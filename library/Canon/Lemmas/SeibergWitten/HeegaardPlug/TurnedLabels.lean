/-
Paths of limits of static ends with more turns.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairTurns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndTerms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEnds

/-!
# Turned ends

The frame of a static end on the wide strip may have a number of whole turns. With more turns the
end has the same official limit, and the path that leads to its limit in two copies is turned, too.

## Main results

* `SeibergWitten.HeegaardPlug.EndCurve.IsPath.exists_turned`: the path of an end in other frames.
* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.IsPath.exists_turned`: **the path of a label
  with more turns.**
-/

open ContinuousLinearMap FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FloerAnalysis.Orientation FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface UniformSpace
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

/-- The limits at a curve which is turned once more. -/
private theorem exists_turned_aux {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}
    {ρ : ℝ} {A φ : Y → ℍ[ℝ]} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
    {X : WideCurve Y g} {l l' : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    {s : MovedEnd (IntervalFunctions g Z.α Z.β) H}
    (h : (X.turned l).IsStaticEnd he u Z f η ρ A φ ι R s.toCoupledEnd)
    (hl : IsUnitaryFrame l) (hl' : IsUnitaryFrame l') (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (hX : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, X.m j (s, t) = 0 ∧ X.c j (s, t) = 0)
    (hη : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, η j s = 1)
    {k c : IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β}
    (hk : IsFrameTurn l' k c) :
    (X.turned (l * l')).IsStaticEnd he u Z f η ρ A φ ι R
      ⟨(X.turned (l * l')).stripTerm Z 0, s.β₂, s.n ∘L k, s.n' ∘L k⟩ ∧
    k ∘L (X.turned (l * l')).stripTerm Z 0 = c + s.β₁ ∘L k ∧
    ∀ κ z, termSum k (.id ℝ _) ∘L MovedEnd.path ⟨⟨(X.turned (l * l')).stripTerm Z 0, s.β₂,
      s.n ∘L k, s.n' ∘L k⟩, s.start, s.terms⟩ κ z =
        termSum c 0 + s.path κ z ∘L termSum k (.id ℝ _) := by
  have h1 := h.turned hl' hα hβ hX hη hk
  rw [WideCurve.turned_turned hl hl'] at h1
  have h2 := WideCurve.comp_stripTerm_turned (X := X.turned l) hl' hX (by linarith) hk 0
  rw [WideCurve.turned_turned hl hl', h.stripTerm_eq 0] at h2
  exact ⟨h1, h2, MovedEnd.termSum_comp_path (hl'.comp_adjoint hα hβ hk) h2 (fun _ => rfl) rfl rfl⟩

/-- **The path of limits of a turned curve**, and its turn. -/
theorem EndCurve.IsPath.exists_turned {D : SliceDatum} {g : ℕ}
    {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : D.Slice) → TangentSpace (𝓡 3) y} {v w : D.Slice → Fin 3 → ℝ} {Z : StripSize g} {r : ℝ}
    {β : D.ZeroTerm} {X : EndCurve D.Slice g} {l l' : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    {t : D.Limit} {s : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
    (h : X.IsPath he u v w Z r β l t s) (hl : IsUnitaryFrame l) (hl' : IsUnitaryFrame l')
    (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (hX : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, X.curve.m j (s, t) = 0 ∧ X.curve.c j (s, t) = 0)
    (hη : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, Z.cutoff j s = 1)
    {k c : IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β}
    (hk : IsFrameTurn l' k c) :
    ∃ s', X.IsPath he u v w Z r β (l * l') t s' ∧ k ∘L s'.β₁ = c + s.β₁ ∘L k ∧
      ∀ κ z, termSum k (.id ℝ _) ∘L s'.path κ z =
        termSum c 0 + s.path κ z ∘L termSum k (.id ℝ _) := by
  have h1 := exists_turned_aux h.isStaticEnd hl hl' hα hβ hX hη hk
  exact ⟨⟨⟨_, s.β₂, s.n ∘L k, s.n' ∘L k⟩, s.start, s.terms⟩,
    ⟨h.isLimitAt, h.start_eq, h.isPairOperator, h1.1⟩, h1.2⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d} {n₀ : ℕ}
  {r : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} {v : V}
  {m : Y → Fin 3 → ℝ} {Z : StripSize (E.genus + 1 - 1)}

/-- **The path of a label with more turns.** -/
theorem AlignedField.StripLabel.IsPath.exists_turned {β : (Q.datum v).ZeroTerm}
    {l : N.StripLabel Ω s n₀ m} {t a}
    (h : l.IsPath Q v Z r β t a) (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) (hμ : μ ∈ Icc (0 : ℝ) 1)
    (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) (hX : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      l.curve.curve.m j (s, t) = 0 ∧ l.curve.curve.c j (s, t) = 0)
    (hη : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, Z.cutoff j s = 1) {j : ℤ} (hj : |j + l.1.2| ≤ n₀)
    {g c' : IntervalFunctions (E.genus + 1 - 1) Z.α Z.β →L[ℝ] _}
    (hg : IsFrameTurn (N.wholeTurn j) g c') :
    let l' : N.StripLabel Ω s n₀ m := ⟨(l.1.1, j + l.1.2), hj, l.2.2⟩
    ∃ a', l'.IsPath Q v Z r β t a' ∧ g ∘L l'.term Z = c' + l.term Z ∘L g ∧ ∀ κ z,
      termSum g (.id ℝ _) ∘L a'.path κ z = termSum c' 0 + a.path κ z ∘L termSum g (.id ℝ _) := by
  intro l'
  have h1 := EndCurve.IsPath.exists_turned h.2 (isUnitaryFrame_wholeTurn l.1.2 hε hμ)
    (isUnitaryFrame_wholeTurn j hε hμ) hα hβ hX hη hg
  refine h1.imp fun a' h2 => ?_
  have h0 : N.wholeTurn l.1.2 * N.wholeTurn j = N.wholeTurn (j + l.1.2) :=
    funext fun _ => (middleTurn_mul _ j _).trans (by rw [add_comm l.1.2 j]; rfl)
  have h3 : l'.IsPath Q v Z r β t a' := ⟨h.1, h0 ▸ h2.1⟩
  refine ⟨h3, ?_, h2.2.2⟩
  have h4 := h2.2.1
  rw [← h3.2.isStaticEnd.stripTerm_eq 0, ← h.2.isStaticEnd.stripTerm_eq 0] at h4
  exact h4

end SeibergWitten.HeegaardPlug
