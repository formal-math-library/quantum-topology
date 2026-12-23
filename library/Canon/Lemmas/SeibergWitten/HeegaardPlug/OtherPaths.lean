/-
The paths of limits of static ends for other zero terms.
-/
import Canon.Lemmas.MonopoleFloer.Signs.RebasedEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.OtherEnds

/-!
# The paths of static ends for other zero terms

The path of the limits of a static end is seen from a static operator of a slice, which is given by
a term of order zero. Seen from another one, the path is moved by a constant term.

## Main results

* `SeibergWitten.HeegaardPlug.EndCurve.IsPath.shift`: **the path for another zero term.**
* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.IsPath.exists_of_isInvertible`: the path of a
  label.
-/

open ContinuousLinearMap FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface SymmetricProductSpace UniformSpace
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

/-- **The path of the limits of an end** for the zero term `β'`. -/
theorem EndCurve.IsPath.shift {D : SliceDatum} {g : ℕ}
    {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : D.Slice) → TangentSpace (𝓡 3) y} {v w : D.Slice → Fin 3 → ℝ} {Z : StripSize g} {r : ℝ}
    {β β' : D.ZeroTerm} {X : EndCurve D.Slice g} {l : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    {t : D.Limit} {s : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
    (h : X.IsPath he u v w Z r β l t s) (hβ : (D.line (.const ℝ β)).IsInvertible)
    (hβ' : (D.line (.const ℝ β')).IsInvertible) :
    X.IsPath he u v w Z r β' l t (s.shift (β' - β)) := by
  have h1 := SliceDatum.isOtherGreen_opposite_green hβ hβ'
  rw [← neg_sub β'] at h1
  refine ⟨h.isLimitAt, ?_, fun θ => ?_, h.isStaticEnd.of_isOtherGreen h1⟩
  · change s.start + (β' - β) = β' - t.term
    rw [h.start_eq]
    abel
  · have h2 := (h.isPairOperator θ).of_isOtherGreen h1
    rwa [sub_neg_eq_add] at h2

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d} {n₀ : ℕ}
  {m : Y → Fin 3 → ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The path of the limits of a label** for another zero term. -/
theorem AlignedField.StripLabel.IsPath.exists_of_isInvertible {l : N.StripLabel Ω s n₀ m}
    {Q : DataPath Y V} {v : V} {Z : StripSize (E.genus + 1 - 1)} {r : ℝ}
    {β β₁ : (Q.datum v).ZeroTerm} {x : (Q.datum v).Limit}
    {a : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection (Q.datum v).pairs))} (h : l.IsPath Q v Z r β₁ x a)
    (hβ : ((Q.datum v).line (.const ℝ β)).IsInvertible)
    (hβ₁ : ((Q.datum v).line (.const ℝ β₁)).IsInvertible) :
    ∃ a', l.IsPath Q v Z r β x a' ∧
      ∀ κ z, a.path κ z = a'.path κ z - termSum 0 (adjoint (β - β₁)) :=
  ⟨_, ⟨h.1, h.2.shift hβ₁ hβ⟩, a.path_shift (β - β₁)⟩

end SeibergWitten.HeegaardPlug
