/-
The paths of limits of static ends in a plug.
-/
import Canon.Lemmas.MonopoleFloer.Signs.GeneratorSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndTerms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OppositeMonopole
import Canon.Lemmas.SeibergWitten.VortexSurface.EndPaths

/-!
# The paths of limits of static ends

A static end of a plug has an official limit, and in two copies of the plug it has a limit that is
coupled with a wide strip. We show that both are joined by a path of invertible limits. This holds
for all large multiples of the one-form, and then for all data whose frame is opposite to that of
the end.

## Main results

* `SeibergWitten.HeegaardPlug.EndCurve.eventually_exists_isPath`: the path for a static curve.
* `SeibergWitten.HeegaardPlug.AlignedField.IsEndCurve.eventually_exists_isPath`: the path of a
  static end.
* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.exists_isPath`: **the path of a label.**
-/

open ContinuousLinearMap Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FloerAnalysis.Orientation FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface SymmetricProductSpace Topology UniformSpace
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **The path of the limits of a static end** exists, if its monopole is not degenerate. -/
theorem EndCurve.eventually_exists_isPath {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {X : EndCurve Y g} {Z : StripSize g}
    {l : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hX : X.curve.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hs : X.curve.IsStatic Z.c) (hXZ : X.curve.Z = ∅)
    (hS : ∀ t, X.curve.stripTerm Z t = X.curve.stripTerm Z 0) (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η) (hl : IsUnitaryFrame l) {v w : Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w)
    (hvw : ∃ c > 0, ∀ y, c ≤ 1 + w y ⬝ᵥ v y) :
    ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Q : DataPath Y V) (a : V),
      AreOpposite e (Q.datum a).frame u (Q.datum a).field 0 0 →
      (∃ h, ((Q.datum a).perturb (q := fun _ => (r • X.form, 0)) h).IsNondegenerate
        (reverseField (fun _ => X.monopole r) 0)) → ∀ {β : (Q.datum a).ZeroTerm},
      ((Q.datum a).line (.const ℝ β)).IsInvertible → ∃ t s,
        X.IsPath (D := Q.datum a) he u v w Z r β l t s ∧
        ∀ z, (greenOperator (oppositeOperator ((Q.datum a).green β))
          (.const ℝ (s.terms z))).IsInvertible := by
  borelize Y
  obtain ⟨ρ₀, h1⟩ := hX.exists_movedEnd hs hXZ hS
    (VortexLine.exists_isProfile (κ := 1 / 2) (by norm_num)).choose_spec
    (StripSize.isEdgeCutoff_cutoff hη) hl hα hβ
  obtain ⟨c, hc, h2⟩ := hvw
  filter_upwards [eventually_ge_atTop (ρ₀ ^ 2)] with r hr V _ _ Q a hQ h3 β hβ'
  obtain ⟨_, h3⟩ := h3
  obtain ⟨t, ht⟩ := h3.exists_isLimitAt
  obtain ⟨s, h4, h5, h6, h7⟩ := h1 Q a (Real.le_sqrt_of_sq_le hr) hβ' hQ hv hw hc h2 ht
  exact ⟨t, s, ⟨ht, h4, h5, h6⟩, h7⟩

variable {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d} {n₀ : ℕ}
  {m : Y → Fin 3 → ℝ} {Z : StripSize (E.genus + 1 - 1)}

/-- **The path of a static end** exists over all data whose frame is opposite to that of the end,
after any number of whole turns. -/
theorem AlignedField.IsEndCurve.eventually_exists_isPath {k : ℕ} {e : StopEnd E}
    {X : EndCurve Y (E.genus + 1 - 1)} (hX : N.IsEndCurve Ω s k m e X) (hB : 1 / 10 < B)
    (hH : H.core < B) (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) (hμ : μ ≤ 1) (hZ : N.IsStripSize s Z)
    (hk : Z.toStripBounds.IsAtLeast k) (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η)
    (hm : ∀ y, m y ⬝ᵥ m y = 1) (n : ℤ) :
    ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} {v : V},
      Q.direction = m → (Q.frame v = fun k y => -e.1.frame k y) → ∀ {β : (Q.datum v).ZeroTerm},
        ((Q.datum v).line (.const ℝ β)).IsInvertible → ∃ t a,
          X.IsPath (D := Q.datum v) e.1.isFrame (fun y => e.1.vector (m y) y)
            (N.exchangeUnit X.form) (N.exchangeUnit (N.inFrame e.1).field) Z r β (N.wholeTurn n) t
              a ∧
          ∀ z, (greenOperator (oppositeOperator ((Q.datum v).green β))
            (.const ℝ (a.terms z))).IsInvertible := by
  obtain ⟨Λ, hΛ, hΛf, hΛX, -⟩ := hX.exists_line hZ hk
  have hu (y : Y) : direction e.1.isFrame (fun y => e.1.vector (m y) y) y ⬝ᵥ
      direction e.1.isFrame (fun y => e.1.vector (m y) y) y = 1 := by
    have h1 := direction_sum_smul e.1.isFrame (x := y) (n := m)
      ((Finset.sum_congr rfl fun j _ => sq _).trans (hm y))
    rw [show direction e.1.isFrame (fun y => e.1.vector (m y) y) y = m y from h1, hm]
  have h1 : ∃ c > 0, ∀ y, c ≤ 1 + N.exchangeUnit (N.inFrame e.1).field y ⬝ᵥ
      N.exchangeUnit X.form y := by
    rw [hX.form_eq, ← hΛf, ← ExactField.eq_of_form_eq (F := N.inFrame Λ.G₁) (G := N.inFrame e.1)
      Λ.surface.frame_first rfl]
    exact Λ.exists_le_dotProduct.imp fun c hc => ⟨hc.1, hc.2 0⟩
  have hμ0 : 0 < μ := by linarith [Z.r_pos, hZ.r_eq]
  have hα : Z.α ≤ 0 := by
    rw [hZ.α_eq]
    have : 0 ≤ ∑ j, |N.rayPlace s s.strip j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  filter_upwards [hX.isStationary, hX.isNondegenerate, EndCurve.eventually_exists_isPath (X := X)
    (l := N.wholeTurn n) (hΛX ▸ Λ.hasLine.isWide) (hΛX ▸ hΛ.isStatic) (hΛX ▸ hΛ.region_eq)
    (hΛX ▸ hΛ.stripTerm_eq) hα (by linarith [hZ.β_eq]) hη
    (isUnitaryFrame_wholeTurn n hε ⟨hμ0.le, hμ⟩) (by
      rw [hX.form_eq]
      exact AlignedField.contMDiff_exchangeUnit hB hH e.1.contMDiff fun y hy =>
        Λ.surface.eq_zero hu (t := 0) (by rw [hΛf, hy]))
    (AlignedField.contMDiff_exchangeUnit (N := N) hB hH (N.inFrame e.1).contMDiff fun _ =>
      (ExactField.field_eq_zero_iff (F := N.toExactField) (G := N.inFrame e.1) rfl).1) h1] with
    r h2 h3 h4 V _ _ Q v hQ hQv β hβ
  have h5 := (ExactField.areOpposite_smul hQv Q.direction 0).symm
  refine h4 Q v ⟨hQv, hQ ▸ h5.field, fun _ => Prod.ext (neg_neg _).symm neg_zero.symm⟩ ?_ hβ
  rw [hX.form_eq]
  exact (ExactField.exists_isNondegenerate_iff hQv).2 (hQ ▸ ⟨h2, h3⟩)

/-- **The path of a label** exists over all data whose frame is opposite to that of the end. -/
theorem AlignedField.StripLabel.exists_isPath {l : N.StripLabel Ω s n₀ m} {k : ℕ}
    (hl : N.IsEndCurve Ω s k m l.1.1 l.curve) (hB : 1 / 10 < B) (hH : H.core < B)
    (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) (hμ : μ ≤ 1) (hZ : N.IsStripSize s Z)
    (hk : Z.toStripBounds.IsAtLeast k) (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η)
    (hm : ∀ y, m y ⬝ᵥ m y = 1) :
    ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} {v : V},
      Q.direction = m → (Q.frame v = fun k y => -l.1.1.1.frame k y) → ∀ {β : (Q.datum v).ZeroTerm},
        ((Q.datum v).line (.const ℝ β)).IsInvertible → ∃ t a, l.IsPath Q v Z r β t a ∧
          ∀ z, (greenOperator (oppositeOperator ((Q.datum v).green β))
            (.const ℝ (a.terms z))).IsInvertible := by
  filter_upwards [hl.eventually_exists_isPath hB hH hε hμ hZ hk hη hm l.1.2] with r hr V _ _ Q v hQ
    hQv β hβ
  obtain ⟨t, a, h1, h2⟩ := hr hQ hQv hβ
  exact ⟨t, a, ⟨hQv, h1⟩, h2⟩

end SeibergWitten.HeegaardPlug
