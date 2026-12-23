/-
Bounded inverses for two curves at rest, at pairs near the explicit ones.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingPartners
import Canon.Lemmas.SeibergWitten.VortexSurface.StripRestingBounds

/-!
# Curves at rest and the pairs near them

A wide curve at rest is exchanged with a partner. Then the coupled static operators of both curves
have bounded inverses at all pairs near the explicit ones, and the bound does not depend on the
scale.

## Main result

* `SeibergWitten.VortexSurface.StripSize.HasRestingBounds.exists_areBoundedEnds`: **these bounds.**
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot Set
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

open private WideCurve.IsStaticEnd.of_isPairOperator from
  Canon.Lemmas.SeibergWitten.VortexSurface.RestingPartners

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {g : ℕ}

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}
  {X : WideCurve Y g}

/-- **Bounded inverses near two curves at rest** which can be exchanged: one number bounds the
inverses of the coupled static operators at all pairs `x` and `x'` near the explicit ones, at all
large scales. -/
theorem StripSize.HasRestingBounds.exists_areBoundedEnds (hZ : Z.HasRestingBounds f η)
    {w : ℝ → Y → Fin 3 → ℝ} {θ : ℝ → Y → ℝ} {A φ : ℝ → ℝ → Y → ℍ[ℝ]}
    {z : ℝ → ℝ → MonopoleFloer.Field Y} {Q : Partner Y g} (hX : X.Z = ∅)
    (h : X.HasLine he u Z f θ (m := 0) (n := 0) nofun (fun _ => nofun) A φ z)
    (hQ : X.HasPartner he u w Z f θ (m := 0) nofun A φ Q)
    (hP : (Q.firstCopy he u w θ A φ X).HasMildChange) (hP' : Q.toCurveCopy.HasMildChange)
    (hS : (greenOperator Z.green (.const ℝ (X.stripTerm Z 0))).IsInvertible)
    (hS' : (greenOperator Z.green (.const ℝ (Q.curve.stripTerm Z 0))).IsInvertible)
    (hA : ∀ ρ t, A ρ t = A ρ 0 ∧ φ ρ t = φ ρ 0) : ∃ M ≥ 0, ∀ᶠ ρ in atTop,
      ∀ {x x' : MonopoleFloer.Field Y}, IsNearStart he u ρ (A ρ 0) (φ ρ 0) x →
      IsNearStart Q.isFrame Q.field ρ (Q.form ρ 0) (Q.spinor ρ 0) x' →
      ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
        {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {β : H →L[ℝ] H}
        {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H}
        {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'} {β' : H' →L[ℝ] H'}
        {s' : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B J C},
        (∀ V V', IsTestField univ V → IsTestField univ V' →
          ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
        IsPairOperator he u ι R (.const ℝ β) (fun _ => A ρ 0) (fun _ => φ ρ 0) →
        IsPairOperator Q.isFrame Q.field ι' R' (.const ℝ β') (fun _ => Q.form ρ 0)
          (fun _ => Q.spinor ρ 0) →
        X.IsStaticEnd he u Z f η ρ (fun y => imQ (x.1 y)) x.2 ι R s →
        Q.curve.IsStaticEnd Q.isFrame Q.field Z f η ρ (fun y => imQ (x'.1 y)) x'.2 ι' R' s' →
        (∀ {s}, Q.curve.IsStaticEnd Q.isFrame Q.field Z f η ρ (Q.form ρ 0) (Q.spinor ρ 0) ι' R' s →
          Q.IsCopy w he u Z f η ρ ι R ι' R' s B J C) →
          AreBoundedEnds M Z.green (adjoint R) Z.green (adjoint R') J C (Z.M / Z.r) s s' := by
  obtain ⟨K₀, h1⟩ := hZ hX h hQ hP hP' hS hS' hA
  obtain ⟨K, hK, hK1⟩ : ∃ K ≥ K₀, 1 ≤ K := ⟨max K₀ 1, le_max_left _ _, le_max_right _ _⟩
  have hs := h.isWide.isCurveSetting
  have hs' := hQ.exists_hasLine.isWide.isCurveSetting
  obtain ⟨ρ₀, h2⟩ := exists_areBoundedEnds_of_isNearStart (he := he) (he' := Q.isFrame)
    hs.contMDiff_field hs.field_ne_zero hs'.contMDiff_field hs'.field_ne_zero hK1
  refine ⟨2 * K + 1, by linarith, ?_⟩
  filter_upwards [h1 K hK, eventually_ge_atTop ρ₀] with ρ h1 hρ
  intro x x' hx hx' H H' _ _ _ _ _ _ ι R β s ι' R' β' s' B J C hι hβ hβ' ha ha' hJ
  have h3 := hJ (WideCurve.IsStaticEnd.of_isPairOperator ha' hβ')
  obtain ⟨h4, -, h5, h6, h7, -, h8⟩ := h1 hι (WideCurve.IsStaticEnd.of_isPairOperator ha hβ) h3
  refine h2 hρ hx hx' hι (fun V V' hV hV' => h3.inner_eq hV hV') hβ ha.isPairOperator hβ'
    ha'.isPairOperator h3.isComplexFor (J.opNorm_le_bound (by linarith) fun x => ?_) h4.1.le ?_ h8
      h5 h6 h7
  · rw [h3.norm_apply]
    exact le_mul_of_one_le_left (norm_nonneg _) hK1
  · rw [← ha'.stripTerm_eq 0]
    exact hS'

end SeibergWitten.VortexSurface
