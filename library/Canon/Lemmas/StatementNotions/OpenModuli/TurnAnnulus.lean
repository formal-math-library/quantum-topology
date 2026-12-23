/-
The half-turn of the half-annulus.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.StatementNotions.OpenModuli.BorderedSurface
import Canon.Lemmas.StatementNotions.OpenModuli.SurfaceFamily

/-!
# The half-turn of the half-annulus

The half-turn `z ↦ -8 / z` of the half-annulus `1 < |z| < 8` exchanges its ends.

## Main definitions

* `StatementNotions.OpenModuli.turnAnnulus`: the half-turn.
-/

open Set Filter Topology TopologicalSpace Manifold
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

theorem toComplex_ne_zero {z : EuclideanHalfSpace 2} (hz : 1 ≤ ‖z.1‖) : toComplex z.1 ≠ 0 :=
  fun h => by
    rw [← norm_toComplex, h, norm_zero] at hz
    linarith

/-- A map of open parts of the half-plane with a complex derivative respects multiplication by
`i`. -/
theorem mfderiv_timesI_of_hasMFDerivAt {U V : Opens (EuclideanHalfSpace 2)} {f : U → V}
    {g : EuclideanHalfSpace 2 → EuclideanHalfSpace 2} {x : U}
    (hf : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f x) (h : ∀ y, (f y).1 = g y.1) {c : ℂ}
    (hg : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) g x.1 ((toComplex.symm : ℂ →L[ℝ] Plane) ∘L
      (c • ContinuousLinearMap.id ℝ ℂ) ∘L (toComplex : Plane →L[ℝ] ℂ))) (v : Plane) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) f x (timesI v) =
      timesI (show Plane from mfderiv (𝓡∂ 2) (𝓡∂ 2) f x v) := by
  have h1 := mfderiv_comp x ((contMDiff_subtype_val (I := 𝓡∂ 2) (U := V)
    (n := 1)).mdifferentiable one_ne_zero _) hf
  have h2 := mfderiv_comp x hg.mdifferentiableAt ((contMDiff_subtype_val (I := 𝓡∂ 2) (U := U)
    (n := 1)).mdifferentiable one_ne_zero _)
  rw [mfderiv_opens_subtype_val, show Subtype.val ∘ f = g ∘ Subtype.val from funext h, h2,
    mfderiv_opens_subtype_val, hg.mfderiv] at h1
  have h3 : ∀ v : Plane, mfderiv (𝓡∂ 2) (𝓡∂ 2) f x v = toComplex.symm (c * toComplex v) :=
    fun v => (DFunLike.congr_fun h1 v).symm
  have h4 := congrArg (fun v => toComplex (timesI v)) (h3 v)
  simp only [toComplex_timesI, ContinuousLinearEquiv.apply_symm_apply] at h4
  apply toComplex.injective
  rw [h3, ContinuousLinearEquiv.apply_symm_apply, toComplex_timesI]
  exact (mul_left_comm _ _ _).trans h4.symm

/-- The half-turn of the half-annulus, which exchanges its ends. -/
def turnAnnulus (z : halfAnnulus) : halfAnnulus :=
  ⟨halfTurn z.1, by
    have h1 : 1 < ‖z.1.1‖ := z.2.1
    have h8 : ‖z.1.1‖ < 8 := z.2.2
    show 1 < ‖(halfTurn z.1).1‖ ∧ ‖(halfTurn z.1).1‖ < 8
    rw [norm_halfTurn, one_lt_div (by linarith), div_lt_iff₀ (by linarith)]
    constructor <;> linarith⟩

theorem ne_zero_of_mem_halfAnnulus (z : halfAnnulus) : z.1.1 ≠ 0 := fun h => by
  have h1 : 1 < ‖z.1.1‖ := z.2.1
  rw [h, norm_zero] at h1
  linarith

theorem radius_turnAnnulus (z : halfAnnulus) : radius (turnAnnulus z) = 8 / radius z :=
  norm_halfTurn z.1

theorem turnAnnulus_turnAnnulus (z : halfAnnulus) : turnAnnulus (turnAnnulus z) = z :=
  Subtype.ext (halfTurn_halfTurn (ne_zero_of_mem_halfAnnulus z))

theorem isLocalDiffeomorph_turnAnnulus : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ turnAnnulus :=
  isLocalDiffeomorph_codRestrict_opens (f := halfTurn ∘ Subtype.val) (fun z =>
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_subtype_val halfAnnulus z)
      (isLocalDiffeomorphAt_halfTurn (ne_zero_of_mem_halfAnnulus z))) halfAnnulus
        fun z => (turnAnnulus z).2

theorem mfderiv_turnAnnulus_timesI (z : halfAnnulus) (v : Plane) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) turnAnnulus z (timesI v) =
      timesI (show Plane from mfderiv (𝓡∂ 2) (𝓡∂ 2) turnAnnulus z v) :=
  mfderiv_timesI_of_hasMFDerivAt (isLocalDiffeomorph_turnAnnulus.mdifferentiable (by simp) z)
    (fun _ => rfl) (hasMFDerivAt_of_hasDerivAt
      ((hasDerivAt_inv (toComplex_ne_zero z.2.1.le)).const_mul (-8))
      (Eventually.of_forall fun y => (toComplex_halfTurn y).trans (div_eq_mul_inv _ _))) v

theorem tendsto_turnAnnulus :
    Tendsto turnAnnulus (comap radius (𝓝[<] 8)) (comap radius (𝓝[>] 1)) := by
  refine tendsto_comap_iff.2 ?_
  rw [show radius ∘ turnAnnulus = fun z => 8 / radius z from funext radius_turnAnnulus]
  have h : Tendsto (fun r : ℝ => 8 / r) (𝓝[<] 8) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : ContinuousAt (fun r : ℝ => 8 / r) 8 := by fun_prop (disch := norm_num)
      have h2 := h1.tendsto
      rw [div_self (by norm_num)] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 8))]
        with r hr hr0
      exact (one_lt_div hr0).2 hr
  exact h.comp tendsto_comap

theorem turnAnnulus_apply_one (z : halfAnnulus) :
    (turnAnnulus z).1.1 1 * -1 < 0 ↔ z.1.1 1 < 0 := by
  have h := congrArg Complex.re (toComplex_halfTurn z.1)
  have h1 : (-8 / toComplex z.1.1).re = -(8 * z.1.1 1 / Complex.normSq (toComplex z.1.1)) := by
    rw [show (-8 : ℂ) = ((-8 : ℝ) : ℂ) by norm_num, div_eq_mul_inv, Complex.re_ofReal_mul,
      Complex.inv_re]
    show -8 * (z.1.1 1 / _) = _
    ring
  have h2 : (turnAnnulus z).1.1 1 = -(8 * z.1.1 1 / Complex.normSq (toComplex z.1.1)) := h.trans h1
  have h3 : 0 < Complex.normSq (toComplex z.1.1) :=
    Complex.normSq_pos.2 (toComplex_ne_zero z.2.1.le)
  rw [h2, neg_mul_neg, mul_one, div_neg_iff]
  constructor
  · rintro (h | h) <;> linarith
  · exact fun h => .inr ⟨by linarith, h3⟩

end StatementNotions.OpenModuli

end
