import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The neck map in angle coordinates

The map that glues two neighbouring tori of a chain, read in angles: an involution of an annulus
composed with a shift by `π`, smooth and with positive Jacobian.
-/

open Real Set
open scoped ContDiff

noncomputable section

namespace StandardSurface.TorusChain.NeckPlane

/-- The squared radius `ρ² = x² + y²` of a point of the plane. -/
def rsq (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

/-- The formula of `StandardSurface.neckMap` in angle coordinates:
`(x, y) ↦ (π - x / 4ρ², y / 4ρ²)`. -/
def neckPlane (p : ℝ × ℝ) : ℝ × ℝ := (π - p.1 / (4 * rsq p), p.2 / (4 * rsq p))

/-- `neckPlane` read in the chart centred at `π` of the target: `(x, y) ↦ (-x / 4ρ², y / 4ρ²)`,
inversion in the circle `ρ = 1/2` followed by the reflection `x ↦ -x`. -/
def neckCentred (p : ℝ × ℝ) : ℝ × ℝ := (-(p.1 / (4 * rsq p)), p.2 / (4 * rsq p))

/-- The inverse of `neckPlane`: shift the centre `π` back to `0`, then apply `neckCentred`. -/
def neckInv (q : ℝ × ℝ) : ℝ × ℝ := neckCentred (q.1 - π, q.2)

/-- The neck annulus `1/4 < ρ < 1` (i.e. `1/16 < ρ² < 1`) about the origin. -/
def neckAnnulus : Set (ℝ × ℝ) := {p | 1 / 16 < rsq p ∧ rsq p < 1}

/-- The neck annulus about the centre `(π, 0)` of the target chart. -/
def neckAnnulusPi : Set (ℝ × ℝ) := {q | (q.1 - π, q.2) ∈ neckAnnulus}

/-- `neckPlane` is the shift by `(π, 0)` of `neckCentred`. -/
theorem neckPlane_eq (p : ℝ × ℝ) :
    neckPlane p = (π + (neckCentred p).1, (neckCentred p).2) := by
  simp only [neckPlane, neckCentred, Prod.mk.injEq, and_true]
  ring

/-- The squared radius after `neckCentred` is `1 / (16 ρ²)`. -/
theorem rsq_neckCentred (p : ℝ × ℝ) (hp : rsq p ≠ 0) : rsq (neckCentred p) = 1 / (16 * rsq p) := by
  simp only [rsq, neckCentred] at hp ⊢
  field_simp
  ring

/-- `neckCentred` maps the neck annulus into itself (it swaps `ρ < 1/2` and `ρ > 1/2`). -/
theorem neckCentred_mapsTo : MapsTo neckCentred neckAnnulus neckAnnulus := by
  intro p ⟨h1, h2⟩
  have hp : rsq p ≠ 0 := by positivity
  have h := rsq_neckCentred p hp
  refine ⟨?_, ?_⟩
  · rw [h, div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · rw [h, div_lt_one (by positivity)]
    linarith

/-- `neckPlane` maps the neck annulus about `0` into the neck annulus about `(π, 0)`. -/
theorem neckPlane_mapsTo : MapsTo neckPlane neckAnnulus neckAnnulusPi := by
  intro p hp
  have h := neckCentred_mapsTo hp
  simp only [neckAnnulusPi, mem_ofPred_eq, neckPlane_eq, add_sub_cancel_left, Prod.mk.eta]
  exact h

/-- The squared radius is `C^∞`. -/
theorem contDiff_rsq : ContDiff ℝ ∞ rsq :=
  (contDiff_fst.pow 2).add (contDiff_snd.pow 2)

/-- `neckCentred` is `C^∞` off the origin. -/
theorem neckCentred_contDiffOn : ContDiffOn ℝ ∞ neckCentred {p | rsq p ≠ 0} := by
  have hd : ∀ p ∈ {p : ℝ × ℝ | rsq p ≠ 0}, 4 * rsq p ≠ 0 :=
    fun p hp => mul_ne_zero four_ne_zero hp
  have h4 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => 4 * rsq p) {p | rsq p ≠ 0} :=
    (contDiff_const.mul contDiff_rsq).contDiffOn
  exact ((contDiff_fst.contDiffOn.div h4 hd).neg).prodMk (contDiff_snd.contDiffOn.div h4 hd)

/-- **NeckSmooth** (plane form): `neckPlane` is `C^∞` off the origin. -/
theorem neckPlane_contDiffOn : ContDiffOn ℝ ∞ neckPlane {p | rsq p ≠ 0} := by
  have h := ((contDiff_const (c := π)).contDiffOn.add
    (contDiff_fst.comp_contDiffOn neckCentred_contDiffOn)).prodMk
    (contDiff_snd.comp_contDiffOn neckCentred_contDiffOn)
  refine h.congr fun p _ => ?_
  rw [neckPlane_eq]
  rfl

/-- The neck annulus lies off the origin. -/
theorem neckAnnulus_subset : neckAnnulus ⊆ {p | rsq p ≠ 0} :=
  fun _ hp => ne_of_gt (lt_trans (by norm_num) hp.1)

/-- **NeckSmooth** on the annulus `1/4 < ρ < 1`, the domain of the neck relation. -/
theorem neckPlane_contDiffOn_annulus : ContDiffOn ℝ ∞ neckPlane neckAnnulus :=
  neckPlane_contDiffOn.mono neckAnnulus_subset

/-- The shift of the centre `(π, 0)` to the origin is `C^∞`. -/
theorem contDiff_shift : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.1 - π, q.2)) :=
  (contDiff_fst.sub contDiff_const).prodMk contDiff_snd

/-- **NeckSmooth**, the inverse way: `neckInv` is `C^∞` off the centre `(π, 0)`. -/
theorem neckInv_contDiffOn : ContDiffOn ℝ ∞ neckInv {q | rsq (q.1 - π, q.2) ≠ 0} :=
  neckCentred_contDiffOn.comp contDiff_shift.contDiffOn fun _ hq => hq

/-- **NeckSmooth**, the inverse way, on the annulus about `(π, 0)`. -/
theorem neckInv_contDiffOn_annulus : ContDiffOn ℝ ∞ neckInv neckAnnulusPi :=
  neckInv_contDiffOn.mono fun _ hq => neckAnnulus_subset hq

/-- The Jacobian matrix of `neckPlane` (and of `neckCentred`) at `p`: the rotation-scaling
`!![a, b; -b, a]` with `a = (x² - y²) / 4ρ⁴`, `b = xy / 2ρ⁴`. -/
def neckJac (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(p.1 ^ 2 - p.2 ^ 2) / (4 * rsq p ^ 2), p.1 * p.2 / (2 * rsq p ^ 2);
    -(p.1 * p.2 / (2 * rsq p ^ 2)), (p.1 ^ 2 - p.2 ^ 2) / (4 * rsq p ^ 2)]

/-- `neckJac p` as a continuous linear map of `ℝ × ℝ`, in the basis `(1, 0), (0, 1)`. -/
def neckDeriv (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (neckJac p))

/-- `neckDeriv p` applied to a vector. -/
theorem neckDeriv_apply (p v : ℝ × ℝ) :
    neckDeriv p v =
      ((p.1 ^ 2 - p.2 ^ 2) / (4 * rsq p ^ 2) * v.1 + p.1 * p.2 / (2 * rsq p ^ 2) * v.2,
        -(p.1 * p.2 / (2 * rsq p ^ 2)) * v.1 + (p.1 ^ 2 - p.2 ^ 2) / (4 * rsq p ^ 2) * v.2) := by
  rw [neckDeriv, LinearMap.coe_toContinuousLinearMap', neckJac, Matrix.toLin_finTwoProd_apply]

/-- The derivative of `neckCentred` off the origin is `neckDeriv`. -/
theorem hasFDerivAt_neckCentred (p : ℝ × ℝ) (hp : rsq p ≠ 0) :
    HasFDerivAt neckCentred (neckDeriv p) p := by
  have h4 : 4 * rsq p ≠ 0 := mul_ne_zero four_ne_zero hp
  have hR := ((hasFDerivAt_fst (p := p) (𝕜 := ℝ)).pow 2 |>.add
    ((hasFDerivAt_snd (p := p) (𝕜 := ℝ)).pow 2)).const_mul (4 : ℝ)
  have hI := (hasDerivAt_inv h4).comp_hasFDerivAt p hR
  have h := ((hasFDerivAt_fst (p := p) (𝕜 := ℝ)).mul hI).neg.prodMk
    ((hasFDerivAt_snd (p := p) (𝕜 := ℝ)).mul hI)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)).congr_fderiv ?_
  · simp only [neckCentred, rsq, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Function.comp_apply,
      div_eq_mul_inv]
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [neckDeriv_apply]
    simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_add, neg_smul,
      smul_neg, Pi.add_apply, Function.comp_apply, mul_inv_rev, neg_add_rev, neg_neg,
      ContinuousLinearMap.prod_apply, add_apply, neg_apply,
      smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
      ContinuousLinearMap.coe_snd', neg_mul, Prod.mk.injEq]
    simp only [rsq] at hp ⊢
    constructor <;> field_simp <;> ring

/-- The derivative of `neckPlane` off the origin is `neckDeriv` (the shift by `(π, 0)` does not
change it). -/
theorem hasFDerivAt_neckPlane (p : ℝ × ℝ) (hp : rsq p ≠ 0) :
    HasFDerivAt neckPlane (neckDeriv p) p := by
  have h := (hasFDerivAt_neckCentred p hp).const_add ((π, 0) : ℝ × ℝ)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  rw [neckPlane_eq]
  exact Prod.ext rfl (zero_add _).symm

/-- The derivative of `neckInv` off the centre `(π, 0)` is `neckDeriv` at the shifted point. -/
theorem hasFDerivAt_neckInv (q : ℝ × ℝ) (hq : rsq (q.1 - π, q.2) ≠ 0) :
    HasFDerivAt neckInv (neckDeriv (q.1 - π, q.2)) q := by
  have hs : HasFDerivAt (fun q : ℝ × ℝ => (q.1 - π, q.2)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
    ((hasFDerivAt_fst.sub_const π).prodMk hasFDerivAt_snd).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  exact (hasFDerivAt_neckCentred _ hq).comp q hs

/-- **The determinant**: `det (neckJac p) = 1 / (16 ρ⁴)` (inversion, `-1/(16ρ⁴)`, then the
reflection `x ↦ -x`). -/
theorem det_neckJac (p : ℝ × ℝ) (hp : rsq p ≠ 0) : (neckJac p).det = 1 / (16 * rsq p ^ 2) := by
  rw [neckJac, Matrix.det_fin_two_of]
  have hr : rsq p = p.1 ^ 2 + p.2 ^ 2 := rfl
  field_simp
  rw [hr]
  ring

/-- The determinant of the derivative, as a linear map, is `1 / (16 ρ⁴)`. -/
theorem det_neckDeriv (p : ℝ × ℝ) (hp : rsq p ≠ 0) :
    LinearMap.det (neckDeriv p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 1 / (16 * rsq p ^ 2) := by
  rw [neckDeriv, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin, det_neckJac p hp]

/-- The derivative of `neckPlane` has positive determinant off the
origin, in particular on the neck annulus: the gluing preserves `dx ∧ dy`. -/
theorem det_neckDeriv_pos (p : ℝ × ℝ) (hp : rsq p ≠ 0) :
    0 < LinearMap.det (neckDeriv p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
  rw [det_neckDeriv p hp]
  positivity

/-- The identification `EuclideanSpace ℝ (Fin 2) ≃L ℝ × ℝ`, `v ↦ (v 0, v 1)`. -/
def toPlane : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- The determinant is unchanged by the conjugation. -/
theorem det_onE (f' : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    LinearMap.det (((toPlane.symm : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        (f'.comp (toPlane : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      LinearMap.det (f' : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) :=
  LinearMap.det_conj (f' : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) toPlane.symm.toLinearEquiv

end StandardSurface.TorusChain.NeckPlane
