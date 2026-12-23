/-
Cones about the axes and their coordinates.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Cones about the axes

A Euclidean space without the origin is covered by open cones about the half axes, with a partition
of unity homogeneous of degree zero.  The cone about the half axis `±e_k` has as coordinates the
distance `a` along the axis and the point `w` where the ray meets the affine hyperplane `±e_k`.

## Main definitions

* `QuantisationTheory.BVBFV.insertCoord`, `QuantisationTheory.BVBFV.removeCoord`: a coordinate and
  the others.
* `QuantisationTheory.BVBFV.coneMap`: the coordinates of the cone.
* `QuantisationTheory.BVBFV.coneWeight`: the partition.
* `QuantisationTheory.BVBFV.annulusCutoff`: the complement of a ball in units of a shrinking scale.

## Main results

* `QuantisationTheory.BVBFV.det_fderiv_coneMap`: the Jacobian.
* `QuantisationTheory.BVBFV.setIntegral_cone`: the integral over a cone.
* `QuantisationTheory.BVBFV.sum_coneWeight`: the weights add up to one.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Function
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ}

/-- The coordinate `k` and the other coordinates, as one point. -/
def insertCoord (k : Fin (n + 1)) :
    ℝ × EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (ContinuousLinearMap.fst ℝ ℝ _).smulRight (EuclideanSpace.single k (1 : ℝ)) +
    ∑ j, ((EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ ℝ _)).smulRight
      (EuclideanSpace.single (k.succAbove j) (1 : ℝ))

/-- The coordinates other than the coordinate `k`. -/
def removeCoord (k : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ∑ j, (EuclideanSpace.proj (k.succAbove j)).smulRight (EuclideanSpace.single j (1 : ℝ))

variable (k : Fin (n + 1)) (a : ℝ) (w : EuclideanSpace ℝ (Fin n))

@[simp] theorem insertCoord_apply_same : insertCoord k (a, w) k = a := by
  simp [insertCoord]

@[simp] theorem insertCoord_apply_succAbove (j : Fin n) :
    insertCoord k (a, w) (k.succAbove j) = w j := by
  simp [insertCoord, Fin.succAbove_ne, Pi.single_apply]

@[simp] theorem removeCoord_apply (y : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    removeCoord k y j = y (k.succAbove j) := by
  simp [removeCoord, Pi.single_apply]

theorem euclidean_ext {y y' : EuclideanSpace ℝ (Fin (n + 1))} (h : y k = y' k)
    (h' : ∀ j, y (k.succAbove j) = y' (k.succAbove j)) : y = y' := by
  ext i
  rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
  exacts [h, h' j]

@[simp] theorem removeCoord_insertCoord : removeCoord k (insertCoord k (a, w)) = w := by
  ext j
  simp

@[simp] theorem insertCoord_removeCoord (y : EuclideanSpace ℝ (Fin (n + 1))) :
    insertCoord k (y k, removeCoord k y) = y :=
  euclidean_ext k (by simp) (by simp)

theorem insertCoord_injective : Injective (insertCoord k) := fun ⟨a, w⟩ ⟨a', w'⟩ h =>
  Prod.ext (by simpa using congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y k) h)
    (by simpa using congrArg (removeCoord k) h)

/-- Splitting off one coordinate keeps the volume. -/
theorem measurePreserving_insertCoord : MeasurePreserving (insertCoord k) := by
  have h := (PiLp.volume_preserving_toLp (Fin (n + 1))).comp
    (((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm _).comp
      ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_ofLp (Fin n))))
  convert h using 1
  swap
  · exact Measure.volume_eq_prod ..
  funext ⟨a, w⟩
  refine euclidean_ext k ?_ fun j => ?_ <;> simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem measurableEmbedding_insertCoord : MeasurableEmbedding (insertCoord k) :=
  (LinearMap.isClosedEmbedding_of_injective (f := (insertCoord k).toLinearMap)
    (LinearMap.ker_eq_bot.2 (insertCoord_injective k))).measurableEmbedding

/-- The sign `±1`. -/
def coneSign (σ : Bool) : ℝ :=
  bif σ then 1 else -1

theorem coneSign_mul_self (σ : Bool) : coneSign σ * coneSign σ = 1 := by
  cases σ <;> simp [coneSign]

theorem abs_coneSign (σ : Bool) : |coneSign σ| = 1 := by
  cases σ <;> simp [coneSign]

variable (σ : Bool)

/-- The direction in the cone with the other coordinates `w`. -/
def coneVector (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  insertCoord k (coneSign σ, w)

/-- The coordinates of the cone about the half axis: `y ↦ y_k (± e_k + w)`. -/
def coneMap (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  y k • coneVector k σ (removeCoord k y)

theorem contDiff_coneVector : ContDiff ℝ ∞ (coneVector k σ) :=
  (insertCoord k).contDiff.comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_coneMap : ContDiff ℝ ∞ (coneMap k σ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.smul
    ((contDiff_coneVector k σ).comp (removeCoord k).contDiff)

theorem one_le_norm_coneVector : 1 ≤ ‖coneVector k σ w‖ := by
  have h := PiLp.norm_apply_le (coneVector k σ w) k
  rwa [coneVector, insertCoord_apply_same, Real.norm_eq_abs, abs_coneSign] at h

theorem coneVector_ne_zero : coneVector k σ w ≠ 0 := fun h => by
  have := one_le_norm_coneVector k w σ
  simp [h] at this
  linarith

theorem hasFDerivAt_coneMap (y : EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt (coneMap k σ) (y k • ((insertCoord k).comp
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).prod (removeCoord k))) +
      (EuclideanSpace.proj k).smulRight (coneVector k σ (removeCoord k y))) y :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.smul ((insertCoord k).hasFDerivAt.comp y
    ((hasFDerivAt_const (coneSign σ) y).prodMk (removeCoord k).hasFDerivAt))

/-- **The Jacobian** of the coordinates of a cone. -/
theorem det_fderiv_coneMap {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y k ≠ 0) :
    (fderiv ℝ (coneMap k σ) y).det = coneSign σ * y k ^ n := by
  classical
  set θ := coneVector k σ (removeCoord k y)
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  rw [(hasFDerivAt_coneMap k σ y).fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.diagonal fun _ => y k
  have hT : LinearMap.toMatrix b b (↑(y k • ((insertCoord k).comp
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).prod (removeCoord k))) +
      (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight θ)) =
      A.updateCol k fun i => ∑ j, (θ j / y k) • A i j := by
    ext i j
    simp only [b, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, Matrix.updateCol_apply]
    rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨j, rfl⟩
    · have h0 : removeCoord j (EuclideanSpace.single j (1 : ℝ)) = 0 := by
        ext l; simp [Fin.succAbove_ne]
      simp [A, Matrix.diagonal_apply, h0, div_mul_cancel₀ _ hy, Prod.mk_zero_zero]
    · rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨i, rfl⟩
      · simp [A, Fin.succAbove_ne, Fin.succAbove_ne i j |>.symm]
      · simp [A, Matrix.diagonal_apply, Fin.succAbove_ne]
  rw [hT, Matrix.det_updateCol_sum, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, pow_succ, show θ k = coneSign σ from insertCoord_apply_same ..]
  field_simp

theorem coneSign_mul_coneMap (y : EuclideanSpace ℝ (Fin (n + 1))) :
    coneSign σ * coneMap k σ y k = y k := by
  rw [coneMap, PiLp.smul_apply, smul_eq_mul, coneVector, insertCoord_apply_same, mul_left_comm,
    coneSign_mul_self, mul_one]

theorem injOn_coneMap : InjOn (coneMap k σ) {y | 0 < y k} := fun y hy y' hy' h => by
  have ha : y k = y' k := by rw [← coneSign_mul_coneMap k σ y, h, coneSign_mul_coneMap]
  refine euclidean_ext k ha fun j => mul_left_cancel₀ (ne_of_gt hy) ?_
  have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v (k.succAbove j)) h
  simpa [coneMap, coneVector, ha] using this

theorem image_coneMap (D : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    coneMap k σ '' ({y | 0 < y k} ∩ coneMap k σ ⁻¹' D) = D ∩ {v | 0 < coneSign σ * v k} := by
  ext v
  constructor
  · rintro ⟨y, ⟨hy, hyD⟩, rfl⟩
    exact ⟨hyD, by rwa [mem_ofPred_eq, coneSign_mul_coneMap]⟩
  · rintro ⟨hvD, hv⟩
    set a := coneSign σ * v k with ha
    refine ⟨insertCoord k (a, a⁻¹ • removeCoord k v), ?_⟩
    have h : coneMap k σ (insertCoord k (a, a⁻¹ • removeCoord k v)) = v := by
      refine euclidean_ext k ?_ fun j => ?_
      · simp [coneMap, coneVector, ha, mul_comm (coneSign σ) (v k), mul_assoc, coneSign_mul_self]
      · have ha0 : a ≠ 0 := ne_of_gt hv
        simp [coneMap, coneVector, mul_inv_cancel_left₀ ha0]
    exact ⟨⟨by rw [mem_ofPred_eq, insertCoord_apply_same]; exact hv,
      by rw [mem_preimage, h]; exact hvD⟩, h⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Integrability on a cone in its coordinates. -/
theorem integrableOn_cone_iff {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hD : MeasurableSet D)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → W) :
    IntegrableOn f (D ∩ {v | 0 < coneSign σ * v k}) ↔
      IntegrableOn (fun y => y k ^ n • f (coneMap k σ y))
        ({y | 0 < y k} ∩ coneMap k σ ⁻¹' D) := by
  have hs : MeasurableSet ({y | 0 < y k} ∩ coneMap k σ ⁻¹' D) :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous).measurableSet.inter
      ((contDiff_coneMap k σ).continuous.measurable hD)
  rw [← image_coneMap, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
    (fun y _ => ((contDiff_coneMap k σ).differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt)
    ((injOn_coneMap k σ).mono inter_subset_left)]
  refine integrableOn_congr_fun (fun y hy => ?_) hs
  rw [det_fderiv_coneMap k σ hy.1.ne', abs_mul, abs_coneSign, one_mul,
    abs_of_pos (pow_pos hy.1 n)]

/-- **The integral over a cone** in its coordinates. -/
theorem setIntegral_cone {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hD : MeasurableSet D)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → W) :
    ∫ v in D ∩ {v | 0 < coneSign σ * v k}, f v =
      ∫ y in {y | 0 < y k} ∩ coneMap k σ ⁻¹' D, y k ^ n • f (coneMap k σ y) := by
  have hs : MeasurableSet ({y | 0 < y k} ∩ coneMap k σ ⁻¹' D) :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous).measurableSet.inter
      ((contDiff_coneMap k σ).continuous.measurable hD)
  rw [← image_coneMap, integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun y _ => ((contDiff_coneMap k σ).differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt)
    ((injOn_coneMap k σ).mono inter_subset_left)]
  refine setIntegral_congr_fun hs fun y hy => ?_
  rw [det_fderiv_coneMap k σ hy.1.ne', abs_mul, abs_coneSign, one_mul,
    abs_of_pos (pow_pos hy.1 n)]

/-- The bump of the cone about a half axis. -/
def coneBump (v : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  expNegInvGlue (coneSign σ * v k / ‖v‖ - ((n : ℝ) + 2)⁻¹)

/-- **The weight** of the cone about a half axis. -/
def coneWeight (v : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  coneBump k σ v / ∑ i : Fin (n + 1) × Bool, coneBump i.1 i.2 v

theorem coneBump_pos_iff (v : EuclideanSpace ℝ (Fin (n + 1))) :
    0 < coneBump k σ v ↔ ((n : ℝ) + 2)⁻¹ < coneSign σ * v k / ‖v‖ := by
  rw [← sub_pos (a := coneSign σ * v k / ‖v‖)]
  refine ⟨fun h => ?_, expNegInvGlue.pos_of_pos⟩
  by_contra h'
  rw [coneBump, expNegInvGlue.zero_of_nonpos (not_lt.1 h')] at h
  exact lt_irrefl _ h

theorem sum_coneBump_pos {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    0 < ∑ i : Fin (n + 1) × Bool, coneBump i.1 i.2 v := by
  refine Finset.sum_pos' (fun i _ => expNegInvGlue.nonneg _) ?_
  by_contra h
  push Not at h
  have hc : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
  have hle : ∀ i, |v i| ≤ ‖v‖ * ((n : ℝ) + 2)⁻¹ := fun i => by
    rw [← div_le_iff₀' (norm_pos_iff.2 hv)]
    have h1 := not_lt.1 fun hp => (h (i, true) (Finset.mem_univ _)).not_gt
      ((coneBump_pos_iff i true v).2 hp)
    have h2 := not_lt.1 fun hp => (h (i, false) (Finset.mem_univ _)).not_gt
      ((coneBump_pos_iff i false v).2 hp)
    simp only [coneSign, cond_true, cond_false, one_mul, neg_one_mul, neg_div] at h1 h2
    rcases abs_choice (v i) with e | e <;> rw [e] <;> first | exact h1 | (rw [neg_div]; exact h2)
  have hsq : ‖v‖ ^ 2 ≤ ((n : ℝ) + 1) * (‖v‖ * ((n : ℝ) + 2)⁻¹) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => sq_le_sq' ?_ ?_).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]) <;>
      linarith [hle i, abs_le.1 (hle i)]
  have hlt : ((n : ℝ) + 1) * ((n : ℝ) + 2)⁻¹ ^ 2 < 1 := by
    rw [inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  nlinarith [mul_pos (sub_pos.2 hlt) (pow_pos (norm_pos_iff.2 hv) 2)]

/-- **The weights add up to one.** -/
theorem sum_coneWeight {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    ∑ i : Fin (n + 1) × Bool, coneWeight i.1 i.2 v = 1 := by
  simp only [coneWeight]
  rw [← Finset.sum_div, div_self (sum_coneBump_pos hv).ne']

theorem coneWeight_smul {r : ℝ} (hr : 0 < r) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    coneWeight k σ (r • v) = coneWeight k σ v := by
  simp only [coneWeight, coneBump, norm_smul, Real.norm_eq_abs, abs_of_pos hr, PiLp.smul_apply,
    smul_eq_mul, mul_left_comm (coneSign _) r, mul_div_mul_left _ _ hr.ne']

theorem contDiffAt_coneWeight {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (coneWeight k σ) v := by
  have h : ∀ i σ', ContDiffAt ℝ ∞ (coneBump (n := n) i σ') v := fun i σ' =>
    expNegInvGlue.contDiff.contDiffAt.comp v
      (((contDiffAt_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt).div
        (contDiffAt_norm ℝ hv) (norm_ne_zero_iff.2 hv)).sub contDiffAt_const)
  exact (h k σ).div (ContDiffAt.sum fun i _ => h i.1 i.2) (sum_coneBump_pos hv).ne'

theorem contDiff_coneWeight_coneVector :
    ContDiff ℝ ∞ fun w => coneWeight k σ (coneVector k σ w) :=
  contDiff_iff_contDiffAt.2 fun w => (contDiffAt_coneWeight k σ (coneVector_ne_zero k w σ)).comp w
    (contDiff_coneVector k σ).contDiffAt

theorem coneSign_mul_pos_of_coneWeight_ne_zero {v : EuclideanSpace ℝ (Fin (n + 1))}
    (h : coneWeight k σ v ≠ 0) : 0 < coneSign σ * v k := by
  have hb : 0 < coneBump k σ v :=
    (expNegInvGlue.nonneg _).lt_of_ne' fun h0 => h (by simp [coneWeight, coneBump, h0])
  by_contra h'
  have := (coneBump_pos_iff k σ v).1 hb
  linarith [inv_pos.2 (show (0 : ℝ) < (n : ℝ) + 2 by positivity),
    div_nonpos_of_nonpos_of_nonneg (not_lt.1 h') (norm_nonneg v)]

/-- The weight lives on bounded coordinates. -/
theorem norm_le_of_coneWeight_ne_zero (h : coneWeight k σ (coneVector k σ w) ≠ 0) :
    ‖w‖ ≤ n + 2 ∧ ‖coneVector k σ w‖ ≤ n + 2 := by
  have hb : 0 < coneBump k σ (coneVector k σ w) :=
    (expNegInvGlue.nonneg _).lt_of_ne' fun h0 => h (by simp [coneWeight, coneBump, h0])
  have h1 := (coneBump_pos_iff k σ _).1 hb
  rw [coneVector, insertCoord_apply_same, coneSign_mul_self, one_div] at h1
  have hpos : 0 < ‖coneVector k σ w‖ := one_pos.trans_le (one_le_norm_coneVector k w σ)
  have h2 : ‖coneVector k σ w‖ ≤ n + 2 := ((inv_lt_inv₀ (by positivity) hpos).1 h1).le
  refine ⟨le_trans ?_ h2, h2⟩
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_succAbove _ k]
  simp [coneVector, sq_nonneg]

/-- A bump equal to one on the unit ball and zero outside twice it. -/
def unitBump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
  ⟨1, 2, one_pos, one_lt_two⟩

theorem unitBump_eq_one {v : EuclideanSpace ℝ (Fin (n + 1))} (h : ‖v‖ ≤ 1) : unitBump n v = 1 :=
  (unitBump n).one_of_mem_closedBall (by simpa [unitBump] using h)

theorem unitBump_eq_zero {v : EuclideanSpace ℝ (Fin (n + 1))} (h : 2 ≤ ‖v‖) : unitBump n v = 0 :=
  (unitBump n).zero_of_le_dist (by simpa [unitBump] using h)

/-- Outside the ball in units of the scale `p.1`, continued by one to the scale zero. -/
def annulusCutoff (p : ℝ × EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  if p.1 = 0 then 1 else 1 - unitBump n (p.1⁻¹ • p.2)

theorem contDiffAt_annulusCutoff {p : ℝ × EuclideanSpace ℝ (Fin (n + 1))} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ annulusCutoff p := by
  by_cases h : p.1 = 0
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ q in 𝓝 p, 2 * |q.1| ≤ ‖q.2‖ := by
      refine ((continuous_const.mul continuous_fst.abs).continuousAt.eventually_lt
        continuous_snd.norm.continuousAt ?_).mono fun q hq => le_of_lt hq
      simpa [h] using hp
    filter_upwards [hev] with q hq
    by_cases hq0 : q.1 = 0
    · simp [annulusCutoff, hq0]
    · rw [annulusCutoff, if_neg hq0, unitBump_eq_zero, sub_zero]
      rwa [norm_smul, norm_inv, Real.norm_eq_abs, le_inv_mul_iff₀' (abs_pos.2 hq0)]
  · refine ContDiffAt.congr_of_eventuallyEq
      (f := fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => 1 - unitBump n (q.1⁻¹ • q.2))
      (contDiffAt_const.sub ((unitBump n).contDiff.contDiffAt.comp p
        ((contDiffAt_fst.inv h).smul contDiffAt_snd))) ?_
    filter_upwards [continuous_fst.continuousAt.eventually_ne h] with q hq
    simp [annulusCutoff, hq]

end QuantisationTheory.BVBFV

end
