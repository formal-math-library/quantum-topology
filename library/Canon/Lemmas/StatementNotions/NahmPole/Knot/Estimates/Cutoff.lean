/-
Cut-off functions on the half space with a straight knot in its boundary.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Adjoint
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Energy
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Profile

/-!
# Cut-off functions at a straight knot

One cut-off vanishes near `y = 0`, the other near the knot and at infinity.  Their derivatives are
at most a multiple of `y⁻¹` and of the inverse distance to the knot, and the system of a product
with a function is that of the field up to the symbol of the derivative.

## Main definitions

* `KapustinWitten.KnotEstimate.heightCutoff`, `knotCutoff`: the cut-off functions.

## Main results

* `KapustinWitten.KnotEstimate.norm_fderiv_heightCutoff`, `norm_fderiv_knotCutoff`: their
  derivatives.
* `KapustinWitten.KnotEstimate.System.op_smul`: the system of a product.
-/

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

/-- The half space `y > 0` in the four coordinates. -/
abbrev upperFour : Set Coord := {z | 0 < z 3}

/-- It is open. -/
theorem isOpen_upperFour : IsOpen upperFour := isOpen_lt continuous_const (continuous_apply 3)

/-- The height as a linear function. -/
abbrev coordHeight : Coord →L[ℝ] ℝ := ContinuousLinearMap.proj 3

/-- A coordinate other than that along the knot is at most the distance to it. -/
theorem abs_le_axisDist (z : Coord) :
    |z 1| ≤ axisDist z ∧ |z 2| ≤ axisDist z ∧ |z 3| ≤ axisDist z := by
  refine ⟨?_, ?_, ?_⟩ <;> refine Real.abs_le_sqrt ?_ <;>
    nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]

/-- The derivative of the square of the distance to the knot. -/
theorem exists_hasFDerivAt_sq_axisDist (z : Coord) :
    ∃ L : Coord →L[ℝ] ℝ, HasFDerivAt (fun w : Coord => w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) L z ∧
      ‖L‖ ≤ 6 * axisDist z := by
  have h : ∀ i : Fin 4, HasFDerivAt (fun w : Coord => w i ^ 2)
      ((2 * z i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) z := fun i => by
    simpa using (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.pow
      (x := z) 2
  refine ⟨_, ((h 1).add (h 2)).add (h 3), ?_⟩
  have hn : ∀ i : Fin 4, ‖(2 * z i) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i‖ ≤ 2 * |z i| := fun i => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_two]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm p i) (by positivity)
  obtain ⟨h1, h2, h3⟩ := abs_le_axisDist z
  exact (norm_add₃_le).trans (by linarith [hn 1, hn 2, hn 3])

/-- A function that vanishes off a compact subset of an open set, on which it is continuous, is
continuous and has compact support. -/
theorem continuous_of_zero_off {G : Type*} [NormedAddCommGroup G] {f : Coord → G} {K : Set Coord}
    (hK : IsCompact K) (hKU : K ⊆ upperFour) (hf : ContinuousOn f upperFour)
    (h0 : ∀ x ∉ K, f x = 0) : Continuous f ∧ HasCompactSupport f :=
  ⟨continuous_of_tsupport fun _ hx => hf.continuousAt (isOpen_upperFour.mem_nhds
      (hKU (closure_minimal (fun y hy => by_contra fun h => Function.mem_support.1 hy (h0 y h))
        hK.isClosed hx))),
    HasCompactSupport.intro hK h0⟩

/-- The integral of such a function is that over the half space. -/
theorem setIntegral_upperFour {f : Coord → ℝ} (h0 : ∀ x ∉ upperFour, f x = 0) :
    ∫ x in upperFour, f x = ∫ x, f x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero h0

/-- The smooth transition of a function has derivative at most twice the bound on its derivative
where its value lies strictly between `0` and `1`, and none where it lies outside `[0, 1]`. -/
theorem norm_fderiv_transition_le {f : Coord → ℝ} {f' : Coord →L[ℝ] ℝ} {z : Coord}
    (hf : HasFDerivAt f f' z) {B : ℝ} (hB0 : 0 ≤ B) (hB : 0 < f z → f z < 1 → ‖f'‖ ≤ B) :
    ‖fderiv ℝ (fun w => Real.smoothTransition (f w)) z‖ ≤ 2 * B ∧
      (f z ≤ 0 ∨ 1 ≤ f z → fderiv ℝ (fun w => Real.smoothTransition (f w)) z = 0) := by
  have e : fderiv ℝ (fun w => Real.smoothTransition (f w)) z =
      deriv Real.smoothTransition (f z) • f' :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      (f z)).hasDerivAt.comp_hasFDerivAt z hf).fderiv
  have h0 : f z ≤ 0 ∨ 1 ≤ f z → deriv Real.smoothTransition (f z) = 0 := by
    rintro (h | h)
    exacts [Real.deriv_smoothTransition_of_nonpos h, Real.deriv_smoothTransition_of_one_le h]
  refine ⟨?_, fun h => by rw [e, h0 h, zero_smul]⟩
  by_cases h : f z ≤ 0 ∨ 1 ≤ f z
  · rw [e, h0 h, zero_smul, norm_zero]
    positivity
  · push Not at h
    rw [e, norm_smul, Real.norm_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]
    exact mul_le_mul (Real.deriv_smoothTransition_le_two _) (hB h.1 h.2) (norm_nonneg _) zero_le_two

/-- The cut-off in the height. -/
def heightCutoff (δ : ℝ) (z : Coord) : ℝ := Real.smoothTransition (2 * z 3 / δ - 1)

/-- The cut-off off the knot and at infinity. -/
def knotCutoff (N : ℝ) (z : Coord) : ℝ :=
  Real.smoothTransition (N ^ 2 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) - 1) *
    Real.smoothTransition (2 - (∑ i, z i ^ 2) / N ^ 2)

/-- The cut-offs are smooth. -/
theorem contDiff_cutoffs (δ N : ℝ) :
    ContDiff ℝ ∞ (heightCutoff δ) ∧ ContDiff ℝ ∞ (knotCutoff N) :=
  ⟨Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul (contDiff_apply ℝ ℝ (3 : Fin 4))).div_const _).sub contDiff_const),
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul
      ((((contDiff_apply ℝ ℝ (1 : Fin 4)).pow 2).add ((contDiff_apply ℝ ℝ (2 : Fin 4)).pow 2)).add
        ((contDiff_apply ℝ ℝ (3 : Fin 4)).pow 2))).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub
        ((ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2).div_const _)))⟩

/-- The derivative of the cut-off in the height is at most `4 / y`, and zero above `δ`. -/
theorem norm_fderiv_heightCutoff {δ : ℝ} (hδ : 0 < δ) {z : Coord} (hz : 0 < z 3) :
    ‖fderiv ℝ (heightCutoff δ) z‖ ≤ 4 / z 3 ∧
      (δ ≤ z 3 → fderiv ℝ (heightCutoff δ) z = 0) := by
  have hf : HasFDerivAt (fun w : Coord => 2 * w 3 / δ - 1) ((2 / δ) • coordHeight) z := by
    refine (((2 / δ) • coordHeight).hasFDerivAt.sub_const 1).congr_of_eventuallyEq
      (Eventually.of_forall fun w => ?_)
    simp
    ring
  obtain ⟨h1, h2⟩ := norm_fderiv_transition_le hf (B := 2 / z 3) (by positivity) fun _ hlt => by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hδ] at hlt
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun p => (norm_le_pi_norm p 3).trans_eq (one_mul _).symm) (by positivity)).trans ?_
    rw [mul_one, div_le_div_iff_of_pos_left two_pos hδ hz]
    linarith
  refine ⟨h1.trans_eq (by ring), fun h => h2 (Or.inr ?_)⟩
  rw [le_sub_iff_add_le, le_div_iff₀ hδ]
  linarith

/-- The derivative of the cut-off off the knot is at most `72 / R`, and zero once `z` is in the
plateau. -/
theorem norm_fderiv_knotCutoff {N : ℝ} (hN : 0 < N) {z : Coord} (hz : 0 < z 3) :
    ‖fderiv ℝ (knotCutoff N) z‖ ≤ 72 / axisDist z ∧
      (2 ≤ N ^ 2 * axisDist z ^ 2 → ∑ i, z i ^ 2 ≤ N ^ 2 → fderiv ℝ (knotCutoff N) z = 0) := by
  have hR := (axisDist_pos hz).1
  obtain ⟨Lq, hLq, hq⟩ := exists_hasFDerivAt_sq_axisDist z
  have hα := norm_fderiv_transition_le ((hLq.const_mul (N ^ 2)).sub_const 1)
    (B := 12 / axisDist z) (by positivity) fun _ hlt => by
      rw [← axisDist_sq] at hlt
      rw [norm_smul, Real.norm_of_nonneg (by positivity), le_div_iff₀ hR]
      nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg N)]
  set Lp : Coord →L[ℝ] ℝ :=
    ∑ i, (2 * z i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i
  have hLp : HasFDerivAt (fun w : Coord => 2 - (∑ i, w i ^ 2) / N ^ 2) (-((N ^ 2)⁻¹ • Lp)) z := by
    have h : HasFDerivAt (fun w : Coord => ∑ i, w i ^ 2) Lp z := HasFDerivAt.fun_sum fun i _ => by
      simpa using (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.pow
        (x := z) 2
    simpa [div_eq_inv_mul] using (h.const_mul (N ^ 2)⁻¹).const_sub 2
  have hβ := norm_fderiv_transition_le hLp (B := 24 / axisDist z) (by positivity) fun hgt _ => by
    rw [sub_pos, div_lt_iff₀ (by positivity)] at hgt
    have hN2 : ∀ i : Fin 4, |z i| ≤ 3 / 2 * N := fun i => by
      rw [← abs_of_pos (show (0 : ℝ) < 3 / 2 * N by positivity)]
      refine sq_le_sq.1 ?_
      nlinarith [Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i), sq_nonneg N]
    have hR2 : axisDist z ≤ 2 * N := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      simp only [Fin.sum_univ_four] at hgt
      nlinarith [sq_nonneg (z 0), sq_nonneg N]
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    have hLn : ‖Lp‖ ≤ 12 * N := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
      simp only [Lp, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
        show ‖2 * z i * p i‖ ≤ 3 * N * ‖p‖ from ?_).trans_eq ?_)
      · rw [norm_mul, norm_mul, Real.norm_two, Real.norm_eq_abs (z i)]
        exact mul_le_mul (by linarith [hN2 i]) (norm_le_pi_norm p i) (norm_nonneg _) (by positivity)
      · simp
        ring
    refine hLn.trans ?_
    rw [mul_div_assoc', le_div_iff₀ hR]
    nlinarith [mul_le_mul_of_nonneg_left hR2 hN.le]
  have hd : fderiv ℝ (knotCutoff N) z =
      Real.smoothTransition (N ^ 2 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) - 1) •
          fderiv ℝ (fun w : Coord => Real.smoothTransition (2 - (∑ i, w i ^ 2) / N ^ 2)) z +
        Real.smoothTransition (2 - (∑ i, z i ^ 2) / N ^ 2) •
          fderiv ℝ (fun w : Coord =>
            Real.smoothTransition (N ^ 2 * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) - 1)) z :=
    fderiv_fun_mul
      (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).comp z
        ((hLq.const_mul (N ^ 2)).sub_const 1).differentiableAt)
      (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).comp z
        hLp.differentiableAt)
  refine ⟨?_, fun h1 h2 => ?_⟩
  · rw [hd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _),
      Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _)
      (Real.smoothTransition.le_one _)).trans hβ.1) ((mul_le_of_le_one_left (norm_nonneg _)
      (Real.smoothTransition.le_one _)).trans hα.1)).trans_eq (by ring)
  · rw [hd, hβ.2 (Or.inr ?_), hα.2 (Or.inr ?_), smul_zero, smul_zero, add_zero]
    · rw [← axisDist_sq]
      linarith
    · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      linarith

/-- The cut-off off the knot is supported in a compact set that meets the edge off the knot only. -/
theorem exists_support_knotCutoff {N : ℝ} (hN : 0 < N) :
    ∃ K : Set Coord, IsCompact K ∧ tsupport (knotCutoff N) ⊆ K ∧
      ∀ z ∈ K, z 3 = 0 → 0 < z 1 ^ 2 + z 2 ^ 2 := by
  set K : Set Coord :=
    {z | 1 ≤ N ^ 2 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) ∧ ∑ i, z i ^ 2 ≤ 2 * N ^ 2}
  have hcl : IsClosed K := by
    refine IsClosed.inter ?_ ?_
    · exact isClosed_le continuous_const
        (g := fun z : Coord => N ^ 2 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2)) (by fun_prop)
    · exact isClosed_le (f := fun z : Coord => ∑ i, z i ^ 2) (by fun_prop) continuous_const
  refine ⟨K, Metric.isCompact_of_isClosed_isBounded hcl ((Metric.isBounded_closedBall (x := 0)
    (r := 2 * N)).subset fun z hz => ?_), closure_minimal (fun z hz => ?_) hcl, fun z hz h0 => ?_⟩
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs, ← abs_of_pos (show (0 : ℝ) < 2 * N by positivity)]
    refine sq_le_sq.1 ?_
    nlinarith [Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i), hz.2]
  · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 (Function.mem_support.1 hz)
    rw [Ne, Real.smoothTransition.zero_iff_nonpos, not_le] at h1 h2
    rw [sub_pos, div_lt_iff₀ (by positivity)] at h2
    exact ⟨by linarith, h2.le⟩
  · by_contra h
    have h1 := hz.1
    rw [h0, zero_pow two_ne_zero, add_zero] at h1
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) (not_lt.1 h)]

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- The symbols of the adjoint system are the adjoint symbols. -/
theorem adjointSystem_allSymbol : S.adjointSystem.allSymbol = S.allSymbolAdj := rfl

/-- They are the adjoints of the symbols. -/
theorem inner_allSymbol (i : Fin 4) (p q : F) :
    ⟪S.allSymbol i p, q⟫ = ⟪p, S.adjointSystem.allSymbol i q⟫ := by
  fin_cases i <;> simp [allSymbol, adjointSystem, S.skew]

/-- A bound for the symbols together. -/
theorem norm_sum_allSymbol_le (L : Coord →L[ℝ] ℝ) (p : F) :
    ‖∑ i, L (Pi.single i 1) • S.allSymbol i p‖ ≤ 4 * ‖L‖ * ‖p‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖L‖ * ‖p‖) fun i _ => ?_).trans_eq
    (by simp; ring))
  rw [norm_smul, S.norm_allSymbol]
  exact mul_le_mul_of_nonneg_right ((L.le_opNorm _).trans (by simp [Pi.norm_single]))
    (norm_nonneg _)

/-- The system of a product with a function. -/
theorem op_smul {φ : Coord → ℝ} {u : Coord → F} {z : Coord} (hφ : DifferentiableAt ℝ φ z)
    (hu : DifferentiableAt ℝ u z) :
    S.op (fun w => φ w • u w) z =
      φ z • S.op u z + ∑ i, fderiv ℝ φ z (Pi.single i 1) • S.allSymbol i (u z) := by
  simp only [op_eq_sum, fderiv_fun_smul hφ hu, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, Finset.sum_add_distrib, smul_add,
    Finset.smul_sum]
  abel

/-- The image of a function continuously differentiable on the half space is continuous there. -/
theorem continuousOn_op {n : WithTop ℕ∞} {u : Coord → F} (hu : ContDiffOn ℝ n u upperFour)
    (hn : 1 ≤ n := by simp) : ContinuousOn (S.op u) upperFour := by
  refine ContinuousOn.congr ?_ fun z _ => S.op_eq_sum u z
  refine (continuousOn_finsetSum _ fun i _ => (S.allSymbol i).continuous.comp_continuousOn
    ((hu.continuousOn_fderiv_of_isOpen isOpen_upperFour hn).clm_apply
      continuousOn_const)).add ((S.contDiffOn_zero.continuousOn.comp
        (f := (Fin.tail : Coord → Fin 3 → ℝ)) (s := upperFour) (Continuous.continuousOn
          (continuous_pi fun i => continuous_apply i.succ)) fun z hz => hz).clm_apply
      hu.continuousOn)

/-- The image vanishes off the support. -/
theorem op_eq_zero {u : Coord → F} {z : Coord} (hz : z ∉ tsupport u) : S.op u z = 0 := by
  simp [op, image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz]

end KapustinWitten.KnotEstimate.System

end
