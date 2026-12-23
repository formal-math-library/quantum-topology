/-
The symmetric windows of a step solution through the regularised products of the two directions.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Descend
import Canon.Lemmas.QuantumGroup.GTL.Tensor.StepWindow

/-!
# The window identity

Let `B' z * B (-z) = 1` off a finite set, so that `B'` is a step datum with the opposite constant
for the opposite step.  Then the step solutions satisfy `Φ' w * Φ (-w) = 1`, and the symmetric
windows of `Φ` tend to `Ψ s * Φ s * (Ψ' (-s))⁻¹`, where `Ψ` and `Ψ'` are the regularised products.
This product has period one and is the exponential of the double series high up.

## Main results

* `QuantumGroup.GTL.IsStep.stepSolution_mul_stepSolution_neg`
* `QuantumGroup.GTL.IsStep.tendsto_window_regStepSolution`
* `QuantumGroup.GTL.IsStep.windowLimit_add_one`, `QuantumGroup.GTL.IsStep.windowLimit_eq_exp`
-/

noncomputable section

open Filter Topology Finset
open scoped Real

namespace QuantumGroup.GTL

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]
  {B B' L L' : ℂ → R} {a : R} {F F' G : Finset ℂ} {ω : ℂ}

/-- The points at which all factors of a window of the step solution, and of both regularised
products, are regular. -/
def windowSet (F F' G : Finset ℂ) (ω : ℂ) : Set ℂ :=
  {s | s ∈ stepSet F ω ∧ s ∈ regStepSet F ω ∧ -s ∈ regStepSet (F' ∪ G ∪ F.image Neg.neg) (-ω)}

/-- The window set holds outside a discrete set. -/
theorem windowSet_mem_codiscrete (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) (hω' : ∀ t : ℝ, t ≤ 0 → -ω ≠ t)
    (F F' G : Finset ℂ) : windowSet F F' G ω ∈ codiscrete ℂ :=
  inter_mem (stepSet_mem_codiscrete hω F) (inter_mem (regStepSet_mem_codiscrete hω F)
    (tendsto_neg_codiscrete (regStepSet_mem_codiscrete hω' _)))

/-- A step off the real line is not a non-positive real. -/
theorem ne_ofReal_of_im_ne_zero (hω : ω.im ≠ 0) (t : ℝ) (_ : t ≤ 0) : ω ≠ t := fun h =>
  hω (by simp [h])

/-- Points high in the upper half plane lie in the window set. -/
theorem exists_forall_im_mem_windowSet (hω : 0 < ω.im) (F F' G : Finset ℂ) :
    ∃ T : ℝ, ∀ s : ℂ, T < s.im → s ∈ windowSet F F' G ω := by
  set H := F ∪ (F' ∪ G ∪ F.image Neg.neg)
  refine ⟨∑ p ∈ H, ‖p‖, fun s hs => ?_⟩
  have hle : ∀ p ∈ H, |p.im| ≤ ∑ p ∈ H, ‖p‖ := fun p hp => (Complex.abs_im_le_norm p).trans
    (single_le_sum (f := fun p => ‖p‖) (fun _ _ => norm_nonneg _) hp)
  refine ⟨fun n hn => ?_, fun n m hn => ?_, fun n m hn => ?_⟩
  · have := hle _ (mem_union_left _ hn)
    simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
      add_zero] at this
    nlinarith [le_abs_self (s.im + n * ω.im), n.cast_nonneg (α := ℝ)]
  · have := hle _ (mem_union_left _ hn)
    simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      Complex.one_im, zero_mul, add_zero] at this
    nlinarith [le_abs_self (s.im + n * ω.im), n.cast_nonneg (α := ℝ)]
  · have := hle _ (mem_union_right _ hn)
    simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      Complex.one_im, Complex.neg_im, zero_mul, add_zero] at this
    nlinarith [neg_le_abs (-s.im + n * -ω.im), n.cast_nonneg (α := ℝ)]

variable [CompleteSpace R]

/-- **The step solutions of the two directions are inverse to each other.** -/
theorem IsStep.stepSolution_mul_stepSolution_neg (h : IsStep B L a F)
    (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) (h' : IsStep B' L' (-a) F')
    (hω' : ∀ t : ℝ, t ≤ 0 → -ω ≠ t) (hinv : ∀ z ∉ G, B' z * B (-z) = 1) {w : ℂ}
    (hw : w ∈ stepSet (F' ∪ G ∪ F.image Neg.neg) (-ω)) :
    stepSolution B' (-ω) w * stepSolution B ω (-w) = 1 := by
  have h1 : -w ∈ stepSet F ω := fun n hn => hw n
    (mem_union_right _ (mem_image.2 ⟨_, hn, by ring⟩))
  have h2 : w ∈ stepSet F' (-ω) := fun n hn => hw n (mem_union_left _ (mem_union_left _ hn))
  refine tendsto_nhds_unique ((h'.tendsto_stepSolution hω' h2).mul (h.tendsto_stepSolution hω h1))
    (tendsto_const_nhds.congr fun N => ?_)
  rw [← prod_mul_distrib]
  refine (prod_eq_one fun n _ => ?_).symm
  rw [show -w + n * ω = -(w + n * -ω) by ring]
  exact hinv _ fun hn => hw n (mem_union_left _ (mem_union_right _ hn))

/-- **The windows of the step solution** tend to `Ψ s * Φ s * (Ψ' (-s))⁻¹`. -/
theorem IsStep.tendsto_window_regStepSolution (h : IsStep B L a F)
    (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) (h' : IsStep B' L' (-a) F')
    (hω' : ∀ t : ℝ, t ≤ 0 → -ω ≠ t) (hinv : ∀ z ∉ G, B' z * B (-z) = 1) {s : ℂ}
    (hs : s ∈ windowSet F F' G ω) :
    Tendsto (fun N => window (stepSolution B ω) N s) atTop
      (𝓝 (regStepSolution B ω (-(ω⁻¹ • a)) s * stepSolution B ω s *
        Ring.inverse (regStepSolution B' (-ω) (-(ω⁻¹ • a)) (-s)))) := by
  obtain ⟨hs0, hs1, hs2⟩ := hs
  have hs' : -s ∈ regStepSet F' (-ω) := fun n m hn =>
    hs2 n m (mem_union_left _ (mem_union_left _ hn))
  have hκ : -((-ω)⁻¹ • -a) = -(ω⁻¹ • a) := by rw [inv_neg, neg_smul_neg]
  obtain ⟨hP', -, hu'⟩ := h'.regStepSolution_spec hω' hs'
  rw [hκ] at hP' hu'
  set κ := -(ω⁻¹ • a)
  set E := NormedSpace.exp ((Real.eulerMascheroniConstant : ℂ) • κ)
  set Q : ℕ → R := fun N => E * ∏ m ∈ range N,
    (stepSolution B' (-ω) (-s + ((m : ℂ) + 1)) * NormedSpace.exp (-(((m : ℂ) + 1)⁻¹ • κ)))
  have hQ : ∀ N, window (stepSolution B ω) N s * Q N = E * (∏ m ∈ range N,
      (stepSolution B ω (s + ((m : ℂ) + 1)) * NormedSpace.exp (-(((m : ℂ) + 1)⁻¹ • κ)))) *
        stepSolution B ω s := fun N => by
    have hneg : (∏ m ∈ range N, stepSolution B ω (s + -1 * ((m : ℂ) + 1))) *
        ∏ m ∈ range N, stepSolution B' (-ω) (-s + ((m : ℂ) + 1)) = 1 := by
      rw [← prod_mul_distrib]
      refine prod_eq_one fun m _ => ?_
      rw [mul_comm, show s + -1 * ((m : ℂ) + 1) = -(-s + ((m : ℂ) + 1)) by ring]
      exact h.stepSolution_mul_stepSolution_neg hω h' hω' hinv (add_natCast_mem_stepSet hs2 m)
    simp only [Q, window_eq_mul, prod_mul_distrib, one_mul]
    linear_combination (E * (∏ m ∈ range N, stepSolution B ω (s + ((m : ℂ) + 1))) *
      (∏ m ∈ range N, NormedSpace.exp (-(((m : ℂ) + 1)⁻¹ • κ))) * stepSolution B ω s) * hneg
  have hQu : ∀ N, IsUnit (Q N) := fun N => (isUnit_cexp _).mul (IsUnit.prod_iff.2 fun m _ =>
    (h'.isUnit_stepSolution hω' (add_natCast_mem_stepSet hs' m)).mul (isUnit_cexp _))
  refine ((((h.regStepSolution_spec hω hs1).1.mul_const (stepSolution B ω s)).mul
    (((NormedRing.inverse_continuousAt hu'.unit).tendsto).comp hP')).congr fun N => ?_)
  exact ((Ring.eq_mul_inverse_iff_mul_eq _ _ _ (hQu N)).2 (hQ N)).symm

/-- **The limit of the windows has period one.** -/
theorem IsStep.windowLimit_add_one (h : IsStep B L a F)
    (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) (h' : IsStep B' L' (-a) F')
    (hω' : ∀ t : ℝ, t ≤ 0 → -ω ≠ t) (hinv : ∀ z ∉ G, B' z * B (-z) = 1) :
    ∀ᶠ s in codiscrete ℂ,
      regStepSolution B ω (-(ω⁻¹ • a)) (s + 1) * stepSolution B ω (s + 1) *
          Ring.inverse (regStepSolution B' (-ω) (-(ω⁻¹ • a)) (-(s + 1))) =
        regStepSolution B ω (-(ω⁻¹ • a)) s * stepSolution B ω s *
          Ring.inverse (regStepSolution B' (-ω) (-(ω⁻¹ • a)) (-s)) := by
  filter_upwards [windowSet_mem_codiscrete hω hω' F F' G,
    tendsto_add_codiscrete 1 (windowSet_mem_codiscrete hω hω' F F' G)] with s hs hs1
  have hs' : -(s + 1) ∈ regStepSet F' (-ω) := fun n m hn =>
    hs1.2.2 n m (mem_union_left _ (mem_union_left _ hn))
  have hκ : -((-ω)⁻¹ • -a) = -(ω⁻¹ • a) := by rw [inv_neg, neg_smul_neg]
  have hstep := h'.regStepSolution_eq hω' hs'
  have hmem := add_natCast_mem_stepSet hs1.2.2 0
  rw [show -(s + 1) + 1 = -s by ring, hκ] at hstep
  rw [show -(s + 1) + (((0 : ℕ) : ℂ) + 1) = -s by simp] at hmem
  have hΦ := h.stepSolution_mul_stepSolution_neg hω h' hω' hinv hmem
  rw [neg_neg] at hΦ
  rw [hstep, h.regStepSolution_eq hω hs.2.1, Ring.mul_inverse_rev,
    show Ring.inverse (stepSolution B' (-ω) (-s)) = stepSolution B ω s from ?_]
  · ring
  · exact left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (IsUnit.of_mul_eq_one _ hΦ)) hΦ

/-- **High up the limit of the windows is an exponential.** -/
theorem IsStep.windowLimit_eq_exp (h : IsStep B L a F) (hω : 0 < ω.im)
    (h' : IsStep B' L' (-a) F') (hinv : ∀ z ∉ G, B' z * B (-z) = 1) :
    ∃ T : ℝ, ∀ s : ℂ, T < s.im →
      regStepSolution B ω (-(ω⁻¹ • a)) s * stepSolution B ω s *
          Ring.inverse (regStepSolution B' (-ω) (-(ω⁻¹ • a)) (-s)) =
        NormedSpace.exp (-((π * Complex.I) • (-(ω⁻¹ • a)))) *
          NormedSpace.exp (-∑' n : ℕ, periodSum L (s + n * ω)) := by
  obtain ⟨T₁, hT₁⟩ := h.tendsto_window_stepSolution hω
  obtain ⟨T₂, hT₂⟩ := exists_forall_im_mem_windowSet hω F F' G
  refine ⟨max T₁ T₂, fun s hs => tendsto_nhds_unique
    (h.tendsto_window_regStepSolution (ne_ofReal_of_im_ne_zero hω.ne') h'
      (ne_ofReal_of_im_ne_zero (by simp [hω.ne'])) hinv
      (hT₂ s ((le_max_right _ _).trans_lt hs)))
    (hT₁ s ((le_max_left _ _).trans_lt hs))⟩

end QuantumGroup.GTL
