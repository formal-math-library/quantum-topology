/-
Step solutions under continuous algebra maps, translations and products.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.StepSolution

/-!
# The algebra of step solutions

The step solution and its regularised product commute with continuous algebra maps, and turn a
product `B₁ (z + c) * B₂ z` into the product of the solutions of the factors, the first one
translated by `c`.  The identities hold on intersections of regular sets, so outside a discrete
set.

## Main results

* `QuantumGroup.GTL.IsStep.stepSolution_map`, `QuantumGroup.GTL.IsStep.regStepSolution_map`
* `QuantumGroup.GTL.IsStep.stepSolution_mul`, `QuantumGroup.GTL.IsStep.regStepSolution_mul`
-/

noncomputable section

open Filter Topology Finset

namespace QuantumGroup.GTL

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
  {R' : Type*} [NormedCommRing R'] [NormedAlgebra ℂ R']
  {F G : Finset ℂ} {ω c : ℂ}

/-- Translating the argument translates the exceptional set of the regular set. -/
theorem add_mem_regStepSet_iff {s : ℂ} :
    s + c ∈ regStepSet F ω ↔ s ∈ regStepSet (F.image fun p => p - c) ω :=
  forall_congr' fun n => forall_congr' fun m => by
    rw [show s + c + ((m : ℂ) + 1) + n * ω = s + ((m : ℂ) + 1) + n * ω + c by ring]
    simp only [mem_image, sub_eq_iff_eq_add, exists_eq_right]

variable {B L B₁ L₁ B₂ L₂ : ℂ → R} {a a₁ a₂ : R} {F₁ F₂ : Finset ℂ}

/-- **A continuous algebra map commutes with the step solution.** -/
theorem IsStep.stepSolution_map (h : IsStep B L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t)
    (φ : R →ₐ[ℂ] R') (hφ : Continuous φ) {B' : ℂ → R'} (hB : ∀ z ∉ G, B' z = φ (B z)) {s : ℂ}
    (hs : s ∈ stepSet F ω) (hsG : s ∈ stepSet G ω) :
    stepSolution B' ω s = φ (stepSolution B ω s) :=
  (((hφ.tendsto _).comp (h.tendsto_stepSolution hω hs)).congr fun N => by
    simp only [Function.comp_apply, map_prod]
    exact prod_congr rfl fun n _ => (hB _ (hsG n)).symm).limUnder_eq

/-- **A continuous algebra map commutes with the regularised product.** -/
theorem IsStep.regStepSolution_map [CompleteSpace R'] (h : IsStep B L a F)
    (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) (φ : R →ₐ[ℂ] R') (hφ : Continuous φ) {B' : ℂ → R'}
    (hB : ∀ z ∉ G, B' z = φ (B z)) {s : ℂ} (hs : s ∈ regStepSet F ω)
    (hsG : s ∈ regStepSet G ω) :
    regStepSolution B' ω (φ (-(ω⁻¹ • a))) s = φ (regStepSolution B ω (-(ω⁻¹ • a)) s) := by
  have hexp : ∀ x : R, φ (NormedSpace.exp x) = NormedSpace.exp (φ x) :=
    letI := NormedAlgebra.restrictScalars ℚ ℂ R
    letI := NormedAlgebra.restrictScalars ℚ ℂ R'
    fun x => NormedSpace.map_exp φ hφ x
  refine (((hφ.tendsto _).comp (h.regStepSolution_spec hω hs).1).congr fun N => ?_).limUnder_eq
  simp only [Function.comp_apply, map_mul, map_prod, hexp, map_smul, map_neg]
  refine congrArg _ (prod_congr rfl fun m _ => ?_)
  rw [← h.stepSolution_map hω φ hφ hB (add_natCast_mem_stepSet hs m)
    (add_natCast_mem_stepSet hsG m)]

/-- **The step solution of a product**, the first factor being translated by `c`. -/
theorem IsStep.stepSolution_mul (h₁ : IsStep B₁ L₁ a₁ F₁) (h₂ : IsStep B₂ L₂ a₂ F₂)
    (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) (hB : ∀ z ∉ G, B z = B₁ (z + c) * B₂ z) {s : ℂ}
    (hs₁ : s + c ∈ stepSet F₁ ω) (hs₂ : s ∈ stepSet F₂ ω) (hsG : s ∈ stepSet G ω) :
    stepSolution B ω s = stepSolution B₁ ω (s + c) * stepSolution B₂ ω s :=
  (((h₁.tendsto_stepSolution hω hs₁).mul (h₂.tendsto_stepSolution hω hs₂)).congr fun N => by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun n _ => by rw [hB _ (hsG n), add_right_comm]).limUnder_eq

/-- **The regularised product of a product**, the first factor being translated by `c`. -/
theorem IsStep.regStepSolution_mul (h₁ : IsStep B₁ L₁ a₁ F₁) (h₂ : IsStep B₂ L₂ a₂ F₂)
    (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) (hB : ∀ z ∉ G, B z = B₁ (z + c) * B₂ z) {s : ℂ}
    (hs₁ : s + c ∈ regStepSet F₁ ω) (hs₂ : s ∈ regStepSet F₂ ω) (hsG : s ∈ regStepSet G ω) :
    regStepSolution B ω (-(ω⁻¹ • (a₁ + a₂))) s =
      regStepSolution B₁ ω (-(ω⁻¹ • a₁)) (s + c) * regStepSolution B₂ ω (-(ω⁻¹ • a₂)) s := by
  refine (((h₁.regStepSolution_spec hω hs₁).1.mul
    (h₂.regStepSolution_spec hω hs₂).1).congr fun N => ?_).limUnder_eq
  rw [mul_mul_mul_comm, ← prod_mul_distrib, ← cexp_add, ← smul_add,
    show -(ω⁻¹ • a₁) + -(ω⁻¹ • a₂) = -(ω⁻¹ • (a₁ + a₂)) by rw [smul_add, neg_add]]
  refine congrArg _ (prod_congr rfl fun m _ => ?_)
  have hm := add_natCast_mem_stepSet hs₁ m
  rw [add_right_comm s c] at hm ⊢
  rw [h₁.stepSolution_mul h₂ hω hB hm (add_natCast_mem_stepSet hs₂ m)
    (add_natCast_mem_stepSet hsG m), mul_mul_mul_comm, ← cexp_add]
  congr 2
  simp only [smul_add, neg_add, smul_neg, neg_neg]

end QuantumGroup.GTL
