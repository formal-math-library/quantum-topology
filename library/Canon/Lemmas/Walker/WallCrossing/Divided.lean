/-
Division of a smooth family of maps by the distance from a common zero.
-/
import Canon.Lemmas.Analysis.Hadamard

/-!
# Divided families

Let `f p` be a smooth family of maps of normed spaces with `f p 0 = 0`.  The family
`ε⁻¹ • f p (ε • a)` extends smoothly to `ε = 0`, by the derivative of `f p` at `0`.

## Main definitions

* `ComparisonTheorems.Walker.divided f`: the extended family.

## Main results

* `ComparisonTheorems.Walker.contDiff_divided`, `ComparisonTheorems.Walker.divided_eq_smul`,
  `ComparisonTheorems.Walker.divided_zero`
-/

open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {P A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] {f : P → A → B}

/-- The family `ε⁻¹ • f p (ε • a)`, extended to `ε = 0`. -/
def divided (f : P → A → B) (ε : ℝ) (p : P) (a : A) : B :=
  Hadamard.meanFDeriv (f p) (ε • a) a

variable [CompleteSpace B]

/-- For `ε = 0` the divided family is the derivative at `0`. -/
theorem divided_zero (p : P) (a : A) : divided f 0 p a = fderiv ℝ (f p) 0 a := by
  rw [divided, zero_smul, Hadamard.meanFDeriv_zero]

/-- For `ε ≠ 0` the divided family is a quotient. -/
theorem divided_eq_smul {p : P} (hf : ContDiff ℝ ∞ (f p)) (h0 : f p 0 = 0) {ε : ℝ} (hε : ε ≠ 0)
    (a : A) : divided f ε p a = ε⁻¹ • f p (ε • a) :=
  Hadamard.meanFDeriv_smul_apply hf h0 hε a

/-- The divided family is smooth in all variables. -/
theorem contDiff_divided [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hf : ContDiff ℝ ∞ fun q : P × A => f q.1 q.2) :
    ContDiff ℝ ∞ fun q : ℝ × P × A => divided f q.1 q.2.1 q.2.2 := by
  have hd : ∀ (p : P) (w : A), fderiv ℝ (f p) w =
      (fderiv ℝ (fun q : P × A => f q.1 q.2) (p, w)).comp (ContinuousLinearMap.inr ℝ P A) :=
    fun p w => ((hf.differentiable (by simp) (p, w)).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right p w)).fderiv
  have h1 : ContDiff ℝ ∞ (fderiv ℝ fun q : P × A => f q.1 q.2) := hf.fderiv_right (by simp)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × P × A => Hadamard.meanFDeriv (f q.2.1) (q.1 • q.2.2) := by
    refine contDiff_intervalIntegral_of_contDiff
      (ψ := fun (q : ℝ × P × A) s => fderiv ℝ (f q.2.1) (s • q.1 • q.2.2)) ?_
    simp only [Function.uncurry_def, hd]
    exact (h1.comp (contDiff_fst.snd.fst.prodMk
      (contDiff_snd.smul (contDiff_fst.fst.smul contDiff_fst.snd.snd)))).clm_comp contDiff_const
  exact h2.clm_apply contDiff_snd.snd

end ComparisonTheorems.Walker
