import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Derivatives of exponentials in a graded completion, term by term

For a homogeneous element `a` of degree `1` of a graded algebra over the complex numbers and a
complex function `f`, the function `exp (f • a)` with values in the graded completion has the
derivative `f' • a * exp (f • a)`, each term being seen through a linear functional.
-/

namespace GradedCompletion

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- A product with a homogeneous element of degree `1` on the left has no term of degree `0`. -/
theorem component_zero_ofHomogeneous_one_mul (a : 𝒜 1) (x : GradedCompletion 𝒜) :
    component 𝒜 0 (ofHomogeneous 𝒜 1 a * x) = 0 := by
  rw [component_zero_mul, component_ofHomogeneous, if_neg (by norm_num), zero_mul]

/-- The term of degree `d + 1` of a product with a homogeneous element `a` of degree `1` on the
left is `a` times the term of degree `d` of the other factor. -/
theorem component_succ_ofHomogeneous_one_mul (a : 𝒜 1) (x : GradedCompletion 𝒜) (d : ℕ) :
    component 𝒜 (d + 1) (ofHomogeneous 𝒜 1 a * x) = (a : A) * component 𝒜 d x := by
  rw [component_mul, Finset.sum_eq_single (1, d)]
  · rw [component_ofHomogeneous_self]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hi : i ≠ 1 := by
      rintro rfl
      exact hne (by rw [Prod.mk.injEq]; exact ⟨rfl, by omega⟩)
    rw [component_ofHomogeneous, if_neg hi, zero_mul]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h

end Semiring

section Complex

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The term of degree `d` of `exp (c • a)`, for a homogeneous element `a` of degree `1` and a
scalar `c`, is `c ^ d / d!` times `a ^ d`. -/
theorem component_exp_smul_ofHomogeneous_degree_one (a : 𝒜 1) (c : ℂ) (d : ℕ) :
    component 𝒜 d (exp (c • ofHomogeneous 𝒜 1 a)) =
      ((d.factorial : ℂ)⁻¹ * c ^ d) • (a : A) ^ d := by
  rw [← map_smul, component_exp_ofHomogeneous_one, Submodule.coe_smul, smul_pow, smul_smul]
  congr 1
  rw [eq_ratCast, Rat.cast_inv, Rat.cast_natCast]

/-- The derivative of `exp (f • a)`, for a homogeneous element `a` of degree `1` and a complex
function `f` with derivative `f'` at `z`: the term of degree `d`, seen through the linear
functional `φ`, has the derivative `φ ((a * exp (f z • a))_d) • f'` at `z`. -/
theorem hasFDerivAt_component_exp_smul (a : 𝒜 1) {f : E → ℂ} {f' : E →L[ℂ] ℂ} {z : E}
    (hf : HasFDerivAt f f' z) (d : ℕ) (φ : Module.Dual ℂ A) :
    HasFDerivAt (fun w => φ (component 𝒜 d (exp (f w • ofHomogeneous 𝒜 1 a))))
      (φ (component 𝒜 d (ofHomogeneous 𝒜 1 a * exp (f z • ofHomogeneous 𝒜 1 a))) • f') z := by
  have hfun : (fun w => φ (component 𝒜 d (exp (f w • ofHomogeneous 𝒜 1 a)))) =
      fun w => ((d.factorial : ℂ)⁻¹ * φ ((a : A) ^ d)) * f w ^ d := by
    funext w
    rw [component_exp_smul_ofHomogeneous_degree_one, map_smul, smul_eq_mul]
    ring
  rw [hfun]
  cases d with
  | zero =>
    rw [component_zero_ofHomogeneous_one_mul, map_zero]
    simp only [pow_zero, mul_one]
    have h := hasFDerivAt_const (𝕜 := ℂ) (((Nat.factorial 0 : ℕ) : ℂ)⁻¹ * φ 1) z
    refine h.congr_fderiv ?_
    ext v
    simp
  | succ d =>
    rw [component_succ_ofHomogeneous_one_mul, component_exp_smul_ofHomogeneous_degree_one,
      mul_smul_comm, ← pow_succ', map_smul, smul_eq_mul]
    have h := (hf.pow (d + 1)).const_mul ((((d + 1).factorial : ℂ)⁻¹) * φ ((a : A) ^ (d + 1)))
    refine h.congr_fderiv ?_
    simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_smul]
    congr 1
    have hd : ((d + 1).factorial : ℂ) = (d + 1) * (d.factorial : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have h1 : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have h2 : ((d : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero d
    rw [hd]
    push_cast
    field_simp

end Complex

end GradedCompletion
