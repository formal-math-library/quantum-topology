import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Nat.Pairing

/-!
# The tensor product of two vectors of Hilbert space

The products of the coordinates of two square-summable sequences form a square-summable sequence,
and the inner product of two such tensor products is the product of the inner products.
-/

open scoped lp InnerProductSpace

noncomputable section

namespace WebsterWilliamson

/-- The products of the coordinates of two square-summable sequences are square-summable. -/
theorem memℓp_tensor (x y : ℓ²(ℕ, ℂ)) : Memℓp (fun k : ℕ ↦ x k.unpair.1 * y k.unpair.2) 2 := by
  have hx (x : ℓ²(ℕ, ℂ)) : Summable fun i ↦ ‖x i‖ ^ 2 := by
    simpa using (lp.memℓp x).summable (by norm_num)
  refine memℓp_gen (Nat.pairEquiv.summable_iff.1 ?_)
  refine ((hx x).mul_of_nonneg (hx y) (fun _ ↦ sq_nonneg _) fun _ ↦ sq_nonneg _).congr fun i ↦ ?_
  simp [mul_pow, Function.uncurry]

/-- The tensor product of two square-summable sequences: the products of their coordinates. -/
def tensor (x y : ℓ²(ℕ, ℂ)) : ℓ²(ℕ, ℂ) := ⟨_, memℓp_tensor x y⟩

/-- The coordinate of a tensor product at the position of a pair. -/
theorem tensor_apply (x y : ℓ²(ℕ, ℂ)) (k : ℕ) : tensor x y k = x k.unpair.1 * y k.unpair.2 := rfl

/-- The inner product of two tensor products is the product of the inner products. -/
theorem inner_tensor (x y x' y' : ℓ²(ℕ, ℂ)) :
    ⟪tensor x y, tensor x' y'⟫_ℂ = ⟪x, x'⟫_ℂ * ⟪y, y'⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, lp.inner_eq_tsum, tsum_mul_tsum_of_summable_norm
    (lp.summable_inner (𝕜 := ℂ) x x').norm (lp.summable_inner (𝕜 := ℂ) y y').norm,
    ← Nat.pairEquiv.tsum_eq]
  refine tsum_congr fun i ↦ ?_
  simp only [tensor_apply, Nat.pairEquiv_apply, Function.uncurry, Nat.unpair_pair,
    RCLike.inner_apply, map_mul]
  ring

/-- The norm of a tensor product is the product of the norms. -/
theorem norm_tensor (x y : ℓ²(ℕ, ℂ)) : ‖tensor x y‖ = ‖x‖ * ‖y‖ := by
  have h := inner_tensor x y x y
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖tensor x y‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 := by rw [mul_pow]; exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h'

/-- The tensor product is homogeneous in both factors. -/
theorem tensor_smul (c d : ℂ) (x y : ℓ²(ℕ, ℂ)) :
    tensor (c • x) (d • y) = (c * d) • tensor x y :=
  lp.ext (funext fun _ ↦ mul_mul_mul_comm c _ d _)

/-- The tensor product depends continuously on the factors. -/
theorem continuous_tensor : Continuous fun x : ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ) ↦ tensor x.1 x.2 := by
  refine continuous_iff_continuousAt.2 fun x ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h (y : ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ)) : ‖tensor y.1 y.2 - tensor x.1 x.2‖ =
      √((‖y.1‖ * ‖y.2‖) ^ 2 - 2 * (⟪y.1, x.1⟫_ℂ * ⟪y.2, x.2⟫_ℂ).re + (‖x.1‖ * ‖x.2‖) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (tensor y.1 y.2 - tensor x.1 x.2)), norm_sub_sq (𝕜 := ℂ),
      norm_tensor, norm_tensor, inner_tensor, RCLike.re_eq_complex_re]
  have hc : Continuous fun y : ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ) ↦ ‖tensor y.1 y.2 - tensor x.1 x.2‖ := by
    simp only [h]
    fun_prop
  simpa using hc.tendsto x

/-- The segment from a vector to its tensor product with a vector of the standard basis does not
pass through the origin. -/
theorem eq_zero_of_tensor_single (a : ℕ) (t : ℝ) {x : ℓ²(ℕ, ℂ)}
    (h : ((1 - t : ℝ) : ℂ) • x + (t : ℂ) • tensor x (lp.single 2 a (1 : ℂ)) = 0) : x = 0 := by
  by_cases ht : t = 1
  · subst ht
    have h' : ‖tensor x (lp.single 2 a (1 : ℂ))‖ = 0 := by simpa using h
    simpa [norm_tensor] using h'
  by_contra hx
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h'
    exact hx (lp.ext (funext h'))
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have h' := congrArg (fun y : ℓ²(ℕ, ℂ) ↦ y j) h
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, lp.coeFn_zero,
    Pi.zero_apply, smul_eq_mul, tensor_apply] at h'
  have h0 : ((1 - t : ℝ) : ℂ) * x j ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (Ne.symm ht))) hj
  by_cases hi : x j.unpair.1 = 0
  · rw [hi, zero_mul, mul_zero, add_zero] at h'
    exact h0 h'
  obtain hlt | heq := (Nat.unpair_left_le j).lt_or_eq
  · exact ih _ hlt hi
  · rw [lp.coeFn_single, Pi.single_apply, heq] at h'
    split_ifs at h'
    · refine hj ?_
      rw [mul_one, ← add_mul, Complex.ofReal_sub, Complex.ofReal_one, sub_add_cancel] at h'
      exact (one_mul _).symm.trans h'
    · rw [mul_zero, mul_zero, add_zero] at h'
      exact h0 h'

end WebsterWilliamson
