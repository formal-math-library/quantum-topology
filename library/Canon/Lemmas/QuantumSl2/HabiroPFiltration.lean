import Canon.RepresentationTheory.QuantumGroup.Habiro.PSubmodule

/-!
# Roots of the polynomials `P_n` and the filtration `P_k`

The polynomial `P_n = ∏_{i < n} (V₁ - v^{2i+1} - v^{-2i-1})` vanishes at the points
`v^{2i+1} + v^{-2i-1}` with `i < n`, and so does every element of the `k`-th term `P_k` of the
filtration of `P` for `i < k`. Evaluation at these points tells elements of `P` apart modulo
`P_k`.
-/

noncomputable section

open Polynomial

namespace QuantumSl2

/-- The polynomial `P_n` vanishes at `v^{2i+1} + v^{-2i-1}` for every `i < n`. -/
theorem eval_habiroP_root {A : Type*} [CommRing A] (v : Aˣ) {i n : ℕ} (h : i < n) :
    (habiroP v n).eval ((v : A) ^ (2 * i + 1) + ((v⁻¹ : Aˣ) : A) ^ (2 * i + 1)) = 0 := by
  rw [habiroP, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.2 h) (by simp)

variable {𝕜 : Type*} [Field 𝕜]

/-- The polynomial `P_n'` vanishes at `v^{2i+1} + v^{-2i-1}` for every `i < n`. -/
theorem eval_habiroPPrime_root (v : 𝕜ˣ) {i n : ℕ} (h : i < n) :
    (habiroPPrime v n).eval ((v : 𝕜) ^ (2 * i + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * i + 1)) = 0 := by
  rw [habiroPPrime, eval_mul, eval_habiroP_root v h, mul_zero]

/-- Every element of `P_k` vanishes at `v^{2i+1} + v^{-2i-1}` for every `i < k`. -/
theorem eval_root_eq_zero_of_mem_pFiltration (v : 𝕜ˣ) {i k : ℕ} (h : i < k) {p : 𝕜[X]}
    (hp : p ∈ pFiltration v k) :
    p.eval ((v : 𝕜) ^ (2 * i + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * i + 1)) = 0 := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, hn, rfl⟩ := hx
    rw [habiroPTilde, eval_mul, eval_habiroPPrime_root v (lt_of_lt_of_le h hn), mul_zero]
  | zero => rw [eval_zero]
  | add x y _ _ hx hy => rw [eval_add, hx, hy, add_zero]
  | smul a x _ hx =>
    show eval _ ((a : 𝕜) • x) = 0
    rw [eval_smul, hx, smul_zero]

/-- The value of `P_0' = 1` at a point. -/
theorem eval_habiroPPrime_zero (v : 𝕜ˣ) (t : 𝕜) : (habiroPPrime v 0).eval t = 1 := by
  simp [habiroPPrime, habiroP, balancedFallingProd]

/-- The value of `P_1'` at a point `t`: `(t - v - v⁻¹) / (v - v⁻¹)`. -/
theorem eval_habiroPPrime_one (v : 𝕜ˣ) (t : 𝕜) :
    (habiroPPrime v 1).eval t =
      ((v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜))⁻¹ * (t - ((v : 𝕜) + ((v⁻¹ : 𝕜ˣ) : 𝕜))) := by
  simp [habiroPPrime, habiroP, balancedFallingProd, balancedNum]

/-- The value of `P_2'` at a point `t`:
`(t - v - v⁻¹) (t - v³ - v⁻³) / ((v² - v⁻²) (v - v⁻¹))`. -/
theorem eval_habiroPPrime_two (v : 𝕜ˣ) (t : 𝕜) :
    (habiroPPrime v 2).eval t =
      (((v : 𝕜) ^ 2 - ((v : 𝕜) ^ 2)⁻¹) * ((v : 𝕜) - (v : 𝕜)⁻¹))⁻¹ *
        ((t - ((v : 𝕜) + (v : 𝕜)⁻¹)) * (t - ((v : 𝕜) ^ 3 + ((v : 𝕜) ^ 3)⁻¹))) := by
  simp [habiroPPrime, habiroP, balancedFallingProd, balancedNum, Finset.prod_range_succ]

end QuantumSl2

end
