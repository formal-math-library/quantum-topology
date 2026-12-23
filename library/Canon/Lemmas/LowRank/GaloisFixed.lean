import Canon.Lemmas.LowRank.Basic

/-!
# Modular data: a label fixed by a Galois permutation

Let `N, S, d, θ` be modular data with Galois symmetry, and let the Galois permutation of a field
automorphism `σ` fix a label `j`.  Then the character `S x j / d j` of `j` takes a sign as its
value at the image of the unit under the Galois permutation, and after a change of the signs of
the rows and columns of `S / D` by these signs the entry at the image of the unit and a label
`b` is the dimension of the image of `b`, divided by `D`.

* `ModularData.IsCongruenceData.div_dim_perm_one`,
  `ModularData.IsCongruenceData.div_dim_perm_one_mul_self`: the signs.
* `ModularData.IsCongruenceData.div_dim_mul_div_dim_mul_perm`: the entries after the change of
  signs.
* `ModularData.IsCongruenceData.sum_sign_mul_s_mul_s`,
  `ModularData.IsCongruenceData.sum_sign_mul_s_mul_t_mul_s`: the relations of the modular
  group after a change of signs.
* `ModularData.IsCongruenceData.exists_twist_div_pow_eq_one`,
  `ModularData.IsCongruenceData.conj_twist_div`: the numbers `θ y / γ` are roots of unity.
-/

namespace ModularData.IsCongruenceData

open Finset
open scoped ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- The twists, divided by `γ`, are roots of unity. -/
theorem exists_twist_div_pow_eq_one (h : IsCongruenceData N dual one S d θ D γ) (y : I) :
    ∃ m : ℕ, 0 < m ∧ (θ y / γ) ^ m = 1 := by
  obtain ⟨m, hm, hθ⟩ := h.twist y
  obtain ⟨n, hn, hγ⟩ := h.gamma_pow_eq_one
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [div_pow, pow_mul, hθ, one_pow, mul_comm, pow_mul, hγ, one_pow, div_one]

/-- Complex conjugation inverts the twists, divided by `γ`. -/
theorem conj_twist_div (h : IsCongruenceData N dual one S d θ D γ) (y : I) :
    conj (θ y / γ) = (θ y / γ)⁻¹ := by
  rw [map_div₀, h.conj_theta, h.conj_gamma, inv_div_inv, inv_div]

/-- The character of a label fixed by a Galois permutation takes a product of two signs as its
value at the image of the unit. -/
theorem div_dim_perm_one (h : IsCongruenceData N dual one S d θ D γ) (σ : ℂ ≃+* ℂ) {j : I}
    (hj : h.perm σ j = j) : S (h.perm σ one) j / d j = h.sign σ one * h.sign σ j := by
  have h1 := h.galois_S_one (h.sign_eq_one_or σ) (h.galois_perm σ) j
  rw [hj] at h1
  rw [h1, mul_div_assoc, div_self (h.pre.hd j), mul_one]

/-- The character of a label fixed by a Galois permutation takes a sign as its value at the
image of the unit. -/
theorem div_dim_perm_one_mul_self (h : IsCongruenceData N dual one S d θ D γ) (σ : ℂ ≃+* ℂ)
    {j : I} (hj : h.perm σ j = j) :
    S (h.perm σ one) j / d j * (S (h.perm σ one) j / d j) = 1 := by
  rw [h.div_dim_perm_one σ hj]
  rcases h.sign_eq_one_or σ one with e | e <;> rcases h.sign_eq_one_or σ j with e' | e' <;>
    rw [e, e'] <;> norm_num

/-- After the change of signs by the values of the character of a label `j` fixed by a Galois
permutation, the entry of `S / D` at the image of the unit and a label `b` is the dimension of
the image of `b`, divided by `D`, up to the value of the character at this image. -/
theorem div_dim_mul_div_dim_mul_perm (h : IsCongruenceData N dual one S d θ D γ) (σ : ℂ ≃+* ℂ)
    {j : I} (hj : h.perm σ j = j) (b : I) :
    S (h.perm σ one) j / d j * (S b j / d j) * (S (h.perm σ one) b / D)
      = S (h.perm σ b) j / d j * (d (h.perm σ b) / D) := by
  have hε := h.sign_eq_one_or σ
  have h1 := h.galois_S_one hε (h.galois_perm σ) b
  have h2 := h.galois_symm (h.galois_perm σ) b j
  rw [hj] at h2
  have e1 : h.sign σ one * h.sign σ one = 1 := by
    rcases hε one with e | e <;> rw [e] <;> norm_num
  have e2 : h.sign σ b * h.sign σ b = 1 := by
    rcases hε b with e | e <;> rw [e] <;> norm_num
  have h4 : S (h.perm σ b) j = h.sign σ b * h.sign σ j * S b j := by
    linear_combination (-h.sign σ b) * h2 - S (h.perm σ b) j * e2
  have hdj := h.pre.hd j
  have hD := h.D_ne_zero
  rw [h.div_dim_perm_one σ hj, h1, h4]
  field_simp
  linear_combination (h.sign σ j * S b j * h.sign σ b * d (h.perm σ b)) * e1

/-- The relation `s² = C` of the modular group, for `s = S / D` and the charge conjugation
`C`, after a change of the signs of the rows and columns. -/
theorem sum_sign_mul_s_mul_s (h : IsCongruenceData N dual one S d θ D γ) {ε : I → ℂ}
    (hε : ∀ v, ε v * ε v = 1) (x y : I) :
    ∑ v, ε x * ε v * (S x v / D) * (ε v * ε y * (S v y / D))
      = ε x * ε y * if x = dual y then 1 else 0 := by
  rw [← h.sum_s_mul_s, mul_sum]
  exact sum_congr rfl fun v _ => by
    linear_combination (ε x * ε y * (S x v / D) * (S v y / D)) * hε v

/-- The relation `s t s = t⁻¹ s t⁻¹ C` of the modular group, for `s = S / D`,
`t = diagonal (θ / γ)` and the charge conjugation `C`, after a change of the signs of the rows
and columns. -/
theorem sum_sign_mul_s_mul_t_mul_s (h : IsCongruenceData N dual one S d θ D γ) {ε : I → ℂ}
    (hε : ∀ v, ε v * ε v = 1) (x y : I) :
    ∑ v, ε x * ε v * (S x v / D) * (θ v / γ) * (ε v * ε y * (S v y / D))
      = (θ x / γ)⁻¹ * (θ y / γ)⁻¹ * (ε x * ε y * (S x (dual y) / D)) := by
  have key : (θ x / γ)⁻¹ * (θ y / γ)⁻¹ * (ε x * ε y * (S x (dual y) / D))
      = ε x * ε y * ((θ x / γ)⁻¹ * (θ y / γ)⁻¹ * (S x (dual y) / D)) := by
    rw [mul_left_comm]
  rw [key, ← h.sum_s_mul_t_mul_s, mul_sum]
  exact sum_congr rfl fun v _ => by
    linear_combination (ε x * ε y * (S x v / D) * (θ v / γ) * (S v y / D)) * hε v

end ModularData.IsCongruenceData
