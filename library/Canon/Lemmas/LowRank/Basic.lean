import Canon.Lemmas.Algebra.ComplexAutomorphism
import Canon.Lemmas.LowRank.Data
import Canon.Lemmas.ModularData.FormalCodegree
import Canon.Lemmas.ModularData.Integrality
import Canon.Lemmas.ModularData.SMatrix
import Canon.Lemmas.ModularData.Twist
import Canon.Lemmas.ModularData.Unitary

/-!
# First consequences of modular data with Galois symmetry

The arithmetic of `ModularData.IsCongruenceData` that every case of the classification in low
rank uses.  Throughout `s = S / D` and `t = diagonal (θ / γ)`.

* Reality: the dimensions and `D` are real, the twists and `γ` have norm one, and complex
  conjugation moves the second label of `S` to its dual.
* The modular relations, entry by entry: `s² = C`, the charge conjugation
  (`sum_s_mul_s`), `s` is unitary (`sum_S_mul_conj_S`), `s t⁻¹ s = t s t`
  (`sum_s_mul_inv_t_mul_s`) and `s t s = t⁻¹ s t⁻¹ C` (`sum_s_mul_t_mul_s`); so
  `(s t⁻¹)³ = s²` and `(s t)³ = 1` in the convention of the library, in which
  `θ x θ y S x y = ∑ z, N x y z θ z d z`.  The number `γ` is a root of unity
  (`gamma_pow_eq_one`).
* Characters: the rows `x ↦ S j x / d j` are the characters of the fusion rule, pairwise
  distinct and orthogonal; their values are algebraic integers, the dimensions are bounded by
  the Frobenius–Perron dimension, and this dimension is itself one of the rows
  (`exists_fp_label`).
* Galois symmetry, for an automorphism `σ` with permutation `π` and signs `ε`: the symmetric
  form `ε y S x (π y) = ε x S (π x) y`, the action on the characters
  `σ (S x y / d y) = S x (π y) / d (π y)`, on `D`, on the dimensions and on `S`, and of `σ²`
  on `γ` and on the twists; the number `d (π one)` is a unit; the pair `(π, ε)` is determined
  by `σ` (`galois_unique`), and composes (`galois_mul`).
* The Galois permutation `perm` as a homomorphism from the automorphisms of `ℂ` to the
  permutations of the labels, with its signs `sign`: the permutations commute (`perm_comm`),
  and complex conjugation acts by the duality (`perm_starRingAut`).
* Integers: a value `S x y / d y` is an integer when every Galois permutation fixes `y`
  (`exists_int_eq_div_dim`).
* `galoisConj`: the image of the data under a field automorphism of `ℂ` is again modular data
  with Galois symmetry.
-/

namespace ModularData.IsCongruenceData

open Finset Matrix
open scoped ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

section Reality

/-- The square root `D` of the global dimension is not zero. -/
theorem D_ne_zero (h : IsCongruenceData N dual one S d θ D γ) : D ≠ 0 := by
  intro h0
  have := sum_dim_sq_ne_zero h.det h.pre.hdual h.pre.hN1 h.pre.hfrob h.pre.hcomm h.pre.hS
    h.pre.hsymm h.pre.hone h.pre.hSdual h.pre.hd h.pre.hddual h.pre.hd1
  rw [← h.sq, h0] at this
  simp at this

/-- The product of the two Gauss sums is the global dimension. -/
theorem gaussSum_mul_gaussSum (h : IsCongruenceData N dual one S d θ D γ) :
    (∑ x, d x ^ 2 * θ x) * ∑ x, d x ^ 2 * (θ x)⁻¹ = D ^ 2 := by
  have := ModularData.gaussSum_mul_gaussSum h.det h.pre.hdual h.pre.hfrob h.pre.hcomm h.pre.hS
    h.pre.hsymm h.pre.hone h.pre.hd h.pre.hddual h.pre.hd1 h.pre.hθ h.pre.hθ1 h.pre.hθ0
  rw [h.sq, ← this]
  congr 1 <;> exact sum_congr rfl fun x _ => mul_comm _ _

/-- The cube root `γ` is not zero. -/
theorem gamma_ne_zero (h : IsCongruenceData N dual one S d θ D γ) : γ ≠ 0 := by
  intro h0
  have h1 := h.gaussSum_mul_gaussSum
  rw [← h.cube, h0] at h1
  have h2 := pow_ne_zero 2 h.D_ne_zero
  rw [← h1] at h2
  simp at h2

/-- The second Gauss sum in terms of `γ` and `D`. -/
theorem gamma_cube_mul_sum (h : IsCongruenceData N dual one S d θ D γ) :
    γ ^ 3 * ∑ x, d x ^ 2 * (θ x)⁻¹ = D := by
  have h1 := h.gaussSum_mul_gaussSum
  rw [← h.cube] at h1
  have hD := h.D_ne_zero
  exact mul_left_cancel₀ hD (by linear_combination h1)

/-- The dimensions are real. -/
theorem conj_dim (h : IsCongruenceData N dual one S d θ D γ) (x : I) : conj (d x) = d x :=
  ModularData.conj_dim h.pre.hdual h.pre.hfrob h.pre.hcomm h.pre.hS h.pre.hsymm h.pre.hone
    h.pre.hddual h.pre.hd1 x

/-- Complex conjugation moves the second label of the `S`-matrix to its dual. -/
theorem conj_S (h : IsCongruenceData N dual one S d θ D γ) (x y : I) :
    conj (S x y) = S x (dual y) :=
  ModularData.conj_S_apply h.pre.hdual h.pre.hfrob h.pre.hcomm h.pre.hS h.pre.hsymm h.pre.hone
    h.pre.hd h.pre.hddual h.pre.hd1 x y

/-- The dual may be moved from the second label of the `S`-matrix to the first. -/
theorem S_dual_right (h : IsCongruenceData N dual one S d θ D γ) (x y : I) :
    S x (dual y) = S (dual x) y := by
  rw [← h.pre.hSdual (dual x) y, h.pre.hdual x]

/-- The number `D` is real. -/
theorem conj_D (h : IsCongruenceData N dual one S d θ D γ) : conj D = D := by
  obtain ⟨r, hr, hr'⟩ := exists_pos_eq_sum_dim_sq h.pre.hdual h.pre.hfrob h.pre.hcomm h.pre.hS
    h.pre.hsymm h.pre.hone h.pre.hddual h.pre.hd1
  rw [← h.sq] at hr'
  have h1 : (D ^ 2).im = 0 := by rw [hr']; exact Complex.ofReal_im r
  have h2 : (D ^ 2).re = r := by rw [hr']; exact Complex.ofReal_re r
  rw [pow_two, Complex.mul_im] at h1
  rw [pow_two, Complex.mul_re] at h2
  have him : D.im = 0 := by
    by_contra him
    have hre : D.re = 0 := by
      have h3 : D.re * D.im = 0 := by linarith
      exact (mul_eq_zero.mp h3).resolve_right him
    rw [hre] at h2
    nlinarith [mul_self_nonneg D.im]
  exact Complex.conj_eq_iff_im.mpr him

/-- The twists have norm one. -/
theorem norm_theta (h : IsCongruenceData N dual one S d θ D γ) (x : I) : ‖θ x‖ = 1 := by
  obtain ⟨m, hm, hx⟩ := h.twist x
  exact Complex.norm_eq_one_of_pow_eq_one hx hm.ne'

/-- Complex conjugation inverts the twists. -/
theorem conj_theta (h : IsCongruenceData N dual one S d θ D γ) (x : I) :
    conj (θ x) = (θ x)⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h.norm_theta x]
  simp

/-- The number `γ` has norm one. -/
theorem norm_gamma (h : IsCongruenceData N dual one S d θ D γ) : ‖γ‖ = 1 := by
  have h1 : conj (∑ x, d x ^ 2 * θ x) = ∑ x, d x ^ 2 * (θ x)⁻¹ := by
    rw [map_sum]
    exact sum_congr rfl fun x _ => by rw [map_mul, map_pow, h.conj_dim, h.conj_theta]
  have h2 := h.gaussSum_mul_gaussSum
  rw [← h1, ← h.cube, map_mul, map_pow, h.conj_D] at h2
  have hD := h.D_ne_zero
  have h3 : (γ * conj γ) ^ 3 = 1 := by
    exact mul_right_cancel₀ (pow_ne_zero 2 hD) (by linear_combination h2)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h3
  have h4 : (‖γ‖ ^ 2) ^ 3 = 1 := by exact_mod_cast h3
  have h5 : ‖γ‖ ^ 6 = 1 := by rw [← h4]; ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg γ) (by norm_num)).mp h5

/-- Complex conjugation inverts `γ`. -/
theorem conj_gamma (h : IsCongruenceData N dual one S d θ D γ) : conj γ = γ⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h.norm_gamma]
  simp

end Reality

section Relations

/-- The square of the `S`-matrix: the sum `∑ v, S x v * S v y` is `D ^ 2` when `x` is the dual
of `y`, and zero otherwise. -/
theorem sum_S_mul_S (h : IsCongruenceData N dual one S d θ D γ) (x y : I) :
    ∑ v, S x v * S v y = if x = dual y then D ^ 2 else 0 := by
  have := S_mul_S_apply h.det h.pre.hdual h.pre.hN1 h.pre.hfrob h.pre.hcomm h.pre.hS
    h.pre.hsymm h.pre.hone h.pre.hSdual h.pre.hd h.pre.hddual h.pre.hd1 x y
  rw [Matrix.mul_apply] at this
  rw [this, h.sq]

/-- The square of `s = S / D` is the charge conjugation. -/
theorem sum_s_mul_s (h : IsCongruenceData N dual one S d θ D γ) (x y : I) :
    ∑ v, S x v / D * (S v y / D) = if x = dual y then 1 else 0 := by
  have hD := h.D_ne_zero
  have h1 : ∑ v, S x v / D * (S v y / D) = (∑ v, S x v * S v y) / D ^ 2 := by
    rw [sum_div]
    exact sum_congr rfl fun v _ => by field_simp
  rw [h1, h.sum_S_mul_S]
  split_ifs
  · field_simp
  · simp

/-- The rows of the `S`-matrix are orthogonal, of square norm `D ^ 2`: the matrix `S / D` is
unitary. -/
theorem sum_S_mul_conj_S (h : IsCongruenceData N dual one S d θ D γ) (x y : I) :
    ∑ v, S x v * conj (S y v) = if x = y then D ^ 2 else 0 := by
  have h1 : ∀ v, S x v * conj (S y v) = S x v * S v (dual y) := fun v => by
    rw [h.conj_S, h.S_dual_right, h.pre.hsymm (dual y) v]
  simp_rw [h1]
  rw [h.sum_S_mul_S, h.pre.hdual y]

/-- The Verlinde formula. -/
theorem verlinde (h : IsCongruenceData N dual one S d θ D γ) (y z w : I) :
    ∑ x, S x y * S x z * S x (dual w) / d x = D ^ 2 * N y z w := by
  rw [h.sq]
  exact ModularData.verlinde h.det h.pre.hdual h.pre.hN1 h.pre.hfrob h.pre.hcomm h.pre.hS
    h.pre.hsymm h.pre.hone h.pre.hSdual h.pre.hd h.pre.hddual h.pre.hd1 y z w

/-- The column of the dimensions is orthogonal to the other columns of the `S`-matrix. -/
theorem sum_dim_mul_S (h : IsCongruenceData N dual one S d θ D γ) (w : I) :
    ∑ x, d x * S x w = if w = one then D ^ 2 else 0 := by
  rw [h.sq]
  exact ModularData.sum_dim_mul_S h.det h.pre.hdual h.pre.hfrob h.pre.hcomm h.pre.hS
    h.pre.hsymm h.pre.hone h.pre.hd h.pre.hddual h.pre.hd1 w

/-- The unit label is a unit of the fusion rule. -/
theorem N_one_left (h : IsCongruenceData N dual one S d θ D γ) (y z : I) :
    N one y z = if y = z then 1 else 0 := by
  have hD := pow_ne_zero 2 h.D_ne_zero
  have h1 := h.verlinde one y z
  have h2 : ∑ x, S x one * S x y * S x (dual z) / d x = ∑ x, S y x * S x (dual z) :=
    sum_congr rfl fun x _ => by
      have := h.pre.hd x
      rw [h.pre.hone, h.pre.hsymm y x]
      field_simp
  rw [h2, h.sum_S_mul_S, h.pre.hdual z] at h1
  have h3 : (N one y z : ℂ) = if y = z then 1 else 0 := by
    split_ifs at h1 ⊢ with hyz
    · exact (mul_right_eq_self₀.mp h1.symm).resolve_right hD
    · exact (mul_eq_zero.mp h1.symm).resolve_left hD
  split_ifs at h3 ⊢ <;> exact_mod_cast h3

/-- The unit label is its own dual. -/
theorem dual_one (h : IsCongruenceData N dual one S d θ D γ) : dual one = one := by
  have h1 := h.pre.hN1 one
  rw [h.N_one_left] at h1
  by_contra h2
  rw [if_neg h2] at h1
  exact zero_ne_one h1

/-- The unit label occurs in the product of two labels exactly when they are dual to each
other, and then once. -/
theorem N_right_one (h : IsCongruenceData N dual one S d θ D γ) (x y : I) :
    N x y one = if x = dual y then 1 else 0 := by
  have hD := pow_ne_zero 2 h.D_ne_zero
  have h1 := h.verlinde x y one
  have h2 : ∑ v, S v x * S v y * S v (dual one) / d v = ∑ v, S x v * S v y :=
    sum_congr rfl fun v _ => by
      have := h.pre.hd v
      rw [h.dual_one, h.pre.hone, h.pre.hsymm x v]
      field_simp
  rw [h2, h.sum_S_mul_S] at h1
  have h3 : (N x y one : ℂ) = if x = dual y then 1 else 0 := by
    split_ifs at h1 ⊢ with hxy
    · exact (mul_right_eq_self₀.mp h1.symm).resolve_right hD
    · exact (mul_eq_zero.mp h1.symm).resolve_left hD
  split_ifs at h3 ⊢ <;> exact_mod_cast h3

/-- The relation `s t⁻¹ s = t s t` of the modular group, for `s = S / D` and
`t = diagonal (θ / γ)`. -/
theorem sum_s_mul_inv_t_mul_s (h : IsCongruenceData N dual one S d θ D γ) (x y : I) :
    ∑ v, S x v / D * (θ v / γ)⁻¹ * (S v y / D) = θ x / γ * (θ y / γ) * (S x y / D) := by
  have key := S_mul_T_mul_S_apply h.det h.pre.hdual h.pre.hN1 h.pre.hfrob h.pre.hcomm h.pre.hS
    h.pre.hsymm h.pre.hone h.pre.hSdual h.pre.hd h.pre.hddual h.pre.hd1 h.pre.hθ h.pre.hθdual
    h.pre.hθ1 h.pre.hθ0 x y
  rw [Matrix.mul_apply] at key
  simp only [Matrix.mul_diagonal] at key
  have hD := h.D_ne_zero
  have hγ := h.gamma_ne_zero
  have hg : ∑ v, (θ v)⁻¹ * d v ^ 2 = D / γ ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hγ), ← h.gamma_cube_mul_sum, mul_comm]
    congr 1
    exact sum_congr rfl fun v _ => mul_comm _ _
  rw [hg] at key
  have h1 : ∑ v, S x v / D * (θ v / γ)⁻¹ * (S v y / D)
      = γ / D ^ 2 * ∑ v, S x v * (θ v)⁻¹ * S v y := by
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by
      have := h.pre.hθ0 v
      field_simp
  rw [h1, key]
  field_simp

/-- The relation `s t s = t⁻¹ s t⁻¹ C` of the modular group, for `s = S / D`,
`t = diagonal (θ / γ)` and the charge conjugation `C`. -/
theorem sum_s_mul_t_mul_s (h : IsCongruenceData N dual one S d θ D γ) (x y : I) :
    ∑ v, S x v / D * (θ v / γ) * (S v y / D)
      = (θ x / γ)⁻¹ * (θ y / γ)⁻¹ * (S x (dual y) / D) := by
  have key := congrArg conj (h.sum_s_mul_inv_t_mul_s x y)
  simp only [map_sum, map_mul, map_div₀, map_inv₀, h.conj_S, h.conj_theta, h.conj_gamma,
    h.conj_D] at key
  rw [← Equiv.sum_comp h.pre.hdual.toPerm]
  simp only [Function.Involutive.coe_toPerm]
  have h1 : ∀ v, S x (dual v) / D * (θ (dual v) / γ) * (S (dual v) y / D)
      = S x (dual v) / D * ((θ v)⁻¹ / γ⁻¹)⁻¹ * (S v (dual y) / D) := fun v => by
    rw [h.pre.hθdual, h.S_dual_right v y, inv_div_inv, inv_div]
  simp_rw [h1]
  rw [key, inv_div_inv, inv_div_inv, inv_div, inv_div]

/-- The number `γ` is a root of unity. -/
theorem gamma_pow_eq_one (h : IsCongruenceData N dual one S d θ D γ) :
    ∃ m : ℕ, 0 < m ∧ γ ^ m = 1 := by
  have hD := h.D_ne_zero
  have hγ := h.gamma_ne_zero
  have hn : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨one⟩
  have h3 := S_mul_T_pow_three h.det h.pre.hdual h.pre.hN1 h.pre.hfrob h.pre.hcomm h.pre.hS
    h.pre.hsymm h.pre.hone h.pre.hSdual h.pre.hd h.pre.hddual h.pre.hd1 h.pre.hθ h.pre.hθdual
    h.pre.hθ1 h.pre.hθ0
  have h4 := S_pow_four h.det h.pre.hdual h.pre.hN1 h.pre.hfrob h.pre.hcomm h.pre.hS
    h.pre.hsymm h.pre.hone h.pre.hSdual h.pre.hd h.pre.hddual h.pre.hd1
  have hg : ∑ v, (θ v)⁻¹ * d v ^ 2 = D / γ ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hγ), ← h.gamma_cube_mul_sum, mul_comm]
    congr 1
    exact sum_congr rfl fun v _ => mul_comm _ _
  have hdet : S.det ≠ 0 := h.det.ne_zero
  have hP : ∏ v, θ v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => h.pre.hθ0 v
  have d3 := congrArg Matrix.det h3
  rw [Matrix.det_pow, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_smul, Matrix.det_mul, hg,
    Finset.prod_inv_distrib] at d3
  have d4 := congrArg Matrix.det h4
  rw [Matrix.det_pow, Matrix.det_smul, Matrix.det_one, mul_one, ← h.sq] at d4
  have e0 : S.det ^ 3 = (D / γ ^ 3) ^ Fintype.card I * (S.det * S.det) * (∏ v, θ v) ^ 3 := by
    rw [← d3, ← mul_pow, mul_assoc, inv_mul_cancel₀ hP, mul_one]
  have e1 : S.det = (D / γ ^ 3) ^ Fintype.card I * (∏ v, θ v) ^ 3 :=
    mul_left_cancel₀ (pow_ne_zero 2 hdet) (by linear_combination e0)
  have e2 : γ ^ (12 * Fintype.card I) = (∏ v, θ v) ^ 12 := by
    rw [e1] at d4
    have hDn : D ^ (4 * Fintype.card I) ≠ 0 := pow_ne_zero _ hD
    have hγn : γ ^ (12 * Fintype.card I) ≠ 0 := pow_ne_zero _ hγ
    have e3 : ((D / γ ^ 3) ^ Fintype.card I * (∏ v, θ v) ^ 3) ^ 4
        = D ^ (4 * Fintype.card I) / γ ^ (12 * Fintype.card I) * (∏ v, θ v) ^ 12 := by
      rw [mul_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 2 <;> ring
    have e4 : ((D ^ 2) ^ 2) ^ Fintype.card I = D ^ (4 * Fintype.card I) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [e3, e4, div_mul_eq_mul_div, div_eq_iff hγn] at d4
    exact (mul_left_cancel₀ hDn d4).symm
  obtain ⟨M, hM, hPM⟩ : ∃ M : ℕ, 0 < M ∧ (∏ v, θ v) ^ M = 1 := by
    choose m hm hθm using h.twist
    refine ⟨∏ v, m v, Finset.prod_pos fun v _ => hm v, ?_⟩
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun v _ => ?_
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ v)
    rw [hk, pow_mul, hθm, one_pow]
  refine ⟨12 * Fintype.card I * M, by positivity, ?_⟩
  rw [pow_mul, e2, ← pow_mul, mul_comm, pow_mul, hPM, one_pow]

end Relations

section Characters

/-- The rows of the `S`-matrix, divided by the dimensions, are characters of the fusion
rule. -/
theorem div_dim_mul_div_dim (h : IsCongruenceData N dual one S d θ D γ) (j x y : I) :
    S j x / d j * (S j y / d j) = ∑ z, (N x y z : ℂ) * (S j z / d j) :=
  div_mul_div_eq_sum h.pre.hS h.pre.hd j x y

/-- The dimension is a character of the fusion rule. -/
theorem dim_mul_dim (h : IsCongruenceData N dual one S d θ D γ) (x y : I) :
    d x * d y = ∑ z, (N x y z : ℂ) * d z :=
  dim_mul_dim_eq_sum h.pre.hS h.pre.hsymm h.pre.hone h.pre.hd1 x y

/-- The characters of distinct labels are distinct. -/
theorem div_dim_injective (h : IsCongruenceData N dual one S d θ D γ) :
    Function.Injective fun j x => S j x / d j :=
  injective_div_of_isUnit_det h.det h.pre.hd

/-- Orthogonality of the characters. -/
theorem sum_div_dim_mul_div_dim_dual (h : IsCongruenceData N dual one S d θ D γ) (i j : I) :
    ∑ x, S i x / d i * (S j (dual x) / d j) = if i = j then D ^ 2 / d i ^ 2 else 0 := by
  split_ifs with hij
  · subst hij
    rw [h.sq]
    exact sum_S_div_mul_S_dual_div h.det h.pre.hdual h.pre.hN1 h.pre.hfrob h.pre.hcomm
      h.pre.hS h.pre.hsymm h.pre.hone h.pre.hSdual h.pre.hd h.pre.hddual h.pre.hd1 i
  · exact sum_mul_dual_eq_zero_of_ne h.pre.hdual h.pre.hfrob h.pre.hcomm
      (h.div_dim_mul_div_dim i) (h.div_dim_mul_div_dim j) fun e => hij (h.div_dim_injective e)

/-- Every nonzero character of the fusion rule is a row of the `S`-matrix divided by its
dimension. -/
theorem exists_eq_div_dim (h : IsCongruenceData N dual one S d θ D γ) {ψ : I → ℂ}
    (hψ : ∀ x y, ψ x * ψ y = ∑ z, (N x y z : ℂ) * ψ z) (h0 : ψ ≠ 0) :
    ∃ j, ∀ x, ψ x = S j x / d j :=
  exists_eq_S_div_of_mul_eq_sum h.det h.pre.hdual h.pre.hfrob h.pre.hcomm h.pre.hS h.pre.hd
    hψ h0

/-- The dimensions are algebraic integers. -/
theorem isIntegral_dim (h : IsCongruenceData N dual one S d θ D γ) (x : I) :
    IsIntegral ℤ (d x) :=
  ModularData.isIntegral_dim h.pre.hS h.pre.hsymm h.pre.hone h.pre.hd1 x

/-- The values of the characters are algebraic integers. -/
theorem isIntegral_div_dim (h : IsCongruenceData N dual one S d θ D γ) (x y : I) :
    IsIntegral ℤ (S x y / d x) :=
  ModularData.isIntegral_S_div_dim h.pre.hS h.pre.hone h.pre.hd x y

/-- The global dimension is divisible by the square of every dimension. -/
theorem isIntegral_sq_div_dim_sq (h : IsCongruenceData N dual one S d θ D γ) (x : I) :
    IsIntegral ℤ (D ^ 2 / d x ^ 2) := by
  rw [h.sq]
  exact isIntegral_sum_dim_sq_div_sq h.det h.pre.hdual h.pre.hN1 h.pre.hfrob h.pre.hcomm
    h.pre.hS h.pre.hsymm h.pre.hone h.pre.hSdual h.pre.hd h.pre.hddual h.pre.hd1 x

/-- The dimensions are bounded by the Frobenius–Perron dimension. -/
theorem norm_dim_le (h : IsCongruenceData N dual one S d θ D γ) {f : I → ℝ}
    (hf1 : ∀ x, 1 ≤ f x) (hf : ∀ x y, f x * f y = ∑ z, (N x y z : ℝ) * f z) (x : I) :
    ‖d x‖ ≤ f x :=
  norm_le_of_mul_eq_sum hf (fun x => lt_of_lt_of_le one_pos (hf1 x)) h.dim_mul_dim x

/-- The Frobenius–Perron dimension is one of the characters: a label `j` with
`S j x / d j = f x` for all `x`, and then `D ^ 2 = d j ^ 2 * ∑ x, f x ^ 2`. -/
theorem exists_fp_label (h : IsCongruenceData N dual one S d θ D γ) {f : I → ℝ}
    (hf1 : ∀ x, 1 ≤ f x) (hf : ∀ x y, f x * f y = ∑ z, (N x y z : ℝ) * f z) :
    ∃ j, (∀ x, S j x / d j = f x) ∧ D ^ 2 = d j ^ 2 * ∑ x, (f x : ℂ) ^ 2 := by
  have hψ : ∀ x y, (f x : ℂ) * f y = ∑ z, (N x y z : ℂ) * f z := fun x y => by
    have := congrArg (fun r : ℝ => (r : ℂ)) (hf x y)
    simpa using this
  have h0 : (fun x => (f x : ℂ)) ≠ 0 := fun e => by
    have h1 := congrFun e one
    have h2 := hf1 one
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at h1
    linarith
  obtain ⟨j, hj⟩ := h.exists_eq_div_dim hψ h0
  refine ⟨j, fun x => (hj x).symm, ?_⟩
  have hdual : ∀ x, (f (dual x) : ℂ) = f x := fun x => by
    have := conj_apply_eq_apply_dual h.pre.hdual h.pre.hfrob h.pre.hcomm hψ h0 x
    rw [Complex.conj_ofReal] at this
    exact this.symm
  have h1 := h.sum_div_dim_mul_div_dim_dual j j
  rw [if_pos rfl] at h1
  simp_rw [← hj, hdual] at h1
  have hdj := pow_ne_zero 2 (h.pre.hd j)
  rw [eq_div_iff hdj] at h1
  rw [← h1, mul_comm]
  congr 1
  exact sum_congr rfl fun x _ => (pow_two _).symm

end Characters

section Galois

variable {σ : ℂ ≃+* ℂ} {π : Equiv.Perm I} {ε : I → ℂ}

/-- The signs of a Galois permutation are not zero. -/
theorem galois_sign_ne_zero (h : IsCongruenceData N dual one S d θ D γ)
    (hS : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) (x : I) : ε x ≠ 0 := by
  intro h0
  have h1 := hS x one
  rw [h0, zero_mul, h.pre.hone, map_eq_zero] at h1
  exact div_ne_zero (h.pre.hd x) h.D_ne_zero h1

/-- The symmetric form of the Galois symmetry: the automorphism moves the second label as it
moves the first. -/
theorem galois_symm (h : IsCongruenceData N dual one S d θ D γ)
    (hS : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) (x y : I) :
    ε y * S x (π y) = ε x * S (π x) y := by
  have h1 := hS x y
  rw [h.pre.hsymm x y, hS y x, h.pre.hsymm (π y) x] at h1
  have hD := h.D_ne_zero
  field_simp at h1
  exact h1

/-- The Galois symmetry on the second label. -/
theorem galois_right (h : IsCongruenceData N dual one S d θ D γ)
    (hS : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) (x y : I) :
    σ (S x y / D) = ε y * (S x (π y) / D) := by
  rw [hS, ← mul_div_assoc, ← mul_div_assoc, h.galois_symm hS]

/-- The row of the `S`-matrix at the image of the unit under a Galois permutation consists of
the dimensions, permuted, up to signs. -/
theorem galois_S_one (h : IsCongruenceData N dual one S d θ D γ) (hε : ∀ x, ε x = 1 ∨ ε x = -1)
    (hS : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) (y : I) :
    S (π one) y = ε one * ε y * d (π y) := by
  have h1 := h.galois_symm hS one y
  rw [h.pre.hsymm one (π y), h.pre.hone] at h1
  have h2 : ε one * ε one = 1 := by rcases hε one with e | e <;> rw [e] <;> norm_num
  linear_combination (-ε one) * h1 - S (π one) y * h2

/-- A field automorphism permutes the characters by its Galois permutation. -/
theorem galois_div_dim (h : IsCongruenceData N dual one S d θ D γ)
    (hS : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) (x y : I) :
    σ (S x y / d y) = S x (π y) / d (π y) := by
  have hD := h.D_ne_zero
  have hdy := h.pre.hd y
  have hdπ := h.pre.hd (π y)
  have hε := h.galois_sign_ne_zero hS y
  have h1 : S x y / d y = S y x / D / (S y one / D) := by
    rw [h.pre.hone, h.pre.hsymm x y]
    field_simp
  rw [h1, map_div₀, hS, hS, h.pre.hone, h.pre.hsymm x (π y)]
  field_simp

/-- The image of a dimension under a field automorphism is a value of the character of the
image of the unit under the Galois permutation. -/
theorem galois_dim_eq_div (h : IsCongruenceData N dual one S d θ D γ)
    (hS : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) (x : I) :
    σ (d x) = S x (π one) / d (π one) := by
  have := h.galois_div_dim hS x one
  rwa [h.pre.hone, h.pre.hd1, div_one] at this

/-- The image of `D` under a field automorphism. -/
theorem galois_D (h : IsCongruenceData N dual one S d θ D γ) (hε : ∀ x, ε x = 1 ∨ ε x = -1)
    (hS : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) : σ D = ε one * D / d (π one) := by
  have hD := h.D_ne_zero
  have hdπ := h.pre.hd (π one)
  have h1 := hS one one
  rw [h.pre.hone, h.pre.hd1, h.pre.hone, one_div, map_inv₀] at h1
  have h2 : ε one * ε one = 1 := by rcases hε one with e | e <;> rw [e] <;> norm_num
  have h3 : σ D ≠ 0 := (map_ne_zero σ).mpr hD
  have h4 : σ D * (ε one * d (π one)) = D := by
    field_simp at h1
    linear_combination -h1
  rw [eq_div_iff hdπ]
  linear_combination ε one * h4 + (-σ D * d (π one)) * h2

/-- The image of the `S`-matrix under a field automorphism. -/
theorem galois_S (h : IsCongruenceData N dual one S d θ D γ) (hε : ∀ x, ε x = 1 ∨ ε x = -1)
    (hS : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) (x y : I) :
    σ (S x y) = ε x * ε one * S (π x) y / d (π one) := by
  have hD := h.D_ne_zero
  have hdπ := h.pre.hd (π one)
  have h1 : σ (S x y) = σ (S x y / D) * σ D := by
    rw [← map_mul]
    congr 1
    field_simp
  rw [h1, hS, h.galois_D hε hS]
  field_simp

/-- The image of a dimension under a field automorphism. -/
theorem galois_dim (h : IsCongruenceData N dual one S d θ D γ) (hε : ∀ x, ε x = 1 ∨ ε x = -1)
    (hS : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) (x : I) :
    σ (d x) = ε x * ε one * d (π x) / d (π one) := by
  rw [← h.pre.hone x, h.galois_S hε hS, h.pre.hone]

/-- The dimension of the image of the unit under a Galois permutation is a unit of the ring
of algebraic integers. -/
theorem isIntegral_inv_dim_galois_one (h : IsCongruenceData N dual one S d θ D γ)
    (hε : ∀ x, ε x = 1 ∨ ε x = -1) (hS : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) :
    IsIntegral ℤ (d (π one))⁻¹ := by
  have h1 := h.galois_dim hε hS (π.symm one)
  rw [π.apply_symm_apply, h.pre.hd1] at h1
  have h2 : IsIntegral ℤ (σ (d (π.symm one))) := map_isIntegral_int σ (h.isIntegral_dim _)
  rw [h1] at h2
  have h3 : ∀ x, IsIntegral ℤ (ε x) := fun x => by
    rcases hε x with e | e <;> rw [e]
    · exact isIntegral_one
    · exact isIntegral_one.neg
  have h4 : (d (π one))⁻¹
      = ε (π.symm one) * ε one * (ε (π.symm one) * ε one * 1 / d (π one)) := by
    have e1 : ε (π.symm one) * ε (π.symm one) = 1 := by
      rcases hε (π.symm one) with e | e <;> rw [e] <;> norm_num
    have e2 : ε one * ε one = 1 := by rcases hε one with e | e <;> rw [e] <;> norm_num
    rw [show ε (π.symm one) * ε one * (ε (π.symm one) * ε one * 1 / d (π one))
      = ε (π.symm one) * ε (π.symm one) * (ε one * ε one) / d (π one) by ring, e1, e2, mul_one,
      one_div]
  rw [h4]
  exact ((h3 _).mul (h3 _)).mul h2

/-- The Galois permutation and the signs of a field automorphism are determined by the
automorphism. -/
theorem galois_unique (h : IsCongruenceData N dual one S d θ D γ) {π' : Equiv.Perm I}
    {ε' : I → ℂ} (hS : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D))
    (hS' : ∀ x y, σ (S x y / D) = ε' x * (S (π' x) y / D)) : π = π' ∧ ε = ε' := by
  have hD := h.D_ne_zero
  have key : ∀ x, π x = π' x := fun x => by
    apply h.div_dim_injective
    funext y
    have h1 : ε x * (S (π x) y / D) = ε' x * (S (π' x) y / D) := by rw [← hS, ← hS']
    have h2 : ε x * (S (π x) one / D) = ε' x * (S (π' x) one / D) := by rw [← hS, ← hS']
    rw [h.pre.hone, h.pre.hone] at h2
    have hd1 := h.pre.hd (π x)
    have hd2 := h.pre.hd (π' x)
    have he1 := h.galois_sign_ne_zero hS x
    have he2 := h.galois_sign_ne_zero hS' x
    change S (π x) y / d (π x) = S (π' x) y / d (π' x)
    rw [div_eq_div_iff hd1 hd2]
    field_simp at h1 h2
    apply mul_left_cancel₀ (mul_ne_zero he1 he2)
    linear_combination (ε' x * d (π' x)) * h1 - (ε' x * S (π' x) y) * h2
  have hπ : π = π' := Equiv.ext key
  subst hπ
  refine ⟨rfl, funext fun x => ?_⟩
  have h2 : ε x * (S (π x) one / D) = ε' x * (S (π x) one / D) := by rw [← hS, ← hS']
  rw [h.pre.hone] at h2
  exact mul_right_cancel₀ (div_ne_zero (h.pre.hd _) hD) h2

/-- The square of a field automorphism on `γ`. -/
theorem galois_gamma (h : IsCongruenceData N dual one S d θ D γ)
    (hT : ∀ x, σ (σ (θ x / γ)) = θ (π x) / γ) : σ (σ γ) = γ / θ (π one) := by
  have hγ := h.gamma_ne_zero
  have h1 := hT one
  rw [h.pre.hθ1, one_div, map_inv₀, map_inv₀] at h1
  rw [← inv_inv (σ (σ γ)), h1, inv_div]

/-- The square of a field automorphism on the twists. -/
theorem galois_theta (h : IsCongruenceData N dual one S d θ D γ)
    (hT : ∀ x, σ (σ (θ x / γ)) = θ (π x) / γ) (x : I) :
    σ (σ (θ x)) = θ (π x) / θ (π one) := by
  have hγ := h.gamma_ne_zero
  have h1 : σ (σ (θ x)) = σ (σ (θ x / γ)) * σ (σ γ) := by
    rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hγ]
  rw [h1, hT, h.galois_gamma hT]
  have := h.pre.hθ0 (π one)
  field_simp

omit [Fintype I] [DecidableEq I] in
/-- The Galois permutation of a composite of field automorphisms is the composite of their
Galois permutations. -/
theorem galois_mul {τ : ℂ ≃+* ℂ} {π' : Equiv.Perm I} {ε' : I → ℂ}
    (hS : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) (hε' : ∀ x, ε' x = 1 ∨ ε' x = -1)
    (hS' : ∀ x y, τ (S x y / D) = ε' x * (S (π' x) y / D)) (x y : I) :
    σ (τ (S x y / D)) = ε' x * ε (π' x) * (S (π (π' x)) y / D) := by
  rw [hS', map_mul, hS, ← mul_assoc]
  congr 2
  rcases hε' x with e | e <;> rw [e] <;> simp

/-- Two field automorphisms commute on the entries of `S / D`. -/
theorem galois_comm (h : IsCongruenceData N dual one S d θ D γ) {τ : ℂ ≃+* ℂ}
    {π' : Equiv.Perm I} {ε' : I → ℂ} (hε : ∀ x, ε x = 1 ∨ ε x = -1)
    (hS : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) (hε' : ∀ x, ε' x = 1 ∨ ε' x = -1)
    (hS' : ∀ x y, τ (S x y / D) = ε' x * (S (π' x) y / D)) (x y : I) :
    σ (τ (S x y / D)) = τ (σ (S x y / D)) := by
  have e1 : ∀ x, σ (ε' x) = ε' x := fun x => by rcases hε' x with e | e <;> rw [e] <;> simp
  have e2 : ∀ x, τ (ε x) = ε x := fun x => by rcases hε x with e | e <;> rw [e] <;> simp
  rw [hS', map_mul, h.galois_right hS, e1, h.galois_right hS x y, map_mul, hS', e2]
  ring

/-- The signs of the Galois symmetry of a field automorphism. -/
noncomputable def sign (h : IsCongruenceData N dual one S d θ D γ) (σ : ℂ ≃+* ℂ) : I → ℂ :=
  (h.galois σ).choose_spec.choose

/-- The Galois permutation of a field automorphism, as a homomorphism from the group of field
automorphisms of `ℂ` to the group of permutations of the labels. -/
noncomputable def perm (h : IsCongruenceData N dual one S d θ D γ) :
    RingAut ℂ →* Equiv.Perm I where
  toFun σ := (h.galois σ).choose
  map_one' :=
    (h.galois_unique (h.galois 1).choose_spec.choose_spec.2.1 (π' := 1) (ε' := fun _ => 1)
      fun x y => by simp).1
  map_mul' σ τ :=
    (h.galois_unique (h.galois (σ * τ)).choose_spec.choose_spec.2.1
      (π' := (h.galois σ).choose * (h.galois τ).choose)
      (ε' := fun x => (h.galois τ).choose_spec.choose x
        * (h.galois σ).choose_spec.choose ((h.galois τ).choose x))
      fun x y => galois_mul (h.galois σ).choose_spec.choose_spec.2.1
        (h.galois τ).choose_spec.choose_spec.1 (h.galois τ).choose_spec.choose_spec.2.1 x y).1

/-- The Galois permutation of a field automorphism is the permutation chosen for it by the Galois
symmetry. -/
private theorem perm_apply (h : IsCongruenceData N dual one S d θ D γ) (σ : ℂ ≃+* ℂ) :
    h.perm σ = (h.galois σ).choose :=
  rfl

/-- The signs of the Galois symmetry are signs. -/
theorem sign_eq_one_or (h : IsCongruenceData N dual one S d θ D γ) (σ : ℂ ≃+* ℂ) (x : I) :
    h.sign σ x = 1 ∨ h.sign σ x = -1 :=
  (h.galois σ).choose_spec.choose_spec.1 x

/-- A field automorphism permutes the rows of `S / D` by its Galois permutation, up to its
signs. -/
theorem galois_perm (h : IsCongruenceData N dual one S d θ D γ) (σ : ℂ ≃+* ℂ) (x y : I) :
    σ (S x y / D) = h.sign σ x * (S (h.perm σ x) y / D) := by
  rw [perm_apply]
  exact (h.galois σ).choose_spec.choose_spec.2.1 x y

/-- The square of a field automorphism permutes the entries of `θ / γ` by its Galois
permutation. -/
theorem galois_perm_twist (h : IsCongruenceData N dual one S d θ D γ) (σ : ℂ ≃+* ℂ) (x : I) :
    σ (σ (θ x / γ)) = θ (h.perm σ x) / γ := by
  rw [perm_apply]
  exact (h.galois σ).choose_spec.choose_spec.2.2 x

/-- A permutation by which a field automorphism moves the rows of `S / D`, up to scalars, is
its Galois permutation. -/
theorem perm_eq (h : IsCongruenceData N dual one S d θ D γ)
    (hS : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) : h.perm σ = π :=
  (h.galois_unique (h.galois_perm σ) hS).1

/-- Scalars by which a field automorphism moves the rows of `S / D`, up to a permutation, are
its signs. -/
theorem sign_eq (h : IsCongruenceData N dual one S d θ D γ)
    (hS : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) : h.sign σ = ε :=
  (h.galois_unique (h.galois_perm σ) hS).2

/-- The signs of a composite of field automorphisms. -/
theorem sign_mul (h : IsCongruenceData N dual one S d θ D γ) (σ τ : ℂ ≃+* ℂ) (x : I) :
    h.sign (σ * τ) x = h.sign τ x * h.sign σ (h.perm τ x) :=
  congrFun (h.sign_eq (σ := σ * τ) (π := h.perm σ * h.perm τ)
    (ε := fun x => h.sign τ x * h.sign σ (h.perm τ x))
    fun x y => galois_mul (h.galois_perm σ) (h.sign_eq_one_or τ) (h.galois_perm τ) x y) x

/-- The Galois permutations commute. -/
theorem perm_comm (h : IsCongruenceData N dual one S d θ D γ) (σ τ : ℂ ≃+* ℂ) :
    h.perm σ * h.perm τ = h.perm τ * h.perm σ := by
  rw [← map_mul, ← map_mul]
  refine h.perm_eq (σ := σ * τ) (ε := h.sign (τ * σ)) fun x y => ?_
  rw [← h.galois_perm (τ * σ)]
  exact h.galois_comm (h.sign_eq_one_or σ) (h.galois_perm σ) (h.sign_eq_one_or τ)
    (h.galois_perm τ) x y

/-- Complex conjugation moves the rows of `S / D` by the duality. -/
theorem conj_div_D (h : IsCongruenceData N dual one S d θ D γ) (x y : I) :
    conj (S x y / D) = S (dual x) y / D := by
  rw [map_div₀, h.conj_S, h.conj_D, h.S_dual_right]

/-- The Galois permutation of complex conjugation is the duality. -/
theorem perm_starRingAut (h : IsCongruenceData N dual one S d θ D γ) :
    h.perm starRingAut = h.pre.hdual.toPerm :=
  h.perm_eq (σ := starRingAut) (ε := fun _ => 1) fun x y => by
    rw [one_mul]
    exact h.conj_div_D x y

/-- A field automorphism permutes the characters by its Galois permutation. -/
theorem map_div_dim (h : IsCongruenceData N dual one S d θ D γ) (σ : ℂ ≃+* ℂ) (x y : I) :
    σ (S x y / d y) = S x (h.perm σ y) / d (h.perm σ y) :=
  h.galois_div_dim (h.galois_perm σ) x y

/-- The value of a character at a label is an integer when every Galois permutation fixes the
character. -/
theorem exists_int_eq_div_dim (h : IsCongruenceData N dual one S d θ D γ) {y : I}
    (hy : ∀ σ : ℂ ≃+* ℂ, h.perm σ y = y) (x : I) : ∃ n : ℤ, S x y / d y = n := by
  refine Complex.exists_intCast_eq_of_isIntegral_of_forall_ringEquiv ?_ fun σ => ?_
  · rw [h.pre.hsymm x y]
    exact h.isIntegral_div_dim y x
  · rw [h.map_div_dim, hy]

/-- The Galois symmetry of the conjugate data: an automorphism `τ` acts on the conjugate of
the data by `σ` as `σ⁻¹ τ σ` acts on the data. -/
theorem galois_perm_map (h : IsCongruenceData N dual one S d θ D γ) (σ τ : ℂ ≃+* ℂ) (x y : I) :
    τ (S.map σ x y / σ D)
      = h.sign (σ⁻¹ * τ * σ) x * (S.map σ (h.perm (σ⁻¹ * τ * σ) x) y / σ D) := by
  have h1 := congrArg σ (h.galois_perm (σ⁻¹ * τ * σ) x y)
  have h2 : σ (h.sign (σ⁻¹ * τ * σ) x) = h.sign (σ⁻¹ * τ * σ) x := by
    rcases h.sign_eq_one_or (σ⁻¹ * τ * σ) x with e | e <;> rw [e] <;> simp
  simp only [RingAut.mul_apply, RingAut.inv_apply, RingEquiv.apply_symm_apply, map_mul,
    map_div₀, h2] at h1
  simpa [map_div₀] using h1

/-- The Galois conjugate of the data by a field automorphism is again modular data with Galois
symmetry. -/
theorem galoisConj (h : IsCongruenceData N dual one S d θ D γ) (σ : ℂ ≃+* ℂ) :
    IsCongruenceData N dual one (S.map σ) (fun x => σ (d x)) (fun x => σ (θ x)) (σ D)
      (σ γ) where
  pre := h.pre.map (σ : ℂ →+* ℂ)
  det := by
    have := h.det.map (σ : ℂ →+* ℂ)
    rwa [RingHom.map_det] at this
  sq := by
    rw [← map_pow, h.sq, map_sum]
    exact sum_congr rfl fun x _ => map_pow _ _ _
  cube := by
    rw [← map_pow, ← map_mul, h.cube, map_sum]
    exact sum_congr rfl fun x _ => by rw [map_mul, map_pow]
  twist x := by
    obtain ⟨m, hm, hx⟩ := h.twist x
    exact ⟨m, hm, by rw [← map_pow, hx, map_one]⟩
  fp := h.fp
  galois τ := by
    refine ⟨h.perm (σ⁻¹ * τ * σ), h.sign (σ⁻¹ * τ * σ), h.sign_eq_one_or _,
      h.galois_perm_map σ τ, fun x => ?_⟩
    have h1 := congrArg σ (h.galois_perm_twist (σ⁻¹ * τ * σ) x)
    simp only [RingAut.mul_apply, RingAut.inv_apply, RingEquiv.apply_symm_apply,
      map_div₀] at h1
    simpa [map_div₀] using h1

/-- The Galois conjugate data have the same Galois permutations as the data. -/
theorem perm_galoisConj (h : IsCongruenceData N dual one S d θ D γ) (σ τ : ℂ ≃+* ℂ) :
    (h.galoisConj σ).perm τ = h.perm τ := by
  rw [(h.galoisConj σ).perm_eq (h.galois_perm_map σ τ), map_mul, map_mul, h.perm_comm,
    mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

end Galois

end ModularData.IsCongruenceData
