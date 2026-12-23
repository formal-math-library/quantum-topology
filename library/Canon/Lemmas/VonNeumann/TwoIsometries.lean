/-
The kernel of the difference of the real parts of two commuting graded isometries.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Two commuting graded isometries

Let `S` and `T` be bounded operators on a Hilbert space that raise a grading by orthogonal
closed subspaces `H 0, H 1, …` by one, with `S⋆ S = T⋆ T = δ`, `S T = T S`, `S⋆ T = T S⋆` and
`T⋆ S = S T⋆` above degree zero, and `S = T` on `H 0`.  Then every vector `ζ` of the closed sum
of the `H n` with `(S + S⋆ - T - T⋆) ζ = 0` lies in the closed span of the vectors `S ^ a x`,
`x` in `H 0`.

On the orthogonal complement of these vectors the operators `S / √δ` and `T / √δ` are doubly
commuting shifts, so that the operator `S + S⋆ - T - T⋆` becomes the difference of two free
Jacobi matrices in two independent variables, which has no square summable null vector.

## Main results

* `eq_zero_of_sq_summable_of_recurrence`: a square summable double sequence `u` with
  `u (a + 1) b + u (a - 1) b = u a (b + 1) + u a (b - 1)` for `a ≥ 1`, the term with a negative
  index being zero, vanishes.
* `mem_closure_span_pow_of_two_isometries`: the statement above.
-/

open scoped InnerProductSpace

namespace TwoIsometries

/-- A summable family of squared norms of a double sequence tends to zero along every
diagonal. -/
theorem tendsto_diagonal_of_sq_summable (u : ℕ → ℕ → ℂ)
    (hsum : Summable fun p : ℕ × ℕ => ‖u p.1 p.2‖ ^ 2) (a b : ℕ) :
    Filter.Tendsto (fun k : ℕ => u (a + k) (b + k)) Filter.atTop (nhds 0) := by
  have hinj : Function.Injective fun k : ℕ => ((a + k, b + k) : ℕ × ℕ) := by
    intro k l h
    have := congrArg Prod.fst h
    simpa using this
  have h1 := (hsum.comp_injective hinj).tendsto_atTop_zero
  have h2 : Filter.Tendsto (fun k : ℕ => ‖u (a + k) (b + k)‖) Filter.atTop (nhds 0) := by
    have h3 := h1.sqrt
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h3
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h2

end TwoIsometries

/-- A square summable double sequence `u` that satisfies
`u (a + 1) b + u (a - 1) b = u a (b + 1) + u a (b - 1)` for all `a ≥ 1` and all `b`, where the
term with index `b - 1` is left out for `b = 0`, is zero. -/
theorem eq_zero_of_sq_summable_of_recurrence (u : ℕ → ℕ → ℂ)
    (hsum : Summable fun p : ℕ × ℕ => ‖u p.1 p.2‖ ^ 2)
    (ha0 : ∀ a, u (a + 2) 0 + u a 0 = u (a + 1) 1)
    (hab : ∀ a b, u (a + 2) (b + 1) + u a (b + 1) = u (a + 1) (b + 2) + u (a + 1) b) :
    ∀ a b, u a b = 0 := by
  -- one step along a diagonal
  have key1 : ∀ b a, u (a + 1) (b + 1) - u a b = u (a + b + 2) 0 := by
    intro b
    induction b with
    | zero => intro a; rw [← ha0 a]; simp
    | succ b ih =>
      intro a
      have h1 := hab a b
      have h2 := ih (a + 1)
      have h3 : a + 1 + b + 2 = a + (b + 1) + 2 := by ring
      rw [h3] at h2
      rw [← h2]
      linear_combination -h1
  -- telescoping along a diagonal
  have key2 : ∀ a b k, u (a + k) (b + k) =
      u a b + ∑ j ∈ Finset.range k, u (a + b + 2 * j + 2) 0 := by
    intro a b k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := key1 (b + k) (a + k)
      have h2 : a + k + (b + k) + 2 = a + b + 2 * k + 2 := by ring
      rw [h2] at h1
      rw [Finset.sum_range_succ, ← h1]
      have h3 : u (a + (k + 1)) (b + (k + 1)) = u (a + k + 1) (b + k + 1) := rfl
      rw [h3]
      linear_combination ih
  -- the value depends on the sum of the indices only
  have key3 : ∀ a b, u a b = u (a + b) 0 := by
    intro a b
    have h1 := TwoIsometries.tendsto_diagonal_of_sq_summable u hsum a b
    have h2 := TwoIsometries.tendsto_diagonal_of_sq_summable u hsum (a + b) 0
    have h3 : ∀ k, u (a + k) (b + k) - u (a + b + k) (0 + k) = u a b - u (a + b) 0 := by
      intro k
      rw [key2 a b k, key2 (a + b) 0 k]
      simp
    have h4 := h1.sub h2
    simp only [h3, sub_zero] at h4
    have h5 := tendsto_nhds_unique h4 tendsto_const_nhds
    exact sub_eq_zero.mp h5.symm
  have key4 : ∀ n, u n 0 = 0 := by
    intro n
    have h1 := key1 n 0
    rw [key3 (0 + 1) (n + 1), key3 0 n] at h1
    have h2 : 0 + 1 + (n + 1) = n + 2 := by ring
    have h3 : 0 + n + 2 = n + 2 := by ring
    have h4 : 0 + n = n := by ring
    rw [h2, h3, h4] at h1
    have h5 : u n 0 = u (n + 2) 0 - (u (n + 2) 0 - u n 0) := by ring
    rw [h5, h1, sub_self]
  intro a b
  rw [key3 a b, key4]

namespace TwoIsometries

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The power `A ^ (a + 1)` applies `A ^ a` first and then `A`. -/
theorem pow_succ_apply (A : K →L[ℂ] K) (a : ℕ) (x : K) : (A ^ (a + 1)) x = A ((A ^ a) x) := by
  rw [pow_succ']
  rfl

/-- The power `A ^ (a + 1)` applies `A` first and then `A ^ a`. -/
theorem pow_succ_apply' (A : K →L[ℂ] K) (a : ℕ) (x : K) : (A ^ (a + 1)) x = (A ^ a) (A x) := by
  rw [pow_succ]
  rfl

/-- The `a`-th power of an operator that raises a grading by one raises it by `a`. -/
theorem pow_mem (H : ℕ → Submodule ℂ K) (A : K →L[ℂ] K)
    (hA : ∀ n, ∀ x ∈ H n, A x ∈ H (n + 1)) :
    ∀ a n, ∀ x ∈ H n, (A ^ a) x ∈ H (n + a) := by
  intro a
  induction a with
  | zero => intro n x hx; simpa using hx
  | succ a ih =>
    intro n x hx
    rw [pow_succ_apply]
    exact hA (n + a) _ (ih n x hx)

/-- An operator `A` that commutes with a grading-raising operator `B` on the pieces of degree at
least `d` commutes there with the powers of `B`. -/
theorem comm_pow (H : ℕ → Submodule ℂ K) (A B : K →L[ℂ] K) (d : ℕ)
    (hB : ∀ n, ∀ x ∈ H n, B x ∈ H (n + 1))
    (hAB : ∀ n, d ≤ n → ∀ x ∈ H n, A (B x) = B (A x)) :
    ∀ b n, d ≤ n → ∀ x ∈ H n, A ((B ^ b) x) = (B ^ b) (A x) := by
  intro b
  induction b with
  | zero => intro n _ x _; simp
  | succ b ih =>
    intro n hn x hx
    rw [pow_succ_apply, pow_succ_apply, hAB (n + b) (by omega) _ (pow_mem H B hB b n x hx),
      ih n hn x hx]

variable [CompleteSpace K]

/-- The adjoint of an operator moves to the other side of the inner product, from the first
argument. -/
theorem inner_star_apply_left (A : K →L[ℂ] K) (x y : K) : ⟪star A y, x⟫_ℂ = ⟪y, A x⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact ContinuousLinearMap.adjoint_inner_left A x y

/-- The adjoint of an operator moves to the other side of the inner product, from the second
argument. -/
theorem inner_star_apply_right (A : K →L[ℂ] K) (x y : K) : ⟪x, star A y⟫_ℂ = ⟪A x, y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact ContinuousLinearMap.adjoint_inner_right A x y

/-- A power of an operator `A` with `A⋆ A = δ` on a grading that it raises is injective on each
piece of the grading. -/
theorem eq_zero_of_pow_apply_eq_zero (H : ℕ → Submodule ℂ K) (A : K →L[ℂ] K) (δ : ℝ)
    (hδ : 0 < δ) (hA : ∀ n, ∀ x ∈ H n, A x ∈ H (n + 1))
    (hAA : ∀ n, ∀ x ∈ H n, star A (A x) = (δ : ℂ) • x) :
    ∀ k n, ∀ x ∈ H n, (A ^ k) x = 0 → x = 0 := by
  intro k
  induction k with
  | zero => intro n x _ h; simpa using h
  | succ k ih =>
    intro n x hx h
    rw [pow_succ_apply] at h
    have h1 := hAA (n + k) _ (pow_mem H A hA k n x hx)
    rw [h, map_zero] at h1
    have h2 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    exact ih n x hx ((smul_eq_zero.mp h1.symm).resolve_left h2)

/-- On the piece of degree zero, where `S` and `T` agree, the adjoint of `T` lowers the powers
of `S` by one, up to the factor `δ`. -/
theorem star_apply_pow_succ_of_mem_zero (H : ℕ → Submodule ℂ K) (S T : K →L[ℂ] K) (δ : ℝ)
    (hS : ∀ n, ∀ x ∈ H n, S x ∈ H (n + 1))
    (hTT : ∀ n, ∀ x ∈ H n, star T (T x) = (δ : ℂ) • x)
    (hT'S : ∀ n, ∀ x ∈ H (n + 1), star T (S x) = S (star T x))
    (h0 : ∀ x ∈ H 0, S x = T x) (k : ℕ) (y : K) (hy : y ∈ H 0) :
    star T ((S ^ (k + 1)) y) = (δ : ℂ) • (S ^ k) y := by
  have hcomm : ∀ n, 1 ≤ n → ∀ x ∈ H n, star T (S x) = S (star T x) := by
    intro n hn x hx
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact hT'S n x hx
  rw [pow_succ_apply', comm_pow H (star T) S 1 hS hcomm k 1 le_rfl _ (hS 0 y hy), h0 y hy,
    hTT 0 y hy, map_smul]

/-- Let `v` be a vector of positive degree that is killed by the adjoints of `S` and `T`. Then
the vectors `S ^ a (T ^ b v)` are pairwise orthogonal, with square norm `δ ^ (a + b) * ‖v‖ ^ 2`,
the adjoint of `S` lowers the exponent `a` and the adjoint of `T` the exponent `b`, up to the
factor `δ`. -/
theorem pow_pow_apply_props (H : ℕ → Submodule ℂ K) (S T : K →L[ℂ] K) (δ : ℝ)
    (hS : ∀ n, ∀ x ∈ H n, S x ∈ H (n + 1)) (hT : ∀ n, ∀ x ∈ H n, T x ∈ H (n + 1))
    (hSS : ∀ n, ∀ x ∈ H n, star S (S x) = (δ : ℂ) • x)
    (hTT : ∀ n, ∀ x ∈ H n, star T (T x) = (δ : ℂ) • x)
    (hST : ∀ n, ∀ x ∈ H n, S (T x) = T (S x))
    (hS'T : ∀ n, ∀ x ∈ H (n + 1), star S (T x) = T (star S x))
    (hT'S : ∀ n, ∀ x ∈ H (n + 1), star T (S x) = S (star T x))
    (n : ℕ) (v : K) (hv : v ∈ H (n + 1)) (hSv : star S v = 0) (hTv : star T v = 0) :
    (∀ a b, T ((S ^ a) ((T ^ b) v)) = (S ^ a) ((T ^ (b + 1)) v)) ∧
    (∀ b, star S ((S ^ 0) ((T ^ b) v)) = 0) ∧
    (∀ a b, star S ((S ^ (a + 1)) ((T ^ b) v)) = (δ : ℂ) • (S ^ a) ((T ^ b) v)) ∧
    (∀ a, star T ((S ^ a) ((T ^ 0) v)) = 0) ∧
    (∀ a b, star T ((S ^ a) ((T ^ (b + 1)) v)) = (δ : ℂ) • (S ^ a) ((T ^ b) v)) ∧
    ∀ a' b' a b, ⟪(S ^ a) ((T ^ b) v), (S ^ a') ((T ^ b') v)⟫_ℂ =
      if a = a' ∧ b = b' then (δ : ℂ) ^ (a + b) * ⟪v, v⟫_ℂ else 0 := by
  have hcommS : ∀ k, 1 ≤ k → ∀ x ∈ H k, star S (T x) = T (star S x) := by
    intro k hk x hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact hS'T k x hx
  have hcommT : ∀ k, 1 ≤ k → ∀ x ∈ H k, star T (S x) = S (star T x) := by
    intro k hk x hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact hT'S k x hx
  have hTmem : ∀ b, (T ^ b) v ∈ H (n + 1 + b) := fun b => pow_mem H T hT b _ v hv
  have hmem : ∀ a b, (S ^ a) ((T ^ b) v) ∈ H (n + 1 + b + a) := fun a b =>
    pow_mem H S hS a _ _ (hTmem b)
  have hTw : ∀ a b, T ((S ^ a) ((T ^ b) v)) = (S ^ a) ((T ^ (b + 1)) v) := by
    intro a b
    rw [comm_pow H T S 0 hS (fun k _ x hx => (hST k x hx).symm) a _ (Nat.zero_le _) _ (hTmem b),
      pow_succ_apply]
  have hS'w0 : ∀ b, star S ((S ^ 0) ((T ^ b) v)) = 0 := by
    intro b
    rw [pow_zero, one_apply_eq_self,
      comm_pow H (star S) T 1 hT hcommS b (n + 1) (by omega) v hv, hSv, map_zero]
  have hS'w : ∀ a b, star S ((S ^ (a + 1)) ((T ^ b) v)) = (δ : ℂ) • (S ^ a) ((T ^ b) v) := by
    intro a b
    rw [pow_succ_apply]
    exact hSS _ _ (hmem a b)
  have hT'w0 : ∀ a, star T ((S ^ a) ((T ^ 0) v)) = 0 := by
    intro a
    rw [pow_zero, one_apply_eq_self,
      comm_pow H (star T) S 1 hS hcommT a (n + 1) (by omega) v hv, hTv, map_zero]
  have hT'w : ∀ a b, star T ((S ^ a) ((T ^ (b + 1)) v)) = (δ : ℂ) • (S ^ a) ((T ^ b) v) := by
    intro a b
    rw [pow_succ_apply, comm_pow H (star T) S 1 hS hcommT a (n + 1 + b + 1) (by omega) _
      (hT _ _ (hTmem b)), hTT _ _ (hTmem b), map_smul]
  refine ⟨hTw, hS'w0, hS'w, hT'w0, hT'w, ?_⟩
  intro a'
  induction a' with
  | zero =>
    intro b'
    induction b' with
    | zero =>
      intro a b
      cases a with
      | zero =>
        cases b with
        | zero => simp
        | succ b =>
          rw [← hTw 0 b, ← inner_star_apply_right, hT'w0 0, inner_zero_right]
          simp
      | succ a =>
        rw [pow_succ_apply S a, ← inner_star_apply_right, hS'w0 0, inner_zero_right]
        simp
    | succ b' ihb =>
      intro a b
      rw [← hTw 0 b', ← inner_star_apply_left]
      cases b with
      | zero =>
        rw [hT'w0 a, inner_zero_left]
        simp
      | succ b =>
        rw [hT'w a b, inner_smul_left, ihb a b, Complex.conj_ofReal]
        by_cases h : a = 0 ∧ b = b'
        · rw [if_pos h, if_pos ⟨h.1, by rw [h.2]⟩]
          ring
        · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, by omega⟩), mul_zero]
  | succ a' iha =>
    intro b' a b
    rw [pow_succ_apply S a', ← inner_star_apply_left]
    cases a with
    | zero =>
      rw [hS'w0 b, inner_zero_left]
      simp
    | succ a =>
      rw [hS'w a b, inner_smul_left, iha b' a b, Complex.conj_ofReal]
      by_cases h : a = a' ∧ b = b'
      · rw [if_pos h, if_pos ⟨by rw [h.1], h.2⟩]
        ring
      · rw [if_neg h, if_neg (fun h' => h ⟨by omega, h'.2⟩), mul_zero]

/-- A vector `ζ` in the kernel of `S + S⋆ - T - T⋆` is orthogonal to all vectors
`S ^ a (T ^ b v)`, where `v` is a vector of positive degree killed by the adjoints of `S` and
`T`: its coefficients along this orthogonal family form a square summable null vector of the
difference of two free Jacobi matrices. -/
theorem inner_pow_pow_apply_eq_zero (H : ℕ → Submodule ℂ K) (S T : K →L[ℂ] K) (δ : ℝ)
    (hδ : 0 < δ)
    (hS : ∀ n, ∀ x ∈ H n, S x ∈ H (n + 1)) (hT : ∀ n, ∀ x ∈ H n, T x ∈ H (n + 1))
    (hSS : ∀ n, ∀ x ∈ H n, star S (S x) = (δ : ℂ) • x)
    (hTT : ∀ n, ∀ x ∈ H n, star T (T x) = (δ : ℂ) • x)
    (hST : ∀ n, ∀ x ∈ H n, S (T x) = T (S x))
    (hS'T : ∀ n, ∀ x ∈ H (n + 1), star S (T x) = T (star S x))
    (hT'S : ∀ n, ∀ x ∈ H (n + 1), star T (S x) = S (star T x))
    (ζ : K) (hker : S ζ + star S ζ - T ζ - star T ζ = 0)
    (n : ℕ) (v : K) (hv : v ∈ H (n + 1)) (hSv : star S v = 0) (hTv : star T v = 0) (a b : ℕ) :
    ⟪(S ^ a) ((T ^ b) v), ζ⟫_ℂ = 0 := by
  classical
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  obtain ⟨hTw, hS'w0, hS'w, hT'w0, hT'w, horth⟩ :=
    pow_pow_apply_props H S T δ hS hT hSS hTT hST hS'T hT'S n v hv hSv hTv
  have hvn : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hv0)
  have hδ0 : (0 : ℝ) ≤ δ := hδ.le
  -- the coefficients of `ζ`
  set c : ℕ → ℕ → ℂ := fun a b => ⟪(S ^ a) ((T ^ b) v), ζ⟫_ℂ with hc
  have hpair : ∀ a b, ⟪star S ((S ^ a) ((T ^ b) v)), ζ⟫_ℂ + c (a + 1) b =
      ⟪star T ((S ^ a) ((T ^ b) v)), ζ⟫_ℂ + c a (b + 1) := by
    intro a b
    have h := congrArg (fun z => ⟪(S ^ a) ((T ^ b) v), z⟫_ℂ) hker
    simp only [inner_sub_right, inner_add_right, inner_zero_right] at h
    rw [inner_star_apply_right, inner_star_apply_right, hTw, ← pow_succ_apply,
      ← inner_star_apply_left S, ← inner_star_apply_left T] at h
    simp only [hc]
    linear_combination h
  have hc1 : ∀ a b, c (a + 2) (b + 1) + δ * c a (b + 1) = c (a + 1) (b + 2) + δ * c (a + 1) b := by
    intro a b
    have h := hpair (a + 1) (b + 1)
    rw [hS'w, hT'w, inner_smul_left, inner_smul_left, Complex.conj_ofReal] at h
    linear_combination h
  have hc2 : ∀ a, c (a + 2) 0 + δ * c a 0 = c (a + 1) 1 := by
    intro a
    have h := hpair (a + 1) 0
    rw [hS'w, hT'w0, inner_smul_left, inner_zero_left, Complex.conj_ofReal] at h
    linear_combination h
  -- the normalisation
  set r : ℂ := (((Real.sqrt δ)⁻¹ : ℝ) : ℂ) with hr
  have hr2 : r ^ 2 * δ = 1 := by
    rw [hr]
    have h1 : ((Real.sqrt δ)⁻¹) ^ 2 * δ = 1 := by
      rw [inv_pow, Real.sq_sqrt hδ0]
      exact inv_mul_cancel₀ hδ.ne'
    exact_mod_cast h1
  have hr0 : r ≠ 0 := by
    intro h
    rw [h] at hr2
    simp at hr2
  have hrconj : (starRingEnd ℂ) r = r := by rw [hr, Complex.conj_ofReal]
  set u : ℕ → ℕ → ℂ := fun a b => r ^ (a + b) * c a b with hu
  have hsum : Summable fun p : ℕ × ℕ => ‖u p.1 p.2‖ ^ 2 := by
    set e : ℕ × ℕ → K := fun p => (r ^ (p.1 + p.2) * ((‖v‖ : ℂ))⁻¹) • (S ^ p.1) ((T ^ p.2) v)
      with he
    have hon : Orthonormal ℂ e := by
      rw [orthonormal_iff_ite]
      intro p q
      simp only [he]
      rw [inner_smul_left, inner_smul_right, horth, inner_self_eq_norm_sq_to_K]
      by_cases hpq : p = q
      · subst hpq
        rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, map_mul, map_pow, hrconj, map_inv₀, Complex.conj_ofReal]
        have h1 : r ^ (p.1 + p.2) * r ^ (p.1 + p.2) * (δ : ℂ) ^ (p.1 + p.2) = 1 := by
          rw [← mul_pow, ← mul_pow, ← sq, hr2, one_pow]
        calc r ^ (p.1 + p.2) * (‖v‖ : ℂ)⁻¹ * (r ^ (p.1 + p.2) * (‖v‖ : ℂ)⁻¹ *
              ((δ : ℂ) ^ (p.1 + p.2) * ((‖v‖ : ℝ) : ℂ) ^ 2))
            = (r ^ (p.1 + p.2) * r ^ (p.1 + p.2) * (δ : ℂ) ^ (p.1 + p.2)) *
              ((‖v‖ : ℂ)⁻¹ * (‖v‖ : ℂ)) ^ 2 := by ring
          _ = 1 := by rw [h1, inv_mul_cancel₀ hvn]; ring
      · have hne : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun h => hpq (Prod.ext h.1 h.2)
        rw [if_neg hne, if_neg hpq, mul_zero, mul_zero]
    have hb := hon.inner_products_summable (x := ζ)
    have h1 : ∀ p : ℕ × ℕ, ‖u p.1 p.2‖ ^ 2 = ‖v‖ ^ 2 * ‖⟪e p, ζ⟫_ℂ‖ ^ 2 := by
      intro p
      have h2 : ⟪e p, ζ⟫_ℂ = (‖v‖ : ℂ)⁻¹ * u p.1 p.2 := by
        simp only [he, hu]
        rw [inner_smul_left, map_mul, map_pow, hrconj, map_inv₀, Complex.conj_ofReal]
        ring
      have h3 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
      have h4 : ‖⟪e p, ζ⟫_ℂ‖ = ‖v‖⁻¹ * ‖u p.1 p.2‖ := by
        rw [h2, norm_mul, norm_inv, Complex.norm_real, norm_norm]
      rw [h4]
      field_simp
    simp only [h1]
    exact hb.mul_left _
  have hzero := eq_zero_of_sq_summable_of_recurrence u hsum
    (fun a => by
      simp only [hu]
      linear_combination (r ^ (a + 2)) * hc2 a - (r ^ a * c a 0) * hr2)
    (fun a b => by
      simp only [hu]
      linear_combination (r ^ (a + b + 3)) * hc1 a b
        - (r ^ (a + b + 1) * c a (b + 1)) * hr2 + (r ^ (a + b + 1) * c (a + 1) b) * hr2)
    a b
  simp only [hu] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hr0)

/-- A vector of degree `m` that is orthogonal to all vectors `S ^ a (T ^ b v)` of degree `m`,
where `v` has positive degree and is killed by the adjoints of `S` and `T`, is of the form
`S ^ m y` with `y` of degree zero. -/
theorem exists_pow_apply_eq_of_forall_inner_eq_zero (H : ℕ → Submodule ℂ K) (S T : K →L[ℂ] K)
    (δ : ℝ) (hδ : 0 < δ)
    (hS : ∀ n, ∀ x ∈ H n, S x ∈ H (n + 1)) (hT : ∀ n, ∀ x ∈ H n, T x ∈ H (n + 1))
    (hS' : ∀ n, ∀ x ∈ H (n + 1), star S x ∈ H n) (hT' : ∀ n, ∀ x ∈ H (n + 1), star T x ∈ H n)
    (hSS : ∀ n, ∀ x ∈ H n, star S (S x) = (δ : ℂ) • x)
    (hTT : ∀ n, ∀ x ∈ H n, star T (T x) = (δ : ℂ) • x)
    (hST : ∀ n, ∀ x ∈ H n, S (T x) = T (S x))
    (hT'S : ∀ n, ∀ x ∈ H (n + 1), star T (S x) = S (star T x))
    (h0 : ∀ x ∈ H 0, S x = T x) :
    ∀ m, ∀ x ∈ H m,
      (∀ n a b, n + 1 + b + a = m → ∀ v ∈ H (n + 1), star S v = 0 → star T v = 0 →
        ⟪(S ^ a) ((T ^ b) v), x⟫_ℂ = 0) →
      ∃ y ∈ H 0, x = (S ^ m) y := by
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hSmem : ∀ k, ∀ y ∈ H 0, (S ^ k) y ∈ H k := by
    intro k y hy
    simpa using pow_mem H S hS k 0 y hy
  intro m
  induction m with
  | zero => intro x hx _; exact ⟨x, hx, by simp⟩
  | succ m ih =>
    intro x hx hperp
    obtain ⟨y, hy, hSx⟩ := ih (star S x) (hS' m x hx) (fun n a b hn v hv hSv hTv => by
      rw [inner_star_apply_right, ← pow_succ_apply]
      exact hperp n (a + 1) b (by omega) v hv hSv hTv)
    obtain ⟨y', hy', hTx⟩ := ih (star T x) (hT' m x hx) (fun n a b hn v hv hSv hTv => by
      rw [inner_star_apply_right, comm_pow H T S 0 hS (fun k _ z hz => (hST k z hz).symm) a _
        (Nat.zero_le _) _ (pow_mem H T hT b _ v hv), ← pow_succ_apply]
      exact hperp n a (b + 1) (by omega) v hv hSv hTv)
    have hyy : y = y' := by
      cases m with
      | zero =>
        simp only [pow_zero, one_apply_eq_self] at hSx hTx
        have h3 : ∀ z ∈ H 0, ⟪y - y', z⟫_ℂ = 0 := by
          intro z hz
          rw [inner_sub_left, ← hSx, ← hTx, inner_star_apply_left, inner_star_apply_left,
            h0 z hz, sub_self]
        exact sub_eq_zero.mp (inner_self_eq_zero.mp (h3 _ (sub_mem hy hy')))
      | succ m =>
        have h3 : star T (star S x) = star S (star T x) := by
          have h4 : star T (star S x) - star S (star T x) ∈ H m :=
            sub_mem (hT' m _ (hS' (m + 1) x hx)) (hS' m _ (hT' (m + 1) x hx))
          have h5 : ⟪star T (star S x) - star S (star T x),
              star T (star S x) - star S (star T x)⟫_ℂ = 0 := by
            rw [inner_sub_left, inner_star_apply_left, inner_star_apply_left,
              inner_star_apply_left, inner_star_apply_left, hST m _ h4, sub_self]
          exact sub_eq_zero.mp (inner_self_eq_zero.mp h5)
        rw [hSx, hTx, star_apply_pow_succ_of_mem_zero H S T δ hS hTT hT'S h0 m y hy,
          pow_succ_apply, hSS m _ (hSmem m y' hy')] at h3
        have h6 : (S ^ m) (y - y') = 0 := by
          rw [map_sub]
          exact sub_eq_zero.mpr (smul_right_injective K hδc h3)
        exact sub_eq_zero.mp
          (eq_zero_of_pow_apply_eq_zero H S δ hδ hS hSS m 0 _ (sub_mem hy hy') h6)
    subst hyy
    have hx'mem : x - (δ : ℂ)⁻¹ • (S ^ (m + 1)) y ∈ H (m + 1) :=
      sub_mem hx (Submodule.smul_mem _ _ (hSmem (m + 1) y hy))
    have hSx' : star S (x - (δ : ℂ)⁻¹ • (S ^ (m + 1)) y) = 0 := by
      rw [map_sub, map_smul, pow_succ_apply, hSS m _ (hSmem m y hy), hSx, smul_smul,
        inv_mul_cancel₀ hδc, one_smul, sub_self]
    have hTx' : star T (x - (δ : ℂ)⁻¹ • (S ^ (m + 1)) y) = 0 := by
      rw [map_sub, map_smul, star_apply_pow_succ_of_mem_zero H S T δ hS hTT hT'S h0 m y hy, hTx,
        smul_smul, inv_mul_cancel₀ hδc, one_smul, sub_self]
    have h6 : ⟪x - (δ : ℂ)⁻¹ • (S ^ (m + 1)) y, x⟫_ℂ = 0 := by
      have h := hperp m 0 0 (by omega) _ hx'mem hSx' hTx'
      simpa using h
    have h7 : ⟪x - (δ : ℂ)⁻¹ • (S ^ (m + 1)) y, S ((S ^ m) y)⟫_ℂ = 0 := by
      rw [← inner_star_apply_left, hSx', inner_zero_left]
    rw [← pow_succ_apply] at h7
    have h8 : ⟪x - (δ : ℂ)⁻¹ • (S ^ (m + 1)) y, x - (δ : ℂ)⁻¹ • (S ^ (m + 1)) y⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, h6, h7, mul_zero, sub_zero]
    refine ⟨(δ : ℂ)⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩
    rw [map_smul]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h8)

end TwoIsometries

open TwoIsometries in
/-- Let `H 0, H 1, …` be pairwise orthogonal closed subspaces of a Hilbert space and `S`, `T`
bounded operators that map `H n` into `H (n + 1)`, whose adjoints map `H (n + 1)` into `H n`,
with `S⋆ S = T⋆ T = δ` and `S T = T S` on every `H n`, `S⋆ T = T S⋆` and
`T⋆ S = S T⋆` on `H (n + 1)`, and `S = T` on `H 0`. If `ζ` lies in the closure of the sum of the
`H n` and `S ζ + S⋆ ζ - T ζ - T⋆ ζ = 0`, then `ζ` lies in the closed span of the vectors
`S ^ a x` with `x` in `H 0`. -/
theorem mem_closure_span_pow_of_two_isometries {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (H : ℕ → Submodule ℂ K) (S T : K →L[ℂ] K)
    (δ : ℝ) (hδ : 0 < δ) (hclosed : ∀ n, IsClosed (H n : Set K))
    (horth : ∀ m n, m ≠ n → ∀ x ∈ H m, ∀ y ∈ H n, ⟪x, y⟫_ℂ = 0)
    (hS : ∀ n, ∀ x ∈ H n, S x ∈ H (n + 1)) (hT : ∀ n, ∀ x ∈ H n, T x ∈ H (n + 1))
    (hS' : ∀ n, ∀ x ∈ H (n + 1), star S x ∈ H n) (hT' : ∀ n, ∀ x ∈ H (n + 1), star T x ∈ H n)
    (hSS : ∀ n, ∀ x ∈ H n, star S (S x) = (δ : ℂ) • x)
    (hTT : ∀ n, ∀ x ∈ H n, star T (T x) = (δ : ℂ) • x)
    (hST : ∀ n, ∀ x ∈ H n, S (T x) = T (S x))
    (hS'T : ∀ n, ∀ x ∈ H (n + 1), star S (T x) = T (star S x))
    (hT'S : ∀ n, ∀ x ∈ H (n + 1), star T (S x) = S (star T x))
    (h0 : ∀ x ∈ H 0, S x = T x) (ζ : K) (hζ : ζ ∈ (⨆ n, H n).topologicalClosure)
    (hker : S ζ + star S ζ - T ζ - star T ζ = 0) :
    ζ ∈ (Submodule.span ℂ {y : K | ∃ a : ℕ, ∃ x ∈ H 0, y = (S ^ a) x}).topologicalClosure := by
  classical
  have : ∀ n, CompleteSpace (H n) := fun n => (hclosed n).completeSpace_coe
  have hV : OrthogonalFamily ℂ (fun n => H n) (fun n => (H n).subtypeₗᵢ) := by
    intro m n hmn x y
    exact horth m n hmn x x.2 y y.2
  have hrange : ζ ∈ LinearMap.range hV.linearIsometry.toLinearMap := by
    rw [hV.range_linearIsometry]
    simpa using hζ
  obtain ⟨f, hf⟩ := hrange
  have hsum : HasSum (fun n => ((f n : H n) : K)) ζ := by
    have h := hV.hasSum_linearIsometry f
    rw [← hf]
    exact h
  -- the pairing with a vector of degree `m` only sees the component of degree `m`
  have hcomp : ∀ m, ∀ w ∈ H m, ⟪w, ζ⟫_ℂ = ⟪w, ((f m : H m) : K)⟫_ℂ := by
    intro m w hw
    have h1 : HasSum (fun n => ⟪w, ((f n : H n) : K)⟫_ℂ) ⟪w, ζ⟫_ℂ := hsum.mapL (innerSL ℂ w)
    have h2 : HasSum (fun n => ⟪w, ((f n : H n) : K)⟫_ℂ) ⟪w, ((f m : H m) : K)⟫_ℂ := by
      apply hasSum_single m
      intro n hn
      exact horth m n (Ne.symm hn) w hw _ (f n).2
    exact h1.unique h2
  have hmem : ∀ m, ((f m : H m) : K) ∈
      Submodule.span ℂ {y : K | ∃ a : ℕ, ∃ x ∈ H 0, y = (S ^ a) x} := by
    intro m
    obtain ⟨y, hy, hfy⟩ := exists_pow_apply_eq_of_forall_inner_eq_zero H S T δ hδ hS hT hS' hT'
      hSS hTT hST hT'S h0 m (f m) (f m).2 (fun n a b hn v hv hSv hTv => by
        have hw : (S ^ a) ((T ^ b) v) ∈ H m := by
          have h := pow_mem H S hS a _ _ (pow_mem H T hT b _ v hv)
          rwa [hn] at h
        rw [← hcomp m _ hw]
        exact inner_pow_pow_apply_eq_zero H S T δ hδ hS hT hSS hTT hST hS'T hT'S ζ hker n v hv
          hSv hTv a b)
    rw [hfy]
    exact Submodule.subset_span ⟨m, y, hy, rfl⟩
  refine mem_closure_of_tendsto hsum (Filter.Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem _ fun m _ => hmem m
