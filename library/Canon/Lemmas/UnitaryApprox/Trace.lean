import Canon.Lemmas.UnitaryApprox.Frobenius
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The trace of a special unitary matrix near the identity

For a special unitary matrix `Δ` of size `n` the trace of `Δ - 1` is of second order in `Δ - 1`:
its norm is at most `n ^ 2 * (1 + 2 * n) ^ n` times the squared Frobenius norm of `Δ - 1`, written
as the explicit sum `∑ i, ∑ j, Complex.normSq ((Δ - 1) i j)` (`norm_trace_sub_one_le`).

The real part is exact for every unitary matrix: `2 * re (trace (Δ - 1))` is minus that sum
(`two_mul_re_trace_sub_one`). For the imaginary part the determinant is used: the roots `λ` of
the characteristic polynomial of `Δ` multiply to `1`, each `λ - 1` is bounded by the Frobenius
norm of `Δ - 1` (`normSq_le_of_isRoot_charpoly`), and for complex numbers `μ` of norm at
most `r` the product of the `1 + μ` differs from `1` plus their sum by at most
`(1 + r) ^ k - 1 - k * r` (`norm_prod_one_add_sub_one_sub_sum_le`).
-/

open Matrix Polynomial

namespace UnitaryApprox

/-- For complex numbers `μ` of norm at most `r`, the product of the `1 + μ` differs from `1` by
at most `(1 + r) ^ k - 1`, where `k` is their number. -/
theorem norm_prod_one_add_sub_one_le (s : Multiset ℂ) {r : ℝ} (hr : ∀ μ ∈ s, ‖μ‖ ≤ r) :
    ‖(s.map fun μ => 1 + μ).prod - 1‖ ≤ (1 + r) ^ Multiset.card s - 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : ‖a‖ ≤ r := hr a (Multiset.mem_cons_self a s)
    have hr0 : 0 ≤ r := (norm_nonneg a).trans ha
    have ih' := ih fun μ hμ => hr μ (Multiset.mem_cons_of_mem hμ)
    have h1 : ((a ::ₘ s).map fun μ => 1 + μ).prod - 1 =
        ((s.map fun μ => 1 + μ).prod - 1) + a * (s.map fun μ => 1 + μ).prod := by
      rw [Multiset.map_cons, Multiset.prod_cons]; ring
    have h2 : ‖(s.map fun μ => 1 + μ).prod‖ ≤ (1 + r) ^ Multiset.card s := by
      have := norm_add_le ((s.map fun μ => 1 + μ).prod - 1) 1
      rw [sub_add_cancel, norm_one] at this
      linarith
    rw [h1, Multiset.card_cons, pow_succ]
    calc ‖((s.map fun μ => 1 + μ).prod - 1) + a * (s.map fun μ => 1 + μ).prod‖
        ≤ ‖(s.map fun μ => 1 + μ).prod - 1‖ + ‖a‖ * ‖(s.map fun μ => 1 + μ).prod‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
      _ ≤ ((1 + r) ^ Multiset.card s - 1) + r * (1 + r) ^ Multiset.card s :=
          add_le_add ih' (mul_le_mul ha h2 (norm_nonneg _) hr0)
      _ = (1 + r) ^ Multiset.card s * (1 + r) - 1 := by ring

/-- For complex numbers `μ` of norm at most `r`, the product of the `1 + μ` differs from `1` plus
the sum of the `μ` by at most `(1 + r) ^ k - 1 - k * r`, where `k` is their number. -/
theorem norm_prod_one_add_sub_one_sub_sum_le (s : Multiset ℂ) {r : ℝ} (hr : ∀ μ ∈ s, ‖μ‖ ≤ r) :
    ‖(s.map fun μ => 1 + μ).prod - 1 - s.sum‖ ≤
      (1 + r) ^ Multiset.card s - 1 - Multiset.card s * r := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : ‖a‖ ≤ r := hr a (Multiset.mem_cons_self a s)
    have hr0 : 0 ≤ r := (norm_nonneg a).trans ha
    have hs : ∀ μ ∈ s, ‖μ‖ ≤ r := fun μ hμ => hr μ (Multiset.mem_cons_of_mem hμ)
    have ih' := ih hs
    have h1 : ((a ::ₘ s).map fun μ => 1 + μ).prod - 1 - (a ::ₘ s).sum =
        ((s.map fun μ => 1 + μ).prod - 1 - s.sum) + a * ((s.map fun μ => 1 + μ).prod - 1) := by
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]; ring
    rw [h1, Multiset.card_cons, pow_succ]
    calc ‖((s.map fun μ => 1 + μ).prod - 1 - s.sum) + a * ((s.map fun μ => 1 + μ).prod - 1)‖
        ≤ ‖(s.map fun μ => 1 + μ).prod - 1 - s.sum‖ +
            ‖a‖ * ‖(s.map fun μ => 1 + μ).prod - 1‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
      _ ≤ ((1 + r) ^ Multiset.card s - 1 - Multiset.card s * r) +
            r * ((1 + r) ^ Multiset.card s - 1) :=
          add_le_add ih' (mul_le_mul ha (norm_prod_one_add_sub_one_le s hs) (norm_nonneg _) hr0)
      _ = (1 + r) ^ Multiset.card s * (1 + r) - 1 - ((Multiset.card s + 1 : ℕ) : ℝ) * r := by
          push_cast; ring

/-- For `0 ≤ r ≤ R` the second-order remainder `(1 + r) ^ k - 1 - k * r` of the binomial
expansion is at most `k ^ 2 * (1 + R) ^ k * r ^ 2`. -/
theorem one_add_pow_sub_le (k : ℕ) {r R : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) :
    (1 + r) ^ k - 1 - k * r ≤ (k : ℝ) ^ 2 * (1 + R) ^ k * r ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hR0 : 0 ≤ R := hr.trans hR
    have h1 : (1 : ℝ) ≤ (1 + R) ^ (k + 1) := one_le_pow₀ (by linarith)
    have h2 : (1 + r) * ((k : ℝ) ^ 2 * (1 + R) ^ k * r ^ 2) ≤
        (1 + R) * ((k : ℝ) ^ 2 * (1 + R) ^ k * r ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : (k : ℝ) * r ^ 2 ≤ (k : ℝ) * r ^ 2 * (1 + R) ^ (k + 1) :=
      le_mul_of_one_le_right (by positivity) h1
    have h4 : 0 ≤ ((k : ℝ) + 1) * r ^ 2 * (1 + R) ^ (k + 1) := by positivity
    calc (1 + r) ^ (k + 1) - 1 - ((k + 1 : ℕ) : ℝ) * r
        = (1 + r) * ((1 + r) ^ k - 1 - k * r) + k * r ^ 2 := by push_cast; ring
      _ ≤ (1 + r) * ((k : ℝ) ^ 2 * (1 + R) ^ k * r ^ 2) + k * r ^ 2 := by
          gcongr
      _ ≤ (1 + R) * ((k : ℝ) ^ 2 * (1 + R) ^ k * r ^ 2) + k * r ^ 2 * (1 + R) ^ (k + 1) :=
          add_le_add h2 h3
      _ = ((k + 1 : ℕ) : ℝ) ^ 2 * (1 + R) ^ (k + 1) * r ^ 2 -
            ((k : ℝ) + 1) * r ^ 2 * (1 + R) ^ (k + 1) := by
          push_cast; ring
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (1 + R) ^ (k + 1) * r ^ 2 := sub_le_self _ h4

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A root `μ` of the characteristic polynomial of a complex matrix `X` has `normSq μ` at most
the squared Frobenius norm of `X`. -/
theorem normSq_le_of_isRoot_charpoly {X : Matrix n n ℂ} {μ : ℂ} (hμ : IsRoot X.charpoly μ) :
    Complex.normSq μ ≤ ∑ i, ∑ j, Complex.normSq (X i j) := by
  have hdet : (Matrix.scalar n μ - X).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hμ
  obtain ⟨v, hv, hXv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hXv' : X *ᵥ v = μ • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hXv
    rw [← hXv]
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
  have hpos : 0 < ∑ j, Complex.normSq (v j) := by
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra h
      exact hv (funext fun j => not_not.1 fun hj => h ⟨j, hj⟩)
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
      ⟨j, Finset.mem_univ j, Complex.normSq_pos.2 hj⟩
  have hrow : ∀ i, Complex.normSq (μ * v i) ≤
      (∑ j, Complex.normSq (X i j)) * ∑ j, Complex.normSq (v j) := by
    intro i
    have hi : μ * v i = ∑ j, X i j * v j := by
      have := congrFun hXv' i
      simpa [Matrix.mulVec, dotProduct] using this.symm
    rw [hi]
    have h1 : ‖∑ j, X i j * v j‖ ≤ ∑ j, ‖X i j‖ * ‖v j‖ :=
      (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _))
    have h2 : (∑ j, ‖X i j‖ * ‖v j‖) ^ 2 ≤ (∑ j, ‖X i j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h3 : ‖∑ j, X i j * v j‖ ^ 2 ≤ (∑ j, ‖X i j‖ * ‖v j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    simp only [Complex.normSq_eq_norm_sq]
    exact h3.trans h2
  have hsum : Complex.normSq μ * ∑ i, Complex.normSq (v i) ≤
      (∑ i, ∑ j, Complex.normSq (X i j)) * ∑ j, Complex.normSq (v j) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Complex.normSq_mul]
    exact hrow i
  exact le_of_mul_le_mul_right hsum hpos

/-- For a unitary complex matrix `Δ`, twice the real part of the trace of `Δ - 1` is minus the
squared Frobenius norm of `Δ - 1`. -/
theorem two_mul_re_trace_sub_one {Δ : Matrix n n ℂ} (hΔ : Δ ∈ Matrix.unitaryGroup n ℂ) :
    2 * ((Δ - 1).trace).re = -∑ i, ∑ j, Complex.normSq ((Δ - 1) i j) := by
  have h1 : ((Δ - 1)ᴴ * (Δ - 1)).trace =
      ((∑ i, ∑ j, Complex.normSq ((Δ - 1) i j) : ℝ) : ℂ) :=
    (coe_sum_normSq_eq_trace (Δ - 1)).symm
  have h2 : (Δ - 1)ᴴ * (Δ - 1) = -((Δ - 1) + (Δ - 1)ᴴ) := by
    have h3 : Δᴴ * Δ = 1 := Matrix.mem_unitaryGroup_iff'.1 hΔ
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, h3]
    simp only [Matrix.mul_one, Matrix.one_mul]
    abel
  rw [h2, Matrix.trace_neg, Matrix.trace_add, Matrix.trace_conjTranspose] at h1
  have h4 := congrArg Complex.re h1
  rw [Complex.ofReal_re] at h4
  rw [← h4]
  simp only [Complex.neg_re, Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

/-- The squared Frobenius norm of `Δ - 1` is at most `4 * n` for a unitary matrix `Δ` of
size `n`. -/
theorem sum_normSq_sub_one_le {Δ : Matrix n n ℂ} (hΔ : Δ ∈ Matrix.unitaryGroup n ℂ) :
    ∑ i, ∑ j, Complex.normSq ((Δ - 1) i j) ≤ 4 * Fintype.card n := by
  have h1 := two_mul_re_trace_sub_one hΔ
  have h2 : -(Fintype.card n : ℝ) ≤ (Δ.trace).re := by
    have h3 : ‖Δ.trace‖ ≤ Fintype.card n := by
      calc ‖Δ.trace‖ ≤ ∑ i : n, ‖Δ i i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary hΔ i i
        _ = Fintype.card n := by simp
    have h4 := Complex.abs_re_le_norm Δ.trace
    have h5 := neg_abs_le (Δ.trace).re
    linarith
  have h6 : ((Δ - 1).trace).re = (Δ.trace).re - Fintype.card n := by
    rw [Matrix.trace_sub, Matrix.trace_one, Complex.sub_re, Complex.natCast_re]
  rw [h6] at h1
  linarith

/-- For a special unitary complex matrix `Δ` of size `n`, the trace of `Δ - 1` has norm at most
`n ^ 2 * (1 + 2 * n) ^ n` times the squared Frobenius norm of `Δ - 1`. -/
theorem norm_trace_sub_one_le {Δ : Matrix n n ℂ} (hΔ : Δ ∈ Matrix.specialUnitaryGroup n ℂ) :
    ‖(Δ - 1).trace‖ ≤ (Fintype.card n : ℝ) ^ 2 * (1 + 2 * Fintype.card n) ^ Fintype.card n *
      ∑ i, ∑ j, Complex.normSq ((Δ - 1) i j) := by
  obtain ⟨hU, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.1 hΔ
  set F : ℝ := ∑ i, ∑ j, Complex.normSq ((Δ - 1) i j) with hF
  have hF0 : 0 ≤ F :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hF4 : F ≤ 4 * Fintype.card n := sum_normSq_sub_one_le hU
  have hcard : Multiset.card Δ.charpoly.roots = Fintype.card n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]
  set t : Multiset ℂ := Δ.charpoly.roots.map fun x => x - 1 with ht
  have hprod : (t.map fun μ => 1 + μ).prod = 1 := by
    rw [ht, Multiset.map_map]
    have : ((fun μ : ℂ => 1 + μ) ∘ fun x : ℂ => x - 1) = id := by
      funext x; simp
    rw [this, Multiset.map_id, ← Matrix.det_eq_prod_roots_charpoly, hdet]
  have hsum : t.sum = (Δ - 1).trace := by
    rw [ht, Multiset.sum_map_sub, Multiset.map_id', ← Matrix.trace_eq_sum_roots_charpoly,
      Multiset.map_const', Multiset.sum_replicate, hcard, Matrix.trace_sub, Matrix.trace_one]
    simp
  have hbound : ∀ μ ∈ t, ‖μ‖ ≤ Real.sqrt F := by
    intro μ hμ
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hμ
    have hroot : IsRoot Δ.charpoly x := (Polynomial.mem_roots'.1 hx).2
    have hroot' : IsRoot (Δ - 1).charpoly (x - 1) := by
      have h0 : (Matrix.scalar n x - Δ).det = 0 := by
        rw [← Matrix.eval_charpoly]; exact hroot
      have h1 : Matrix.scalar n (x - 1) - (Δ - 1) = Matrix.scalar n x - Δ := by
        rw [map_sub, map_one]; abel
      rw [IsRoot, Matrix.eval_charpoly, h1, h0]
    have h2 := normSq_le_of_isRoot_charpoly hroot'
    rw [Complex.normSq_eq_norm_sq] at h2
    exact Real.le_sqrt_of_sq_le h2
  have hr0 : 0 ≤ Real.sqrt F := Real.sqrt_nonneg F
  have hrR : Real.sqrt F ≤ 2 * Fintype.card n := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, hF4.trans ?_⟩
    have h1 : (Fintype.card n : ℝ) ≤ (Fintype.card n : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow two_ne_zero _
    nlinarith
  have h1 := norm_prod_one_add_sub_one_sub_sum_le t hbound
  have hcard' : Multiset.card t = Fintype.card n := by
    rw [ht, Multiset.card_map, hcard]
  rw [hprod, sub_self, zero_sub, norm_neg, hsum, hcard'] at h1
  have h2 := one_add_pow_sub_le (Fintype.card n) hr0 hrR
  rw [Real.sq_sqrt hF0] at h2
  exact h1.trans h2

end UnitaryApprox
