import Canon.Lemmas.Subfactor.TowerWords

/-!
# The descending word `e k * ⋯ * e 1` of a Jones tower

Let `T 0 ⊆ T 1 ⊆ ⋯` be the levels of a Jones tower inside a star-algebra `B`, with Jones
projections `e 1, e 2, …` and Markov constant `τ = tr (e 1)`. This file collects the properties of
the descending word `w k = e k * ⋯ * e 1 = Tower.down e 1 k` that go with Jones's elements
`v_k = E k * ⋯ * E 1`: its trace is `τ ^ k`, it is not zero, it conjugates an element `x` of
`T 1` to `τ ^ (k - 1) • (E x * e k)`, where `E x` is the conditional expectation of `x` in `T 0`,
and, unless `τ = 1`, it does not lie in the level `T k` and the Jones projections `e 1` and `e 2`
do not commute.

The last section states the same for the multiples `c ^ k • w k` with a self-adjoint scalar `c`
such that `c² τ = 1`: these are the products of the renormalised projections `c • e i`, and the
powers of `τ` disappear from the identities.
-/

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The trace of the descending word `e k * ⋯ * e 1` is `τ ^ k`. -/
theorem tr_down_one (h : IsAlgebraicJonesTower T e tr) (k : ℕ) :
    tr (down e 1 k) = tr (e 1) ^ k := by
  induction k with
  | zero => rw [down_zero, pow_zero, h.tr_one]
  | succ k ih =>
    rw [down_succ_right, Nat.add_comm 1 k, h.tr_e_mul k (down_one_mem h k), smul_mul_assoc,
      one_mul, map_smul, smul_eq_mul, ih, pow_succ, mul_comm]

/-- The descending word `e k * ⋯ * e 1` is not zero. -/
theorem down_one_ne_zero (h : IsAlgebraicJonesTower T e tr) (k : ℕ) : down e 1 k ≠ 0 := by
  intro h0
  have h1 := tr_down_one h k
  rw [h0, map_zero] at h1
  exact pow_ne_zero k h.tau_ne_zero h1.symm

/-- The ascending word `e 1 * ⋯ * e k` is not zero. -/
theorem up_one_ne_zero (h : IsAlgebraicJonesTower T e tr) (k : ℕ) : up e 1 k ≠ 0 := by
  intro h0
  have h1 := star_up h le_rfl k
  rw [h0, star_zero] at h1
  exact down_one_ne_zero h k h1.symm

/-- Conjugation by the descending word: if `y` in `T 0` is the conditional expectation of `x` in
`T 1`, in the form `e 1 * x * e 1 = y * e 1`, then
`e (k + 1) ⋯ e 1 * x * e 1 ⋯ e (k + 1) = τ ^ k • (y * e (k + 1))`. -/
theorem down_one_mul_mul_up_one (h : IsAlgebraicJonesTower T e tr) (k : ℕ) {x y : B}
    (hy : y ∈ T 0) (hxy : e 1 * x * e 1 = y * e 1) :
    down e 1 (k + 1) * x * up e 1 (k + 1) = tr (e 1) ^ k • (y * e (k + 1)) := by
  calc down e 1 (k + 1) * x * up e 1 (k + 1)
      = down e 2 k * (e 1 * x * e 1) * up e 2 k := by
        rw [down_succ, up_succ]; simp only [mul_assoc]
    _ = y * (down e 1 (k + 1) * up e 2 k) := by
        rw [hxy, down_succ, ← mul_assoc (down e 2 k) y,
          down_mul_comm_of_mem h (j := 0) (by omega) k hy]
        simp only [mul_assoc]
    _ = tr (e 1) ^ k • (y * e (k + 1)) := by
        rw [down_mul_up_succ h le_rfl k, mul_smul_comm, Nat.add_comm 1 k]

/-- Unless `τ = 1`, the Jones projections `e 1` and `e 2` do not commute. -/
theorem e_two_mul_e_one_ne (h : IsAlgebraicJonesTower T e tr) (hτ : tr (e 1) ≠ 1) :
    e 2 * e 1 ≠ e 1 * e 2 := by
  intro hc
  have h1 : tr (e 1) • e 1 = e 1 * e 2 := by
    rw [← h.e_mul_e_succ_mul_e 0, mul_assoc, hc, ← mul_assoc, h.e_mul_self 0]
  have h2 : tr (e 1) • e 2 = e 1 * e 2 := by
    rw [← h.e_succ_mul_e_mul_e_succ 0, mul_assoc, ← hc, ← mul_assoc, h.e_mul_self 1, hc]
  have h3 : e 1 = e 2 := smul_right_injective B h.tau_ne_zero (h1.trans h2.symm)
  have h4 : (tr (e 1) - 1) • e 1 = 0 := by
    rw [sub_smul, one_smul, h1, ← h3, h.e_mul_self 0, sub_self]
  rcases smul_eq_zero.1 h4 with h5 | h5
  · exact hτ (sub_eq_zero.1 h5)
  · exact h.e_ne_zero 0 h5

/-- Unless `τ = 1`, the Jones projections `e 1` and `e 2` are different. -/
theorem e_one_ne_e_two (h : IsAlgebraicJonesTower T e tr) (hτ : tr (e 1) ≠ 1) : e 1 ≠ e 2 :=
  fun h12 => e_two_mul_e_one_ne h hτ (by rw [← h12])

/-- Unless `τ = 1`, the descending word `e (k + 1) * ⋯ * e 1` of the level `T (k + 2)` does not
lie in the level `T (k + 1)`. -/
theorem down_one_notMem (h : IsAlgebraicJonesTower T e tr) (hτ : tr (e 1) ≠ 1) (k : ℕ) :
    down e 1 (k + 1) ∉ T (k + 1) := by
  intro hmem
  have hw : down e 1 (k + 1) ∈ T (k + 2) := down_one_mem h (k + 1)
  have hc : e (k + 2) * down e 1 (k + 1) = down e 1 (k + 1) * e (k + 2) :=
    h.e_commute (k + 1) hmem
  have h1 : tr (e 1) • down e 1 (k + 1) = down e 1 (k + 1) * e (k + 2) := by
    have h2 : down e 1 (k + 1) = e (k + 1) * down e 1 k := by
      rw [down_succ_right, Nat.add_comm 1 k]
    calc tr (e 1) • down e 1 (k + 1)
        = e (k + 1) * e (k + 2) * e (k + 1) * down e 1 k := by
          rw [h.e_mul_e_succ_mul_e k, smul_mul_assoc, ← h2]
      _ = e (k + 1) * (e (k + 2) * down e 1 (k + 1)) := by rw [h2]; simp only [mul_assoc]
      _ = down e 1 (k + 1) * e (k + 2) := by
          rw [hc, ← mul_assoc, h2, ← mul_assoc, h.e_mul_self k]
  have h3 : (tr (e 1) - 1) • (down e 1 (k + 1) * e (k + 2)) = 0 := by
    rw [sub_smul, one_smul, ← smul_mul_assoc, h1, mul_assoc, h.e_mul_self (k + 1), sub_self]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · exact hτ (sub_eq_zero.1 h4)
  · exact down_one_ne_zero h (k + 1) (h.eq_zero_of_mul_e (k + 1) hw h4)

/-! ### The renormalised word -/

variable {c : ℂ}

omit [StarRing B] [StarModule ℂ B] in
/-- If `c² τ = 1` then `c ^ k * c ^ k * τ ^ k = 1`. -/
theorem pow_mul_pow_mul_tau_pow (hcτ : c ^ 2 * tr (e 1) = 1) (k : ℕ) :
    c ^ k * c ^ k * tr (e 1) ^ k = 1 := by
  rw [← mul_pow, ← mul_pow, ← sq, hcτ, one_pow]

omit [StarRing B] [StarModule ℂ B] in
/-- The product `(c • e k) * ⋯ * (c • e 1)` is `c ^ k` times the descending word. -/
theorem smul_down_one_succ (e : ℕ → B) (c : ℂ) (k : ℕ) :
    c • e (k + 1) * c ^ k • down e 1 k = c ^ (k + 1) • down e 1 (k + 1) := by
  rw [down_succ_right, Nat.add_comm 1 k, pow_succ']
  exact smul_mul_smul_comm _ _ _ _

/-- The adjoint of `c ^ k • (e k * ⋯ * e 1)`, for a self-adjoint scalar `c`, is
`c ^ k • (e 1 * ⋯ * e k)`. -/
theorem star_smul_down_one (h : IsAlgebraicJonesTower T e tr) (hc : star c = c) (k : ℕ) :
    star (c ^ k • down e 1 k) = c ^ k • up e 1 k := by
  rw [star_smul, star_down h le_rfl, star_pow, hc]

/-- If `c² τ = 1`, the element `v = c ^ (k + 1) • (e (k + 1) * ⋯ * e 1)` satisfies
`star v * v = c • (c • e 1)`. -/
theorem star_smul_down_one_mul_self (h : IsAlgebraicJonesTower T e tr) (hc : star c = c)
    (hcτ : c ^ 2 * tr (e 1) = 1) (k : ℕ) :
    star (c ^ (k + 1) • down e 1 (k + 1)) * c ^ (k + 1) • down e 1 (k + 1) = c • c • e 1 := by
  rw [star_smul_down_one h hc, smul_mul_smul_comm, up_mul_down h le_rfl k, smul_smul, smul_smul]
  congr 1
  calc c ^ (k + 1) * c ^ (k + 1) * tr (e 1) ^ k
      = c * c * (c ^ k * c ^ k * tr (e 1) ^ k) := by ring
    _ = c * c := by rw [pow_mul_pow_mul_tau_pow hcτ k, mul_one]

/-- If `c² τ = 1`, the element `v = c ^ (k + 1) • (e (k + 1) * ⋯ * e 1)` satisfies
`v * x * star v = c • (y * (c • e (k + 1)))` for `x` in `T 1` with conditional expectation `y`
in `T 0`, in the form `e 1 * x * e 1 = y * e 1`. -/
theorem smul_down_one_mul_mul_star (h : IsAlgebraicJonesTower T e tr) (hc : star c = c)
    (hcτ : c ^ 2 * tr (e 1) = 1) (k : ℕ) {x y : B} (hy : y ∈ T 0)
    (hxy : e 1 * x * e 1 = y * e 1) :
    c ^ (k + 1) • down e 1 (k + 1) * x * star (c ^ (k + 1) • down e 1 (k + 1)) =
      c • (y * c • e (k + 1)) := by
  rw [star_smul_down_one h hc, smul_mul_assoc, smul_mul_smul_comm,
    down_one_mul_mul_up_one h k hy hxy, smul_smul, mul_smul_comm, smul_smul]
  congr 1
  calc c ^ (k + 1) * c ^ (k + 1) * tr (e 1) ^ k
      = c * c * (c ^ k * c ^ k * tr (e 1) ^ k) := by ring
    _ = c * c := by rw [pow_mul_pow_mul_tau_pow hcτ k, mul_one]

/-- If `c² τ = 1`, the trace of `c ^ k • (e k * ⋯ * e 1)` is `c ^ (-k)`. -/
theorem pow_mul_tr_smul_down_one (h : IsAlgebraicJonesTower T e tr)
    (hcτ : c ^ 2 * tr (e 1) = 1) (k : ℕ) : c ^ k * tr (c ^ k • down e 1 k) = 1 := by
  rw [map_smul, smul_eq_mul, tr_down_one h, ← mul_assoc]
  exact pow_mul_pow_mul_tau_pow hcτ k

/-- Unless `τ = 1`, a non-zero multiple of the descending word `e (k + 1) * ⋯ * e 1` does not lie
in the level `T (k + 1)`. -/
theorem smul_down_one_notMem (h : IsAlgebraicJonesTower T e tr) (hτ : tr (e 1) ≠ 1)
    (hc : c ≠ 0) (k : ℕ) : c • down e 1 (k + 1) ∉ T (k + 1) := by
  intro hmem
  have h1 := (T (k + 1)).smul_mem hmem c⁻¹
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
  exact down_one_notMem h hτ k h1

/-- Unless `τ = 1`, the products `(c • e 2) * (c • e 1)` and `(c • e 1) * (c • e 2)` are
different, for a non-zero scalar `c`. -/
theorem smul_e_two_mul_smul_e_one_ne (h : IsAlgebraicJonesTower T e tr) (hτ : tr (e 1) ≠ 1)
    (hc : c ≠ 0) : c • e 2 * c • e 1 ≠ c • e 1 * c • e 2 := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm]
  intro h1
  exact e_two_mul_e_one_ne h hτ (smul_right_injective B (mul_ne_zero hc hc) h1)

end Tower

end Subfactor
