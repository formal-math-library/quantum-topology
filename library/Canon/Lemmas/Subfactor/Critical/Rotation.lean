import Canon.Lemmas.Subfactor.TowerRotationPeriod

/-!
# The phase of an element under the rotation

Let `R` lie in `(T 0)' ∩ T k` of a Jones tower and let `R * e k * ⋯ * e 1 = a * e 1` with `a` in
`(T 1)' ∩ T (k + 1)` and `star a = ω • a`, `ω` of modulus one: `a` is `R` with one string moved to
its left. If `R` is self-adjoint, the rotation of `R` by two strings is `conj ω • R`, so the
period of the rotation makes `ω` a `k`-th root of unity.

## Main results

* `Subfactor.Tower.rot_eq_conj_smul`: the rotation of `R`.
* `Subfactor.Tower.pow_eq_one_of_side`: `ω ^ k = 1`.
-/

open scoped ComplexConjugate

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {k : ℕ} {R a : B} {ω : ℂ}

/-- The rotation by two strings of a self-adjoint element whose side element has phase `ω`. -/
theorem rot_eq_conj_smul (h : IsAlgebraicJonesTower T e tr) (hk : 2 ≤ k)
    (hR : R ∈ relativeCommutant (T 0) (T k)) (hRs : star R = R)
    (ha : a ∈ relativeCommutant (T 1) (T (k + 1))) (hRa : R * down e 1 k = a * e 1)
    (hω : star a = ω • a) (hω1 : ω * conj ω = 1) : rot T e tr k R = conj ω • R := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n, p, q, hpq⟩ := exists_isBasisPair h
  have hRm := mem_of_mem_relativeCommutant hR
  have h2 : e 1 * star a = up e 1 (m + 1) * R := by
    have h3 := congrArg star hRa
    rw [star_mul, star_mul, hRs, star_down h le_rfl, h.star_e 0] at h3
    exact h3.symm
  have hVas : down e 1 (m + 1) * star a = tr (e 1) ^ m • (e (m + 1) * R) := by
    rw [down_succ, mul_assoc, h2, up_succ]
    simp only [← mul_assoc]
    rw [← down_succ, down_mul_up_succ h le_rfl, smul_mul_assoc, Nat.add_comm 1 m]
  have hVa : down e 1 (m + 1) * a = (conj ω * tr (e 1) ^ m) • (e (m + 1) * R) := by
    have h4 : a = conj ω • star a := by rw [hω, smul_smul, mul_comm, hω1, one_smul]
    conv_lhs => rw [h4]
    rw [mul_smul_comm, hVas, smul_smul]
  have he1 : e 1 ∈ T (m + 1) := h.mono_le hk (h.e_mem 0)
  have hterm : ∀ j, cexp T tr (m + 1) (down e 1 (m + 1) * p j * R * down e 1 (m + 1)) * q j =
      (conj ω * tr (e 1) ^ (m + 1)) • (R * (p j * e 1 * q j)) := by
    intro j
    have hp : p j ∈ T (m + 1) := h.mono_le (by omega) (hpq.1 j)
    have hy : R * p j * e 1 ∈ T (m + 1) := mul_mem (mul_mem hRm hp) he1
    have h5 : down e 1 (m + 1) * p j * R * down e 1 (m + 1) =
        (conj ω * tr (e 1) ^ m) • (e (m + 1) * (R * p j * e 1)) :=
      calc down e 1 (m + 1) * p j * R * down e 1 (m + 1)
          = down e 1 (m + 1) * (p j * a) * e 1 := by
            rw [mul_assoc _ R, hRa]; simp only [mul_assoc]
        _ = down e 1 (m + 1) * a * (p j * e 1) := by
            rw [mul_comm_of_mem_relativeCommutant ha (hpq.1 j)]; simp only [mul_assoc]
        _ = _ := by rw [hVa, smul_mul_assoc]; simp only [mul_assoc]
    have h6 : cexp T tr (m + 1) (e (m + 1) * (R * p j * e 1)) =
        tr (e 1) • (R * p j * e 1) := by
      have := cexp_mul_e_mul h (one_mem (T (m + 1))) hy
      rwa [one_mul, one_mul] at this
    rw [h5, cexp_smul h _ (mul_mem (h.e_mem m) (h.mono _ hy)), h6, smul_smul, smul_mul_assoc,
      mul_assoc (conj ω), ← pow_succ]
    simp only [mul_assoc]
  rw [rot_eq_sum h hpq (by omega) hR, Finset.sum_congr rfl fun j _ => hterm j, ← Finset.smul_sum,
    ← Finset.mul_sum, hpq.2.2, mul_one, smul_smul, ← mul_assoc, mul_comm _ (conj ω), mul_assoc,
    ← mul_pow, inv_mul_cancel₀ h.tau_ne_zero, one_pow, mul_one]

/-- The rotation is homogeneous on `(T 0)' ∩ T k`. -/
theorem rot_smul_of_mem (h : IsAlgebraicJonesTower T e tr) (hk : 1 ≤ k)
    (hR : R ∈ relativeCommutant (T 0) (T k)) (c : ℂ) :
    rot T e tr k (c • R) = c • rot T e tr k R := by
  obtain ⟨n, p, q, hpq⟩ := exists_isBasisPair h
  have hV := down_one_mem h k
  have e1 : ∀ j, cexp T tr k (down e 1 k * p j * (c • R) * down e 1 k) * q j =
      c • (cexp T tr k (down e 1 k * p j * R * down e 1 k) * q j) := fun j => by
    rw [mul_smul_comm, smul_mul_assoc, cexp_smul h _ (mul_mem (mul_mem (mul_mem hV
      (h.mono_le (by omega) (hpq.1 j))) (h.mono _ (mem_of_mem_relativeCommutant hR))) hV),
      smul_mul_assoc]
  rw [rot_eq_sum h hpq hk ((relativeCommutant (T 0) (T k)).smul_mem hR c),
    rot_eq_sum h hpq hk hR, Finset.sum_congr rfl fun j _ => e1 j, ← Finset.smul_sum, smul_comm]

/-- **The phase is a root of unity.** -/
theorem pow_eq_one_of_side (h : IsAlgebraicJonesTower T e tr) (hk : 2 ≤ k)
    (hR : R ∈ relativeCommutant (T 0) (T k)) (hRs : star R = R) (hR0 : R ≠ 0)
    (ha : a ∈ relativeCommutant (T 1) (T (k + 1))) (hRa : R * down e 1 k = a * e 1)
    (hω : star a = ω • a) (hω1 : ω * conj ω = 1) : ω ^ k = 1 := by
  have hrot := rot_eq_conj_smul h hk hR hRs ha hRa hω hω1
  have hit : ∀ j, (rot T e tr k)^[j] R = conj ω ^ j • R := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, rot_smul_of_mem h (by omega) hR, hrot, smul_smul,
        pow_succ]
  have h1 : (conj ω ^ k - 1) • R = 0 := by
    rw [sub_smul, ← hit k, rot_iterate h hR, one_smul, sub_self]
  have h2 : conj ω ^ k = 1 := sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hR0)
  have h3 := congrArg (starRingEnd ℂ) h2
  rwa [map_pow, Complex.conj_conj, map_one] at h3

end Tower

end Subfactor
