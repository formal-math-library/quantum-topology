/-
Dominant weights on the upper wall of the alcove.
-/
import Canon.Lemmas.RootSystem.MarkTwoThree

/-!
# Dominant weights on the upper wall of the alcove

Let `C` be an indecomposable Cartan datum of finite type, `β` its highest short root `φ` or its
highest root `θ`, and `m_i = ⟨ϖ_i, β^∨⟩` the marks of the coroot of `β`.  The upper wall of the
alcove at level `ℓ` is the set of weights `x` with `⟨x + ρ, β^∨⟩ = ℓ`, that is, with
`∑ i, x i m_i = ℓ - h + 1`, where `h = ⟨ρ, β^∨⟩ + 1` is the Coxeter number (for `φ`) or the dual
Coxeter number (for `θ`).

A dominant weight on the wall exists for every `ℓ ≥ h`, unless `ℓ = h` and no mark is `1`: with
a mark `1` at `i` the weight `(ℓ - h + 1) ϖ_i` is on the wall; without a mark `1` all marks are at
least `2`, then `2` and `3` are marks, and every integer at least `2` is a combination `2 a + 3 b`
with `a`, `b` natural numbers.

## Main results

* `CartanDatum.exists_isDominant_corootPairing_highestShortRoot_add_rho_eq`: the wall of `φ`.
* `CartanDatum.exists_isDominant_corootPairing_highestRoot_add_rho_eq`: the wall of `θ`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

omit C in
/-- Integers `m i` among which `1` occurs, or `2` and `3` occur: every `t ≥ 1`, respectively
every `t ≥ 2`, is a combination `∑ i, x i * m i` with coefficients `x i ≥ 0`. -/
theorem exists_nonneg_sum_mul_eq {m : I → ℤ} {t : ℤ}
    (h : (1 ≤ t ∧ ∃ i, m i = 1) ∨ (2 ≤ t ∧ ∃ j k, m j = 2 ∧ m k = 3)) :
    ∃ x : I → ℤ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i * m i = t := by
  rcases h with ⟨ht, i, hi⟩ | ⟨ht, j, k, hj, hk⟩
  · refine ⟨Pi.single i t, fun l => ?_, ?_⟩
    · rw [Pi.single_apply]
      split_ifs <;> omega
    · rw [Finset.sum_eq_single i (fun l _ hl => by rw [Pi.single_eq_of_ne hl, zero_mul])
        (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, hi, mul_one]
  · obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ 2 * a + 3 * b = t := by
      rcases Int.emod_two_eq_zero_or_one t with h0 | h1
      · exact ⟨t / 2, 0, by omega, le_rfl, by omega⟩
      · exact ⟨(t - 3) / 2, 1, by omega, by norm_num, by omega⟩
    refine ⟨Pi.single j a + Pi.single k b, fun l => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> omega
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single j (fun l _ hl => by rw [Pi.single_eq_of_ne hl, zero_mul])
        (fun h => absurd (Finset.mem_univ j) h),
        Finset.sum_eq_single k (fun l _ hl => by rw [Pi.single_eq_of_ne hl, zero_mul])
        (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same, Pi.single_eq_same, hj, hk]
      linarith

/-- (W1.2) A dominant weight on the upper wall `⟨x + ρ, φ^∨⟩ = ℓ` of the alcove bounded by the
highest short root: it exists for `ℓ` at least the Coxeter number, unless `ℓ` is the Coxeter
number and no mark of `φ^∨` is `1`. -/
theorem exists_isDominant_corootPairing_highestShortRoot_add_rho_eq (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable) {ℓ : ℕ} (hℓ : C.coxeterNumber ≤ ℓ)
    (h : (∃ i, C.corootPairing C.highestShortRoot (Pi.single i 1) = 1) ∨
      C.coxeterNumber < ℓ) :
    ∃ x : I → ℤ, C.IsDominant x ∧
      C.corootPairing C.highestShortRoot (x + C.rho) = ℓ := by
  have key : ∃ x : I → ℤ, (∀ i, 0 ≤ x i) ∧
      ∑ i, x i * C.corootPairing C.highestShortRoot (Pi.single i 1) =
        (ℓ : ℤ) - C.coxeterNumber + 1 := by
    apply exists_nonneg_sum_mul_eq
    by_cases h1 : ∃ i, C.corootPairing C.highestShortRoot (Pi.single i 1) = 1
    · exact Or.inl ⟨by omega, h1⟩
    · have hlt := h.resolve_left h1
      have hall : ∀ i, 2 ≤ C.corootPairing C.highestShortRoot (Pi.single i 1) := fun i => by
        have h2 := hC.one_le_corootPairing_highestShortRoot_single C hI i
        have h3 : C.corootPairing C.highestShortRoot (Pi.single i 1) ≠ 1 := fun e => h1 ⟨i, e⟩
        omega
      obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ :=
        C.exists_corootPairing_highestShortRoot_single_eq_two_and_three hC hI hall
      exact Or.inr ⟨by omega, j, k, hj, hk⟩
  obtain ⟨x, hx, hsum⟩ := key
  refine ⟨x, hx, ?_⟩
  rw [hC.corootPairing_highestShortRoot_add_rho C hI, hsum]
  ring

/-- (W1.2) A dominant weight on the upper wall `⟨x + ρ, θ^∨⟩ = m` of the alcove bounded by the
highest root: it exists for `m` at least the dual Coxeter number, unless `m` is the dual
Coxeter number and no comark is `1`. -/
theorem exists_isDominant_corootPairing_highestRoot_add_rho_eq (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable) {m : ℕ} (hm : C.dualCoxeterNumber ≤ m)
    (h : (∃ i, C.comark i = 1) ∨ C.dualCoxeterNumber < m) :
    ∃ x : I → ℤ, C.IsDominant x ∧ C.corootPairing C.highestRoot (x + C.rho) = m := by
  have key : ∃ x : I → ℤ, (∀ i, 0 ≤ x i) ∧
      ∑ i, x i * (C.comark i : ℤ) = (m : ℤ) - C.dualCoxeterNumber + 1 := by
    apply exists_nonneg_sum_mul_eq
    by_cases h1 : ∃ i, C.comark i = 1
    · obtain ⟨i, hi⟩ := h1
      exact Or.inl ⟨by omega, i, by exact_mod_cast hi⟩
    · have hlt := h.resolve_left h1
      have hall : ∀ i, 2 ≤ C.comark i := fun i => by
        have h2 := C.comark_pos (hC.exists_isGreatest_roots hI) i
        have h3 : C.comark i ≠ 1 := fun e => h1 ⟨i, e⟩
        omega
      obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := C.exists_comark_eq_two_and_three hC hI hall
      exact Or.inr ⟨by omega, j, k, by exact_mod_cast hj, by exact_mod_cast hk⟩
  obtain ⟨x, hx, hsum⟩ := key
  refine ⟨x, hx, ?_⟩
  rw [C.corootPairing_highestRoot_add_rho, hsum]
  ring

end CartanDatum

end QuantumGroup
