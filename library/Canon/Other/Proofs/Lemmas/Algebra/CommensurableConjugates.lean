import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Group

/-!
# Elements commensurable with all their conjugates

In a torsion-free group in which commuting is transitive on non-trivial elements and no
non-trivial element has roots of arbitrarily high order, an element with every conjugate
commensurable with it is central.

## Main results

* `Canon.commute_of_commensurable_conj`
-/

namespace Canon

variable {G : Type*} [Group G] (hT : ∀ (a : G) (n : ℕ), 0 < n → a ^ n = 1 → a = 1)
  (hC : ∀ a b c : G, b ≠ 1 → Commute a b → Commute c b → Commute a c)
  (hD : ∀ d : G, d ≠ 1 → ∃ M : ℕ, ∀ (r : G) (n : ℕ), r ^ n = d → n ≤ M)

include hT in
theorem eq_one_of_zpow_eq_one_of_torsionFree {a : G} {m : ℤ} (hm : m ≠ 0) (h : a ^ m = 1) :
    a = 1 := by
  refine hT a m.natAbs (Int.natAbs_pos.2 hm) ?_
  rcases Int.natAbs_eq m with h' | h' <;> rw [h'] at h
  · rwa [zpow_natCast] at h
  · rwa [zpow_neg, inv_eq_one, zpow_natCast] at h

include hT hC hD in
/-- If conjugation takes a power of an element to a coprime power, the latter has exponent
plus or minus one. -/
theorem natAbs_eq_one_of_conj_zpow {g δ : G} (hδ : δ ≠ 1) {n j : ℤ} (hj : j ≠ 0)
    (hnj : IsCoprime n j) (h : g * δ ^ n * g⁻¹ = δ ^ j) : j.natAbs = 1 := by
  have hne : ∀ m : ℤ, m ≠ 0 → δ ^ m ≠ 1 := fun m hm h =>
    hδ (eq_one_of_zpow_eq_one_of_torsionFree hT hm h)
  -- every power of `j` divides `δ`
  have key : ∀ i : ℕ, ∃ z : G, z ^ (j ^ i) = δ := by
    intro i
    have hy : ∀ i : ℕ, (g⁻¹ ^ i * δ * (g⁻¹ ^ i)⁻¹) ^ (j ^ i) = δ ^ (n ^ i) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have h1 : g⁻¹ * δ ^ j * g⁻¹⁻¹ = δ ^ n := by rw [← h]; group
        rw [pow_succ' g⁻¹ i, pow_succ j i, show g⁻¹ * g⁻¹ ^ i * δ * (g⁻¹ * g⁻¹ ^ i)⁻¹ =
          g⁻¹ * (g⁻¹ ^ i * δ * (g⁻¹ ^ i)⁻¹) * g⁻¹⁻¹ by group, zpow_mul, conj_zpow, ih, conj_zpow,
          ← zpow_mul, mul_comm, zpow_mul, ← conj_zpow, h1, ← zpow_mul, pow_succ' n i]
    obtain ⟨a, b, hab⟩ : IsCoprime (n ^ i) (j ^ i) := hnj.pow
    set y := g⁻¹ ^ i * δ * (g⁻¹ ^ i)⁻¹ with hy'
    by_cases hn : n ^ i = 0
    · refine ⟨δ ^ b, ?_⟩
      rw [hn, mul_zero, zero_add] at hab
      rw [← zpow_mul, hab, zpow_one]
    have hcomm : Commute y δ := by
      refine hC y (δ ^ (n ^ i)) δ (hne _ hn) ?_ ((Commute.refl δ).zpow_right _)
      rw [← hy i]
      exact (Commute.refl y).zpow_right _
    refine ⟨y ^ a * δ ^ b, ?_⟩
    rw [(hcomm.zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm a, zpow_mul, hy i,
      ← zpow_mul, ← zpow_add, mul_comm (n ^ i), hab, zpow_one]
  by_contra habs
  obtain ⟨M, hM⟩ := hD δ hδ
  obtain ⟨z, hz⟩ := key (M + 1)
  have h2 : 2 ≤ j.natAbs := by have := Int.natAbs_pos.2 hj; omega
  have hlarge : M < j.natAbs ^ (M + 1) :=
    (Nat.lt_succ_self M).trans (Nat.lt_pow_self h2)
  rcases Int.natAbs_eq (j ^ (M + 1)) with h' | h' <;> rw [h', Int.natAbs_pow] at hz
  · rw [zpow_natCast] at hz
    exact (hM _ _ hz).not_gt hlarge
  · rw [zpow_neg, ← inv_zpow, zpow_natCast] at hz
    exact (hM _ _ hz).not_gt hlarge

include hT hC hD in
/-- An element with every conjugate commensurable with it is central. -/
theorem commute_of_commensurable_conj {δ : G}
    (h : ∀ g : G, ∃ n : ℕ, 0 < n ∧ ∃ j : ℤ, (g * δ * g⁻¹) ^ n = δ ^ j) (g : G) :
    Commute g δ := by
  by_cases hδ : δ = 1
  · rw [hδ]
    exact Commute.one_right g
  obtain ⟨n, hn, j, hnj⟩ := h g
  rw [conj_pow, ← zpow_natCast] at hnj
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hne : ∀ m : ℤ, m ≠ 0 → δ ^ m ≠ 1 := fun m hm h =>
    hδ (eq_one_of_zpow_eq_one_of_torsionFree hT hm h)
  have hj : j ≠ 0 := fun hj => hne n hn0 (by
    rw [hj, zpow_zero, mul_inv_eq_one, mul_eq_left] at hnj
    exact hnj)
  -- reduce the exponents to coprime ones
  obtain ⟨d, n', j', hd0, hgcd, hn', hj'⟩ := Int.exists_gcd_one' (m := (n : ℤ)) (n := j)
    (Int.gcd_pos_of_ne_zero_left j hn0)
  have hcop : IsCoprime n' j' := Int.isCoprime_iff_gcd_eq_one.2 hgcd
  have hd : (d : ℤ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hn'0 : n' ≠ 0 := fun h0 => hn0 (by rw [hn', h0, zero_mul])
  have hj'0 : j' ≠ 0 := fun h0 => hj (by rw [hj', h0, zero_mul])
  have hred : g * δ ^ n' * g⁻¹ = δ ^ j' := by
    have hc : Commute (g * δ ^ n' * g⁻¹) (δ ^ j') := by
      refine hC _ (δ ^ j) _ (hne _ hj) ?_ ((Commute.refl δ).zpow_zpow _ _)
      rw [← hnj, ← conj_zpow, ← conj_zpow]
      exact (Commute.refl _).zpow_zpow _ _
    refine mul_inv_eq_one.1 (eq_one_of_zpow_eq_one_of_torsionFree hT hd ?_)
    rw [hc.inv_right.mul_zpow, conj_zpow, ← zpow_mul, inv_zpow, ← zpow_mul, ← hn', ← hj', hnj,
      mul_inv_cancel]
  have h1 := natAbs_eq_one_of_conj_zpow hT hC hD hδ hj'0 hcop hred
  have h2 := natAbs_eq_one_of_conj_zpow hT hC hD (g := g⁻¹) hδ hn'0 hcop.symm
    (by rw [← hred]; group)
  have hconj : g * δ * g⁻¹ = δ ∨ g * δ * g⁻¹ = δ⁻¹ := by
    rcases Int.natAbs_eq_iff.1 h1 with rfl | rfl <;>
      rcases Int.natAbs_eq_iff.1 h2 with rfl | rfl <;>
      simp only [Nat.cast_one, zpow_one, zpow_neg] at hred
    · exact Or.inl hred
    · exact Or.inr (inv_eq_iff_eq_inv.1 (conj_inv (b := g) ▸ hred))
    · exact Or.inr hred
    · exact Or.inl (inv_injective (conj_inv (b := g) ▸ hred))
  rcases hconj with h' | h'
  · exact mul_inv_eq_iff_eq_mul.1 h'
  -- a conjugation inverting `δ` would commute with it
  by_cases hg : g = 1
  · rw [hg]
    exact Commute.one_left δ
  refine hC g (g ^ 2) δ (fun h0 => hg (hT g 2 two_pos h0)) ((Commute.refl g).pow_right 2) ?_
  refine (mul_inv_eq_iff_eq_mul.1 ?_ : g ^ 2 * δ = δ * g ^ 2).symm
  rw [sq, show g * g * δ * (g * g)⁻¹ = g * (g * δ * g⁻¹) * g⁻¹ by group, h', ← conj_inv, h',
    inv_inv]

end Canon
