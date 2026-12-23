/-
Finite abelian groups with a quadratic function all of whose subgroups are degenerate.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quadratic functions on finite abelian groups without non-degenerate subgroups

Let `q` be a complex function on a finite abelian group `G` with `q (a * c) = q a * q c * b a c`
for a symmetric function `b` that is multiplicative in its first variable (a quadratic function
with its bicharacter), `q 1 = 1` and `q a⁻¹ = q a`.  If `q` takes the value `1` at the unit
element only, and every subgroup other than the trivial one has an element other than the unit
that pairs trivially with the subgroup, then `G` has at most two elements
(`ModularData.exists_forall_eq_one_or_eq_of_forall_subgroup`): the unit and an element `δ` with
`q δ = -1` that pairs trivially with every element.
-/

namespace ModularData

variable {G : Type*} [CommGroup G] {q : G → ℂ} {b : G → G → ℂ}

private theorem pairing_ne_zero (hq0 : ∀ a, q a ≠ 0)
    (hqmul : ∀ a c, q (a * c) = q a * q c * b a c) (a c : G) : b a c ≠ 0 := fun h0 =>
  hq0 (a * c) (by rw [hqmul, h0, mul_zero])

private theorem pairing_one_left (hq0 : ∀ a, q a ≠ 0)
    (hqmul : ∀ a c, q (a * c) = q a * q c * b a c)
    (hbmul : ∀ a a' c, b (a * a') c = b a c * b a' c) (c : G) : b 1 c = 1 := by
  have h1 := hbmul 1 1 c
  rw [mul_one] at h1
  have h2 := pairing_ne_zero hq0 hqmul 1 c
  exact (mul_left_cancel₀ h2 (by rw [mul_one]; exact h1)).symm

private theorem pairing_self (hq1 : q 1 = 1) (hqinv : ∀ a, q a⁻¹ = q a) (hq0 : ∀ a, q a ≠ 0)
    (hqmul : ∀ a c, q (a * c) = q a * q c * b a c)
    (hbmul : ∀ a a' c, b (a * a') c = b a c * b a' c) (hbsymm : ∀ a c, b a c = b c a) (a : G) :
    b a a = q a ^ 2 := by
  have h1 := hqmul a a⁻¹
  rw [mul_inv_cancel, hq1, hqinv, hbsymm a a⁻¹] at h1
  have h2 := hbmul a a⁻¹ a
  rw [mul_inv_cancel, pairing_one_left hq0 hqmul hbmul] at h2
  have h3 := pairing_ne_zero hq0 hqmul a a
  have h4 : b a⁻¹ a = (b a a)⁻¹ := eq_inv_of_mul_eq_one_right h2.symm
  rw [h4] at h1
  field_simp at h1
  rw [h1]

private theorem pairing_pow_left (hq0 : ∀ a, q a ≠ 0)
    (hqmul : ∀ a c, q (a * c) = q a * q c * b a c)
    (hbmul : ∀ a a' c, b (a * a') c = b a c * b a' c) (a c : G) (k : ℕ) :
    b (a ^ k) c = b a c ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, pairing_one_left hq0 hqmul hbmul]
  | succ k ih => rw [pow_succ, hbmul, ih, pow_succ]

private theorem quadratic_pow (hq1 : q 1 = 1) (hqinv : ∀ a, q a⁻¹ = q a) (hq0 : ∀ a, q a ≠ 0)
    (hqmul : ∀ a c, q (a * c) = q a * q c * b a c)
    (hbmul : ∀ a a' c, b (a * a') c = b a c * b a' c) (hbsymm : ∀ a c, b a c = b c a) (a : G)
    (k : ℕ) : q (a ^ k) = q a ^ (k ^ 2) := by
  induction k with
  | zero => simp [hq1]
  | succ k ih =>
    rw [pow_succ, hqmul, ih, pairing_pow_left hq0 hqmul hbmul,
      pairing_self hq1 hqinv hq0 hqmul hbmul hbsymm]
    ring

/-- **Quadratic functions without non-degenerate subgroups.** Let `q` be a quadratic function
on a finite abelian group `G ≠ 1`, with bicharacter `b`, that takes the value `1` at the unit
element only. If every subgroup `H ≠ 1` has an element other than the unit that pairs trivially
with `H`, then `G` has exactly two elements: the unit and an element `δ` with `q δ = -1` that
pairs trivially with every element. -/
theorem exists_forall_eq_one_or_eq_of_forall_subgroup [Finite G]
    (hq1 : q 1 = 1) (hqinv : ∀ a, q a⁻¹ = q a) (hq0 : ∀ a, q a ≠ 0)
    (hqmul : ∀ a c, q (a * c) = q a * q c * b a c)
    (hbmul : ∀ a a' c, b (a * a') c = b a c * b a' c) (hbsymm : ∀ a c, b a c = b c a)
    (hq : ∀ a, a ≠ 1 → q a ≠ 1)
    (hrad : ∀ H : Subgroup G, H ≠ ⊥ → ∃ u ∈ H, u ≠ 1 ∧ ∀ x ∈ H, b u x = 1)
    (hG : ∃ a : G, a ≠ 1) :
    ∃ δ : G, δ ≠ 1 ∧ q δ = -1 ∧ (∀ c, b δ c = 1) ∧ ∀ a, a = 1 ∨ a = δ := by
  -- an element of the radical of a subgroup, other than the unit, is an involution with `q = -1`
  have hstep : ∀ u : G, u ≠ 1 → b u u = 1 → q u = -1 ∧ u * u = 1 := by
    intro u hu huu
    have h1 : q u ^ 2 = 1 := by
      rw [← pairing_self hq1 hqinv hq0 hqmul hbmul hbsymm, huu]
    have h2 : q u = -1 := by
      rcases sq_eq_one_iff.mp h1 with h3 | h3
      · exact absurd h3 (hq u hu)
      · exact h3
    refine ⟨h2, ?_⟩
    by_contra h4
    refine hq _ h4 ?_
    rw [hqmul, huu, h2]
    norm_num
  obtain ⟨a₀, ha₀⟩ := hG
  have htop : (⊤ : Subgroup G) ≠ ⊥ := fun h0 => ha₀ (by
    have : a₀ ∈ (⊤ : Subgroup G) := Subgroup.mem_top a₀
    rwa [h0, Subgroup.mem_bot] at this)
  obtain ⟨δ, -, hδ1, hδ⟩ := hrad ⊤ htop
  have hδc : ∀ c, b δ c = 1 := fun c => hδ c (Subgroup.mem_top c)
  obtain ⟨hqδ, hδδ⟩ := hstep δ hδ1 (hδc δ)
  refine ⟨δ, hδ1, hqδ, hδc, fun a => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ha1, haδ⟩ := hcon
  obtain ⟨u, huH, hu1, hu⟩ := hrad (Subgroup.zpowers a) (Subgroup.zpowers_ne_bot.mpr ha1)
  obtain ⟨hqu, huu⟩ := hstep u hu1 (hu u huH)
  have huδ : u = δ := by
    by_contra hne
    have h1 : q (u * δ) = 1 := by
      rw [hqmul, hqu, hqδ, hbsymm, hδc]
      norm_num
    have h2 : u * δ = 1 := by
      by_contra h3
      exact hq _ h3 h1
    exact hne (by rw [← mul_one u, ← hδδ, ← mul_assoc, h2, one_mul])
  subst huδ
  -- `u` is a power of `a`
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr huH)
  have hA : (q a ^ 2) ^ k = 1 := by
    rw [← pairing_self hq1 hqinv hq0 hqmul hbmul hbsymm, ← pairing_pow_left hq0 hqmul hbmul, hk]
    exact hu a (Subgroup.mem_zpowers a)
  have hB : q a ^ (k ^ 2) = -1 := by
    rw [← quadratic_pow hq1 hqinv hq0 hqmul hbmul hbsymm, hk, hqu]
  -- `k` is odd
  have hkodd : Odd k := by
    by_contra hk2
    obtain ⟨i, hi⟩ := Nat.not_odd_iff_even.mp hk2
    have h1 : q a ^ (k ^ 2) = ((q a ^ 2) ^ k) ^ i := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      rw [hi]
      ring
    rw [h1, hA, one_pow] at hB
    norm_num at hB
  -- the square of `a` is not the unit
  have haa : a * a ≠ 1 := by
    intro h1
    have h2 : a ^ 2 = 1 := by rw [sq, h1]
    rw [pow_eq_pow_mod k h2, Nat.odd_iff.mp hkodd, pow_one] at hk
    exact haδ hk
  obtain ⟨u', hu'H, hu'1, hu'⟩ :=
    hrad (Subgroup.zpowers (a * a)) (Subgroup.zpowers_ne_bot.mpr haa)
  obtain ⟨hqu', -⟩ := hstep u' hu'1 (hu' u' hu'H)
  obtain ⟨j, hj⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hu'H)
  have hC : q a ^ ((2 * j) ^ 2) = -1 := by
    rw [← quadratic_pow hq1 hqinv hq0 hqmul hbmul hbsymm, pow_mul, sq, hj, hqu']
  have h1 : (q a ^ ((2 * j) ^ 2)) ^ k = ((q a ^ 2) ^ k) ^ (2 * j ^ 2) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [hC, hA, one_pow, Odd.neg_one_pow hkodd] at h1
  norm_num at h1

end ModularData
