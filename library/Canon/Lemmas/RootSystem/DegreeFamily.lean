/-
Families of natural numbers of degree at most two.
-/
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.Linarith

/-!
# Families of small degree

A family `N` of natural numbers indexed by `i` and `k ≥ 1` has the degree `∑ k, k * N (i, k)` at
`i`. If all degrees are at most two, only the entries with `k ≤ 2` are nonzero and the degree is
`N (i, 1) + 2 * N (i, 2)`; so there are two families of degree two, and two of degree one and two
at the two indices of a rank two datum.
-/

namespace QuantumGroup

variable {I : Type*} [DecidableEq I]

/-- An entry counted `k` times is at most the degree. -/
theorem mul_apply_le_degree (N : (I × ℕ+) →₀ ℕ) (i : I) (k : ℕ+) :
    ((k : ℕ) : ℤ) * N (i, k) ≤
      N.sum fun p n => if p.1 = i then ((p.2 : ℕ) : ℤ) * n else 0 := by
  by_cases hp : (i, k) ∈ N.support
  · refine le_trans ?_ (Finset.single_le_sum (f := fun u =>
      if u.1 = i then ((u.2 : ℕ) : ℤ) * N u else 0) (fun u _ => by split <;> positivity) hp)
    simp
  · rw [Finsupp.notMem_support_iff.1 hp, Finsupp.sum]
    simp only [Nat.cast_zero, mul_zero]
    exact Finset.sum_nonneg fun u _ => by split <;> positivity

/-- A family of degree at most two at every index lives at `k = 1` and `k = 2`, and its degree is
read off from these entries. -/
theorem family_of_degree_le_two [Fintype I] (N : (I × ℕ+) →₀ ℕ)
    (h : ∀ i, (N.sum fun p n => if p.1 = i then ((p.2 : ℕ) : ℤ) * n else 0) ≤ 2) :
    (∀ i (k : ℕ+), 2 < (k : ℕ) → N (i, k) = 0) ∧
      ∀ i, (N.sum fun p n => if p.1 = i then ((p.2 : ℕ) : ℤ) * n else 0) =
        N (i, 1) + 2 * N (i, 2) := by
  have hbig : ∀ i (k : ℕ+), 2 < (k : ℕ) → N (i, k) = 0 := fun i k hk => by
    by_contra h0
    have h1 := mul_apply_le_degree N i k
    have h2 : (3 : ℤ) ≤ ((k : ℕ) : ℤ) := by exact_mod_cast hk
    have h3 : (1 : ℤ) ≤ N (i, k) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    nlinarith [h i]
  refine ⟨hbig, fun i => ?_⟩
  have hsub : N.support ⊆ (Finset.univ : Finset I) ×ˢ {(1 : ℕ+), 2} := by
    intro p hp
    have hk : ¬ 2 < (p.2 : ℕ) := fun hk => Finsupp.mem_support_iff.1 hp (hbig p.1 p.2 hk)
    have hpos := p.2.2
    rcases (show (p.2 : ℕ) = 1 ∨ (p.2 : ℕ) = 2 by
      have := p.2.pos
      omega) with e | e
    · simp [show p.2 = 1 from PNat.coe_inj.1 e]
    · simp [show p.2 = 2 from PNat.coe_inj.1 e]
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun p _ => by simp), Finset.sum_product]
  simp [Finset.sum_pair (show (1 : ℕ+) ≠ 2 by decide), Finset.sum_add_distrib]

omit [DecidableEq I] in
/-- Two families that agree at `k = 1` and `k = 2` and vanish beyond are equal. -/
theorem family_ext {N M : (I × ℕ+) →₀ ℕ} (hN : ∀ i (k : ℕ+), 2 < (k : ℕ) → N (i, k) = 0)
    (hM : ∀ i (k : ℕ+), 2 < (k : ℕ) → M (i, k) = 0) (h₁ : ∀ i, N (i, 1) = M (i, 1))
    (h₂ : ∀ i, N (i, 2) = M (i, 2)) : N = M := by
  ext ⟨i, k⟩
  by_cases hk : 2 < (k : ℕ)
  · rw [hN i k hk, hM i k hk]
  · have := k.pos
    rcases (show (k : ℕ) = 1 ∨ (k : ℕ) = 2 by omega) with e | e
    · rw [show k = 1 from PNat.coe_inj.1 e, h₁]
    · rw [show k = 2 from PNat.coe_inj.1 e, h₂]

/-- One index: the families of degree two. -/
theorem degree_eq_two_iff (N : (Fin 1 × ℕ+) →₀ ℕ) :
    (N.sum fun p n => if p.1 = 0 then ((p.2 : ℕ) : ℤ) * n else 0) = 2 ↔
      N = Finsupp.single (0, 1) 2 ∨ N = Finsupp.single (0, 2) 1 := by
  constructor
  · intro hdeg
    obtain ⟨hbig, hsum⟩ := family_of_degree_le_two N fun i => by
      rw [Fin.eq_zero i]
      exact hdeg.le
    have e := (hsum 0).symm.trans hdeg
    rcases (show (N (0, 1) = 2 ∧ N (0, 2) = 0) ∨ (N (0, 1) = 0 ∧ N (0, 2) = 1) by omega)
      with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine Or.inl (family_ext hbig ?_ ?_ ?_)
      · intro i k hk
        have : k ≠ 1 := by rintro rfl; simp at hk
        simp [this.symm]
      all_goals intro i; rw [Fin.eq_zero i]; simp [h₁, h₂]
    · refine Or.inr (family_ext hbig ?_ ?_ ?_)
      · intro i k hk
        have : k ≠ 2 := by rintro rfl; simp at hk
        simp [this.symm]
      all_goals intro i; rw [Fin.eq_zero i]; simp [h₁, h₂]
  · rintro (rfl | rfl) <;> simp

/-- Two indices: the families of degree one at the first and two at the second. -/
theorem degree_eq_one_two_iff (N : (Fin 2 × ℕ+) →₀ ℕ) :
    ((N.sum fun p n => if p.1 = 0 then ((p.2 : ℕ) : ℤ) * n else 0) = 1 ∧
      (N.sum fun p n => if p.1 = 1 then ((p.2 : ℕ) : ℤ) * n else 0) = 2) ↔
      N = Finsupp.single (0, 1) 1 + Finsupp.single (1, 2) 1 ∨
        N = Finsupp.single (0, 1) 1 + Finsupp.single (1, 1) 2 := by
  constructor
  · intro hx
    obtain ⟨hbig, hsum⟩ := family_of_degree_le_two N fun i => by
      fin_cases i
      · exact hx.1.le.trans one_le_two
      · exact hx.2.le
    have e₀ := (hsum 0).symm.trans hx.1
    have e₁ := (hsum 1).symm.trans hx.2
    have a : N (0, 1) = 1 ∧ N (0, 2) = 0 := by omega
    rcases (show (N (1, 1) = 0 ∧ N (1, 2) = 1) ∨ (N (1, 1) = 2 ∧ N (1, 2) = 0) by omega)
      with b | b
    · refine Or.inl (family_ext hbig ?_ ?_ ?_)
      · intro i k hk
        have : k ≠ 1 ∧ k ≠ 2 := ⟨by rintro rfl; simp at hk, by rintro rfl; simp at hk⟩
        simp [this.1.symm, this.2.symm]
      all_goals intro i; fin_cases i <;> simp [a, b]
    · refine Or.inr (family_ext hbig ?_ ?_ ?_)
      · intro i k hk
        have : k ≠ 1 := by rintro rfl; simp at hk
        simp [this.symm]
      all_goals intro i; fin_cases i <;> simp [a, b]
  · have h : ∀ (x y : (Fin 2 × ℕ+) →₀ ℕ) (i : Fin 2),
        ((x + y).sum fun p n => if p.1 = i then ((p.2 : ℕ) : ℤ) * n else 0) =
          (x.sum fun p n => if p.1 = i then ((p.2 : ℕ) : ℤ) * n else 0) +
            y.sum fun p n => if p.1 = i then ((p.2 : ℕ) : ℤ) * n else 0 := fun x y i =>
      Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by split <;> simp [mul_add]
    rintro (rfl | rfl) <;> simp [h]

end QuantumGroup
