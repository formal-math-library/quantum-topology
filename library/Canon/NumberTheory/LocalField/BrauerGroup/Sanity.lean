import Canon.NumberTheory.LocalField.BrauerGroup
import Mathlib.Algebra.Central.Basic

noncomputable section

open Module WithZero

namespace BrauerGroupSanity

universe u

variable {K : Type u} [Field K]

/-- A division algebra of `K`-dimension `1` has invariant `0`, whatever the Hasse datum. -/
private lemma hasseInvariant_eq_zero_of_finrank_eq_one (v : Valuation K ℤᵐ⁰) (D : Type*)
    [DivisionRing D] [Algebra K D] (hD : finrank K D = 1) : v.hasseInvariant D = 0 := by
  unfold Valuation.hasseInvariant
  split_ifs with h
  · rw [QuotientAddGroup.eq_zero_iff, Valuation.extendAddVal, hD, Nat.cast_one, div_one]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨-log (v (Algebra.norm K (h.2.some.γ : D))),
      by simp only [neg_smul, zsmul_eq_mul, mul_one]⟩
  · rfl

/-- The invariant of any division algebra is `0` for a non-surjective valuation. -/
private lemma hasseInvariant_eq_zero_of_not_surjective (v : Valuation K ℤᵐ⁰) (D : Type*)
    [DivisionRing D] [Algebra K D] (hv : ¬ Function.Surjective v) : v.hasseInvariant D = 0 := by
  rw [Valuation.hasseInvariant, dif_neg fun h => hv h.1]

/-- `K` as a central simple algebra over itself, the representative of the trivial class. -/
private abbrev selfCSA (K : Type u) [Field K] : CSA.{u, u} K := ⟨AlgCat.of K K⟩

/-- Degenerate: the trivial class `[K] ∈ Br(K)` has local invariant `0`. -/
theorem localInvariant_trivial (v : Valuation K ℤᵐ⁰) :
    BrauerGroup.localInvariant v (Quotient.mk _ (selfCSA K)) = 0 := by
  classical
  have hK : ∀ a : selfCSA K, IsUnit a ∨ a = 0 := by
    show ∀ a : K, IsUnit a ∨ a = 0
    intro a
    by_cases ha : a = 0
    · exact Or.inr ha
    · exact Or.inl (isUnit_iff_ne_zero.2 ha)
  have hK1 : finrank K (selfCSA K) = 1 := finrank_self K
  have h : ∃ n : ℕ, ∃ D : CSA.{u, u} K,
      (∀ a : D, IsUnit a ∨ a = 0) ∧
        Quotient.mk _ D = (Quotient.mk _ (selfCSA K) : BrauerGroup.{u, u} K) ∧
        finrank K D = n := ⟨1, selfCSA K, hK, rfl, hK1⟩
  rw [BrauerGroup.localInvariant, dif_pos h]
  have hle : Nat.find h ≤ 1 := Nat.find_min' h ⟨selfCSA K, hK, rfl, hK1⟩
  have hn := (Nat.find_spec h).choose_spec.2.2
  have hpos : 0 < finrank K (Nat.find_spec h).choose := Module.finrank_pos
  let _ := DivisionRing.ofIsUnitOrEqZero (Nat.find_spec h).choose_spec.1
  exact hasseInvariant_eq_zero_of_finrank_eq_one v _ (by omega)

/-- Agreement: if every central division algebra of class `x` has Hasse invariant `q`, then
`inv_K(x) = q`. -/
theorem localInvariant_eq_of_forall (v : Valuation K ℤᵐ⁰) (x : BrauerGroup.{u, u} K)
    (q : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))
    (hx : ∃ D : CSA.{u, u} K, (∀ a : D, IsUnit a ∨ a = 0) ∧ Quotient.mk _ D = x)
    (hq : ∀ (D : CSA.{u, u} K) (hD : ∀ a : D, IsUnit a ∨ a = 0), Quotient.mk _ D = x →
      letI := DivisionRing.ofIsUnitOrEqZero hD
      v.hasseInvariant D = q) :
    BrauerGroup.localInvariant v x = q := by
  classical
  obtain ⟨D, hD, hDx⟩ := hx
  have h : ∃ n : ℕ, ∃ D : CSA.{u, u} K,
      (∀ a : D, IsUnit a ∨ a = 0) ∧ Quotient.mk _ D = x ∧ finrank K D = n :=
    ⟨_, D, hD, hDx, rfl⟩
  rw [BrauerGroup.localInvariant, dif_pos h]
  exact hq _ (Nat.find_spec h).choose_spec.1 (Nat.find_spec h).choose_spec.2.1

/-- Normalisation: for a non-surjective (non-normalised) valuation, such as `v²`, every class has
invariant `0`. -/
theorem localInvariant_of_not_surjective (v : Valuation K ℤᵐ⁰) (hv : ¬ Function.Surjective v)
    (x : BrauerGroup.{u, u} K) : BrauerGroup.localInvariant v x = 0 := by
  classical
  rw [BrauerGroup.localInvariant]
  split_ifs with h
  · let _ := DivisionRing.ofIsUnitOrEqZero (Nat.find_spec h).choose_spec.1
    exact hasseInvariant_eq_zero_of_not_surjective v _ hv
  · rfl

end BrauerGroupSanity
