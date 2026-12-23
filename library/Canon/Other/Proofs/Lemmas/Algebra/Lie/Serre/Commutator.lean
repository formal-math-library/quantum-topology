import Canon.Other.Proofs.QuantumGroup.CartanDatum
import Mathlib.Algebra.Lie.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Serre elements commute with the opposite generators

In any Lie algebra, if `[E i, F j]` is `δ H i` and `[H i, F j]` is `-a i j • F j`, then the Serre
element `ad (F a)^(1 - a a b) (F b)` commutes with every `E c`. No relation among the `F` is
needed, so this shows that the ideal of the Serre elements is stable under the `E c`.
-/

namespace Canon.SerreAlgebra

variable {I : Type*} (D : CartanDatum I) {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
  {H E F : I → L}

/-- The weight of an iterated bracket of two generators. -/
theorem lie_H_iterate (hHF : ∀ i j, ⁅H i, F j⁆ = -(D.a i j • F j)) (c a b : I) (m : ℕ) :
    ⁅H c, (fun y => ⁅F a, y⁆)^[m] (F b)⁆ =
      -((m * D.a c a + D.a c b) • (fun y => ⁅F a, y⁆)^[m] (F b)) := by
  induction m with
  | zero => simp [hHF]
  | succ m ih =>
    rw [Function.iterate_succ_apply', leibniz_lie, hHF, ih, neg_lie, zsmul_lie, lie_neg,
      lie_zsmul]
    push_cast
    module

/-- The commutator of `E a` with an iterated bracket of `F a` on `F b`. -/
theorem lie_E_iterate (hHF : ∀ i j, ⁅H i, F j⁆ = -(D.a i j • F j))
    (hEF : ∀ i, ⁅E i, F i⁆ = H i) (hEF' : ∀ i j, i ≠ j → ⁅E i, F j⁆ = 0) {a b : I} (hab : a ≠ b)
    (m : ℕ) : ⁅E a, (fun y => ⁅F a, y⁆)^[m + 1] (F b)⁆ =
      -(((m + 1 : ℕ) * (D.a a b + m) : ℤ) • (fun y => ⁅F a, y⁆)^[m] (F b)) := by
  induction m with
  | zero => simp [leibniz_lie, hEF, hEF' a b hab, hHF]
  | succ m ih =>
    rw [Function.iterate_succ_apply' _ (m + 1), leibniz_lie, hEF, ih, lie_H_iterate D hHF,
      lie_neg, lie_zsmul, ← Function.iterate_succ_apply' (fun y => ⁅F a, y⁆) m (F b), D.a_self]
    push_cast
    module

/-- A Serre element in the `F` commutes with every `E c`. -/
theorem lie_E_serre (hHF : ∀ i j, ⁅H i, F j⁆ = -(D.a i j • F j))
    (hEF : ∀ i, ⁅E i, F i⁆ = H i) (hEF' : ∀ i j, i ≠ j → ⁅E i, F j⁆ = 0) {a b : I} (hab : a ≠ b)
    (c : I) : ⁅E c, (fun y => ⁅F a, y⁆)^[(-D.a a b).toNat + 1] (F b)⁆ = 0 := by
  have hn : ((-D.a a b).toNat : ℤ) = -D.a a b := Int.toNat_of_nonneg (by
    have := D.a_nonpos hab
    omega)
  rcases eq_or_ne c a with rfl | hca
  · rw [lie_E_iterate D hHF hEF hEF' hab, hn]
    simp
  have hmove : ∀ (m : ℕ) (y : L),
      ⁅E c, (fun y => ⁅F a, y⁆)^[m] y⁆ = (fun y => ⁅F a, y⁆)^[m] ⁅E c, y⁆ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', leibniz_lie,
        hEF' c a hca, zero_lie, zero_add, ih]
  have hzero : ∀ m, (fun y => ⁅F a, y⁆)^[m] (0 : L) = 0 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, lie_zero]
  rw [hmove]
  rcases eq_or_ne c b with rfl | hcb
  · rw [hEF, Function.iterate_succ_apply, ← lie_skew, hHF, neg_neg]
    rcases eq_or_ne (D.a c a) 0 with h0 | h0
    · rw [h0, zero_smul, hzero]
    · obtain ⟨m, hm⟩ : ∃ m, (-D.a a c).toNat = m + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun e => h0 (D.a_eq_zero_symm (by omega))
      rw [hm, Function.iterate_succ_apply, lie_zsmul, lie_self, smul_zero, hzero]
  · rw [hEF' c b hcb, hzero]

end Canon.SerreAlgebra
