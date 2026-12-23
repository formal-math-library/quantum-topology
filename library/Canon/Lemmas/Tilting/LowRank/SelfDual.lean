import Canon.Lemmas.Tilting.LowRank.Dual
import Canon.Lemmas.Tilting.LowRank.Rank

/-!
# Self-dual and non-self-dual simple objects of quantum group categories of low level

The class of the indecomposable tilting module of highest weight `x` is isomorphic to its dual
exactly when `-w₀ x = x` (`Tilting.quantumGroupCategory.nonempty_iso_rightDual_iff`).  This file
evaluates the criterion in the types `A₁`, `A₃` and `D₄`, with an explicit word for `w₀`.

* `Tilting.quantumGroupCategory.nonempty_iso_rightDual_typeA_one_levelRMatrixRoot`: every simple
  object of the category of type `A₁` at a level `k` is isomorphic to its right dual.
* `Tilting.quantumGroupCategory.nonempty_iso_rightDual_typeD4_levelRMatrixRoot_one`: so is every
  simple object of the category of type `D₄` at the level `1`.
* `quantumGroupCategory.exists_simple_isEmpty_iso_rightDual_typeA_three_levelRMatrixRoot_one`:
  the category of type `A₃` at the level `1` has a simple object that is not isomorphic to its
  right dual.

In each statement the right duals are those of an arbitrary right rigid structure.
-/

namespace Tilting

open QuantumGroup CartanDatum CategoryTheory MonoidalCategory

/-- In type `A₁` the reflection in the simple root is `x ↦ -x` on the weight lattice. -/
theorem neg_weightWord_typeA_one (x : Fin 1 → ℤ) : -(typeA 1).weightWord [0] x = x := by
  funext i
  fin_cases i
  simp [weightWord, simpleReflection, simpleRoot, typeA, ofSymm, CartanMatrix.A]
  ring

/-- Every simple object of the category of the quantum group of type `A₁` at a level `k` is
isomorphic to its right dual, for any choice of right duals. -/
theorem quantumGroupCategory.nonempty_iso_rightDual_typeA_one_levelRMatrixRoot (k : ℕ)
    [RightRigidCategory
      (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index))]
    (X : quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index))
    (hX : Simple X) : Nonempty (X ≅ Xᘁ) := by
  have hl := typeA_lacingNumber (n := 1) le_rfl
  have ho := (isSimple_typeA (n := 1) le_rfl).orderOf_levelRMatrixRoot_zpow_index_sq k
  rw [hl, typeA_dualCoxeterNumber, one_mul] at ho
  exact quantumGroupCategory.nonempty_iso_rightDual_of_forall (typeA 1) _
    (isSimple_typeA le_rfl) (fun hn => absurd (by rw [hl]; exact one_dvd _) hn)
    (fun _ => by rw [hl, Nat.div_one, typeA_dualCoxeterNumber, ho]; omega) (w := [0])
    (by decide) (fun x _ => neg_weightWord_typeA_one x) X hX

/-- Every simple object of the category of the quantum group of type `D₄` at the level `1` is
isomorphic to its right dual, for any choice of right duals. -/
theorem quantumGroupCategory.nonempty_iso_rightDual_typeD4_levelRMatrixRoot_one
    [RightRigidCategory (quantumGroupCategory typeD4 (typeD4.levelRMatrixRoot 1 ^ typeD4.index))]
    (X : quantumGroupCategory typeD4 (typeD4.levelRMatrixRoot 1 ^ typeD4.index))
    (hX : Simple X) : Nonempty (X ≅ Xᘁ) := by
  have hl := typeD4_lacingNumber
  have ho := isSimple_typeD4.orderOf_levelRMatrixRoot_zpow_index_sq 1
  rw [hl, typeD4_dualCoxeterNumber, one_mul] at ho
  refine quantumGroupCategory.nonempty_iso_rightDual_of_forall typeD4 _ isSimple_typeD4
    (fun hn => absurd (by rw [hl]; exact one_dvd _) hn)
    (fun _ => by rw [hl, Nat.div_one, typeD4_dualCoxeterNumber, ho]; omega)
    (w := [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]) (by decide) (fun x hx => ?_) X hX
  rw [ho, alcove_typeD4_seven] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide

/-- The category of the quantum group of type `A₃` at the level `1` has a simple object that is
not isomorphic to its right dual, for any choice of right duals: the class of the tilting module
of the first fundamental weight, whose dual has the third fundamental weight. -/
theorem quantumGroupCategory.exists_simple_isEmpty_iso_rightDual_typeA_three_levelRMatrixRoot_one
    [RightRigidCategory
      (quantumGroupCategory (typeA 3) ((typeA 3).levelRMatrixRoot 1 ^ (typeA 3).index))] :
    ∃ X : quantumGroupCategory (typeA 3) ((typeA 3).levelRMatrixRoot 1 ^ (typeA 3).index),
      Simple X ∧ IsEmpty (X ≅ Xᘁ) := by
  have hn : 1 ≤ 3 := by omega
  have hl := typeA_lacingNumber hn
  have ho := (isSimple_typeA hn).orderOf_levelRMatrixRoot_zpow_index_sq 1
  rw [hl, typeA_dualCoxeterNumber, one_mul] at ho
  have hw : -(typeA 3).weightWord [0, 1, 0, 2, 1, 0] (Pi.single 0 1) = Pi.single 2 1 := by
    decide
  refine quantumGroupCategory.exists_simple_isEmpty_iso_rightDual (typeA 3) _
    (isSimple_typeA hn) (fun hn => absurd (by rw [hl]; exact one_dvd _) hn)
    (fun _ => by rw [hl, Nat.div_one, typeA_dualCoxeterNumber, ho]; omega)
    (w := [0, 1, 0, 2, 1, 0]) (by decide) (x := Pi.single 0 1) ?_ ?_ ?_
  · rw [ho, show 1 + (3 + 1) = 3 + 2 from rfl, alcove_typeA_add_two hn]
    exact Or.inr ⟨0, rfl⟩
  · rw [hw, ho, show 1 + (3 + 1) = 3 + 2 from rfl, alcove_typeA_add_two hn]
    exact Or.inr ⟨2, rfl⟩
  · rw [hw]
    decide

end Tilting
