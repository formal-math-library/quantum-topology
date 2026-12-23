/-
The ranks of the subcategories of integer weights of the categories of the quantum groups of
types `A₁` and `A₂`.
-/
import Canon.Lemmas.QuantumGroup.LevelArithmetic
import Canon.Lemmas.Tilting.LowRank.IntegerWeightTransparent
import Canon.Lemmas.Tilting.LowRank.Rank

/-!
# The subcategories of integer weights in types `A₁` and `A₂`

The classes of simple objects of the subcategory of integer weights of the category of a quantum
group correspond to the weights of the Weyl alcove that lie in the root lattice
(`Tilting.quantumGroupCategory.rank_integerWeight`).  This file counts them for the categories
`PSU(2)_k` and `PSU(3)_4` of the classification of the prime modular categories of low rank.

* `QuantumGroup.CartanDatum.mem_closure_range_simpleRoot_typeA_one_iff`,
  `QuantumGroup.CartanDatum.mem_closure_range_simpleRoot_typeA_two_iff`: the root lattice of type
  `A₁` consists of the even weights, and that of type `A₂` of the weights `(a, b)` with
  `a ≡ b` modulo `3`, in the coordinates of the fundamental weights.
* `QuantumGroup.CartanDatum.setOf_mem_alcove_typeA_one_and_mem_closure`,
  `QuantumGroup.CartanDatum.setOf_mem_alcove_typeA_two_seven_and_mem_closure`: the weights of
  the alcove in the root lattice, for type `A₁` at every `ℓ` and for type `A₂` at `ℓ = 7`.
* `Tilting.quantumGroupCategory.rank_integerWeight_typeA_one_levelRMatrixRoot`: `PSU(2)_k` has
  rank `(k + 2) / 2`, rounded down: `2`, `3`, `4`, `5` at the levels `3`, `5`, `7`, `9`.
* `Tilting.quantumGroupCategory.rank_integerWeight_typeA_two_levelRMatrixRoot_four`: `PSU(3)_4`
  has rank `5`.
-/

open QuantumGroup CategoryTheory MonoidalCategory

namespace QuantumGroup.CartanDatum

/-- The root lattice of type `A₁` consists of the even weights. -/
theorem mem_closure_range_simpleRoot_typeA_one_iff (x : Fin 1 → ℤ) :
    x ∈ AddSubgroup.closure (Set.range (typeA 1).simpleRoot) ↔ 2 ∣ x 0 := by
  rw [mem_addSubgroup_closure_range_simpleRoot_iff]
  have hc : (typeA 1).cartan = !![2] := by decide
  have hw : ∀ β : Fin 1 → ℤ, (typeA 1).toWeight β 0 = 2 * β 0 := fun β => by
    rw [toWeight_apply, hc, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, mul_comm]
  constructor
  · rintro ⟨β, rfl⟩
    exact ⟨β 0, hw β⟩
  · rintro ⟨c, hc'⟩
    refine ⟨fun _ => c, funext fun i => ?_⟩
    rw [Subsingleton.elim i 0, hc', hw]

/-- The root lattice of type `A₂` consists of the weights whose two coordinates, in the basis
of the fundamental weights, are congruent modulo `3`. -/
theorem mem_closure_range_simpleRoot_typeA_two_iff (x : Fin 2 → ℤ) :
    x ∈ AddSubgroup.closure (Set.range (typeA 2).simpleRoot) ↔ 3 ∣ x 0 - x 1 := by
  rw [mem_addSubgroup_closure_range_simpleRoot_iff]
  have hc : (typeA 2).cartan = !![2, -1; -1, 2] := by decide
  have hw0 : ∀ β : Fin 2 → ℤ, (typeA 2).toWeight β 0 = 2 * β 0 - β 1 := fun β => by
    rw [toWeight_apply, hc, Fin.sum_univ_two]
    simp only [Fin.isValue, Int.reduceNeg, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_neg, mul_one]
    ring
  have hw1 : ∀ β : Fin 2 → ℤ, (typeA 2).toWeight β 1 = 2 * β 1 - β 0 := fun β => by
    rw [toWeight_apply, hc, Fin.sum_univ_two]
    simp only [Fin.isValue, Int.reduceNeg, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_neg, mul_one]
    ring
  constructor
  · rintro ⟨β, rfl⟩
    exact ⟨β 0 - β 1, by rw [hw0, hw1]; ring⟩
  · rintro ⟨c, hc'⟩
    refine ⟨![x 1 + 2 * c, x 1 + c], funext fun i => ?_⟩
    fin_cases i
    · change (typeA 2).toWeight _ 0 = x 0
      rw [hw0]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
    · change (typeA 2).toWeight _ 1 = x 1
      rw [hw1]
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero]
      ring

/-- The weights of the Weyl alcove of type `A₁` at `ℓ` that lie in the root lattice are the even
numbers `2 m` with `m < ℓ / 2`. -/
theorem setOf_mem_alcove_typeA_one_and_mem_closure (ℓ : ℕ) :
    {x : Fin 1 → ℤ | x ∈ (typeA 1).alcove ℓ ∧
        x ∈ AddSubgroup.closure (Set.range (typeA 1).simpleRoot)} =
      (fun (m : ℕ) (_ : Fin 1) => (2 * m : ℤ)) '' ((Finset.range (ℓ / 2) : Finset ℕ) : Set ℕ) := by
  ext x
  rw [Set.mem_ofPred_eq, mem_alcove_typeA le_rfl, mem_closure_range_simpleRoot_typeA_one_iff]
  simp only [Fin.forall_fin_one, Fin.sum_univ_one, Set.mem_image, Finset.coe_range, Set.mem_Iio]
  constructor
  · rintro ⟨⟨h0, hlt⟩, c, hc⟩
    refine ⟨c.toNat, by omega, funext fun i => ?_⟩
    rw [Subsingleton.elim i 0, hc]
    omega
  · rintro ⟨m, hm, rfl⟩
    exact ⟨⟨by positivity, by push_cast; omega⟩, ⟨m, rfl⟩⟩

/-- The Weyl alcove of type `A₁` at `ℓ` has `ℓ / 2` weights in the root lattice. -/
theorem ncard_setOf_mem_alcove_typeA_one_and_mem_closure (ℓ : ℕ) :
    {x : Fin 1 → ℤ | x ∈ (typeA 1).alcove ℓ ∧
        x ∈ AddSubgroup.closure (Set.range (typeA 1).simpleRoot)}.ncard = ℓ / 2 := by
  have hinj : Function.Injective fun (m : ℕ) (_ : Fin 1) => (2 * m : ℤ) := fun a b hab => by
    have h := congrFun hab 0
    simp only at h
    omega
  rw [setOf_mem_alcove_typeA_one_and_mem_closure, Set.ncard_image_of_injective _ hinj,
    Set.ncard_coe_finset, Finset.card_range]

/-- The weights of the Weyl alcove of type `A₂` at `7` that lie in the root lattice are `(0, 0)`,
`(1, 1)`, `(2, 2)`, `(3, 0)` and `(0, 3)`. -/
theorem setOf_mem_alcove_typeA_two_seven_and_mem_closure :
    {x : Fin 2 → ℤ | x ∈ (typeA 2).alcove 7 ∧
        x ∈ AddSubgroup.closure (Set.range (typeA 2).simpleRoot)} =
      {![0, 0], ![1, 1], ![2, 2], ![3, 0], ![0, 3]} := by
  ext x
  rw [Set.mem_ofPred_eq, mem_alcove_typeA one_le_two, mem_closure_range_simpleRoot_typeA_two_iff]
  simp only [Fin.forall_fin_two, Fin.sum_univ_two, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, hlt⟩, c, hc⟩
    have hx : x = ![x 0, x 1] := by
      ext i
      fin_cases i <;> rfl
    have h0' : x 0 ≤ 4 := by push_cast at hlt; omega
    have h1' : x 1 ≤ 4 := by push_cast at hlt; omega
    rw [hx]
    generalize x 0 = a at *
    generalize x 1 = b at *
    interval_cases a <;> interval_cases b <;> first | omega | simp
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp

/-- The Weyl alcove of type `A₂` at `7` has five weights in the root lattice. -/
theorem ncard_setOf_mem_alcove_typeA_two_seven_and_mem_closure :
    {x : Fin 2 → ℤ | x ∈ (typeA 2).alcove 7 ∧
        x ∈ AddSubgroup.closure (Set.range (typeA 2).simpleRoot)}.ncard = 5 := by
  have hset : ({![0, 0], ![1, 1], ![2, 2], ![3, 0], ![0, 3]} : Set (Fin 2 → ℤ)) =
      (({![0, 0], ![1, 1], ![2, 2], ![3, 0], ![0, 3]} : Finset (Fin 2 → ℤ)) :
        Set (Fin 2 → ℤ)) := by
    push_cast
    rfl
  rw [setOf_mem_alcove_typeA_two_seven_and_mem_closure, hset, Set.ncard_coe_finset]
  decide

end QuantumGroup.CartanDatum

namespace Tilting

open QuantumGroup.CartanDatum

/-- The subcategory of integer weights of the category of the quantum group of type `A₁` at a
parameter `ζ` with `ζ ^ 2` of order `ℓ ≥ 2` has rank `ℓ / 2`. -/
theorem quantumGroupCategory.rank_integerWeight_typeA_one (ζ : ℂˣ) (h : 2 ≤ orderOf (ζ ^ 2)) :
    TensorCat.rank (quantumGroupCategory.integerWeight (typeA 1) ζ).FullSubcategory =
      orderOf (ζ ^ 2) / 2 := by
  rw [quantumGroupCategory.rank_integerWeight (typeA 1) ζ (isSimple_typeA le_rfl)
    (fun hn => absurd (by rw [typeA_lacingNumber le_rfl]; exact one_dvd _) hn)
    (fun _ => by rw [typeA_lacingNumber le_rfl, Nat.div_one, typeA_dualCoxeterNumber]; exact h),
    ncard_setOf_mem_alcove_typeA_one_and_mem_closure]

/-- The subcategory of integer weights of the category of the quantum group of type `A₁` at the
level `k`, the category `PSU(2)_k`, has rank `(k + 2) / 2`. -/
theorem quantumGroupCategory.rank_integerWeight_typeA_one_levelRMatrixRoot (k : ℕ) :
    TensorCat.rank (quantumGroupCategory.integerWeight (typeA 1)
      ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)).FullSubcategory = (k + 2) / 2 := by
  have ho := (isSimple_typeA (n := 1) le_rfl).orderOf_levelRMatrixRoot_zpow_index_sq k
  rw [typeA_lacingNumber le_rfl, typeA_dualCoxeterNumber, one_mul] at ho
  rw [quantumGroupCategory.rank_integerWeight_typeA_one _ (by rw [ho]; omega), ho]

/-- The subcategory of integer weights of the category of the quantum group of type `A₂` at a
parameter `ζ` with `ζ ^ 2` of order `7` has rank `5`. -/
theorem quantumGroupCategory.rank_integerWeight_typeA_two (ζ : ℂˣ) (h : orderOf (ζ ^ 2) = 7) :
    TensorCat.rank (quantumGroupCategory.integerWeight (typeA 2) ζ).FullSubcategory = 5 := by
  have h2 : (typeA 2).dualCoxeterNumber ≤ orderOf (ζ ^ 2) / (typeA 2).lacingNumber := by
    rw [typeA_lacingNumber one_le_two, Nat.div_one, typeA_dualCoxeterNumber, h]
    norm_num
  rw [quantumGroupCategory.rank_integerWeight (typeA 2) ζ (isSimple_typeA one_le_two)
    (fun hn => absurd (by rw [typeA_lacingNumber one_le_two]; exact one_dvd _) hn)
    (fun _ => h2), h, ncard_setOf_mem_alcove_typeA_two_seven_and_mem_closure]

/-- The subcategory of integer weights of the category of the quantum group of type `A₂` at the
level `4`, the category `PSU(3)_4`, has rank `5`. -/
theorem quantumGroupCategory.rank_integerWeight_typeA_two_levelRMatrixRoot_four :
    TensorCat.rank (quantumGroupCategory.integerWeight (typeA 2)
      ((typeA 2).levelRMatrixRoot 4 ^ (typeA 2).index)).FullSubcategory = 5 := by
  have ho := (isSimple_typeA (n := 2) one_le_two).orderOf_levelRMatrixRoot_zpow_index_sq 4
  rw [typeA_lacingNumber one_le_two, typeA_dualCoxeterNumber, one_mul] at ho
  exact quantumGroupCategory.rank_integerWeight_typeA_two _ ho

end Tilting
