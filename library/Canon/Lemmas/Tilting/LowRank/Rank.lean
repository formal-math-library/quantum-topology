import Canon.Lemmas.RootSystem.LacingNumberOne
import Canon.Lemmas.Tilting.LowRank.Alcove
import Canon.Lemmas.Tilting.LowRank.CartanData
import Canon.Lemmas.Tilting.QuantumGroupFusion

/-!
# Ranks of the quantum group categories of low level

The rank of the category of a quantum group at a root of unity is the number of weights of its
Weyl alcove (`Tilting.quantumGroupCategory.rank_eq_ncard_alcove`).  This file lists the alcoves
that occur in the classification of the modular categories of rank at most five and counts them.

* `QuantumGroup.CartanDatum.IsSimple.mem_alcove_iff_of_lacingNumber_eq_one`: in a simply laced
  type the alcove at `ℓ` consists of the dominant weights `x` with `∑ i, θ i * (x i + 1) < ℓ`,
  where `θ i` are the coefficients of the highest root on the simple roots.
* `QuantumGroup.CartanDatum.mem_alcove_typeA`: in type `A_n` these are the dominant weights `x`
  with `∑ i, x i + n < ℓ`; `alcove_typeA_add_two`: at `ℓ = n + 2`, the level one, they are the
  zero weight and the fundamental weights.
* `QuantumGroup.CartanDatum.alcove_seven_of_highestRoot_eq`, `alcove_typeD4_seven`: for a simply
  laced datum of rank four with highest root `α₀ + 2 α₁ + α₂ + α₃`, the type `D₄`, the alcove at
  `ℓ = 7` consists of the zero weight and the three fundamental weights at the ends of the
  diagram.
* `Tilting.quantumGroupCategory.rank_typeA_one`, `rank_typeA_add_two`, `rank_typeD4`: the ranks
  `ℓ - 1`, `n + 1` and `4` of the categories of the quantum groups of type `A₁` at `ℓ`, of type
  `A_n` at `ℓ = n + 2` and of type `D₄` at `ℓ = 7`, for a parameter `ζ` with `ζ ^ 2` of order
  `ℓ`; `rank_typeA_one_levelRMatrixRoot`, `rank_typeA_levelRMatrixRoot_one`,
  `rank_typeD4_levelRMatrixRoot_one`: the same ranks at the parameter of a level.
-/

universe v

namespace QuantumGroup

namespace CartanDatum

section General

variable {I : Type*} [Fintype I] (C : CartanDatum I)

variable {C}

/-- In the Cartan datum of a simple Lie algebra with lacing number `1`, the dual Coxeter number
is one more than the sum of the coefficients of the highest root on the simple roots. -/
theorem IsSimple.dualCoxeterNumber_of_lacingNumber_eq_one (hC : C.IsSimple)
    (h : C.lacingNumber = 1) :
    C.dualCoxeterNumber = (∑ i, C.highestRoot i).toNat + 1 := by
  rw [dualCoxeterNumber, hC.corootPairing_highestRoot_of_lacingNumber_eq_one h]
  simp [rho]

end General

/-! ### Type `A` -/

/-- The Weyl alcove of type `A_n` at `ℓ = n + 2`, the level one, consists of the zero weight
and the fundamental weights. -/
theorem alcove_typeA_add_two {n : ℕ} (hn : 1 ≤ n) :
    (typeA n).alcove (n + 2) = insert 0 (Set.range fun i : Fin n => Pi.single i (1 : ℤ)) := by
  ext x
  rw [mem_alcove_typeA hn]
  constructor
  · rintro ⟨h0, hlt⟩
    have hsum : ∑ i, x i ≤ 1 := by
      push_cast at hlt
      omega
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hx (funext hcon)
      have hi1 : 1 ≤ x i := lt_of_le_of_ne (h0 i) (Ne.symm hi)
      have hsplit : ∑ j, x j = x i + ∑ j ∈ Finset.univ.erase i, x j :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      have hrest : ∀ j, j ≠ i → x j ≤ ∑ l ∈ Finset.univ.erase i, x l := fun j hj =>
        Finset.single_le_sum (fun l _ => h0 l) (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
      have hnonneg : 0 ≤ ∑ l ∈ Finset.univ.erase i, x l := Finset.sum_nonneg fun l _ => h0 l
      refine ⟨i, funext fun j => ?_⟩
      change (Pi.single i 1 : Fin n → ℤ) j = x j
      by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same]
        omega
      · rw [Pi.single_eq_of_ne hj]
        have := hrest j hj
        have := h0 j
        omega
  · rintro (rfl | ⟨i, rfl⟩)
    · simp
    · refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj
          simp
        · simp [Pi.single_eq_of_ne hj]
      · rw [Finset.sum_pi_single']
        simp only [Finset.mem_univ, if_true]
        push_cast
        omega

/-- The Weyl alcove of type `A_n` at `ℓ = n + 2` has `n + 1` weights. -/
theorem ncard_alcove_typeA_add_two {n : ℕ} (hn : 1 ≤ n) :
    ((typeA n).alcove (n + 2)).ncard = n + 1 := by
  have hinj : Function.Injective fun i : Fin n => Pi.single i (1 : ℤ) := fun i j hij => by
    by_contra hne
    have h := congrFun hij i
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h
    exact one_ne_zero h
  rw [alcove_typeA_add_two hn, Set.ncard_insert_of_notMem, ← Set.image_univ,
    Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  rintro ⟨i, hi⟩
  have h := congrFun hi i
  simp at h

/-- The Weyl alcove of type `A₁` at `ℓ` consists of the weights `0, …, ℓ - 2`. -/
theorem alcove_typeA_one (ℓ : ℕ) :
    (typeA 1).alcove ℓ =
      (fun (m : ℕ) (_ : Fin 1) => (m : ℤ)) '' ((Finset.range (ℓ - 1) : Finset ℕ) : Set ℕ) := by
  ext x
  rw [mem_alcove_typeA le_rfl]
  simp only [Fin.forall_fin_one, Fin.sum_univ_one, Set.mem_image, Finset.coe_range, Set.mem_Iio]
  constructor
  · rintro ⟨h0, hlt⟩
    refine ⟨(x 0).toNat, ?_, funext fun i => ?_⟩
    · push_cast at hlt
      omega
    · rw [Fin.fin_one_eq_zero i, Int.toNat_of_nonneg h0]
  · rintro ⟨m, hm, rfl⟩
    refine ⟨Int.natCast_nonneg m, ?_⟩
    push_cast
    omega

/-- The Weyl alcove of type `A₁` at `ℓ` has `ℓ - 1` weights. -/
theorem ncard_alcove_typeA_one (ℓ : ℕ) : ((typeA 1).alcove ℓ).ncard = ℓ - 1 := by
  have hinj : Function.Injective fun (m : ℕ) (_ : Fin 1) => (m : ℤ) := fun a b hab =>
    Int.natCast_inj.1 (congrFun hab 0)
  rw [alcove_typeA_one, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset,
    Finset.card_range]

/-! ### Type `D₄` -/

/-- The Weyl alcove at `ℓ = 7`, the level one, of a simply laced Cartan datum of rank four whose
highest root is `α₀ + 2 α₁ + α₂ + α₃`, as for the type `D₄` with the branch node `1`: the zero
weight and the fundamental weights of the three end nodes. -/
theorem alcove_seven_of_highestRoot_eq {C : CartanDatum (Fin 4)} (hC : C.IsSimple)
    (h : C.lacingNumber = 1) (hθ : C.highestRoot = ![1, 2, 1, 1]) :
    C.alcove 7 = {0, Pi.single 0 1, Pi.single 2 1, Pi.single 3 1} := by
  ext x
  rw [hC.mem_alcove_iff_of_lacingNumber_eq_one h, hθ]
  simp only [IsDominant, Fin.forall_fin_succ, Fin.sum_univ_four, Set.mem_insert_iff,
    Set.mem_singleton_iff, funext_iff, Pi.zero_apply]
  simp
  omega

/-- The Weyl alcove at `ℓ = 7` of a simply laced Cartan datum of rank four with highest root
`α₀ + 2 α₁ + α₂ + α₃` has four weights. -/
theorem ncard_alcove_seven_of_highestRoot_eq {C : CartanDatum (Fin 4)} (hC : C.IsSimple)
    (h : C.lacingNumber = 1) (hθ : C.highestRoot = ![1, 2, 1, 1]) :
    (C.alcove 7).ncard = 4 := by
  have hset : ({0, Pi.single 0 1, Pi.single 2 1, Pi.single 3 1} : Set (Fin 4 → ℤ)) =
      (({0, Pi.single 0 1, Pi.single 2 1, Pi.single 3 1} : Finset (Fin 4 → ℤ)) :
        Set (Fin 4 → ℤ)) := by
    push_cast
    rfl
  rw [alcove_seven_of_highestRoot_eq hC h hθ, hset, Set.ncard_coe_finset]
  decide

/-- The Weyl alcove of type `D₄` at `ℓ = 7`, the level one: the zero weight and the fundamental
weights of the three end nodes of the diagram. -/
theorem alcove_typeD4_seven :
    typeD4.alcove 7 = {0, Pi.single 0 1, Pi.single 2 1, Pi.single 3 1} :=
  alcove_seven_of_highestRoot_eq isSimple_typeD4 typeD4_lacingNumber typeD4_highestRoot

end CartanDatum

end QuantumGroup

namespace Tilting

open QuantumGroup CartanDatum

/-- **The rank of the category of a quantum group of a simply laced type.**  Let `C` be the
Cartan datum of a simple Lie algebra with lacing number `1` and `ζ` a complex unit with `ζ ^ 2`
of order `ℓ`, at least the dual Coxeter number.  Then the rank of the category of the quantum
group at `ζ` is the number of weights of the Weyl alcove at `ℓ`. -/
theorem quantumGroupCategory.rank_eq_ncard_alcove_of_lacingNumber_eq_one {I : Type v}
    [Fintype I] (C : CartanDatum I) (ζ : ℂˣ) (hC : C.IsSimple) (h : C.lacingNumber = 1)
    (hℓ : C.dualCoxeterNumber ≤ orderOf (ζ ^ 2)) :
    TensorCat.rank (quantumGroupCategory C ζ) = (C.alcove (orderOf (ζ ^ 2))).ncard :=
  quantumGroupCategory.rank_eq_ncard_alcove C ζ hC (fun hn => absurd (h ▸ one_dvd _) hn)
    fun _ => by rw [h, Nat.div_one]; exact hℓ

/-- The category of the quantum group of type `A₁` at a parameter `ζ` with `ζ ^ 2` of order
`ℓ ≥ 2` has rank `ℓ - 1`. -/
theorem quantumGroupCategory.rank_typeA_one (ζ : ℂˣ) (h : 2 ≤ orderOf (ζ ^ 2)) :
    TensorCat.rank (quantumGroupCategory (typeA 1) ζ) = orderOf (ζ ^ 2) - 1 := by
  rw [quantumGroupCategory.rank_eq_ncard_alcove_of_lacingNumber_eq_one (typeA 1) ζ
    (isSimple_typeA le_rfl) (typeA_lacingNumber le_rfl) (by rwa [typeA_dualCoxeterNumber]),
    ncard_alcove_typeA_one]

/-- The category of the quantum group of type `A_n`, `n ≥ 1`, at a parameter `ζ` with `ζ ^ 2`
of order `n + 2`, the level one, has rank `n + 1`. -/
theorem quantumGroupCategory.rank_typeA_add_two {n : ℕ} (hn : 1 ≤ n) (ζ : ℂˣ)
    (h : orderOf (ζ ^ 2) = n + 2) :
    TensorCat.rank (quantumGroupCategory (typeA n) ζ) = n + 1 := by
  rw [quantumGroupCategory.rank_eq_ncard_alcove_of_lacingNumber_eq_one (typeA n) ζ
    (isSimple_typeA hn) (typeA_lacingNumber hn) (by rw [typeA_dualCoxeterNumber, h]; omega), h,
    ncard_alcove_typeA_add_two hn]

/-- The category of the quantum group of a simply laced Cartan datum of rank four with highest
root `α₀ + 2 α₁ + α₂ + α₃`, the type `D₄`, at a parameter `ζ` with `ζ ^ 2` of order `7`, the
level one, has rank `4`. -/
theorem quantumGroupCategory.rank_eq_four_of_highestRoot_eq {C : CartanDatum (Fin 4)}
    (hC : C.IsSimple) (h : C.lacingNumber = 1) (hθ : C.highestRoot = ![1, 2, 1, 1]) (ζ : ℂˣ)
    (hζ : orderOf (ζ ^ 2) = 7) :
    TensorCat.rank (quantumGroupCategory C ζ) = 4 := by
  have hdual : C.dualCoxeterNumber = 6 := by
    rw [hC.dualCoxeterNumber_of_lacingNumber_eq_one h, hθ]
    simp [Fin.sum_univ_four]
  rw [quantumGroupCategory.rank_eq_ncard_alcove_of_lacingNumber_eq_one C ζ hC h
    (by rw [hdual, hζ]; omega), hζ, ncard_alcove_seven_of_highestRoot_eq hC h hθ]

/-- The category of the quantum group of type `A₁` at the level `k` has rank `k + 1`. -/
theorem quantumGroupCategory.rank_typeA_one_levelRMatrixRoot (k : ℕ) :
    TensorCat.rank
      (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)) =
        k + 1 := by
  have ho := (isSimple_typeA (n := 1) le_rfl).orderOf_levelRMatrixRoot_zpow_index_sq k
  rw [typeA_lacingNumber le_rfl, typeA_dualCoxeterNumber, one_mul] at ho
  rw [quantumGroupCategory.rank_typeA_one _ (by rw [ho]; omega), ho]
  omega

/-- The category of the quantum group of type `A_n`, `n ≥ 1`, at the level `1` has rank
`n + 1`. -/
theorem quantumGroupCategory.rank_typeA_levelRMatrixRoot_one {n : ℕ} (hn : 1 ≤ n) :
    TensorCat.rank
      (quantumGroupCategory (typeA n) ((typeA n).levelRMatrixRoot 1 ^ (typeA n).index)) =
        n + 1 := by
  have ho := (isSimple_typeA hn).orderOf_levelRMatrixRoot_zpow_index_sq 1
  rw [typeA_lacingNumber hn, typeA_dualCoxeterNumber, one_mul] at ho
  exact quantumGroupCategory.rank_typeA_add_two hn _ (by rw [ho]; omega)

/-- The category of the quantum group of a simply laced Cartan datum of rank four with highest
root `α₀ + 2 α₁ + α₂ + α₃`, the type `D₄`, at the level `1` has rank `4`. -/
theorem quantumGroupCategory.rank_eq_four_levelRMatrixRoot_one_of_highestRoot_eq
    {C : CartanDatum (Fin 4)} (hC : C.IsSimple) (h : C.lacingNumber = 1)
    (hθ : C.highestRoot = ![1, 2, 1, 1]) :
    TensorCat.rank (quantumGroupCategory C (C.levelRMatrixRoot 1 ^ C.index)) = 4 := by
  have hdual : C.dualCoxeterNumber = 6 := by
    rw [hC.dualCoxeterNumber_of_lacingNumber_eq_one h, hθ]
    simp [Fin.sum_univ_four]
  have ho := hC.orderOf_levelRMatrixRoot_zpow_index_sq 1
  rw [h, hdual, one_mul] at ho
  exact quantumGroupCategory.rank_eq_four_of_highestRoot_eq hC h hθ _ ho

/-- The category of the quantum group of type `D₄` at a parameter `ζ` with `ζ ^ 2` of order
`7`, the level one, has rank `4`. -/
theorem quantumGroupCategory.rank_typeD4 (ζ : ℂˣ) (hζ : orderOf (ζ ^ 2) = 7) :
    TensorCat.rank (quantumGroupCategory typeD4 ζ) = 4 :=
  quantumGroupCategory.rank_eq_four_of_highestRoot_eq isSimple_typeD4 typeD4_lacingNumber
    typeD4_highestRoot ζ hζ

/-- The category of the quantum group of type `D₄` at the level `1` has rank `4`. -/
theorem quantumGroupCategory.rank_typeD4_levelRMatrixRoot_one :
    TensorCat.rank (quantumGroupCategory typeD4 (typeD4.levelRMatrixRoot 1 ^ typeD4.index)) = 4 :=
  quantumGroupCategory.rank_eq_four_levelRMatrixRoot_one_of_highestRoot_eq isSimple_typeD4
    typeD4_lacingNumber typeD4_highestRoot

end Tilting
