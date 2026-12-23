import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# The transitive groups of degree five

The five transitive subgroups of the permutations of five points, one in each conjugacy class.

## Main results

* `SmallIndexSubfactors.exists_mem_fivePointGroup_apply_eq_zero`: they are transitive.
* `SmallIndexSubfactors.natCard_fivePointGroup`: their orders are `5`, `10`, `20`, `60`, `120`.
-/

open Equiv MulAction

namespace SmallIndexSubfactors

/-- The permutation `x ↦ 2 x` of the residues modulo five. -/
def doublingPerm : Perm (Fin 5) :=
  ⟨![0, 2, 4, 1, 3], ![0, 3, 1, 4, 2], by decide, by decide⟩

/-- The transitive groups of degree five, one in each conjugacy class: the rotations, the
dihedral group, the affine group, the alternating group and the symmetric group. -/
def fivePointGroup : Fin 5 → Subgroup (Perm (Fin 5)) :=
  ![Subgroup.closure {finRotate 5}, Subgroup.closure {finRotate 5, doublingPerm ^ 2},
    Subgroup.closure {finRotate 5, doublingPerm}, alternatingGroup (Fin 5), ⊤]

/-- Each of the five groups moves every point to the base point. -/
theorem exists_mem_fivePointGroup_apply_eq_zero (k : Fin 5) (a : Fin 5) :
    ∃ g ∈ fivePointGroup k, g a = 0 := by
  refine ⟨finRotate 5 ^ (5 - a.val), pow_mem ?_ _, ?_⟩
  · fin_cases k
    · exact Subgroup.subset_closure rfl
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · exact Perm.mem_alternatingGroup.2 (by decide +kernel)
    · exact Subgroup.mem_top _
  · fin_cases a <;> decide +kernel

/-- The orders of the five groups. -/
theorem natCard_fivePointGroup (k : Fin 5) :
    Nat.card (fivePointGroup k) = ![5, 10, 20, 60, 120] k := by
  have aux : ∀ (S : Set (Perm (Fin 5))) (F : Finset (Perm (Fin 5))),
      S ⊆ F → 1 ∈ F → (∀ a ∈ F, ∀ b ∈ F, a * b ∈ F) → (∀ a ∈ F, a⁻¹ ∈ F) →
      (∀ a ∈ F, a ∈ Subgroup.closure S) → Nat.card (Subgroup.closure S) = F.card := by
    intro S F hSF h1 hm hi hF
    have : (Subgroup.closure S : Set (Perm (Fin 5))) = F := Set.Subset.antisymm (fun a ha =>
      Subgroup.closure_induction (fun x hx => hSF hx) h1 (fun x y _ _ hx hy => hm x hx y hy)
        (fun x _ hx => hi x hx) ha) hF
    rw [← SetLike.coe_sort_coe, this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  fin_cases k
  · change Nat.card (Subgroup.closure ({finRotate 5} : Set (Perm (Fin 5)))) = 5
    refine (aux _ (Finset.univ.image fun i : Fin 5 => finRotate 5 ^ i.val) ?_ ?_ ?_ ?_
      (Finset.forall_mem_image.2 fun i _ => ?_)).trans ?_
    · rintro _ rfl; rw [Finset.mem_coe]; decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact pow_mem (Subgroup.subset_closure (Set.mem_singleton _)) _
    · decide +kernel
  · change Nat.card (Subgroup.closure ({finRotate 5, doublingPerm ^ 2} : Set (Perm (Fin 5)))) = 10
    refine (aux _ (Finset.univ.image fun i : Fin 5 × Fin 2 =>
      finRotate 5 ^ i.1.val * (doublingPerm ^ 2) ^ i.2.val) ?_ ?_ ?_ ?_
      (Finset.forall_mem_image.2 fun i _ => ?_)).trans ?_
    · rintro _ (rfl | rfl) <;> rw [Finset.mem_coe] <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact mul_mem (pow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _)
        (pow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))) _)
    · decide +kernel
  · change Nat.card (Subgroup.closure ({finRotate 5, doublingPerm} : Set (Perm (Fin 5)))) = 20
    refine (aux _ (Finset.univ.image fun i : Fin 5 × Fin 4 =>
      finRotate 5 ^ i.1.val * doublingPerm ^ i.2.val) ?_ ?_ ?_ ?_
      (Finset.forall_mem_image.2 fun i _ => ?_)).trans ?_
    · rintro _ (rfl | rfl) <;> rw [Finset.mem_coe] <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact mul_mem (pow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _)
        (pow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))) _)
    · decide +kernel
  · change Nat.card (alternatingGroup (Fin 5)) = 60
    rw [nat_card_alternatingGroup, Nat.card_fin]
    rfl
  · change Nat.card (⊤ : Subgroup (Perm (Fin 5))) = 120
    rw [Subgroup.card_top, Nat.card_perm, Nat.card_fin]
    rfl


end SmallIndexSubfactors
