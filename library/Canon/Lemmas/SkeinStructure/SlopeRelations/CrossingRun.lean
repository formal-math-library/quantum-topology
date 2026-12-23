/-
The braid of Aiston's closed curve as a signed ascending run of generators.
-/
import Canon.Homfly.FramedAnnulus
import Canon.Lemmas.Braid.NatFamily
import Canon.Lemmas.SkeinStructure.SlopeRelations.AffineTelescope

/-!
# Signed ascending runs

The word `crossingWord k i` of `A_(i,j)` represents the product of all the generators in
ascending order, the first `i` positive and the others inverted.

## Main results

* `SkeinStructure.SlopeRelations.ascProd_signed_eq_mk_crossingWord`: the product in a group under
  a homomorphism from the braid group.
-/

namespace SkeinStructure.SlopeRelations

open Braid Garside Homfly.FramedAnnulus

/-- A product of a list listed by `Fin n` is an ascending product. -/
theorem prod_ofFn_eq_ascProd {G : Type*} [Group G] (c : ℕ → G) (n : ℕ) :
    (List.ofFn fun l : Fin n => c l).prod = ascProd c n := by
  induction n with
  | zero => simp [ascProd_zero]
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      ascProd_succ, ← ih]
    simp

/-- **The braid of `A_(i,j)`.**  The image of the braid of `crossingWord (n+1) i` is the ascending
product of the images of the generators, the first `i` positive and the others inverted. -/
theorem ascProd_signed_eq_mk_crossingWord {G : Type*} [Group G] (n i : ℕ)
    (ι : BraidGroup (n + 1) →* G) :
    ascProd (fun l => if l < i then ι (BraidGroup.σNat (n + 1) l)
        else (ι (BraidGroup.σNat (n + 1) l))⁻¹) n =
      ι (BraidGroup.mk (n + 1) (FreeGroup.mk (crossingWord (n + 1) i))) := by
  have hlist : (crossingWord (n + 1) i) =
      List.ofFn fun l : Fin n => ((l : Fin (n + 1 - 1)), decide ((l : ℕ) < i)) := rfl
  have hmk : ∀ w : List (Fin (n + 1 - 1) × Bool), BraidGroup.mk (n + 1) (FreeGroup.mk w) =
      (w.map fun x => cond x.2 (BraidGroup.σ x.1) (BraidGroup.σ x.1)⁻¹).prod := fun w => by
    rw [BraidGroup.mk_eq_lift, FreeGroup.lift_mk]
  rw [hmk, hlist, List.map_ofFn, map_list_prod, List.map_ofFn]
  rw [← prod_ofFn_eq_ascProd]
  congr 1
  refine List.ofFn_inj.2 (funext fun l => ?_)
  rw [BraidGroup.σNat_of_lt (show (l : ℕ) < n + 1 - 1 by simp)]
  by_cases h : (l : ℕ) < i <;> simp [h]

end SkeinStructure.SlopeRelations
