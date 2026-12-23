import Canon.Lemmas.Port.Combinatorics.SurfaceWord.Classify
import Mathlib.Data.List.FinRange
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The standard relators of surface groups

The product of the commutators of `g` pairs of generators, the product of `k` squares, and the
product of `m` commutators with the relator of a Klein bottle. A product of squares and
commutators of all the generators presents one of these groups.

## Main definitions

* `Port.SurfaceWord.orientableWord`, `Port.SurfaceWord.squaresWord`,
  `Port.SurfaceWord.nonorientableWord`: the standard relators.

## Main results

* `Port.SurfaceWord.nonempty_mulEquiv_orientableWord`,
  `Port.SurfaceWord.nonempty_mulEquiv_squaresWord`: reindexing to the standard relators.
* `Port.SurfaceWord.nonempty_mulEquiv_nonorientableWord`: an even number of squares is a product
  of commutators and a Klein bottle.
-/

namespace Port.SurfaceWord

open FreeGroup
open scoped commutatorElement

/-- The product of the commutators of `g` pairs of generators. -/
def orientableWord (g : ℕ) : FreeGroup (Fin g × Fin 2) :=
  (List.ofFn fun i => ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, (1 : Fin 2))⁆).prod

/-- The product of the squares of `k` generators. -/
def squaresWord (k : ℕ) : FreeGroup (Fin k) :=
  (List.ofFn fun i => FreeGroup.of i ^ 2).prod

/-- The product of `m` commutators followed by the relator of a Klein bottle. -/
def nonorientableWord (m : ℕ) : FreeGroup ((Fin m × Fin 2) ⊕ Fin 2) :=
  FreeGroup.map Sum.inl (orientableWord m) *
    (FreeGroup.of (Sum.inr 0) * FreeGroup.of (Sum.inr 1) * (FreeGroup.of (Sum.inr 0))⁻¹ *
      FreeGroup.of (Sum.inr 1))

variable {α β : Type*}

/-- A product of squares, as an element of the free group. -/
theorem mk_squareWord (S : List α) :
    FreeGroup.mk (squareWord S) = (S.map fun a => FreeGroup.of a ^ 2).prod := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    rw [List.map_cons, List.prod_cons, ← ih, pow_two, squareWord, List.flatMap_cons]
    rfl

/-- A product of commutators, as an element of the free group. -/
theorem mk_commutatorWord (C : List (α × α)) :
    FreeGroup.mk (commutatorWord C) =
      (C.map fun p => ⁅FreeGroup.of p.1, FreeGroup.of p.2⁆).prod := by
  induction C with
  | nil => rfl
  | cons p C ih =>
    rw [List.map_cons, List.prod_cons, ← ih, commutatorElement_def, commutatorWord,
      List.flatMap_cons]
    rfl

/-- Renaming the generators of a single relator gives the same group. -/
theorem nonempty_mulEquiv_of_map (e : α ≃ β) {r : FreeGroup α} {s : FreeGroup β}
    (h : FreeGroup.map e r = s) :
    Nonempty (PresentedGroup {r} ≃* PresentedGroup {s}) := by
  have : FreeGroup.freeGroupCongr e '' {r} = {s} := by rw [Set.image_singleton]; exact congrArg _ h
  exact ⟨(PresentedGroup.equivPresentedGroup {r} e).trans
    (QuotientGroup.quotientMulEquivOfEq (congrArg Subgroup.normalClosure this))⟩

/-- A product of the commutators of all the generators presents the standard orientable group. -/
theorem nonempty_mulEquiv_orientableWord {C : List (α × α)}
    (hC : (C.flatMap fun p => [p.1, p.2]).Nodup) (hmem : ∀ a, a ∈ C.flatMap fun p => [p.1, p.2]) :
    Nat.card α = 2 * C.length ∧
      Nonempty (PresentedGroup {FreeGroup.mk (commutatorWord C)} ≃*
        PresentedGroup {orientableWord C.length}) := by
  let f : Fin C.length × Fin 2 → α := fun p => ![C[p.1].1, C[p.1].2] p.2
  have hsurj : Function.Surjective f := by
    intro a
    obtain ⟨p, hp, ha⟩ := List.mem_flatMap.1 (hmem a)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    simp at ha
    rcases ha with rfl | rfl
    · exact ⟨(⟨i, hi⟩, 0), rfl⟩
    · exact ⟨(⟨i, hi⟩, 1), rfl⟩
  have : Finite α := Finite.of_surjective f hsurj
  have hlen : (C.flatMap fun p => [p.1, p.2]).length = 2 * C.length := by
    simp [List.length_flatMap, mul_comm]
  have hcard : Nat.card α = 2 * C.length := by
    classical
    have := Fintype.ofFinite α
    rw [← hlen, ← List.toFinset_card_of_nodup hC, Nat.card_eq_fintype_card]
    exact congrArg Finset.card
      (Finset.eq_univ_iff_forall.2 fun a => List.mem_toFinset.2 (hmem a)).symm
  have hbij : Function.Bijective f := (Nat.bijective_iff_surjective_and_card f).2
    ⟨hsurj, by simp [hcard, mul_comm]⟩
  refine ⟨hcard, nonempty_mulEquiv_of_map (Equiv.ofBijective f hbij).symm ?_⟩
  apply FreeGroup.map_injective (f := Equiv.ofBijective f hbij) (Equiv.injective _)
  rw [FreeGroup.map.comp, Equiv.self_comp_symm, FreeGroup.map.id, mk_commutatorWord,
    orientableWord, map_list_prod]
  simp [List.map_ofFn, Function.comp_def, map_commutatorElement, f]
  congr 1
  apply List.ext_getElem <;> simp

/-- A product of the squares of all the generators presents the standard non-orientable group. -/
theorem nonempty_mulEquiv_squaresWord {S : List α} (hS : S.Nodup) (hmem : ∀ a, a ∈ S) :
    Nat.card α = S.length ∧
      Nonempty (PresentedGroup {FreeGroup.mk (squareWord S)} ≃*
        PresentedGroup {squaresWord S.length}) := by
  classical
  let e : Fin S.length ≃ α := List.Nodup.getEquivOfForallMemList S hS hmem
  refine ⟨by rw [← Nat.card_congr e, Nat.card_fin], nonempty_mulEquiv_of_map e.symm ?_⟩
  apply FreeGroup.map_injective (f := e) e.injective
  rw [FreeGroup.map.comp, Equiv.self_comp_symm, FreeGroup.map.id, mk_squareWord, squaresWord,
    map_list_prod]
  simp [List.map_ofFn, Function.comp_def, e]
  congr 1
  apply List.ext_getElem <;> simp

end Port.SurfaceWord
