import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Classify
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

* `Canon.SurfaceWord.orientableWord`, `Canon.SurfaceWord.squaresWord`,
  `Canon.SurfaceWord.nonorientableWord`: the standard relators.

## Main results

* `Canon.SurfaceWord.nonempty_mulEquiv_orientableWord`,
  `Canon.SurfaceWord.nonempty_mulEquiv_squaresWord`: reindexing to the standard relators.
* `Canon.SurfaceWord.nonempty_mulEquiv_nonorientableWord`: an even number of squares is a product
  of commutators and a Klein bottle.
-/

namespace Canon.SurfaceWord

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

/-- An even number of squares is a product of commutators with a Klein bottle. -/
theorem nonempty_mulEquiv_nonorientableWord (m : ℕ) :
    Nonempty (PresentedGroup {squaresWord (2 * m + 2)} ≃*
      PresentedGroup {nonorientableWord m}) := by
  let : BEq ((Fin m × Fin 2) ⊕ Fin 2) := instBEqOfDecidableEq
  let C : List (((Fin m × Fin 2) ⊕ Fin 2) × ((Fin m × Fin 2) ⊕ Fin 2)) :=
    List.ofFn fun i => (Sum.inl (i, 0), Sum.inl (i, 1))
  let c : (Fin m × Fin 2) ⊕ Fin 2 := Sum.inr 0
  let d : (Fin m × Fin 2) ⊕ Fin 2 := Sum.inr 1
  have hflat : (C.flatMap fun p => [p.1, p.2]).Nodup ∧
      ∀ z, z ∈ C.flatMap (fun p => [p.1, p.2]) ↔ ∃ q, z = Sum.inl q := by
    refine ⟨List.nodup_flatMap.2 ⟨fun p hp => ?_, ?_⟩, fun z => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      simp
    · exact List.pairwise_ofFn.2 fun i j hij => by
        simp [Function.onFun, Fin.ext_iff]; omega
    · simp only [C, List.mem_flatMap, List.mem_ofFn, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨p, ⟨i, rfl⟩, rfl | rfl⟩ <;> exact ⟨_, rfl⟩
      · rintro ⟨⟨i, j⟩, rfl⟩
        exact ⟨_, ⟨i, rfl⟩, by fin_cases j <;> simp⟩
  have hnames : ([d] ++ [c] ++ C.flatMap fun p => [p.1, p.2]).Nodup := by
    simp [c, d, hflat.1, hflat.2]
  have hcount : ∀ z, (squareWord ([d] ++ [c]) ++ commutatorWord C).countP (fun l => l.1 = z) ≤ 2 :=
    fun z => by
      rw [List.countP_append, countP_squareWord, countP_commutatorWord, ← mul_add,
        ← List.count_append]
      have := List.nodup_iff_count_le_one.1 hnames z
      omega
  obtain ⟨S', c', hperm, hrel⟩ := related_squareWord_commutatorWord [d] C c hcount
  have hklein : Related (commutatorWord C ++ [(c, true), (d, true), (c, false), (d, true)])
      (squareWord ([d] ++ [c]) ++ commutatorWord C) := by
    have h := related_square (P := commutatorWord C) (U := [(c, true)]) (X := [(c, false)])
      (Y := []) (x := d) true (fun l hl => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with (hl | rfl) | rfl
        · intro he
          have := fst_mem_of_mem (S := []) (List.mem_append.2 (Or.inr hl))
          simp [d, hflat.2, he] at this
        all_goals simp [c, d])
    refine Related.trans ?_ (related_rotate (commutatorWord C) (squareWord ([d] ++ [c])))
    simpa [squareWord, FreeGroup.invRev] using h
  obtain ⟨hcard, ⟨e⟩⟩ := nonempty_mulEquiv_squaresWord (hperm.nodup_iff.2 hnames) fun z => by
    rw [hperm.mem_iff]
    rcases z with q | j
    · simp [hflat.2]
    · fin_cases j <;> simp [c, d]
  obtain ⟨e'⟩ := (hklein.trans hrel).nonempty_mulEquiv
  have hword : FreeGroup.mk (commutatorWord C ++ [(c, true), (d, true), (c, false), (d, true)]) =
      nonorientableWord m := by
    rw [← mul_mk, mk_commutatorWord, nonorientableWord, orientableWord, map_list_prod]
    simp [C, List.map_ofFn, Function.comp_def, map_commutatorElement]
    rfl
  rw [hword] at e'
  have hlen : (S' ++ [c']).length = 2 * m + 2 := by
    rw [← hcard]
    simp [mul_comm]
  rw [hlen] at e
  exact ⟨(e'.trans e).symm⟩

end Canon.SurfaceWord
