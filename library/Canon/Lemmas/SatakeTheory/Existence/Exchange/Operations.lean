import Canon.Lemmas.SatakeTheory.Existence.Exchange.OrderedOperations
import Canon.Lemmas.SatakeTheory.Existence.OneLabelFunctor
import Mathlib.Data.Fintype.Perm

/-!
# Joining two steps over two labels, alone and next to a third

Two steps join over two labels in two orders, which agree when the labels are apart and are opposite
convolutions when the labels are brought together.  Exchanging the steps exchanges the orders and
the labels.  With a third step, joining the first with the convolution of the others in the order
first, second, third is attaching the third to a join of the first two; in the order second, first,
third it is also attaching the second to a join of the outer two; the other order of that join gives
the order second, third, first.

## Main definitions and results

* `SatakeTheory.swapSteps`, `SatakeTheory.swapLabels`, `SatakeTheory.swapSteps_joinSteps`: exchanges.
* `SatakeTheory.joinSteps_swap_mergeLabels`: the labels of the exchanged join brought together.
* `SatakeTheory.joinFirstTwo_attachLast`, `SatakeTheory.joinFirstTwo_swap_attachLast`,
  `SatakeTheory.joinOuterTwo_swap_attachFirst`: the three orders of three steps.
* `SatakeTheory.comp_positionMap_eq`: the parts of an operation on steps.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap all surjective_all joinFirst joinLast
  surjective_joinFirst surjective_joinLast)

noncomputable section

namespace SatakeTheory

variable {X Y Z : FactorisationOperad.{w}}

/-- An operation with at most one input over each output is ordered by any order. -/
theorem isOrderedBy_of_injective {f : X ⟶ Y}
    (h : ∀ a a' b, f.index a = some b → f.index a' = some b → a = a')
    (o : Fin X.index.card → ℕ) : IsOrderedBy f o := by
  refine fun b j a a' => ⟨fun h' => ?_, fun ⟨h₁, h₂, h₃⟩ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := f.meets_of_before b j a a' h'
    obtain rfl := h a a' b h₁.2.choose h₂.2.choose
    exact absurd h' (f.before_irrefl b j a)
  · obtain rfl := h a a' b h₁.2.choose h₂.2.choose
    exact absurd h₃ (lt_irrefl _)

/-- Convolution of steps is ordered by position. -/
theorem isOrderedBy_stepsMap {p q : ℕ} (f : Fin p →o Fin q) (hf : Function.Surjective f) :
    IsOrderedBy (stepsMap.{w} f hf) (fun a : Fin p => a.val) := by
  refine fun (b : Fin q) (j : Fin 1) (a a' : Fin p) => ⟨fun h => ?_, fun h => ?_⟩
  · exact ⟨((stepsMap.{w} f hf).meets_of_before b j a a' h).1,
      ((stepsMap.{w} f hf).meets_of_before b j a a' h).2, h.2.2⟩
  · exact ⟨Option.some_injective _ h.1.2.choose, Option.some_injective _ h.2.1.2.choose, h.2.2⟩

/-- A join of steps is ordered by its order. -/
theorem isOrderedBy_joinSteps (n : ℕ) (o : Equiv.Perm (Fin (n + 1))) :
    IsOrderedBy (joinSteps.{w} n o) (fun a : Fin (n + 1) => (o a).val) :=
  fun (b : Fin 1) j (a a' : Fin (n + 1)) => ⟨fun h =>
    ⟨((joinSteps.{w} n o).meets_of_before b j a a' h).1,
      ((joinSteps.{w} n o).meets_of_before b j a a' h).2, h⟩, fun h => h.2.2⟩

/-- The two steps of a pair exchanged. -/
def swapSteps : steps.{w} 2 ⟶ steps 2 :=
  ofOrder (fun a : Fin 2 => some (Equiv.swap (0 : Fin 2) 1 a)) (fun _ _ _ i => i)
    (fun a : Fin 2 => a.val) Fin.val_injective (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ _ _ => trivial)
    fun (b : Fin 2) j =>
      ⟨Equiv.swap (0 : Fin 2) 1 b, congrArg some (Equiv.swap_apply_self _ _ b), j, rfl⟩

theorem isOrderedBy_swapSteps (o : Fin 2 → ℕ) : IsOrderedBy swapSteps.{w} o :=
  isOrderedBy_of_injective (f := swapSteps.{w}) (fun _ _ _ h h' =>
    (Equiv.swap (0 : Fin 2) 1).injective
      ((Option.some_injective _ h).trans (Option.some_injective _ h').symm)) o

/-- **Brought together, the exchanged join is convolution of the exchanged steps.** -/
theorem joinSteps_swap_mergeLabels :
    joinSteps.{w} 1 (Equiv.swap 0 1) ≫ mergeLabels 1 = swapSteps ≫ convolveSteps 1 :=
  (isOrderedBy_joinSteps 1 (Equiv.swap 0 1)).comp_eq_comp_of_total
    (isOrderedBy_of_injective (fun a a' _ _ _ => Subsingleton.elim (α := Fin 1) a a') fun _ => 0)
    (isOrderedBy_swapSteps fun _ => 0) (isOrderedBy_stepsMap _ _)
    (fun a : Fin 2 => (Equiv.swap (0 : Fin 2) 1 a).val) (fun _ => (0 : Fin 1))
    (fun a : Fin 2 => Equiv.swap (0 : Fin 2) 1 a) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _)
    (show ∀ a a' : Fin 2, _ by decide) (show ∀ a a' : Fin 2, _ by decide)

/-- One label. -/
abbrev oneLabel : FactorisationColour.{w} := FactorisationColour.whole 0 true

/-- Two labels that may meet. -/
abbrev twoLabels : FactorisationColour.{w} := FactorisationColour.whole 1 true

/-- Two labels apart. -/
abbrev apartLabels : FactorisationColour.{w} := ⟨1, ⊥, true⟩

/-- Two positions with given colours. -/
abbrev couple (c d : FactorisationColour.{w}) : FactorisationOperad.{w} where
  index := FinPtd.of 2
  colour := (fun b => match b with | 0 => c | 1 => d : Fin 2 → FactorisationColour.{w})

/-- The first two of three steps joined in a given order, the third kept. -/
def joinFirstTwo (o : Equiv.Perm (Fin 2)) : steps.{w} 3 ⟶ couple twoLabels oneLabel :=
  ofOrder (fun a : Fin 3 => some (![0, 0, 1] a : Fin 2))
    (fun (a : Fin 3) b _ _ => Fin.ofNat _ (![0, 1, 0] a))
    (fun a : Fin 3 => ![(o 0).val, (o 1).val, 2] a) (by
      have h : ∀ o : Equiv.Perm (Fin 2), Function.Injective
        (fun a : Fin 3 => ![(o 0).val, (o 1).val, 2] a) := by decide
      exact h o) (fun _ => rfl)
    (fun b : Fin 2 => match b with | 0 => rfl | 1 => rfl) (fun _ _ _ _ _ _ => trivial)
    (fun b : Fin 2 => match b with
      | 0 => fun j : Fin 2 => match j with
        | 0 => ⟨(0 : Fin 3), rfl, (0 : Fin 1), rfl⟩
        | 1 => ⟨(1 : Fin 3), rfl, (0 : Fin 1), rfl⟩
      | 1 => fun j : Fin 1 => ⟨(2 : Fin 3), rfl, (0 : Fin 1), Subsingleton.elim (α := Fin 1) _ j⟩)

/-- The first and the last of three steps joined in a given order, the second kept before them. -/
def joinOuterTwo (o : Equiv.Perm (Fin 2)) : steps.{w} 3 ⟶ couple oneLabel twoLabels :=
  ofOrder (fun a : Fin 3 => some (![1, 0, 1] a : Fin 2))
    (fun (a : Fin 3) b _ _ => Fin.ofNat _ (![0, 0, 1] a))
    (fun a : Fin 3 => ![(o 0).val, 2, (o 1).val] a) (by
      have h : ∀ o : Equiv.Perm (Fin 2), Function.Injective
        (fun a : Fin 3 => ![(o 0).val, 2, (o 1).val] a) := by decide
      exact h o) (fun _ => rfl)
    (fun b : Fin 2 => match b with | 0 => rfl | 1 => rfl) (fun _ _ _ _ _ _ => trivial)
    (fun b : Fin 2 => match b with
      | 0 => fun j : Fin 1 => ⟨(1 : Fin 3), rfl, (0 : Fin 1), Subsingleton.elim (α := Fin 1) _ j⟩
      | 1 => fun j : Fin 2 => match j with
        | 0 => ⟨(0 : Fin 3), rfl, (0 : Fin 1), rfl⟩
        | 1 => ⟨(2 : Fin 3), rfl, (0 : Fin 1), rfl⟩)

/-- A step with one label attached after one with two, at its second label. -/
def attachLast : couple.{w} twoLabels oneLabel ⟶ single twoLabels :=
  ofOrder (fun _ : Fin 2 => some (0 : Fin 1))
    (fun (a : Fin 2) _ _ i => Fin.ofNat _ (![i.val, 1] a))
    (fun a : Fin 2 => a.val) Fin.val_injective
    (fun b : Fin 2 => match b with | 0 => rfl | 1 => rfl) (fun _ => rfl)
    (fun (a : Fin 2) _ _ => match a with
      | 0 => fun _ _ _ => trivial
      | 1 => fun _ _ _ => trivial)
    (fun _ j => ⟨(0 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) _ _), j,
      Fin.ofNat_val_eq_self (n := 2) j⟩)

/-- A step with one label attached before one with two, at its second label. -/
def attachFirst : couple.{w} oneLabel twoLabels ⟶ single twoLabels :=
  ofOrder (fun _ : Fin 2 => some (0 : Fin 1))
    (fun (a : Fin 2) _ _ i => Fin.ofNat _ (![1, i.val] a))
    (fun a : Fin 2 => a.val) Fin.val_injective
    (fun b : Fin 2 => match b with | 0 => rfl | 1 => rfl) (fun _ => rfl)
    (fun (a : Fin 2) _ _ => match a with
      | 0 => fun _ _ _ => trivial
      | 1 => fun _ _ _ => trivial)
    (fun _ j => ⟨(1 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) _ _), j,
      Fin.ofNat_val_eq_self (n := 2) j⟩)

/-- Joining the first two steps and attaching the third is joining the first with the
convolution of the others. -/
theorem joinFirstTwo_attachLast : joinFirstTwo.{w} (Equiv.refl _) ≫ attachLast =
    stepsMap joinLast surjective_joinLast ≫ joinSteps 1 (Equiv.refl _) :=
  (isOrderedBy_ofOrder _ _ _ _ _ _ _ _).comp_eq_comp_of_total
    (isOrderedBy_ofOrder _ _ _ _ _ _ _ _) (isOrderedBy_stepsMap _ _)
    (isOrderedBy_joinSteps 1 (Equiv.refl _)) (fun a : Fin 3 => a.val)
    (fun a : Fin 3 => (![0, 0, 1] a : Fin 2)) (fun a : Fin 3 => joinLast a)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun (a : Fin 3) _ _ _ _ => match a with | 0 => rfl | 1 => rfl | 2 => rfl)
    (show ∀ a a' : Fin 3, _ by decide) (show ∀ a a' : Fin 3, _ by decide)

/-- Joining the first two steps in the other order and attaching the third is joining the outer
steps and attaching the second before them. -/
theorem joinFirstTwo_swap_attachLast : joinFirstTwo.{w} (Equiv.swap 0 1) ≫ attachLast =
    joinOuterTwo (Equiv.refl _) ≫ attachFirst :=
  (isOrderedBy_ofOrder _ _ _ _ _ _ _ _).comp_eq_comp_of_total
    (isOrderedBy_ofOrder _ _ _ _ _ _ _ _) (isOrderedBy_ofOrder _ _ _ _ _ _ _ _)
    (isOrderedBy_ofOrder _ _ _ _ _ _ _ _) (fun a : Fin 3 => ![1, 0, 2] a)
    (fun a : Fin 3 => (![0, 0, 1] a : Fin 2)) (fun a : Fin 3 => (![1, 0, 1] a : Fin 2))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun (a : Fin 3) _ _ _ _ => match a with | 0 => rfl | 1 => rfl | 2 => rfl)
    (show ∀ a a' : Fin 3, _ by decide) (show ∀ a a' : Fin 3, _ by decide)

/-- Joining the outer steps in the other order and attaching the second before them is joining the
first with the convolution of the others in the other order. -/
theorem joinOuterTwo_swap_attachFirst : joinOuterTwo.{w} (Equiv.swap 0 1) ≫ attachFirst =
    stepsMap joinLast surjective_joinLast ≫ joinSteps 1 (Equiv.swap 0 1) :=
  (isOrderedBy_ofOrder _ _ _ _ _ _ _ _).comp_eq_comp_of_total
    (isOrderedBy_ofOrder _ _ _ _ _ _ _ _) (isOrderedBy_stepsMap _ _)
    (isOrderedBy_joinSteps 1 (Equiv.swap 0 1)) (fun a : Fin 3 => ![2, 0, 1] a)
    (fun a : Fin 3 => (![1, 0, 1] a : Fin 2)) (fun a : Fin 3 => joinLast a)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun (a : Fin 3) _ _ _ _ => match a with | 0 => rfl | 1 => rfl | 2 => rfl)
    (show ∀ a a' : Fin 3, _ by decide) (show ∀ a a' : Fin 3, _ by decide)

/-- The two labels of the first colour taken apart. -/
def separateFirst : couple.{w} twoLabels oneLabel ⟶ couple apartLabels oneLabel :=
  ofOrder (fun a : Fin 2 => some a) (fun (_ : Fin 2) _ _ i => Fin.ofNat _ i.val)
    (fun a : Fin 2 => a.val) Fin.val_injective
    (fun b : Fin 2 => match b with | 0 => rfl | 1 => rfl)
    (fun b : Fin 2 => match b with | 0 => rfl | 1 => rfl)
    (fun (a : Fin 2) _ _ => match a with
      | 0 => fun _ _ _ => trivial
      | 1 => fun _ _ _ => trivial)
    (fun b : Fin 2 => match b with
      | 0 => fun j : Fin 2 => ⟨(0 : Fin 2), rfl, j, Fin.ofNat_val_eq_self (n := 2) j⟩
      | 1 => fun j : Fin 1 => ⟨(1 : Fin 2), rfl, j, Fin.ofNat_val_eq_self (n := 1) j⟩)

/-- The two labels of the second colour taken apart. -/
def separateLast : couple.{w} oneLabel twoLabels ⟶ couple oneLabel apartLabels :=
  ofOrder (fun a : Fin 2 => some a) (fun (_ : Fin 2) _ _ i => Fin.ofNat _ i.val)
    (fun a : Fin 2 => a.val) Fin.val_injective
    (fun b : Fin 2 => match b with | 0 => rfl | 1 => rfl)
    (fun b : Fin 2 => match b with | 0 => rfl | 1 => rfl)
    (fun (a : Fin 2) _ _ => match a with
      | 0 => fun _ _ _ => trivial
      | 1 => fun _ _ _ => trivial)
    (fun b : Fin 2 => match b with
      | 0 => fun j : Fin 1 => ⟨(0 : Fin 2), rfl, j, Fin.ofNat_val_eq_self (n := 1) j⟩
      | 1 => fun j : Fin 2 => ⟨(1 : Fin 2), rfl, j, Fin.ofNat_val_eq_self (n := 2) j⟩)

/-- A step attached after one with two labels apart, at its second label. -/
def attachLastApart : couple.{w} apartLabels oneLabel ⟶ single apartLabels :=
  ofOrder (fun _ : Fin 2 => some (0 : Fin 1))
    (fun (a : Fin 2) _ _ i => Fin.ofNat _ (![i.val, 1] a))
    (fun a : Fin 2 => a.val) Fin.val_injective
    (fun b : Fin 2 => match b with | 0 => rfl | 1 => rfl) (fun _ => rfl)
    (fun (a : Fin 2) _ _ => match a with
      | 0 => fun (i i' : Fin 2) (h : Fin.ofNat 2 i.val = Fin.ofNat 2 i'.val) => by
          rw [Fin.ofNat_val_eq_self, Fin.ofNat_val_eq_self] at h
          exact h
      | 1 => fun _ _ _ => trivial)
    (fun _ j => ⟨(0 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) _ _), j,
      Fin.ofNat_val_eq_self (n := 2) j⟩)

/-- A step attached before one with two labels apart, at its second label. -/
def attachFirstApart : couple.{w} oneLabel apartLabels ⟶ single apartLabels :=
  ofOrder (fun _ : Fin 2 => some (0 : Fin 1))
    (fun (a : Fin 2) _ _ i => Fin.ofNat _ (![1, i.val] a))
    (fun a : Fin 2 => a.val) Fin.val_injective
    (fun b : Fin 2 => match b with | 0 => rfl | 1 => rfl) (fun _ => rfl)
    (fun (a : Fin 2) _ _ => match a with
      | 0 => fun _ _ _ => trivial
      | 1 => fun (i i' : Fin 2) (h : Fin.ofNat 2 i.val = Fin.ofNat 2 i'.val) => by
          rw [Fin.ofNat_val_eq_self, Fin.ofNat_val_eq_self] at h
          exact h)
    (fun _ j => ⟨(1 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) _ _), j,
      Fin.ofNat_val_eq_self (n := 2) j⟩)

/-- An operation with one input is ordered by any order. -/
theorem isOrderedBy_single {c : FactorisationColour.{w}} {Y : FactorisationOperad.{w}}
    (f : single c ⟶ Y) : IsOrderedBy f fun _ => 0 :=
  isOrderedBy_of_injective (fun a a' _ _ _ => Subsingleton.elim (α := Fin 1) a a') _

theorem attachLast_separateLabels :
    attachLast.{w} ≫ separateLabels 1 = separateFirst ≫ attachLastApart :=
  (isOrderedBy_ofOrder _ _ _ _ _ _ _ _).comp_eq_comp_of_total (isOrderedBy_single _)
    (isOrderedBy_ofOrder _ _ _ _ _ _ _ _) (isOrderedBy_ofOrder _ _ _ _ _ _ _ _)
    (fun a : Fin 2 => a.val) (fun _ => (0 : Fin 1)) (fun a => a)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun (a : Fin 2) _ _ _ => match a with
      | 0 => fun i : Fin 2 => match i with | 0 => rfl | 1 => rfl
      | 1 => fun _ => rfl)
    (show ∀ a a' : Fin 2, _ by decide) (show ∀ a a' : Fin 2, _ by decide)

theorem attachFirst_separateLabels :
    attachFirst.{w} ≫ separateLabels 1 = separateLast ≫ attachFirstApart :=
  (isOrderedBy_ofOrder _ _ _ _ _ _ _ _).comp_eq_comp_of_total (isOrderedBy_single _)
    (isOrderedBy_ofOrder _ _ _ _ _ _ _ _) (isOrderedBy_ofOrder _ _ _ _ _ _ _ _)
    (fun a : Fin 2 => a.val) (fun _ => (0 : Fin 1)) (fun a => a)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun (a : Fin 2) _ _ _ => match a with
      | 0 => fun _ => rfl
      | 1 => fun i : Fin 2 => match i with | 0 => rfl | 1 => rfl)
    (show ∀ a a' : Fin 2, _ by decide) (show ∀ a a' : Fin 2, _ by decide)

/-- The two labels of the first colour brought together. -/
def mergeFirst : couple.{w} twoLabels oneLabel ⟶ steps 2 :=
  ofOrder (fun a : Fin 2 => some a) (fun _ _ _ _ => (0 : Fin 1))
    (fun a : Fin 2 => a.val) Fin.val_injective
    (fun b : Fin 2 => match b with | 0 => rfl | 1 => rfl) (fun _ => rfl)
    (fun (a : Fin 2) _ _ => match a with
      | 0 => fun _ _ _ => trivial
      | 1 => fun _ _ _ => trivial)
    (fun (b : Fin 2) j => ⟨b, rfl, ⟨0, Nat.succ_pos _⟩, Subsingleton.elim (α := Fin 1) _ j⟩)

/-- The two labels of the second colour brought together. -/
def mergeLast : couple.{w} oneLabel twoLabels ⟶ steps 2 :=
  ofOrder (fun a : Fin 2 => some a) (fun _ _ _ _ => (0 : Fin 1))
    (fun a : Fin 2 => a.val) Fin.val_injective
    (fun b : Fin 2 => match b with | 0 => rfl | 1 => rfl) (fun _ => rfl)
    (fun (a : Fin 2) _ _ => match a with
      | 0 => fun _ _ _ => trivial
      | 1 => fun _ _ _ => trivial)
    (fun (b : Fin 2) j => ⟨b, rfl, ⟨0, Nat.succ_pos _⟩, Subsingleton.elim (α := Fin 1) _ j⟩)

theorem attachLast_mergeLabels :
    attachLast.{w} ≫ mergeLabels 1 = mergeFirst ≫ convolveSteps 1 :=
  (isOrderedBy_ofOrder _ _ _ _ _ _ _ _).comp_eq_comp_of_total (isOrderedBy_single _)
    (isOrderedBy_ofOrder _ _ _ _ _ _ _ _) (isOrderedBy_stepsMap _ _)
    (fun a : Fin 2 => a.val) (fun _ => (0 : Fin 1)) (fun a => a)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ => rfl)
    (show ∀ a a' : Fin 2, _ by decide) (show ∀ a a' : Fin 2, _ by decide)

theorem attachFirst_mergeLabels :
    attachFirst.{w} ≫ mergeLabels 1 = mergeLast ≫ convolveSteps 1 :=
  (isOrderedBy_ofOrder _ _ _ _ _ _ _ _).comp_eq_comp_of_total (isOrderedBy_single _)
    (isOrderedBy_ofOrder _ _ _ _ _ _ _ _) (isOrderedBy_stepsMap _ _)
    (fun a : Fin 2 => a.val) (fun _ => (0 : Fin 1)) (fun a => a)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ => rfl)
    (show ∀ a a' : Fin 2, _ by decide) (show ∀ a a' : Fin 2, _ by decide)

/-- Two labels that may meet, exchanged. -/
def swapLabels : single.{w} twoLabels ⟶ single twoLabels :=
  ofOrder (fun a => some a) (fun _ _ _ (i : Fin 2) => (Equiv.swap 0 1 i : Fin 2))
    (fun a : Fin 1 => a.val) Fin.val_injective (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ _ _ => trivial)
    (fun b (j : Fin 2) => ⟨b, rfl, (Equiv.swap 0 1 j : Fin 2), Equiv.swap_apply_self _ _ j⟩)

/-- Two labels apart, exchanged. -/
def swapLabelsApart : single.{w} apartLabels ⟶ single apartLabels :=
  ofOrder (fun a => some a) (fun _ _ _ (i : Fin 2) => (Equiv.swap 0 1 i : Fin 2))
    (fun a : Fin 1 => a.val) Fin.val_injective (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ _ => (Equiv.swap (0 : Fin 2) 1).injective.eq_iff.1)
    (fun b (j : Fin 2) => ⟨b, rfl, (Equiv.swap 0 1 j : Fin 2), Equiv.swap_apply_self _ _ j⟩)

theorem swapLabels_swapLabels : swapLabels.{w} ≫ swapLabels = 𝟙 (single twoLabels) :=
  (show swapLabels ≫ swapLabels = 𝟙 (single twoLabels) ≫ 𝟙 (single twoLabels) from
    (isOrderedBy_single _).comp_eq_comp_of_total (isOrderedBy_single _) (isOrderedBy_single _)
      (isOrderedBy_single _) (fun _ => 0) (fun a => a) (fun a => a) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ _ _ (i : Fin 2) => match i with | 0 => rfl | 1 => rfl) (by simp)
      (by simp)).trans (Category.comp_id _)

/-- Exchanging the steps of a join is exchanging its order and its labels. -/
theorem swapSteps_joinSteps (o : Equiv.Perm (Fin 2)) :
    swapSteps.{w} ≫ joinSteps 1 o ≫ swapLabels = joinSteps 1 ((Equiv.swap 0 1).trans o) := by
  have key : swapSteps.{w} ≫ joinSteps 1 o = joinSteps 1 ((Equiv.swap 0 1).trans o) ≫ swapLabels :=
    (isOrderedBy_swapSteps fun _ => 0).comp_eq_comp_of_total (isOrderedBy_joinSteps 1 o)
      (isOrderedBy_joinSteps 1 _) (isOrderedBy_single _)
      (fun a : Fin 2 => (o (Equiv.swap 0 1 a)).val) (fun a : Fin 2 => Equiv.swap (0 : Fin 2) 1 a)
      (fun _ => (0 : Fin 1)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ => rfl)
      (by
        have h : ∀ (o : Equiv.Perm (Fin 2)) (a a' : Fin 2), (o (Equiv.swap 0 1 a)).val <
          (o (Equiv.swap 0 1 a')).val ↔ (o (Equiv.swap 0 1 a)).val < (o (Equiv.swap 0 1 a')).val ∨
            (Equiv.swap 0 1 a).val = (Equiv.swap 0 1 a').val ∧ 0 < 0 := by decide
        exact h o)
      (by
        have h : ∀ (o : Equiv.Perm (Fin 2)) (a a' : Fin 2), (o (Equiv.swap 0 1 a)).val <
          (o (Equiv.swap 0 1 a')).val ↔ 0 < 0 ∨ (0 : Fin 1).val = (0 : Fin 1).val ∧
            (((Equiv.swap 0 1).trans o) a).val < (((Equiv.swap 0 1).trans o) a').val := by decide
        exact h o)
  rw [← Category.assoc, key, Category.assoc, swapLabels_swapLabels, Category.comp_id]

theorem swapLabels_mergeLabels : swapLabels.{w} ≫ mergeLabels 1 = mergeLabels 1 :=
  (show _ = mergeLabels 1 ≫ 𝟙 (steps 1) from (isOrderedBy_single _).comp_eq_comp_of_total
    (isOrderedBy_single _) (isOrderedBy_single _) (isOrderedBy_single _) (fun _ => 0) (fun a => a)
    (fun a => a) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ => rfl)
    (by simp) (by simp)).trans (Category.comp_id _)

theorem swapLabels_separateLabels :
    swapLabels.{w} ≫ separateLabels 1 = separateLabels 1 ≫ swapLabelsApart :=
  (isOrderedBy_single _).comp_eq_comp_of_total (isOrderedBy_single _) (isOrderedBy_single _)
    (isOrderedBy_single _) (fun _ => 0) (fun a => a) (fun a => a) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ => rfl) (by simp) (by simp)

/-- Operations with at most one input over each output are equal when their positions and labels
are. -/
theorem hom_ext_of_injective {f g : X ⟶ Y}
    (hf : ∀ a a' b, f.index a = some b → f.index a' = some b → a = a')
    (hi : ∀ a b, f.index a = some b ↔ g.index a = some b)
    (hl : ∀ a b h h' i, f.label a b h i = g.label a b h' i) : f = g :=
  hom_ext_of_meets (fun a => Option.ext fun b => hi a b) hl
    (isOrderedBy_of_injective hf fun _ => 0) (isOrderedBy_of_injective (fun a a' b h h' =>
      hf a a' b ((hi a b).2 h) ((hi a' b).2 h')) fun _ => 0) fun _ _ _ _ _ => Iff.rfl

/-- The position of a selected step. -/
theorem index_selectSteps {p q : ℕ} (g : Fin q ↪ Fin p) {a : Fin p} {b : Fin q} :
    (selectSteps.{w} g).index a = some b ↔ g b = a := by
  change (if h : ∃ b, g b = a then some h.choose else none) = some b ↔ g b = a
  split_ifs with h
  · exact ⟨fun e => Option.some_injective _ e ▸ h.choose_spec,
      fun e => congrArg some (g.injective (h.choose_spec.trans e.symm))⟩
  · exact iff_of_false (fun e => nomatch e) fun e => h ⟨b, e⟩

/-- The parts of a selection of steps. -/
theorem selectSteps_positionMap {p q : ℕ} (g : Fin q ↪ Fin p) (b : Fin q) :
    selectSteps.{w} g ≫ positionMap (steps q) b = positionMap (steps p) (g b) := by
  have key : ∀ (a : Fin p) (c : Fin 1),
      (selectSteps.{w} g ≫ positionMap (steps q) b).index a = some c ↔ a = g b := fun a c => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨b', hb', hc⟩ := exists_of_comp_eq_some h
      exact index_positionMap.1 hc ▸ ((index_selectSteps g).1 hb').symm
    · exact comp_eq_some ((index_selectSteps g).2 h.symm) (index_positionMap.2 rfl)
  exact hom_ext_of_injective (fun a a' c h h' => ((key a c).1 h).trans ((key a' c).1 h').symm)
    (fun a c => (key a c).trans index_positionMap.symm)
    fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

/-- A selection of one step. -/
theorem selectSteps_eq_positionMap {p : ℕ} (g : Fin 1 ↪ Fin p) :
    selectSteps.{w} g = positionMap (steps p) (g 0) :=
  hom_ext_of_injective (fun a a' b h h' =>
      ((index_selectSteps.{w} g).1 h).symm.trans ((index_selectSteps.{w} g).1 h'))
    (fun a (b : Fin 1) => (index_selectSteps.{w} g).trans
      (Iff.trans (by rw [Subsingleton.elim b 0, eq_comm]) index_positionMap.symm))
    fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

theorem index_comp_positionMap {f : X ⟶ Y} {a : Fin X.index.card} {b : Fin Y.index.card}
    {c : Fin 1} : (f ≫ positionMap Y b).index a = some c ↔ f.index a = some b := by
  refine ⟨fun h => ?_, fun h => comp_eq_some h (index_positionMap.2 rfl)⟩
  obtain ⟨b', hb', hc⟩ := exists_of_comp_eq_some h
  exact index_positionMap.1 hc ▸ hb'

/-- A part of an operation on steps is an operation on some of the steps. -/
theorem comp_positionMap_eq {p m : ℕ} {f : steps.{w} p ⟶ Y} {b : Fin Y.index.card}
    {o : Fin p → ℕ} (hf : IsOrderedBy f o) (g : Fin m ↪ Fin p)
    {h : steps.{w} m ⟶ single (Y.colour b)} {o' : Fin m → ℕ} (hh : IsOrderedBy h o')
    (hi : ∀ a, f.index a = some b ↔ ∃ i, g i = a) (hi' : ∀ i, h.index i = some (0 : Fin 1))
    (hl : ∀ i e e' l, f.label (g i) b e l = h.label i (0 : Fin 1) e' l)
    (ho : ∀ i i', o (g i) < o (g i') ↔ o' i < o' i') :
    f ≫ positionMap Y b = selectSteps g ≫ h := by
  have hs : IsOrderedBy (selectSteps.{w} g) fun _ => 0 := isOrderedBy_of_injective
    (fun a a' b h h' =>
      ((index_selectSteps.{w} g).1 h).symm.trans ((index_selectSteps.{w} g).1 h')) _
  refine hom_ext_of_meets (fun a => Option.ext fun c => ?_) (fun a c e e' l => ?_)
    (hf.before_comp_iff (isOrderedBy_of_injective (fun a a' c h h' =>
      (index_positionMap.1 h).trans (index_positionMap.1 h').symm) fun _ => 0))
    (hs.before_comp_iff hh) fun a a' c e e' => ?_
  · refine (index_comp_positionMap.trans (hi a)).trans ⟨fun ⟨i, e⟩ => ?_, fun e => ?_⟩
    · exact comp_eq_some ((index_selectSteps.{w} g).2 e)
        ((hi' i).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _)))
    · exact (exists_of_comp_eq_some e).imp fun i e => (index_selectSteps.{w} g).1 e.1
  · obtain ⟨i, ei, ec⟩ := exists_of_comp_eq_some e'
    obtain rfl := (index_selectSteps.{w} g).1 ei
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (compLabel_eq f (positionMap Y b) (index_comp_positionMap.1 e)
      (index_positionMap.2 rfl) l).trans ((hl i _ ec l).trans
        (compLabel_eq (selectSteps g) h ei ec l).symm)
  · obtain ⟨i, rfl⟩ := (hi a).1 (index_comp_positionMap.1 e)
    obtain ⟨i', rfl⟩ := (hi a').1 (index_comp_positionMap.1 e')
    constructor
    · rintro ⟨b', b'', -, -, h | h⟩
      · exact absurd h (lt_irrefl _)
      · exact ⟨i, i', (index_selectSteps.{w} g).2 rfl, (index_selectSteps.{w} g).2 rfl,
          Or.inl ((ho i i').1 h.2)⟩
    · rintro ⟨k, k', hk, hk', h | h⟩
      · obtain rfl := g.injective ((index_selectSteps.{w} g).1 hk)
        obtain rfl := g.injective ((index_selectSteps.{w} g).1 hk')
        exact ⟨b, b, index_comp_positionMap.1 e, index_comp_positionMap.1 e',
          Or.inr ⟨rfl, (ho _ _).2 h⟩⟩
      · exact absurd h.2 (lt_irrefl _)

/-- A part of an operation that has only one input. -/
theorem comp_positionMap_eq_of_injective {f : X ⟶ Y} {b : Fin Y.index.card}
    {g : X ⟶ single (Y.colour b)} (h : ∀ a a', f.index a = some b → f.index a' = some b → a = a')
    (hi : ∀ a, f.index a = some b ↔ g.index a = some (0 : Fin 1))
    (hl : ∀ a e e' l, f.label a b e l = g.label a (0 : Fin 1) e' l) : f ≫ positionMap Y b = g := by
  refine hom_ext_of_injective (fun a a' c e e' => h a a' (index_comp_positionMap.1 e)
    (index_comp_positionMap.1 e')) (fun a c => ?_) fun a c e e' l => ?_
  · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact index_comp_positionMap.trans (hi a)
  · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (compLabel_eq f (positionMap Y b) (index_comp_positionMap.1 e)
      (index_positionMap.2 rfl) l).trans (hl a _ e' l)

theorem joinFirstTwo_positionMap_zero (o : Equiv.Perm (Fin 2)) :
    joinFirstTwo.{w} o ≫ positionMap (couple twoLabels oneLabel) (0 : Fin 2) =
      firstSteps 2 ≫ joinSteps 1 o :=
  comp_positionMap_eq (isOrderedBy_ofOrder _ _ _ _ _ _ _ _) _ (isOrderedBy_joinSteps 1 o)
    (show ∀ a : Fin 3, some (![0, 0, 1] a : Fin 2) = some 0 ↔ ∃ i : Fin 2, i.castSucc = a by decide)
    (fun _ => rfl) (fun (i : Fin 2) _ _ _ => match i with | 0 => rfl | 1 => rfl)
    (by
      have h : ∀ (o : Equiv.Perm (Fin 2)) (i i' : Fin 2),
        ![(o 0).val, (o 1).val, 2] i.castSucc < ![(o 0).val, (o 1).val, 2] i'.castSucc ↔
          (o i).val < (o i').val := by decide
      exact h o)

theorem joinFirstTwo_positionMap_one (o : Equiv.Perm (Fin 2)) :
    joinFirstTwo.{w} o ≫ positionMap (couple twoLabels oneLabel) (1 : Fin 2) =
      positionMap (steps 3) (2 : Fin 3) :=
  comp_positionMap_eq_of_injective
    (show ∀ a a' : Fin 3, some (![0, 0, 1] a : Fin 2) = some 1 → some (![0, 0, 1] a' : Fin 2) =
      some 1 → a = a' by decide)
    (fun a => (show ∀ a : Fin 3, some (![0, 0, 1] a : Fin 2) = some 1 ↔ a = 2 by decide) a |>.trans
      index_positionMap.symm)
    fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

/-- The first and the last of three steps. -/
abbrev outerSteps : steps.{w} 3 ⟶ steps 2 := selectSteps (Fin.succAboveEmb 1)

theorem joinOuterTwo_positionMap_zero (o : Equiv.Perm (Fin 2)) :
    joinOuterTwo.{w} o ≫ positionMap (couple oneLabel twoLabels) (0 : Fin 2) =
      positionMap (steps 3) (1 : Fin 3) :=
  comp_positionMap_eq_of_injective
    (show ∀ a a' : Fin 3, some (![1, 0, 1] a : Fin 2) = some 0 → some (![1, 0, 1] a' : Fin 2) =
      some 0 → a = a' by decide)
    (fun a => (show ∀ a : Fin 3, some (![1, 0, 1] a : Fin 2) = some 0 ↔ a = 1 by decide) a |>.trans
      index_positionMap.symm)
    fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

theorem joinOuterTwo_positionMap_one (o : Equiv.Perm (Fin 2)) :
    joinOuterTwo.{w} o ≫ positionMap (couple oneLabel twoLabels) (1 : Fin 2) =
      outerSteps ≫ joinSteps 1 o :=
  comp_positionMap_eq (isOrderedBy_ofOrder _ _ _ _ _ _ _ _) _ (isOrderedBy_joinSteps 1 o)
    (show ∀ a : Fin 3, some (![1, 0, 1] a : Fin 2) = some 1 ↔
      ∃ i : Fin 2, Fin.succAboveEmb 1 i = a by decide)
    (fun _ => rfl) (fun (i : Fin 2) _ _ _ => match i with | 0 => rfl | 1 => rfl)
    (by
      have h : ∀ (o : Equiv.Perm (Fin 2)) (i i' : Fin 2),
        ![(o 0).val, 2, (o 1).val] (Fin.succAboveEmb 1 i) <
          ![(o 0).val, 2, (o 1).val] (Fin.succAboveEmb 1 i') ↔ (o i).val < (o i').val := by decide
      exact h o)

theorem joinFirst_positionMap_zero :
    stepsMap.{w} joinFirst surjective_joinFirst ≫ positionMap (steps 2) (0 : Fin 2) =
      firstSteps 2 ≫ convolveSteps 1 :=
  comp_positionMap_eq (isOrderedBy_stepsMap _ _) _ (isOrderedBy_stepsMap _ _)
    (show ∀ a : Fin 3, some (joinFirst a) = some 0 ↔ ∃ i : Fin 2, i.castSucc = a by decide)
    (fun _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => Iff.rfl

theorem joinFirst_positionMap_one :
    stepsMap.{w} joinFirst surjective_joinFirst ≫ positionMap (steps 2) (1 : Fin 2) =
      positionMap (steps 3) (2 : Fin 3) :=
  comp_positionMap_eq_of_injective
    (show ∀ a a' : Fin 3, some (joinFirst a) = some 1 → some (joinFirst a') = some 1 → a = a' by
      decide)
    (fun a => (show ∀ a : Fin 3, some (joinFirst a) = some 1 ↔ a = 2 by decide) a |>.trans
      index_positionMap.symm)
    fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

theorem joinLast_positionMap_zero :
    stepsMap.{w} joinLast surjective_joinLast ≫ positionMap (steps 2) (0 : Fin 2) =
      positionMap (steps 3) (0 : Fin 3) :=
  comp_positionMap_eq_of_injective
    (show ∀ a a' : Fin 3, some (joinLast a) = some 0 → some (joinLast a') = some 0 → a = a' by
      decide)
    (fun a => (show ∀ a : Fin 3, some (joinLast a) = some 0 ↔ a = 0 by decide) a |>.trans
      index_positionMap.symm)
    fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

theorem joinLast_positionMap_one :
    stepsMap.{w} joinLast surjective_joinLast ≫ positionMap (steps 2) (1 : Fin 2) =
      lastSteps 2 ≫ convolveSteps 1 :=
  comp_positionMap_eq (isOrderedBy_stepsMap _ _) _ (isOrderedBy_stepsMap _ _)
    (show ∀ a : Fin 3, some (joinLast a) = some 1 ↔ ∃ i : Fin 2, i.succ = a by decide)
    (fun _ => rfl) (fun _ _ _ _ => rfl)
    (show ∀ i i' : Fin 2, i.succ.val < i'.succ.val ↔ i.val < i'.val by decide)

theorem swapSteps_positionMap (b : Fin 2) :
    swapSteps.{w} ≫ positionMap (steps 2) b = positionMap (steps 2) (Equiv.swap (0 : Fin 2) 1 b) :=
  comp_positionMap_eq_of_injective (fun _ _ h h' => (Equiv.swap (0 : Fin 2) 1).injective
      ((Option.some_injective _ h).trans (Option.some_injective _ h').symm))
    (fun a => (show ∀ a b : Fin 2, some (Equiv.swap (0 : Fin 2) 1 a) = some b ↔
      a = Equiv.swap (0 : Fin 2) 1 b by decide) a b |>.trans index_positionMap.symm)
    fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

/-- A part of a change of labels is the change of labels of a part. -/
theorem positionMap_of_index_eq {c c' : Fin 2 → FactorisationColour.{w}}
    {f : (⟨FinPtd.of 2, c⟩ : FactorisationOperad) ⟶ ⟨FinPtd.of 2, c'⟩}
    (hf : ∀ a : Fin 2, f.index a = some a) (b : Fin 2) {g : single (c b) ⟶ single (c' b)}
    (hg : g.index (0 : Fin 1) = some (0 : Fin 1))
    (hl : ∀ l, f.label b b (hf b) l = g.label (0 : Fin 1) (0 : Fin 1) hg l) :
    f ≫ positionMap ⟨FinPtd.of 2, c'⟩ b = positionMap ⟨FinPtd.of 2, c⟩ b ≫ g := by
  have key : ∀ a : Fin 2, f.index a = some b ↔ a = b := fun a => by rw [hf a, Option.some_inj]
  refine comp_positionMap_eq_of_injective
    (fun a a' h h' => ((key a).1 h).trans ((key a').1 h').symm)
    (fun a => (key a).trans ⟨fun h => comp_eq_some (index_positionMap.2 h) hg, fun h =>
      have ⟨e, h', _⟩ := exists_of_comp_eq_some h
      index_positionMap.1 h'⟩) fun a e e' l => ?_
  obtain rfl := (key a).1 e
  exact (hl l).trans
    (compLabel_eq (positionMap ⟨FinPtd.of 2, c⟩ a) g (index_positionMap.2 rfl) hg l).symm

theorem separateFirst_positionMap_zero :
    separateFirst.{w} ≫ positionMap (couple apartLabels oneLabel) (0 : Fin 2) =
      positionMap (couple twoLabels oneLabel) (0 : Fin 2) ≫ separateLabels 1 :=
  positionMap_of_index_eq (fun _ => rfl) 0 rfl fun i : Fin 2 => Fin.ofNat_val_eq_self i

theorem separateFirst_positionMap_one :
    separateFirst.{w} ≫ positionMap (couple apartLabels oneLabel) (1 : Fin 2) =
      positionMap (couple twoLabels oneLabel) (1 : Fin 2) :=
  comp_positionMap_eq_of_injective
    (fun _ _ h h' => (Option.some_injective _ h).trans (Option.some_injective _ h').symm)
    (fun _ => Option.some_inj.trans index_positionMap.symm)
    fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

theorem separateLast_positionMap_zero :
    separateLast.{w} ≫ positionMap (couple oneLabel apartLabels) (0 : Fin 2) =
      positionMap (couple oneLabel twoLabels) (0 : Fin 2) :=
  comp_positionMap_eq_of_injective
    (fun _ _ h h' => (Option.some_injective _ h).trans (Option.some_injective _ h').symm)
    (fun _ => Option.some_inj.trans index_positionMap.symm)
    fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

theorem separateLast_positionMap_one :
    separateLast.{w} ≫ positionMap (couple oneLabel apartLabels) (1 : Fin 2) =
      positionMap (couple oneLabel twoLabels) (1 : Fin 2) ≫ separateLabels 1 :=
  positionMap_of_index_eq (fun _ => rfl) 1 rfl fun i : Fin 2 => Fin.ofNat_val_eq_self i

theorem mergeFirst_positionMap_zero :
    mergeFirst.{w} ≫ positionMap (steps 2) (0 : Fin 2) =
      positionMap (couple twoLabels oneLabel) (0 : Fin 2) ≫ mergeLabels 1 :=
  positionMap_of_index_eq (fun _ => rfl) 0 rfl fun _ => rfl

theorem mergeFirst_positionMap_one :
    mergeFirst.{w} ≫ positionMap (steps 2) (1 : Fin 2) =
      positionMap (couple twoLabels oneLabel) (1 : Fin 2) :=
  comp_positionMap_eq_of_injective
    (fun _ _ h h' => (Option.some_injective _ h).trans (Option.some_injective _ h').symm)
    (fun _ => Option.some_inj.trans index_positionMap.symm)
    fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

theorem mergeLast_positionMap_zero :
    mergeLast.{w} ≫ positionMap (steps 2) (0 : Fin 2) =
      positionMap (couple oneLabel twoLabels) (0 : Fin 2) :=
  comp_positionMap_eq_of_injective
    (fun _ _ h h' => (Option.some_injective _ h).trans (Option.some_injective _ h').symm)
    (fun _ => Option.some_inj.trans index_positionMap.symm)
    fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

theorem mergeLast_positionMap_one :
    mergeLast.{w} ≫ positionMap (steps 2) (1 : Fin 2) =
      positionMap (couple oneLabel twoLabels) (1 : Fin 2) ≫ mergeLabels 1 :=
  positionMap_of_index_eq (fun _ => rfl) 1 rfl fun _ => rfl

end SatakeTheory
