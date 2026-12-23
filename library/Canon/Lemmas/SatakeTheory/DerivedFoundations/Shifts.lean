import Canon.Lemmas.FoundationalLemmas.SuspensionSquare.ShiftEquivalence
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects

/-!
# Shifts in a stable infinity-category

Shifts add up, exist for every integer, and are computed by any pair of shift functors: the `m`-th
shift by the `m`-th power of suspension and the `-m`-th shift by the `m`-th power of the loop
functor.  Suspension is left adjoint to loops on the homotopy category.

See more: Lurie, *Higher algebra*, Section 1.1.2.

## Main results

* `SatakeTheory.DerivedFoundations.isShift_add`
* `SatakeTheory.DerivedFoundations.exists_isShift`
* `SatakeTheory.DerivedFoundations.isShift_iterate_suspension`,
  `SatakeTheory.DerivedFoundations.isShift_iterate_loop`
* `SatakeTheory.DerivedFoundations.nonempty_adjunction_suspension_loop`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

noncomputable section

namespace SatakeTheory.DerivedFoundations

variable {C : SSet.{u}}

/-- **Shifts add up**: `x[m][n] = x[m + n]` for all integers. -/
theorem isShift_add (hC : IsStableCategory C) {m n : ℤ} {x y z : C _⦋0⦌} (h : IsShift C m x y)
    (h' : IsShift C n y z) : IsShift C (m + n) x z := by
  let := suspensionHasShift hC
  obtain ⟨a⟩ := (isShift_iff (suspensionShiftIso hC) hC m x y).1 h
  obtain ⟨a'⟩ := (isShift_iff (suspensionShiftIso hC) hC n y z).1 h'
  exact (isShift_iff (suspensionShiftIso hC) hC (m + n) x z).2
    ⟨(shiftFunctorAdd _ m n).app _ ≪≫ (shiftFunctor _ n).mapIso a ≪≫ a'⟩

/-- Every object has a shift by every integer, unique up to isomorphism in the homotopy
category. -/
theorem exists_isShift (hC : IsStableCategory C) (n : ℤ) (x : C _⦋0⦌) :
    ∃ y, ∀ y', IsShift C n x y' ↔ Nonempty (hoObj y ≅ hoObj y') := by
  let := suspensionHasShift hC
  have hφ := fun y => isShift_iff (suspensionShiftIso hC) hC n x y
  obtain ⟨y, hy⟩ : ∃ y : C _⦋0⦌, hoObj y = (hoObj x)⟦n⟧ := ⟨_, rfl⟩
  refine ⟨y, fun y' => (hφ y').trans ?_⟩
  rw [hy]

variable {S L : C ⟶ C}

/-- The `m`-th shift is the `m`-th power of suspension. -/
theorem isShift_iterate_suspension (h : AreShiftFunctors C S L) (m : ℕ) (x : C _⦋0⦌) :
    IsShift C m x ((S.app _)^[m] x) := by
  change IsIteratedSuspension C m x _
  induction m generalizing x with
  | zero => exact ⟨Iso.refl _⟩
  | succ m ih => exact ⟨S.app _ x, isSuspension_app_of_areShiftFunctors h x, ih _⟩

/-- **The `-m`-th shift is the `m`-th power of the loop functor.** -/
theorem isShift_iterate_loop (hC : IsStableCategory C) (h : AreShiftFunctors C S L) (m : ℕ)
    (x : C _⦋0⦌) : IsShift C (-m) x ((L.app _)^[m] x) := by
  have key : IsIteratedSuspension C m ((L.app _)^[m] x) x := by
    induction m with
    | zero => exact ⟨Iso.refl _⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨_, isSuspension_app_loop_of_areShiftFunctors hC h _, ih⟩
  simpa using IsShift.neg hC (n := m) key

/-- **Suspension is left adjoint to loops** on the homotopy category. -/
theorem nonempty_adjunction_suspension_loop (hC : IsStableCategory C)
    (h : AreShiftFunctors C S L) :
    Nonempty ((hoFunctor.map S).toFunctor ⊣ (hoFunctor.map L).toFunctor) := by
  have := hC.quasicategory
  obtain ⟨η⟩ := (FoundationalLemmas.SuspensionSquare.areNaturallyEquivalent_suspension_loop hC
    h).nonempty_iso_hoFunctor
  obtain ⟨ε⟩ := (FoundationalLemmas.SuspensionSquare.areNaturallyEquivalent_loop_suspension hC
    h).nonempty_iso_hoFunctor
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at η ε
  exact ⟨(CategoryTheory.Equivalence.mk _ _ η.symm ε).toAdjunction⟩

end SatakeTheory.DerivedFoundations
