import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Fin.Basic

open CategoryTheory

namespace PrefiberedNotFibered

/-- The object map on subsets of `Fin 2`: `∅ ↦ 0`, `{1} ↦ 0`, `{0} ↦ 1`, `{0, 1} ↦ 2`.
See more: none printed; the library's own model (B.5).
Catalogue: none; auxiliary to qt-def-fibered-category. -/
def proj (s : Finset (Fin 2)) : Fin 3 :=
  if 0 ∉ s then 0 else if 1 ∉ s then 1 else 2

/-- `proj` is monotone for inclusion.
See more: none printed; the library's own model (B.5).
Catalogue: none; auxiliary to qt-def-fibered-category. -/
theorem proj_mono : Monotone proj := by
  have key : ∀ s t : Finset (Fin 2), s ≤ t → proj s ≤ proj t := by decide
  exact fun s t h => key s t h

/-- The functor of posets from the subsets of `Fin 2` to `Fin 3` given by `proj`.
See more: none printed; the library's own model (B.5).
Catalogue: none; auxiliary to qt-def-fibered-category. -/
abbrev projFunctor : Finset (Fin 2) ⥤ Fin 3 := proj_mono.functor

/-- An arrow `a ⟶ b` over `f : R ⟶ S` is cartesian in the weak sense when `a` lies over `R`, `b`
over `S`, and every object over `R` below `b` lies below `a`.
See more: none printed; the library's own model.
Catalogue: none; auxiliary to qt-def-fibered-category. -/
theorem isCartesian_of {R S : Fin 3} {a b : Finset (Fin 2)} (f : R ⟶ S) (φ : a ⟶ b)
    (ha : proj a = R) (hb : proj b = S) (H : ∀ a', proj a' = R → a' ≤ b → a' ≤ a) :
    projFunctor.IsCartesian f φ := by
  have : projFunctor.IsHomLift f φ := IsHomLift.of_fac _ _ _ ha hb (Subsingleton.elim _ _)
  refine ⟨fun {a'} φ' _ => ?_⟩
  have ha' : proj a' = R := IsHomLift.domain_eq projFunctor f φ'
  exact ⟨homOfLE (H a' ha' (leOfHom φ')),
    ⟨IsHomLift.of_fac _ _ _ ha' ha (Subsingleton.elim _ _), Subsingleton.elim _ _⟩,
    fun _ _ => Subsingleton.elim _ _⟩

/-- `projFunctor` is prefibered: below each object, over each lower base object, there is a
largest object over it.
See more: none printed; the library's own model (B.5).
Catalogue: none; auxiliary to qt-def-fibered-category. -/
theorem isPreFibered : projFunctor.IsPreFibered := by
  have key : ∀ (a : Finset (Fin 2)) (R : Fin 3), R ≤ proj a →
      ∃ b, b ≤ a ∧ proj b = R ∧ ∀ a', proj a' = R → a' ≤ a → a' ≤ b := by
    decide
  refine ⟨fun {a} {R} f => ?_⟩
  obtain ⟨b, hba, hb, H⟩ := key a R (leOfHom f)
  exact ⟨b, homOfLE hba, isCartesian_of f (homOfLE hba) hb rfl H⟩

/-- No subset over `1` contains `{1}`.
See more: none printed; the library's own model; B.5.
Catalogue: none; auxiliary to qt-def-fibered-category. -/
theorem not_le_of_proj_eq_one (ξ : Finset (Fin 2)) (hξ : proj ξ = 1) : ¬ ({1} ≤ ξ) := by
  revert ξ
  decide

end PrefiberedNotFibered
