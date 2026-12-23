import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.Lemmas.SSet.HomSpaceNerveCat
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Initial, terminal and zero vertices of the nerve of a category

In the nerve of a category `D`, the vertex of an object `x` is initial (`SSet.IsHomInitial`:
every mapping space out of it is contractible) exactly when `x` is an initial object of `D`, it
is terminal (`SSet.IsHomTerminal`) exactly when `x` is a terminal object, and it is a zero
vertex (`SSet.IsZeroVertex`) exactly when `x` is a zero object. Nerves of preorders have zero
vertices only when all their elements are equivalent; nerves of categories such as abelian groups
give pointed examples with non-zero objects.

## Main results

* `SSet.isHomInitial_nerve_iff_isInitial`, `SSet.isHomTerminal_nerve_iff_isTerminal`, `SSet.isZeroVertex_nerve_iff_isZero`.
-/

universe v u

namespace SSet

open CategoryTheory Limits Simplicial

variable {D : Type u} [Category.{v} D]

/-- The vertex of `x` in the nerve of `D` is initial exactly when `x` is an initial object. -/
theorem isHomInitial_nerve_iff_isInitial (x : D) :
    IsHomInitial (nerve D) (nerveEquiv.symm x) ↔ Nonempty (IsInitial x) := by
  constructor
  · intro h
    have hu : ∀ y : D, Nonempty (Unique (x ⟶ y)) := fun y =>
      (trivialFibrations_toUnit_homSpace_nerve_iff_unique x y).1 (h (nerveEquiv.symm y))
    exact ⟨IsInitial.ofUniqueHom (fun y => (hu y).some.default)
      (fun y f => (hu y).some.uniq f)⟩
  · rintro ⟨hx⟩ w
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective w
    exact (trivialFibrations_toUnit_homSpace_nerve_iff_unique x y).2
      ⟨⟨⟨hx.to y⟩, fun _ => hx.hom_ext _ _⟩⟩

/-- The vertex of `x` in the nerve of `D` is terminal exactly when `x` is a terminal object. -/
theorem isHomTerminal_nerve_iff_isTerminal (x : D) :
    IsHomTerminal (nerve D) (nerveEquiv.symm x) ↔ Nonempty (IsTerminal x) := by
  constructor
  · intro h
    have hu : ∀ y : D, Nonempty (Unique (y ⟶ x)) := fun y =>
      (trivialFibrations_toUnit_homSpace_nerve_iff_unique y x).1 (h (nerveEquiv.symm y))
    exact ⟨IsTerminal.ofUniqueHom (fun y => (hu y).some.default)
      (fun y f => (hu y).some.uniq f)⟩
  · rintro ⟨hx⟩ w
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective w
    exact (trivialFibrations_toUnit_homSpace_nerve_iff_unique y x).2
      ⟨⟨⟨hx.from y⟩, fun _ => hx.hom_ext _ _⟩⟩

/-- The vertex of `x` in the nerve of `D` is a zero vertex exactly when `x` is a zero object. -/
theorem isZeroVertex_nerve_iff_isZero (x : D) :
    IsZeroVertex (nerve D) (nerveEquiv.symm x) ↔ IsZero x := by
  unfold IsZeroVertex
  rw [isHomInitial_nerve_iff_isInitial, isHomTerminal_nerve_iff_isTerminal]
  constructor
  · rintro ⟨⟨hi⟩, ⟨ht⟩⟩
    exact ⟨fun y => ⟨⟨⟨hi.to y⟩, fun _ => hi.hom_ext _ _⟩⟩,
      fun y => ⟨⟨⟨ht.from y⟩, fun _ => ht.hom_ext _ _⟩⟩⟩
  · intro h
    exact ⟨⟨h.isInitial⟩, ⟨h.isTerminal⟩⟩

end SSet
