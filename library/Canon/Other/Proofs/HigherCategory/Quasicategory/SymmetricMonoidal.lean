import Canon.Other.Proofs.HigherCategory.Quasicategory.Basic
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Symmetric monoidal quasicategories

A symmetric monoidal quasicategory is a strict diagram of quasicategories over Segal's category of
finite pointed sets whose Segal maps are categorical equivalences: the straightened form of a
coCartesian fibration over finite pointed sets with that property.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace Canon

/-- A symmetric monoidal quasicategory: a diagram `m ↦ C⟨m⟩` of quasicategories over Segal's
category of finite pointed sets whose Segal maps `C⟨m⟩ ⟶ C⟨1⟩^m` are categorical equivalences.


-/
structure SymmetricMonoidalQuasicategory where
  /-- The diagram of quasicategories. -/
  diagram : SegalGamma ⥤ SSet.{u}
  /-- Its values are quasicategories. -/
  isQuasicategory : ∀ X, SSet.Quasicategory (diagram.obj X)
  /-- The Segal maps are categorical equivalences. -/
  segal : ∀ m, SSet.IsCategoricalEquivalence_o
    (Pi.lift fun β : Fin m ↦ diagram.map (SegalGamma.proj m β))

namespace SymmetricMonoidalQuasicategory

/-- The underlying quasicategory, at `⟨1⟩`.

-/
abbrev underlying (C : SymmetricMonoidalQuasicategory.{u}) : SSet.{u} :=
  C.diagram.obj (SegalGamma.mk 1)

end SymmetricMonoidalQuasicategory

end Canon
