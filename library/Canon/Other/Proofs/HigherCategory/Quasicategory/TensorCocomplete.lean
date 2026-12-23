import Canon.Other.Proofs.HigherCategory.Quasicategory.Good

/-!
# Cocomplete symmetric monoidal quasicategories

A symmetric monoidal quasicategory is cocomplete when it has all small colimits and tensoring
with any object preserves them.
-/

open CategoryTheory MonoidalCategory Simplicial

universe u

namespace Canon.SymmetricMonoidalQuasicategory

/-- A symmetric monoidal quasicategory is cocomplete, compatibly with its tensor product, if it
has colimits of all small diagrams and tensoring with any object preserves them.


-/
structure IsTensorCocomplete (C : SymmetricMonoidalQuasicategory.{u + 1}) : Prop where
  /-- All small diagrams have colimits. -/
  hasColimit : ∀ (K : SSet.{u}) (F : SSet.uliftFunctor.{u + 1}.obj K ⟶ C.underlying),
    ∃ η : (SSet.coconeSpace_o F) _⦋0⦌, SSet.IsColimitCocone_o η
  /-- Tensoring with an object preserves colimits, separately in each variable. -/
  preservesColimit : ∀ (K : SSet.{u}) (i j : Fin 2), i ≠ j →
    ∀ (d : SSet.uliftFunctor.{u + 1}.obj K ⟶ C.diagram.obj (SegalGamma.mk 2))
      (w : (C.diagram.obj (SegalGamma.mk 2)) _⦋0⦌) (θ : SSet.Homotopy d (SSet.const w)),
      SSet.Subcomplex.range (θ.h ≫ C.diagram.map (SegalGamma.proj 2 i)) ≤ SSet.core _ →
      SSet.IsColimitCocone_o ((SSet.coconeSpace_o.map d (C.diagram.map (SegalGamma.proj 2 j))).app _
        (SSet.coconeSpace_o.ofHomotopy θ)) →
      SSet.IsColimitCocone_o ((SSet.coconeSpace_o.map d C.tensor).app _
        (SSet.coconeSpace_o.ofHomotopy θ))

end Canon.SymmetricMonoidalQuasicategory
