import Canon.Other.Proofs.HigherCategory.Quasicategory.Sifted
import Canon.Other.Proofs.HigherCategory.Quasicategory.SymmetricMonoidal

/-!
# Good symmetric monoidal quasicategories

A symmetric monoidal quasicategory is good when it has small sifted colimits and its tensor
product preserves them: the hypothesis for forming higher categories of algebras and bimodules.
-/

open CategoryTheory Simplicial

universe u

namespace Canon.SymmetricMonoidalQuasicategory

/-- The tensor product `C⟨2⟩ ⟶ C⟨1⟩`, induced by the map sending both points to the point. -/
def tensor (C : SymmetricMonoidalQuasicategory.{u}) :
    C.diagram.obj (SegalGamma.mk 2) ⟶ C.underlying :=
  C.diagram.map ⟨fun _ ↦ some 0⟩

/-- A symmetric monoidal quasicategory is good if it admits colimits of diagrams indexed by small
sifted simplicial sets and its tensor product preserves them.


-/
structure IsGood (C : SymmetricMonoidalQuasicategory.{u + 1}) : Prop where
  /-- Small sifted diagrams have colimits. -/
  hasColimit : ∀ K : SSet.{u}, SSet.IsSifted_o K →
    ∀ F : SSet.uliftFunctor.{u + 1}.obj K ⟶ C.underlying,
      ∃ η : (SSet.coconeSpace_o F) _⦋0⦌, SSet.IsColimitCocone_o η
  /-- The tensor product preserves their colimits. -/
  preservesColimit : ∀ K : SSet.{u}, SSet.IsSifted_o K →
    ∀ (F : SSet.uliftFunctor.{u + 1}.obj K ⟶ C.diagram.obj (SegalGamma.mk 2))
      (η : (SSet.coconeSpace_o F) _⦋0⦌), SSet.IsColimitCocone_o η →
      SSet.IsColimitCocone_o ((SSet.coconeSpace_o.map F C.tensor).app _ η)

end Canon.SymmetricMonoidalQuasicategory
