import Canon.Lemmas.ClassicalLanglands.DModule.StructureHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.SupportDualityHolonomic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.Topology.Sets.Closeds

/-!
# Restriction of holonomic complexes to a closed subset

On a smooth proper variety over a field of characteristic zero, the inclusion of the holonomic
complexes that vanish off a closed subset among all holonomic complexes has a left adjoint.

## Main results

* `CategoryTheory.ObjectProperty.bijective_unit_comp`: the maps out of a restriction.
* `SatakeTheory.holonomicComplexes_structureModule`
* `SatakeTheory.isRightAdjoint_supportOutside_holonomic`
-/

universe v u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry Opposite
open ClassicalLanglands TopologicalSpace DerivedCategory

/-- The maps out of a value of a left adjoint to an inclusion of full subcategories. -/
theorem CategoryTheory.ObjectProperty.bijective_unit_comp {C : Type u} [Category.{v} C]
    {H : ObjectProperty C} {P : ObjectProperty H.FullSubcategory}
    {L : H.FullSubcategory ⥤ P.FullSubcategory} (adj : L ⊣ P.ι) (A : H.FullSubcategory)
    (N : P.FullSubcategory) :
    Function.Bijective fun g : (L.obj A).obj.obj ⟶ N.obj.obj => (adj.unit.app A).hom ≫ g := by
  have h : (fun g : (L.obj A).obj.obj ⟶ N.obj.obj => (adj.unit.app A).hom ≫ g) =
      H.fullyFaithfulι.homEquiv ∘ (adj.homEquiv A N) ∘
        (P.fullyFaithfulι.homEquiv.symm ∘ H.fullyFaithfulι.homEquiv.symm) := by
    funext g
    simp [adj.homEquiv_unit]
    rfl
  rw [h]
  exact (Equiv.bijective _).comp ((Equiv.bijective _).comp
    ((Equiv.bijective _).comp (Equiv.bijective _)))

namespace SatakeTheory

attribute [local instance] HasDerivedCategory.standard

/-- The structure sheaf is a holonomic complex. -/
theorem holonomicComplexes_structureModule {k : Type u} [Field k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] :
    holonomicComplexes X ((singleFunctor _ 0).obj (structureModule X)) := by
  refine ⟨⟨⟨0, inferInstance⟩, 0, inferInstance⟩, fun i => ?_⟩
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · exact (IsHolonomicDModule (X := X)).prop_of_isZero (isZero_of_isGE _ 0 i hi)
  · exact (IsHolonomicDModule (X := X)).prop_of_iso
      ((singleFunctorCompHomologyFunctorIso _ 0).app _).symm isHolonomicDModule_structureModule
  · exact (IsHolonomicDModule (X := X)).prop_of_isZero (isZero_of_isLE _ 0 i hi)

/-- **Restriction to a closed subset** exists on holonomic complexes: the inclusion of those that
vanish off the subset has a left adjoint. -/
theorem isRightAdjoint_supportOutside_holonomic {k : Type u} [Field k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [IsProper X.hom] (Z : Closeds X.left) :
    ((supportOutside Z.compl (differentialOperatorSheaf X)).inverseImage
      (holonomicComplexes X).ι).ι.IsRightAdjoint := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := {}
  have : X.left.IsSeparated := ⟨by
    rw [← terminal.comp_from X.hom]
    infer_instance⟩
  let DH : (holonomicComplexes X).FullSubcategoryᵒᵖ ⥤ (holonomicComplexes X).FullSubcategory :=
    (holonomicComplexes X).lift ((holonomicComplexes X).ι.op ⋙ duality X)
      fun A => holonomicComplexes_duality X A.unop.obj A.unop.property
  obtain ⟨e⟩ := nonempty_duality_duality_iso X
  obtain ⟨L, ⟨adj⟩⟩ := exists_leftAdjoint_supportOutside_holonomic (X := X) Z.compl
    (TopologicalSpace.NoetherianSpace.isCompact _) DH (fun _ => ⟨Iso.refl _⟩)
    (NatIso.ofComponents (fun A => (holonomicComplexes X).isoMk (e.symm.app A)) fun f =>
      (holonomicComplexes X).hom_ext (e.symm.hom.naturality f))
  exact ⟨L, ⟨adj⟩⟩

end SatakeTheory
