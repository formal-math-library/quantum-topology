/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Universal

/-!
# The constant sheaf on a closed subset of a smooth separated variety

On a smooth, separated and quasi-compact scheme over a field of characteristic zero the inclusion
of the holonomic complexes that vanish off a closed subset among all holonomic complexes has a left
adjoint, so every closed subset has a constant sheaf.

## Main results

* `SatakeTheory.isRightAdjoint_complexesOn`
* `SatakeTheory.exists_isConstantComplex`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands TopologicalSpace
  DerivedCategory

noncomputable section

namespace SatakeTheory

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom]

/-- **Restriction to a closed subset** exists on holonomic complexes: the inclusion of those that
vanish off the subset has a left adjoint. -/
theorem isRightAdjoint_complexesOn (Z : Closeds X.left) : (complexesOn X Z).ι.IsRightAdjoint := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := {}
  have : X.left.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from X.hom]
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

/-- **Every closed subset has a constant sheaf.** -/
theorem exists_isConstantComplex (Z : Closeds X.left) :
    ∃ (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
      (t : (singleFunctor _ 0).obj (structureModule X) ⟶ K), IsConstantComplex Z t := by
  have := isRightAdjoint_complexesOn X Z
  let adj := Adjunction.ofIsRightAdjoint (complexesOn X Z).ι
  refine ⟨_, (adj.unit.app (structureComplex X)).hom,
    ⟨((complexesOn X Z).ι.leftAdjoint.obj (structureComplex X)).obj.property,
      ((complexesOn X Z).ι.leftAdjoint.obj (structureComplex X)).property⟩, fun N hN => ?_⟩
  exact (Function.bijective_iff_existsUnique _).1
    (ObjectProperty.bijective_unit_comp adj (structureComplex X) ⟨⟨N, hN.1⟩, hN.2⟩)

end SatakeTheory

end
