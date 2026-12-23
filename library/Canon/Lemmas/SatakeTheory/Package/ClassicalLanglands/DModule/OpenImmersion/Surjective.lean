import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Restriction

/-!
# Pushforward of D-modules along a surjective open immersion

A surjective open immersion, that is an isomorphism, restricts every module to itself, so that
the pushforward of D-modules along it is an equivalence.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

/-- A map of sheaves of modules is invertible if it is on all sections. -/
theorem isIso_modules_of_isIso_sections {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (h : ∀ U, IsIso (f.val.app U)) : IsIso f := by
  have : IsIso ((SheafOfModules.forget _).map f) :=
    (PresheafOfModules.isoMk (fun U => asIso (f.val.app U))
      fun {_ _} i => f.val.naturality i).isIso_hom
  exact isIso_of_reflects_iso _ (SheafOfModules.forget _)

section

variable {k : Type u} [CommRing k] {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y)
  [IsOpenImmersion j.left]

attribute [local instance] sectionsAlgebra

/-- A module is the pushforward of its restriction when the immersion is surjective. -/
theorem isIso_unit_restrictDModulesAdjunction (hj : j.left.opensRange = ⊤) :
    IsIso (restrictDModulesAdjunction j).unit := by
  suffices ∀ M, IsIso ((restrictDModulesAdjunction j).unit.app M) from
    NatIso.isIso_of_isIso_app _
  refine fun M => isIso_modules_of_isIso_sections _ fun W => ?_
  have hle : W.unop ≤ j.left ''ᵁ (j.left ⁻¹ᵁ W.unop) := by
    rw [j.left.image_preimage_eq_opensRange_inf, hj, top_inf_eq]
  have : IsIso (j.left.opensFunctorAdjunction.counit.app W.unop) :=
    ⟨homOfLE hle, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ConcreteCategory.bijective_of_isIso
    (M.val.presheaf.map (j.left.opensFunctorAdjunction.counit.app W.unop).op)

end

end SatakePackage.ClassicalLanglands
