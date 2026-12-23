import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.HeckeProduct

/-!
# Isomorphisms of maps of stacks of bundles

Transformations between morphisms to a prestack in groupoids are invertible.  So the map of stacks
of bundles along a composite of homomorphisms is isomorphic to the composite of the maps.

## Main results

* `DerivedGeometry.ClassicalPrestack.isIso_transformation`
* `MainEquivalence.nonempty_bunStackMap_comp_iso`,
  `MainEquivalence.nonempty_bunStackMap_retract_iso`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsTheory.BunPicard

/-- **Transformations between morphisms to a prestack in groupoids** are invertible. -/
theorem DerivedGeometry.ClassicalPrestack.isIso_transformation {k : Type u} [CommRing k]
    {V X : ClassicalPrestack k} {F G : V.toBasedCategory ⥤ᵇ X.toBasedCategory} (α : F ⟶ G) :
    IsIso α := by
  have h (a) : IsIso (α.toNatTrans.app a) := by
    have : IsIso (X.p.map (α.toNatTrans.app a)) := by
      rw [IsHomLift.fac' X.p (𝟙 (V.p.obj a)) (α.toNatTrans.app a)]
      infer_instance
    have := X.isStronglyCocartesian (α.toNatTrans.app a)
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso X.p (X.p.map (α.toNatTrans.app a)) _
  have : IsIso (X := F.toFunctor) α.toNatTrans := NatIso.isIso_of_isIso_app _
  exact BasedNatIso.isIso_of_toNatTrans_isIso _

namespace MainEquivalence

variable {k : CommRingCat.{u}} (X : Over (Spec k)) {G G₁ G₂ : Over (Spec k)} [GrpObj G]
  [GrpObj G₁] [GrpObj G₂] {π₁ : G ⟶ G₁} {π₂ : G₁ ⟶ G₂} {π : G ⟶ G₂} [IsMonHom π₁] [IsMonHom π₂]
  [IsMonHom π] [IsAffineHom G₁.hom] [Flat G₁.hom] [LocallyOfFinitePresentation G₁.hom]
  [IsAffineHom G₂.hom] [Flat G₂.hom] [LocallyOfFinitePresentation G₂.hom]

/-- **Maps of stacks of bundles along composites.** -/
theorem nonempty_bunStackMap_comp_iso (h : π₁ ≫ π₂ = π) :
    Nonempty ((bunStackMap X π₁).comp (bunStackMap X π₂) ≅ bunStackMap X π) := by
  subst h
  obtain ⟨α⟩ := SatakeTheory.Tori.nonempty_bunStackMap_comp X π₁ π₂
  have := ClassicalPrestack.isIso_transformation α
  exact ⟨asIso α⟩

omit [IsAffineHom G₂.hom] [Flat G₂.hom] [LocallyOfFinitePresentation G₂.hom] in
/-- **Maps of stacks of bundles along retractions.** -/
theorem nonempty_bunStackMap_retract_iso [IsAffineHom G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {r : G₁ ⟶ G} [IsMonHom r] (h : π₁ ≫ r = 𝟙 G) :
    Nonempty ((bunStackMap X π₁).comp (bunStackMap X r) ≅
      BasedFunctor.id (bunStack X G).toBasedCategory) := by
  obtain ⟨α⟩ := nonempty_bunStackMap_comp_iso X h
  obtain ⟨β⟩ := SatakeTheory.Tori.nonempty_hom_bunStackMap_id X G
  have := ClassicalPrestack.isIso_transformation β
  exact ⟨α ≪≫ (asIso β).symm⟩

end MainEquivalence
