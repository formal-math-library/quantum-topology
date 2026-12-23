import Canon.Lemmas.StatementNotions.WebsterWilliamson.UnitCone

/-!
# Reduced cohomology of fibres

Cones of units restrict to the fibres of a closed map. So an object supported at a point is the
direct image of its inverse image to this point, and a closed map from a space without reduced
cohomology that only collapses one closed set computes the reduced cohomology of its target.

## Main results

* `IsUnitCone.fibre`: cones of units and fibres.
* `isUnitCone_toPoint_of_collapse`: collapsing a closed set.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Topology Pretriangulated TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

section Adjunction

/-- Whether the unit is invertible only depends on the left adjoint. -/
theorem isIso_unit_app_of_leftAdjoint_iso {C D : Type*} [Category* C] [Category* D] {L L' : C ⥤ D}
    {R R' : D ⥤ C} (adj : L ⊣ R) (adj' : L' ⊣ R') (e : L ≅ L') (X : C) [IsIso (adj.unit.app X)] :
    IsIso (adj'.unit.app X) := by
  have h := unit_conjugateEquiv adj' adj e.hom X
  have : IsIso (conjugateEquiv adj' adj e.hom) := inferInstance
  have : IsIso (adj'.unit.app X ≫ (conjugateEquiv adj' adj e.hom).app (L'.obj X)) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_right _ ((conjugateEquiv adj' adj e.hom).app (L'.obj X))

end Adjunction

variable {R : Type u} [Ring R] {X Y D : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

/-- The map from a space to the point. -/
abbrev toPoint (X : TopCat.{u}) : X ⟶ TopCat.of PUnit.{u + 1} :=
  TopCat.ofHom (ContinuousMap.const X PUnit.unit)

/-- The unit of a homeomorphism is invertible. -/
instance isIso_unit_of_isIso (f : X ⟶ Y) [IsIso f] : IsIso (directImageAdjunction R f).unit :=
  have : (inverseImagePlus R f).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (inverseImagePlus R f) (inverseImagePlus R (inv f))
      (inverseImagePlusSectionIso (IsIso.inv_hom_id f)).symm
      (inverseImagePlusSectionIso (IsIso.hom_inv_id f))).isEquivalence_functor
  inferInstance

/-- The inclusion of a fibre. -/
abbrev fibreIncl (e : D ⟶ X) (x : X) : TopCat.of (e ⁻¹' {x}) ⟶ D :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

theorem toPoint_comp_pointMap (e : D ⟶ X) (x : X) :
    toPoint (TopCat.of (e ⁻¹' {x})) ≫ pointMap x = fibreIncl e x ≫ e := by
  ext z
  exact z.2.symm

/-- Base change to a point, for a closed map. -/
theorem isIso_baseChange_fibre [T2Space D] {e : D ⟶ X} (he : IsClosedMap e) (x : X)
    (hx : IsCompact (e ⁻¹' {x})) (G : DPlus R D) :
    IsIso ((baseChange R (toPoint_comp_pointMap e x)).app G) := by
  have : CompactSpace (e ⁻¹' {x}) := isCompact_iff_compactSpace.1 hx
  refine isIso_baseChange_app_of_isClosedMap _ he ?_ ?_ ?_ ?_ _
  · exact fun s _ ↦ isClosed_discrete _
  · exact fun y ↦ (isClosed_discrete {y}).preimage (toPoint _).hom.continuous |>.isCompact
  · exact fun _ _ _ _ _ h ↦ Subtype.ext h
  · exact fun _ z hz ↦ ⟨⟨z, hz⟩, rfl, rfl⟩

/-- The inverse image to a point of a cone of a unit is a cone of the unit of the fibre. -/
theorem IsUnitCone.fibre [T2Space D] {e : D ⟶ X} (he : IsClosedMap e) {F C : DPlus R X}
    (h : IsUnitCone e F C) (x : X) (hx : IsCompact (e ⁻¹' {x})) :
    IsUnitCone (toPoint (TopCat.of (e ⁻¹' {x}))) ((inverseImagePlus R (pointMap x)).obj F)
      ((inverseImagePlus R (pointMap x)).obj C) :=
  h.baseChange (toPoint_comp_pointMap e x) (isIso_baseChange_fibre he x hx _)

/-- An object is zero if its inverse images to points are. -/
theorem isZero_iff_pointMap (F : DPlus R X) :
    IsZero F ↔ ∀ x : X, IsZero ((inverseImagePlus R (pointMap x)).obj F) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  refine ⟨fun h x ↦ Functor.map_isZero _ h, fun h ↦ (isZero_iff_stalkPlus F).2 fun x ↦ ?_⟩
  exact (Functor.map_isZero (stalkPlus R (X := TopCat.of PUnit.{u + 1}) PUnit.unit) (h x)).of_iso
    ((pointStalkIso (R := R) x).symm.app F)

/-- A morphism is invertible if its inverse images to points are. -/
theorem isIso_iff_pointMap {F G : DPlus R X} (f : F ⟶ G) :
    IsIso f ↔ ∀ x : X, IsIso ((inverseImagePlus R (pointMap x)).map f) := by
  refine ⟨fun h x ↦ inferInstance, fun h ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_isConeOf f
  exact hC.isZero_iff.1 ((isZero_iff_pointMap C).2 fun x ↦
    (hC.map (inverseImagePlus R (pointMap x))).isZero_iff.2 (h x))

/-- An object with zero inverse images to the points other than `x` is the direct image of its
inverse image to `x`. -/
theorem isIso_unit_pointMap [T2Space X] {x : X} {C : DPlus R X}
    (hC : ∀ y ≠ x, IsZero ((inverseImagePlus R (pointMap y)).obj C)) :
    IsIso ((directImageAdjunction R (pointMap x)).unit.app C) := by
  obtain ⟨N, hN⟩ := exists_isConeOf ((directImageAdjunction R (pointMap x)).unit.app C)
  have hx : IsClosedMap (pointMap x) := fun s _ ↦ (s.toFinite.image _).isClosed
  refine hN.isZero_iff.1 ((isZero_iff_pointMap N).2 fun y ↦ ?_)
  have h := IsUnitCone.fibre hx hN y (Set.toFinite _).isCompact
  by_cases hy : y = x
  · subst hy
    have : IsIso (toPoint (TopCat.of (pointMap y ⁻¹' {y}))) :=
      ⟨TopCat.ofHom ⟨fun _ ↦ ⟨PUnit.unit, rfl⟩, continuous_const⟩, rfl, rfl⟩
    exact h.isZero_iff.2 inferInstance
  · have h₁ := hC y hy
    exact h.isZero_iff.2 ⟨0, h₁.eq_of_src _ _,
      (Functor.map_isZero (inverseImagePlus R _ ⋙ directImagePlus R _) h₁).eq_of_src _ _⟩

attribute [local instance] directImagePlusCommShift

/-- **Collapsing a closed set.** Let `e` be a closed map onto `X` from a space without reduced
cohomology that is injective off the fibre over `x`. Then the reduced cohomology of `X` is that of
this fibre, shifted by one. -/
theorem isUnitCone_toPoint_of_collapse [T2Space D] [T2Space X] {e : D ⟶ X} (he : IsClosedMap e)
    {E N : DPlus R (TopCat.of PUnit.{u + 1})}
    (hD : IsIso ((directImageAdjunction R (toPoint D)).unit.app E)) (x : X)
    (hK : IsCompact (e ⁻¹' {x})) (hx : ∀ y ≠ x, ∃! z, e z = y)
    (hN : IsUnitCone (toPoint (TopCat.of (e ⁻¹' {x}))) E N) :
    IsUnitCone (toPoint X) E (N⟦(-1 : ℤ)⟧) := by
  obtain ⟨C, hC⟩ := exists_isConeOf ((directImageAdjunction R e).unit.app
    ((inverseImagePlus R (toPoint X)).obj E))
  have hz : ∀ y ≠ x, IsZero ((inverseImagePlus R (pointMap y)).obj C) := fun y hy ↦ by
    obtain ⟨z, hz, hz'⟩ := hx y hy
    have hf : e ⁻¹' {y} = {z} := Set.eq_singleton_iff_unique_mem.2 ⟨hz, hz'⟩
    have h := IsUnitCone.fibre he hC y (hf ▸ isCompact_singleton)
    have : IsIso (toPoint (TopCat.of (e ⁻¹' {y}))) :=
      ⟨TopCat.ofHom ⟨fun _ ↦ ⟨z, hz⟩, continuous_const⟩,
        by ext t; exact (hz' t t.2).symm, rfl⟩
    exact h.isZero_iff.2 inferInstance
  have := isIso_unit_pointMap hz
  have e₁ : (directImagePlus R (toPoint X)).obj C ≅ (inverseImagePlus R (pointMap x)).obj C :=
    (directImagePlus R (toPoint X)).mapIso
      (asIso ((directImageAdjunction R (pointMap x)).unit.app C)) ≪≫
        (directImagePlusSectionIso (i := pointMap x) (q := toPoint X) rfl).app _
  have h₂ := (IsUnitCone.fibre he hC x hK).of_iso
    ((inverseImagePlusSectionIso (i := pointMap x) (q := toPoint X) rfl).app E) (Iso.refl _)
  obtain ⟨e₂⟩ := h₂.nonempty_iso hN (Iso.refl _) (Iso.refl _) (by simp)
  have : IsIso (((directImageAdjunction R (toPoint X)).comp
      (directImageAdjunction R e)).unit.app E) :=
    isIso_unit_app_of_leftAdjoint_iso (directImageAdjunction R (toPoint D)) _
      (inverseImagePlusCompIso e (toPoint X)).symm E
  have : IsIso ((directImageAdjunction R (toPoint X)).unit.app E ≫
      (directImagePlus R (toPoint X)).map ((directImageAdjunction R e).unit.app
        ((inverseImagePlus R (toPoint X)).obj E))) := by
    simpa using this
  have h₃ : IsUnitCone (toPoint X) E (((directImagePlus R (toPoint X)).obj C)⟦(-1 : ℤ)⟧) :=
    IsConeOf.of_isIso_comp (hC.map (directImagePlus R (toPoint X)))
  exact IsUnitCone.of_iso h₃ (Iso.refl _) ((shiftFunctor _ (-1 : ℤ)).mapIso (e₁ ≪≫ e₂))

end StatementNotions.WebsterWilliamson
