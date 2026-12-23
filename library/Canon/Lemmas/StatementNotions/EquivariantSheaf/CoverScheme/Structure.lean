/-
The scheme of a stable affine cover is smooth and separated.
-/
import Canon.Lemmas.StatementNotions.EquivariantSheaf.CoverScheme.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# The scheme of a stable affine cover is smooth and separated

The scheme glued from the members of the cover of a smooth variety is smooth, separated and
quasi-compact over the complex numbers.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.toSpecComplex`: the structure morphism, with the instances.
* `FurtherTheory.EquivariantSheaf.isPullback_memberHom`: members meet in members.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {P : Type} [Preorder P] (X : GradedRingDiagram P) [hX : IsSmoothVariety X]

/-- The structure morphism of the glued scheme. -/
def toSpecComplex : coverScheme X ⟶ Spec (.of ℂ) :=
  colimit.desc (specDiagram X)
    { pt := Spec (.of ℂ)
      ι :=
        { app := fun U => Spec.map (CommRingCat.ofHom (algebraMap ℂ (X.ring U.unop)))
          naturality := fun U V f => by
            refine Eq.trans ?_ (Category.comp_id _).symm
            refine (Spec.map_comp _ _).symm.trans (congrArg _ (CommRingCat.hom_ext
              (RingHom.ext fun x => (X.res (leOfHom f.unop)).commutes x))) } }

theorem memberHom_toSpecComplex (U : P) : memberHom X U ≫ toSpecComplex X =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (X.ring U))) :=
  colimit.ι_desc _ _

/-- The glued scheme is smooth. -/
instance : Smooth (toSpecComplex X) := by
  have h0 : IsZariskiLocalAtSource @Smooth.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0})
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth.{0})
    (Scheme.IsLocallyDirected.openCover (specDiagram X))).2 fun U => ?_
  have h1 := hX.smooth U.unop
  have h2 : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ (X.ring U.unop)))) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth.{0})).2 (RingHom.smooth_algebraMap.2 h1)
  rw [← memberHom_toSpecComplex] at h2
  exact h2

/-- The glued scheme is quasi-compact. -/
instance : CompactSpace (coverScheme X) := by
  have := hX.finite
  refine isCompact_univ_iff.1 ?_
  have h : (Set.univ : Set (coverScheme X)) = ⋃ U, (member X U : Set (coverScheme X)) := by
    rw [← TopologicalSpace.Opens.coe_iSup, iSup_member]
    rfl
  rw [h]
  exact isCompact_iUnion fun U => (isAffineOpen_member X U).isCompact

/-- The members meet as in the diagram. -/
theorem isPullback_memberHom {U V W : P} (hU : U ≤ W) (hV : V ≤ W) (h : IsLUB {U, V} W) :
    IsPullback (Spec.map (CommRingCat.ofHom (X.res hU).toRingHom))
      (Spec.map (CommRingCat.ofHom (X.res hV).toRingHom)) (memberHom X U) (memberHom X V) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (X.res hV).toRingHom)) :=
    inferInstanceAs (IsOpenImmersion ((specDiagram X).map (homOfLE hV).op))
  refine IsOpenImmersion.isPullback _ _ _ _
    ((specMap_memberHom X hV).trans (specMap_memberHom X hU).symm) ?_
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨z, hz⟩ := (member_inf_member X h).le ⟨hx, ⟨x, rfl⟩⟩
    refine ⟨z, (memberHom X V).isOpenEmbedding.injective ?_⟩
    rw [← hz, ← specMap_memberHom X hV]
    rfl
  · rintro _ ⟨z, rfl⟩
    refine ⟨Spec.map (CommRingCat.ofHom (X.res hU).toRingHom) z, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, specMap_memberHom, specMap_memberHom]

/-- The functions on two members generate those on their intersection. -/
theorem productMap_surjective {U V W : P} (hU : U ≤ W) (hV : V ≤ W) (h : IsLUB {U, V} W) :
    Function.Surjective (Algebra.TensorProduct.productMap (X.res hU) (X.res hV)) := by
  rw [← AlgHom.range_eq_top, Algebra.TensorProduct.productMap_range]
  exact hX.separated hU hV h

/-- A morphism is separated when the intersections of the members of an open cover are closed in
the products. -/
theorem isSeparated_of_openCover {S T : Scheme.{0}} (f : S ⟶ T) (𝒰 : S.OpenCover)
    (h : ∀ i j, IsClosedImmersion (pullback.lift (f := 𝒰.f i ≫ f) (g := 𝒰.f j ≫ f)
      (pullback.fst (𝒰.f i) (𝒰.f j)) (pullback.snd (𝒰.f i) (𝒰.f j))
      (by rw [← Category.assoc, pullback.condition, Category.assoc]))) : IsSeparated f := by
  refine ⟨IsZariskiLocalAtTarget.of_openCover
    (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒰 f f) fun ⟨i, j⟩ => ?_⟩
  refine (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    (f := (pullbackDiagonalMapIdIso (𝒰.f i) (𝒰.f j) f).inv) _).mp ?_
  have h1 := h i j
  refine (congrArg (IsClosedImmersion ·) ?_).mpr h1
  refine pullback.hom_ext ?_ ?_
  · rw [pullback.lift_fst]
    exact (Category.assoc _ _ _).trans
      (pullbackDiagonalMapIdIso_inv_snd_fst (𝒰.f i) (𝒰.f j) f)
  · rw [pullback.lift_snd]
    exact (Category.assoc _ _ _).trans
      (pullbackDiagonalMapIdIso_inv_snd_snd (𝒰.f i) (𝒰.f j) f)

/-- The intersection of two members is closed in their product. -/
theorem isClosedImmersion_lift_memberHom (U V : P) :
    IsClosedImmersion (pullback.lift (f := memberHom X U ≫ toSpecComplex X)
      (g := memberHom X V ≫ toSpecComplex X) (pullback.fst (memberHom X U) (memberHom X V))
      (pullback.snd (memberHom X U) (memberHom X V))
      (by rw [← Category.assoc, pullback.condition, Category.assoc])) := by
  obtain ⟨W, hW⟩ := hX.exists_isLUB U V
  have hU : U ≤ W := hW.1 (Set.mem_insert _ _)
  have hV : V ≤ W := hW.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h1 : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.productMap (X.res hU) (X.res hV)).toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ (productMap_surjective X hU hV hW)
  have h2 : IsPullback (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := ℂ) (A := X.ring U)).toRingHom))
      (memberHom X U ≫ toSpecComplex X) (memberHom X V ≫ toSpecComplex X) := by
    rw [memberHom_toSpecComplex, memberHom_toSpecComplex]
    exact isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct ℂ (X.ring U) (X.ring V))
  have h3 := isPullback_memberHom X hU hV hW
  have h4 : IsClosedImmersion (h3.isoPullback.inv ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.productMap (X.res hU) (X.res hV)).toRingHom) ≫ h2.isoPullback.hom) :=
    inferInstance
  refine (congrArg (IsClosedImmersion ·) ?_).mpr h4
  refine pullback.hom_ext ?_ ?_
  · rw [pullback.lift_fst, Category.assoc, Category.assoc, h2.isoPullback_hom_fst,
      ← Spec.map_comp, ← h3.isoPullback_inv_fst]
    refine congrArg (fun f => h3.isoPullback.inv ≫ Spec.map f) (CommRingCat.hom_ext
      (RingHom.ext fun x => ?_))
    exact (Algebra.TensorProduct.productMap_left_apply (X.res hU) (X.res hV) x).symm
  · rw [pullback.lift_snd, Category.assoc, Category.assoc, h2.isoPullback_hom_snd,
      ← Spec.map_comp, ← h3.isoPullback_inv_snd]
    refine congrArg (fun f => h3.isoPullback.inv ≫ Spec.map f) (CommRingCat.hom_ext
      (RingHom.ext fun x => ?_))
    exact (Algebra.TensorProduct.productMap_right_apply (X.res hU) (X.res hV) x).symm

/-- The glued scheme is separated. -/
instance : IsSeparated (toSpecComplex X) :=
  isSeparated_of_openCover _ (Scheme.IsLocallyDirected.openCover (specDiagram X))
    fun U V => isClosedImmersion_lift_memberHom X U.unop V.unop

end FurtherTheory.EquivariantSheaf

end
