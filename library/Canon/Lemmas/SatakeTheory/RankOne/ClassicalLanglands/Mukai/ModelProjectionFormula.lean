import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelKernelFunctors
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelProjection
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelSegal

/-!
# The projection formula in a family of derived categories of quasi-coherent sheaves

In a family of derived categories of quasi-coherent sheaves the derived direct image along a
morphism of quasi-compact separated schemes satisfies the projection formula, as a natural
equivalence of functors of two variables: on K-flat complexes pullback and tensor product are the
inverse image and the tensor product of complexes, and right adjoints are unique.  With the Segal
conditions this gives the calculus of kernels of the family.

## Main results

* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.projection`: the projection formula.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.exists_kernelFunctors`: the calculus of kernels.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat CobordismGeneral.Localisation

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

/-- The pair map splits into the two projections. -/
theorem nerveProdMap_lift_fst_snd (A B : Type (u + 1)) [Category.{u} A] [Category.{u} B] :
    nerveProdMap A B ≫ lift (nerveMap (CategoryTheory.Prod.fst A B))
      (nerveMap (CategoryTheory.Prod.snd A B)) = 𝟙 (nerve A ⊗ nerve B) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- Intersections of affine open subschemes of a separated scheme include by affine morphisms. -/
theorem isAffineHom_finsetInf_ι {X : Scheme.{u}} [X.IsSeparated] {ι : Type} (U : ι → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) {s : Finset ι} (hs : s.Nonempty) :
    IsAffineHom (s.inf U).ι := by
  have : IsAffine (s.inf U : X.Opens) := isAffineOpen_finsetInf hU hs
  have : IsAffineHom ((s.inf U).ι ≫ terminal.from X) := by
    rw [terminal.hom_ext ((s.inf U).ι ≫ terminal.from X)
      (terminal.from (s.inf U : X.Opens).toScheme)]
    infer_instance
  exact MorphismProperty.of_postcomp (W := @IsAffineHom) (W' := @IsSeparated) _
    (terminal.from X) inferInstance inferInstance

variable {S : Scheme.{u}} {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple (quasicompactSeparated S)) ⟶ E}
  {q : E ⟶ operatorBase (quasicompactSeparated S)}

/-- The derived tensor product on pairs of K-flat complexes. -/
theorem IsFamilyTensor.areNaturallyEquivalent_tensorHom_modelLocalization
    (h : IsDerivedQCohFamily (quasicompactSeparated S) L q)
    {X : (quasicompactSeparated S).FullSubcategory}
    {T : (familyValue q X : SSet.{u + 1}) ⊗ (familyValue q X : SSet.{u + 1}) ⟶ familyValue q X}
    (hT : IsFamilyTensor q X T) :
    AreNaturallyEquivalent ((h.modelLocalization X ⊗ₘ h.modelLocalization X) ≫ T)
      (nerveProdMap _ _ ≫ nerveMap (kFlatTensor X.obj.left) ≫ h.modelLocalization X) := by
  have e := (hT.areNaturallyEquivalent_modelLocalization h).comp_left (nerveProdMap _ _)
  rwa [h.pairLocalization_eq, Category.assoc,
    reassoc_of% (nerveProdMap_lift_fst_snd _ _)] at e

variable [InnerFibration q] [S.IsSeparated] [CompactSpace S]

set_option maxHeartbeats 1000000 in
/-- **The projection formula in the family.** -/
theorem IsDerivedQCohFamily.projection (h : IsDerivedQCohFamily (quasicompactSeparated S) L q)
    {X Y : (quasicompactSeparated S).FullSubcategory} (f : X ⟶ Y)
    (F : derivedQCat (q := q) Y ⟶ derivedQCat X) (R : derivedQCat (q := q) X ⟶ derivedQCat Y)
    (adj : InfinityCat.Adjunction F R) (hF : IsFamilyPullback q f F.hom)
    (T : (familyValue q X : SSet.{u + 1}) ⊗ (familyValue q X : SSet.{u + 1}) ⟶ familyValue q X)
    (T' : (familyValue q Y : SSet.{u + 1}) ⊗ (familyValue q Y : SSet.{u + 1}) ⟶ familyValue q Y)
    (hT : IsFamilyTensor q X T) (hT' : IsFamilyTensor q Y T') :
    AreNaturallyEquivalent (F.hom ▷ (familyValue q X : SSet.{u + 1}) ≫ T ≫ R.hom)
      ((familyValue q Y : SSet.{u + 1}) ◁ R.hom ≫ T') := by
  obtain ⟨_, _⟩ := quasiCompact_isSeparated_hom_left f
  have := X.property.1
  have := X.property.2
  have := Y.property.1
  have := Y.property.2
  have : X.obj.left.IsSeparated := isSeparated_left X.obj
  have : Y.obj.left.IsSeparated := isSeparated_left Y.obj
  have : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  have : CompactSpace Y.obj.left := QuasiCompact.compactSpace_of_compactSpace Y.obj.hom
  obtain ⟨nX, UX, hUX, hUXc⟩ := exists_finite_affine_cover X.obj.left
  obtain ⟨nY, UY, hUY, hUYc⟩ := exists_finite_affine_cover Y.obj.left
  let hX (i : ULift.{u} (Fin nX)) : IsAffineOpen (UX i.down) := hUX i.down
  let hY (i : ULift.{u} (Fin nY)) : IsAffineOpen (UY i.down) := hUY i.down
  have hXc : ⨆ i : ULift.{u} (Fin nX), UX i.down = ⊤ := Equiv.ulift.iSup_comp.trans hUXc
  have hYc : ⨆ i : ULift.{u} (Fin nY), UY i.down = ⊤ := Equiv.ulift.iSup_comp.trans hUYc
  have := quasiCompact_finsetInf_ι UX hUX
  have hf := isAffineOpen_finsetInf_inf_preimage UX f.hom.left hUX
  let lX : nerveQCat (isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ derivedQCat (q := q) X :=
    ObjectProperty.homMk (h.modelLocalization X)
  let lY : nerveQCat (isKFlatQuasicoherent Y.obj.left).FullSubcategory ⟶ derivedQCat (q := q) Y :=
    ObjectProperty.homMk (h.modelLocalization Y)
  obtain ⟨L', R', hL, hR, ⟨adj'⟩⟩ := exists_derivedAdjunction hX hY hYc hXc f.hom.left UX hf hUXc
    (locX := lX) (locY := lY) (h.isLocalizationAt_modelLocalization X)
    (h.isLocalizationAt_modelLocalization Y)
  have := (derivedQCat (q := q) X).property
  have := (derivedQCat (q := q) Y).property
  have eF : AreNaturallyEquivalent F.hom L'.hom :=
    areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp (h.isLocalizationAt_modelLocalization Y)
      inferInstance (natEquiv_of_areNaturallyEquivalent
        ((hF.areNaturallyEquivalent_modelLocalization h).trans hL.symm)))
  have eR := adj.areNaturallyEquivalent_right adj' eF
  have key := areNaturallyEquivalent_projection f.hom.left hX hXc hY hYc UX
    (fun _ hs => isAffineHom_finsetInf_ι UX hUX hs) hf hUXc
    (h.isLocalizationAt_modelLocalization X) (h.isLocalizationAt_modelLocalization Y)
    (L := L'.hom) (R := R'.hom) hL hR
    (hT.areNaturallyEquivalent_tensorHom_modelLocalization h)
    (hT'.areNaturallyEquivalent_tensorHom_modelLocalization h)
  rw [tensorHom_id, id_tensorHom] at key
  have l := ((eF.tensorHom (areNaturallyEquivalent_refl (𝟙 (familyValue q X : SSet.{u + 1})))
    ).comp_right T).comp_right R.hom
  have r := ((areNaturallyEquivalent_refl (𝟙 (familyValue q Y : SSet.{u + 1}))).tensorHom
    eR).comp_right T'
  simp only [tensorHom_id, id_tensorHom, Category.assoc] at l r
  exact l.trans ((eR.comp_left (L'.hom ▷ _ ≫ T)).trans (key.trans r.symm))

omit [InnerFibration q] in
/-- **The calculus of kernels in a family** of derived categories of quasi-coherent sheaves. -/
theorem IsDerivedQCohFamily.exists_kernelFunctors
    (h : IsDerivedQCohFamily (quasicompactSeparated S) L q) :
    ∃ T : KernelFunctors
        (fun (X Y : (quasicompactSeparated S).FullSubcategory) (f : X ⟶ Y) => Flat f.hom.left)
        (fun X : (quasicompactSeparated S).FullSubcategory => (familyValue q X : SSet.{u + 1})),
      (∀ {X Y : (quasicompactSeparated S).FullSubcategory} (f : X ⟶ Y),
          IsFamilyPullback q f (T.pull f) ∧ IsFamilyPushforward q f (T.push f)) ∧
        ∀ X, IsFamilyTensor q X (T.tensor X) ∧
          IsTransportUnit.{u, u + 1} q (op X) (T.unit X) :=
  have := h.isCoCartesianFibration.1
  Scheme.exists_kernelFunctors h.modelLocalization h.isLocalizationAt_modelLocalization
    (fun _ _ hF => hF.areNaturallyEquivalent_modelLocalization h) h.isCoCartesianFibration
    h.isEquivalence_toUnit h.isEquivalence_lift_rho h.isEquivalence_lift_rho₃
    h.projection

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme
