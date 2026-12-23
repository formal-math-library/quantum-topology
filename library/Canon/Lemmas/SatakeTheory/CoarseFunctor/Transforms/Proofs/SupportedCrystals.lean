import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.OpenPushforward
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ClosedParts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ChartArrows
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.SquareClasses

/-!
# Crystals supported on a subscheme

A crystal on a scheme is supported on the image of a map if it is zero at all other points over
fields.  Direct images from opens are supported on them.

## Main definitions

* `SatakeTheory.Transforms.IsSupportedOn`

## Main results

* `SatakeTheory.Transforms.exists_rightAdjoint_of_isAffine`: direct images from affine opens.
* `SatakeTheory.Transforms.isSupportedOn_obj_of_adjunction`: their supports.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Pretriangulated Simplicial SSet InfinityCat
  DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsSpectral SatakeTheory.CoarseFunctor
open AlgebraicGeometry (Spec Scheme IsSeparated IsClosedImmersion QuasiCompact LocallyOfFiniteType
  IsOpenImmersion IsImmersion IsAffine algSpec)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]

/-- Pullback of crystals along composites of maps of schemes. -/
def pullComp {A B C : Over (Spec (.of k))} (f : A ⟶ B) (g : B ⟶ C) :
    Crystals.pull (schemeMap g) ⋙ Crystals.pull (schemeMap f) ≅
      Crystals.pull (schemeMap (f ≫ g)) :=
  eqToIso ((Crystals.pull_comp _ _).symm.trans (congrArg Crystals.pull (schemeMap_comp f g)))

/-- A crystal on a scheme is supported on the image of a map if it is zero at all other points over
fields. -/
def IsSupportedOn {A Y : Over (Spec (.of k))} (a : A ⟶ Y) :
    ObjectProperty (Crystals (schemePoints Y)) := fun M ↦
  ∀ (K : Type u) [Field K] [Algebra k K] (y : (algSpec (.of k)).obj (op (.of k K)) ⟶ Y),
    Disjoint (Set.range y.left) (Set.range a.left) → IsZero ((Crystals.pull (schemeMap y)).obj M)

/-- Pullbacks along composites are zero at the same crystals. -/
theorem isZero_pull_pull_iff {A B C : Over (Spec (.of k))} (f : A ⟶ B) (g : B ⟶ C)
    {M : Crystals (schemePoints C)} :
    IsZero ((Crystals.pull (schemeMap f)).obj ((Crystals.pull (schemeMap g)).obj M)) ↔
      IsZero ((Crystals.pull (schemeMap (f ≫ g))).obj M) :=
  ((pullComp f g).app M).isZero_iff

section Supported

variable {A Y : Over (Spec (.of k))} (a : A ⟶ Y)

instance : (IsSupportedOn a).IsClosedUnderIsomorphisms :=
  ⟨fun e h K _ _ y hy => (h K y hy).of_iso ((Crystals.pull (schemeMap y)).mapIso e.symm)⟩

instance : (IsSupportedOn a).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun M h K _ _ y hy =>
    ((shiftFunctor _ n).map_isZero (h K y hy)).of_iso
      (((Crystals.pull (schemeMap y)).commShiftIso n).app M)⟩

instance : (IsSupportedOn a).IsTriangulatedClosed₂ :=
  .mk' fun _ hT h₁ h₃ K _ _ y hy => Triangle.isZero₂_of_isZero₁₃ _
    ((Crystals.pull _).map_distinguished _ hT) (h₁ K y hy) (h₃ K y hy)

instance : (IsSupportedOn a).IsTriangulated where
  exists_zero :=
    have ⟨Z, hZ⟩ := HasZeroObject.zero (C := Crystals (schemePoints Y))
    ⟨Z, hZ, fun _ _ _ y _ => (Crystals.pull (schemeMap y)).map_isZero hZ⟩

end Supported

omit [CharZero k] in
/-- A point over a field lies in a subscheme or off it. -/
theorem disjoint_or_exists_comp_eq {A Y : Over (Spec (.of k))} (a : A ⟶ Y) [IsImmersion a.left]
    {K : Type u} [Field K] [Algebra k K] (y : (algSpec (.of k)).obj (op (.of k K)) ⟶ Y) :
    Disjoint (Set.range y.left) (Set.range a.left) ∨ ∃ y', y' ≫ a = y := by
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := Set.not_disjoint_iff.1 h
  have : Subsingleton ((algSpec (.of k)).obj (op (.of k K))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have : AlgebraicGeometry.IsReduced ((algSpec (.of k)).obj (op (.of k K))).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of K)))
  refine AlgebraicGeometry.exists_lift_over_of_range_subset a y ?_
  rintro _ ⟨t, rfl⟩
  exact Subsingleton.elim s t ▸ hs

/-- **Direct images from affine opens**: pullback of crystals has a fully faithful right
adjoint. -/
theorem exists_rightAdjoint_of_isAffine {U Y : Over (Spec (.of k))} [IsSeparated Y.hom] (r : U ⟶ Y)
    [IsOpenImmersion r.left] [IsAffine U.left] :
    ∃ (R : Crystals (schemePoints U) ⥤ Crystals (schemePoints Y))
      (_ : Crystals.pull (schemeMap r) ⊣ R), R.Full ∧ R.Faithful := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  let W := r.left.opensRange
  obtain ⟨q, hq, hr⟩ := exists_isIso_openι_eq (W := W) r rfl
  have hW : AlgebraicGeometry.IsAffineOpen W := AlgebraicGeometry.isAffineOpen_opensRange r.left
  obtain ⟨R, adj, hR, hR', -⟩ :=
    LanglandsTheory.CrystalPoint.exists_openDeRham_pushforward (isEquivalence_toAnimated k) hW
  let V := AlgebraicGeometry.openOver W
  let j : V ⟶ Y := AlgebraicGeometry.openι W
  let K := Crystals.ofStable (schemePoints Y)
  let K' := Crystals.ofStable (schemePoints V)
  let F : StableHomotopy (Prestack.isStableCategory_qcoh (schemePoints Y).deRham) ⥤
      StableHomotopy (Prestack.isStableCategory_qcoh (schemePoints V).deRham) :=
    Prestack.sheafPullback (deRhamMap (schemeMap j))
  let R' : StableHomotopy (Prestack.isStableCategory_qcoh (schemePoints V).deRham) ⥤
    StableHomotopy (Prestack.isStableCategory_qcoh (schemePoints Y).deRham) := R
  have : R'.Full := hR
  have : R'.Faithful := hR'
  let a : F ⊣ R' := adj
  let s : F ⋙ K' ≅ K ⋙ Crystals.pull (schemeMap j) :=
    Tori.hoToColoursSquare hm (deRhamMap (schemeMap j))
  let b : Crystals.pull (schemeMap j) ⊣ (K'.inv ⋙ R') ⋙ K :=
    (K.asEquivalence.symm.toAdjunction.comp (a.comp K'.asEquivalence.toAdjunction)).ofNatIsoLeft
      (Functor.isoWhiskerLeft K.inv s ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight K.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)
  have : IsIso (deRhamMap (schemeMap q)) :=
    inferInstanceAs (IsIso ((Scheme.schemePoints (.of k) ⋙ functorDeRham k).map q))
  have : (Crystals.pull (schemeMap q)).IsEquivalence :=
    isEquivalence_pullbackColourMap_of_isIso hm (deRhamMap (schemeMap q))
  let E := (Crystals.pull (schemeMap q)).asEquivalence
  exact ⟨_, (b.comp E.toAdjunction).ofNatIsoLeft (pullComp q j ≪≫ eqToIso (by rw [hr])),
    inferInstance, inferInstance⟩

/-- **Direct images from opens** are zero at points off the open. -/
theorem isSupportedOn_obj_of_adjunction {U Y : Over (Spec (.of k))} [IsSeparated Y.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] {r : U ⟶ Y} [IsOpenImmersion r.left]
    {R : Crystals (schemePoints U) ⥤ Crystals (schemePoints Y)}
    (adj : Crystals.pull (schemeMap r) ⊣ R) (B : Crystals (schemePoints U)) :
    IsSupportedOn r (R.obj B) := by
  intro K _ _ y hy
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  let T : Over (Spec (.of k)) := Over.mk (y.left.imageι ≫ Y.hom)
  let σ : T ⟶ Y := Over.homMk y.left.imageι
  let y' : (algSpec (.of k)).obj (op (.of k K)) ⟶ T := Over.homMk y.left.toImage
  have hσy : y' ≫ σ = y := Over.OverMorphism.ext y.left.toImage_imageι
  have : IsClosedImmersion σ.left := inferInstanceAs (IsClosedImmersion y.left.imageι)
  have hσ := hasDirectImages_schemeMap σ
  have : (Crystals.pull (schemeMap σ)).IsRightAdjoint :=
    LanglandsSpectral.isRightAdjoint_colourPullback hm hσ.isUniversallyLeftAdjointable
  let a := Adjunction.ofIsRightAdjoint (Crystals.pull (schemeMap σ))
  have : AlgebraicGeometry.IsNoetherian ((algSpec (.of k)).obj (op (.of k K))).left :=
    inferInstanceAs (AlgebraicGeometry.IsNoetherian (Spec (.of K)))
  have hr : Disjoint (Set.range r.left) (Set.range σ.left) := by
    refine (hy.symm.closure_right r.left.isOpenEmbedding.isOpen_range).mono_right ?_
    exact ((Scheme.IdealSheafData.range_subschemeι _).trans y.left.support_ker).le
  have h₀ : IsZero ((Crystals.pull (schemeMap σ)).obj (R.obj B)) := by
    let X := (Crystals.pull (schemeMap σ)).obj (R.obj B)
    have hX := isZero_pull_of_disjoint hσ ⟨_, a.isUniversalArrowTo_unit X⟩ r hr
    refine (IsZero.iff_id_eq_zero _).2 ((a.homEquiv X _).symm.injective
      ((adj.homEquiv _ _).symm.injective (hX.eq_of_src _ _)))
  exact hσy ▸ ((Crystals.pull (schemeMap y')).map_isZero h₀).of_iso ((pullComp y' σ).app _).symm

end SatakeTheory.Transforms
