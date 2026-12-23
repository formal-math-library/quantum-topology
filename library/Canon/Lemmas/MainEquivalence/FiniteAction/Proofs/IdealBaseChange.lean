import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.SectionIdeal

/-!
# Base change of the ideal of an affine map

The ideal of an affine map `f`, the fibre of `𝟙 ⟶ f_* f^* 𝟙`, does not see equivalences of the
source. Its pullback is the ideal of the base change of `f`, in particular for products with a
prestack.

## Main results

* `SatakeTheory.MainEquivalence.isUnitFibre_fst`: fibre products.
* `SatakeTheory.MainEquivalence.isUnitFibre_prodMap`: products.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne MonoidalCategory
  SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

section Products

variable {k : Type u} [CommRing k] {T V X : Prestack k}

/-- The product of a map with a prestack is its base change. -/
theorem isPullback_points_prodMap (S : Prestack k) (p : T ⟶ V) :
    IsPullback (Hom.points (prod.snd S T)) (Hom.points (prod.map (𝟙 S) p)) (Hom.points p)
      (Hom.points (prod.snd S V)) := by
  have hA : ∀ U : Prestack k, IsPullback (Hom.points (prod.fst S U)) (Hom.points (prod.snd S U))
      S.proj U.proj := fun U => IsPullback.of_hasPullback S.proj U.proj
  refine IsPullback.flip (IsPullback.of_right ?_ (congrArg (fun m : prod S T ⟶ V => Hom.points m)
    (prod.map_snd (𝟙 S) p)) (hA V))
  rw [Hom.points_proj]
  convert hA T using 1
  exact congrArg (fun m : prod S T ⟶ S => Hom.points m)
    ((prod.map_fst (𝟙 S) p).trans (Category.comp_id _))

/-- The product of a path replacement with a prestack. -/
theorem isEquivalence_prodMap_incl (S : Prestack k) (f : X ⟶ V) :
    InfinityCat.IsEquivalence (Hom.points (prod.map (𝟙 S) (pathReplacement.incl f))) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (prod S X).points := quasicategory_of_leftFibrations (prod S X).property
  have : Quasicategory (prod S (pathReplacement f)).points :=
    quasicategory_of_leftFibrations (prod S (pathReplacement f)).property
  let r : pathReplacement f ⟶ X := fibreProduct.snd (𝟙 V) f
  have hr : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points r) :=
    InfinityCat.pathFibreProduct.trivialFibrations_snd_id f.hom V.property
  have h : prod.map (𝟙 S) (pathReplacement.incl f) ≫ prod.map (𝟙 S) r = 𝟙 _ :=
    (Prestack.prod.map_id_comp _ _).trans ((congrArg _ (pathReplacement.incl_snd f)).trans
      (prod.map_id_id S X))
  exact isEquivalence_section_of_rlp (rlp_points_prodMap r hr) (congrArg Hom.points h)

end Products

variable {k : Type u} [Field k] [CharZero k] {S T T' U V X : Prestack k}

omit [CharZero k] in
/-- The product of an affine map with a prestack is affine. -/
theorem isAffineMorphism_idProdMap {f : X ⟶ V} (hf : IsAffineMorphism (Hom.points f))
    (S : Prestack k) : IsAffineMorphism (Hom.points (prod.map (𝟙 S) f)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations V.property
  have := quasicategory_of_leftFibrations (prod S V).property
  exact hf.of_isPullback (isPullback_points_prodMap S f)
    (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.{u + 1}.rlp) _ _ S.property)

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap

/-- The ideal of a map does not see equivalences of the source. -/
theorem isUnitFibre_comp_iff {e : T ⟶ T'} (he : InfinityCat.IsEquivalence (Hom.points e))
    {b : T ⟶ U} {b' : T' ⟶ U} (h : e ≫ b' = b) {Q : ColoursQCoh hm U} :
    IsUnitFibre (pullbackColourMap hm b) Q ↔ IsUnitFibre (pullbackColourMap hm b') Q := by
  have := isEquivalence_pullbackColourMap hm e he
  let E := (pullbackColourMap hm e).asEquivalence
  let i : pullbackColourMap hm b ≅ pullbackColourMap hm b' ⋙ E.functor := pullbackColourMapOfEq hm h
  refine ⟨fun hQ => hQ.of_equivalence E.symm ?_, fun hQ => hQ.of_equivalence E i.symm⟩
  exact Functor.isoWhiskerRight i _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ E.unitIso.symm ≪≫ Functor.rightUnitor _

/-- Base change of the ideal of an affine left fibration. -/
theorem isUnitFibre_of_isPullback {p : T' ⟶ V} (hp : leftFibrations (Hom.points p))
    (ha : IsAffineMorphism (Hom.points p)) {g : U ⟶ V} {a : T ⟶ T'} {b : T ⟶ U}
    (w : a ≫ p = b ≫ g)
    (hsq : IsPullback (Hom.points a) (Hom.points b) (Hom.points p) (Hom.points g))
    {Q : ColoursQCoh hm V} (h : IsUnitFibre (pullbackColourMap hm p) Q) :
    IsUnitFibre (pullbackColourMap hm b) ((pullbackColourMap hm g).obj Q) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations V.property
  have := isLeftAdjoint_pullbackColourMap (hm := hm) ha
  have := isLeftAdjoint_pullbackColourMap (hm := hm) (ha.of_isPullback_over hp V.property
    (by rw [Hom.points_proj g]; exact U.property) hsq)
  obtain ⟨e, -, -, he⟩ := exists_baseChangeSquare hm p hp ha g w hsq
  exact h.exchange e (CategoryTheory.Adjunction.ofIsLeftAdjoint _)
    (CategoryTheory.Adjunction.ofIsLeftAdjoint _) (he _ _ _)

/-- The ideal of a map is that of its path replacement. -/
theorem isUnitFibre_pathReplacement_iff (f : X ⟶ V) {Q : ColoursQCoh hm V} :
    IsUnitFibre (pullbackColourMap hm (pathReplacement.proj f)) Q ↔
      IsUnitFibre (pullbackColourMap hm f) Q := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory X.obj.left := quasicategory_of_leftFibrations X.property
  have : Quasicategory (pathFibreProduct (𝟙 V.obj) f.hom).left :=
    quasicategory_of_leftFibrations (pathReplacement f).property
  exact (isUnitFibre_comp_iff (isEquivalence_section_of_rlp
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id f.hom V.property)
    (congrArg Hom.points (pathReplacement.incl_snd f))) (pathReplacement.incl_proj f)).symm

/-- **Base change of the ideal of an affine map.** -/
theorem isUnitFibre_fst {f : X ⟶ V} (hf : IsAffineMorphism (Hom.points f)) (g : U ⟶ V)
    {Q : ColoursQCoh hm V} (h : IsUnitFibre (pullbackColourMap hm f) Q) :
    IsUnitFibre (pullbackColourMap hm (fibreProduct.fst g f)) ((pullbackColourMap hm g).obj Q) :=
  isUnitFibre_of_isPullback (pathReplacement.leftFibrations_points f)
    (isAffineMorphism_points_of_dgPointsMap _ ((isAffineMorphism_pathReplacement_iff f).2 hf))
    (fibreProduct.toPathReplacement_proj g f) (isPullback_points_toPathReplacement g f)
    ((isUnitFibre_pathReplacement_iff f).2 h)

/-- **The ideal of the product** of an affine map with a prestack. -/
theorem isUnitFibre_prodMap {f : X ⟶ V} (hf : IsAffineMorphism (Hom.points f)) (S : Prestack k)
    {Q : ColoursQCoh hm V} (h : IsUnitFibre (pullbackColourMap hm f) Q) :
    IsUnitFibre (pullbackColourMap hm (prod.map (𝟙 S) f))
      ((pullbackColourMap hm (prod.snd S V)).obj Q) :=
  (isUnitFibre_comp_iff (isEquivalence_prodMap_incl S f) ((Prestack.prod.map_id_comp _ _).trans
    (congrArg _ (pathReplacement.incl_proj f)))).2 (isUnitFibre_of_isPullback
      (pathReplacement.leftFibrations_points f)
      (isAffineMorphism_points_of_dgPointsMap _ ((isAffineMorphism_pathReplacement_iff f).2 hf))
      (prod.map_snd (𝟙 S) _).symm (isPullback_points_prodMap S _)
      ((isUnitFibre_pathReplacement_iff f).2 h))

end SatakeTheory.MainEquivalence
