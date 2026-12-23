import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictDGPoints
import Canon.Lemmas.InfinityCat.MarkedDescent.ArrowsLocality
import Canon.Lemmas.LanglandsStatement.Whittaker.ChartDescent
import Canon.Lemmas.SatakeTheory.Existence.ElementFamilies
import Canon.Lemmas.SatakeTheory.Existence.Proofs.ElementsScheme
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Contraction

/-!
# Spaces of maps of crystals from the levels of an atlas

Let every point over a reduced algebra of a prestack in groupoids have an element of a functor `F`
after smooth maps of algebras that cover the spectrum.  Crystals descend along the points with an
element of `F`, so a space of maps of crystals is contractible as soon as it is over the points with
`m + 1` elements for all `m`.  When these are the points of a scheme `Y m`, it is the space of maps
of the pullbacks to `Y m`.

## Main definitions and results

* `SatakeTheory.descends_augmentation_nerveElements`: the descent;
* `SatakeTheory.elementDeRham`: the map from the de Rham prestack of the scheme of the points with an
  element;
* `SatakeTheory.trivialFibrations_toUnit_mapSpace_of_levels`: the reduction to the levels.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  AlgebraicGeometry DerivedGeometry
open InfinityCat InfinityCat.MarkedPair DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack
open LanglandsStatement (schemeDeRham)
open DerivedGeometry.ReductionPoint (schemePointsPrestack schemePointOfDgPoint
  isPullback_schemePointOfDgPoint schemeDeRhamPrestackMap)

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] (X : ClassicalPrestack k)

/-- **Sections descend along the points with an element.** -/
theorem descends_augmentation_nerveElements (F : X.obj ⥤ Type (u + 1))
    (hF : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (b : X.obj) (m : x ⟶ b), Nonempty (F.obj b) ∧ (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom)) :
    Descends (moduleFamilyProj k)
      (baseAt (dgPoints.algebra X.deRham ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
      (strictCechNerve.augmentation (nerveElements (classicalPoints X) F).hom) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := Prestack.quasicategory_dgPoints X.deRham
  have hd := descends_reachedPoints X (fun z : F.Elements => z.1) fun x hx p => by
    obtain ⟨b, m, ⟨a⟩, h⟩ := hF x hx p
    exact ⟨⟨b, a⟩, b, m, ⟨𝟙 b⟩, h⟩
  have himage : X.reachedPoints (fun z : F.Elements => z.1) =
      imageVertices (nerveElements (classicalPoints X) F).hom := by
    ext y
    constructor
    · rintro ⟨z, ⟨f⟩⟩
      exact ⟨elementsOverMk (classicalPoints X) F (n := ⦋0⦌) y (F.map f z.2),
        fst_elementsOverMk (classicalPoints X) (n := ⦋0⦌) y _⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨σ, a, rfl⟩ := exists_elementsOverMk (classicalPoints X) (n := ⦋0⦌) z
      exact ⟨⟨_, a⟩, ⟨eqToHom (congrArg classicalPointAt
        (fst_elementsOverMk (classicalPoints X) (n := ⦋0⦌) σ a).symm)⟩⟩
  rw [himage] at hd
  have h := hd.comp (descends_lift_augmentation (isCoCartesianFamily_moduleFamilyProj k).1
    (leftFibrations_elementsOver (classicalPoints X) F) _)
  rwa [Subcomplex.lift_ι] at h

section Level

variable {X} {Y : Over (Spec (CommRingCat.of k))} {F : X.obj ⥤ Type (u + 1)}
  {Φ : F.Elements ⥤ ((Scheme.schemePoints (CommRingCat.of k)).obj Y).Elements}
  (hΦ : Φ ⋙ CategoryOfElements.π _ = CategoryOfElements.π F ⋙ X.p)
  {T : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).Elements ⥤ F.Elements} (hT : T ⋙ Φ = 𝟭 _)

omit [CharZero k] in
include hΦ hT in
theorem elementPoints_condition : (T ⋙ CategoryOfElements.π F) ⋙ X.p =
    CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj Y) := by
  rw [Functor.assoc, ← hΦ, ← Functor.assoc, hT]
  rfl

/-- The points of the scheme as points of the prestack. -/
def elementPoints : (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (CommRingCat.of k)).obj Y)).toBasedCategory ⥤ᵇ X.toBasedCategory where
  toFunctor := T ⋙ CategoryOfElements.π F
  w := elementPoints_condition hΦ hT

/-- The map of de Rham prestacks. -/
def elementDeRham : schemeDeRham Y ⟶ X.deRham :=
  ClassicalPrestack.deRhamMap (elementPoints hΦ hT)

omit [CharZero k] in
theorem elementSection_condition :
    dgPointsMap (elementDeRham hΦ hT) ≫ classicalPoints X =
      (schemePointOfDgPoint Y ≫ nerveMap T) ≫ nerveMap (CategoryOfElements.π F) := by
  have h : nerveMap T ≫ nerveMap (CategoryOfElements.π F) = pointsMap (elementPoints hΦ hT) := rfl
  have h' : classicalPoints (schemePointsPrestack Y) = schemePointOfDgPoint Y := rfl
  exact (dgPointsMap_classicalPoints (elementPoints hΦ hT)).trans
    ((congrArg₂ (· ≫ ·) h' h.symm).trans (Category.assoc _ _ _).symm)

/-- The dg points of the scheme as dg points with an element. -/
def elementSection : (dgPoints (schemeDeRham Y) : SSet.{u + 1}) ⟶
    (nerveElements (classicalPoints X) F).left :=
  pullback.lift _ _ (elementSection_condition hΦ hT)

omit [CharZero k] in
theorem elementSection_hom : elementSection hΦ hT ≫ (nerveElements (classicalPoints X) F).hom =
    dgPointsMap (elementDeRham hΦ hT) :=
  pullback.lift_fst _ _ _

omit [CharZero k] in
theorem elementSection_elementsScheme :
    elementSection hΦ hT ≫ elementsScheme X hΦ = 𝟙 _ := by
  refine (isPullback_schemePointOfDgPoint Y).hom_ext ?_ ?_
  · rw [Category.assoc, elementsScheme_point, Category.id_comp]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap Φ) (pullback.lift_snd _ _
      (elementSection_condition hΦ hT))).trans ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (schemePointOfDgPoint Y ≫ ·) (congrArg nerveMap hT)).trans (Category.comp_id _)
  · rw [Category.assoc, elementsScheme_algebra, ← Category.assoc, elementSection_hom,
      dgPointsMap_algebra, Category.id_comp]

/-- **Maps of crystals over the points with an element are those on the scheme.** -/
theorem trivialFibrations_toUnit_mapOver_nerveElements [Φ.Full] [Φ.Faithful]
    (a b : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)
    (h : SSet.trivialFibrations (toUnit ((QCoh (schemeDeRham Y) : SSet.{u + 1}).mapSpace
      ((underlyingPullback (elementDeRham hΦ hT)).app _ a)
      ((underlyingPullback (elementDeRham hΦ hT)).app _ b)))) :
    SSet.trivialFibrations (toUnit (mapOver (nerveElements (classicalPoints X) F).hom
      (sheafArrows a b).hom)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := isCoCartesianFibration_moduleFamilyProj k
  let V := nerveElements (classicalPoints X) F
  let A := sectionsAt.value (moduleFamilyProj k) (dgPoints.algebra X.deRham ▷ NFin.{u + 1})
    (NFin.pt 1) a
  have hbase : V.hom ≫ A ≫ moduleFamilyProj k = elementsScheme X hΦ ≫
      baseAt (dgPoints.algebra (schemeDeRham Y) ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) := by
    have e (Z : Prestack k) : baseAt (dgPoints.algebra Z ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) =
        dgPoints.algebra Z ≫ lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt.{u + 1} 1)) := by
      rw [baseAt, lift_whiskerRight, Category.id_comp, comp_lift, comp_const, Category.comp_id]
    rw [show A ≫ moduleFamilyProj k = _ from (sectionsAt.value_comp a).trans (e _), e,
      ← Category.assoc (elementsScheme X hΦ), elementsScheme_algebra]
    exact (Category.assoc _ _ _).symm
  have hsurj : Function.Surjective Φ.obj := fun y => ⟨T.obj y, Functor.congr_obj hT y⟩
  have hd : Descends (moduleFamilyProj k) (V.hom ≫ A ≫ moduleFamilyProj k)
      (elementSection hΦ hT) := by
    rw [hbase]
    refine (descends_of_trivialFibration hq.1
      (trivialFibrations_elementsScheme X hΦ hsurj)).of_comp_left ?_
    rw [elementSection_elementsScheme]
    exact descends_id hq.1 _
  have hloc := isLocalAlong_sectionArrows_of_descends hq
    ((sectionsAt.value_comp _).trans (sectionsAt.value_comp _).symm)
    (sectionsAt.isCoCartesianEdge_value a) (sectionsAt.isCoCartesianEdge_value b)
    (elementSection hΦ hT) V.hom hd
  refine (trivialFibrations_toUnit_iff_of_isLocalAlong
    (leftFibrations_sheafArrows a b) hloc).2 ?_
  rw [← trivialFibrations_toUnit_mapOver_sheafArrows_iff, ← elementSection_hom hΦ hT] at h
  exact h

end Level

/-- **Spaces of maps of crystals are contractible when those on the levels of an atlas are.** -/
theorem trivialFibrations_toUnit_mapSpace_of_levels {F : X.obj ⥤ Type (u + 1)}
    (hF : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (b : X.obj) (m : x ⟶ b), Nonempty (F.obj b) ∧ (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    {Y : ℕ → Over (Spec (CommRingCat.of k))}
    {Φ : ∀ m, (elementFamilies F (Fin (m + 1))).Elements ⥤
      ((Scheme.schemePoints (CommRingCat.of k)).obj (Y m)).Elements}
    (hΦ : ∀ m, Φ m ⋙ CategoryOfElements.π _ = CategoryOfElements.π _ ⋙ X.p)
    {T : ∀ m, ((Scheme.schemePoints (CommRingCat.of k)).obj (Y m)).Elements ⥤
      (elementFamilies F (Fin (m + 1))).Elements} (hT : ∀ m, T m ⋙ Φ m = 𝟭 _)
    [∀ m, (Φ m).Full] [∀ m, (Φ m).Faithful] (a b : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ m, SSet.trivialFibrations (toUnit ((QCoh (schemeDeRham (Y m)) : SSet.{u + 1}).mapSpace
      ((underlyingPullback (elementDeRham (hΦ m) (hT m))).app _ a)
      ((underlyingPullback (elementDeRham (hΦ m) (hT m))).app _ b)))) :
    SSet.trivialFibrations (toUnit ((QCoh X.deRham : SSet.{u + 1}).mapSpace a b)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := Prestack.quasicategory_dgPoints X.deRham
  let K : SSet.{u + 1} := dgPoints X.deRham
  let f := (nerveElements (classicalPoints X) F).hom
  have hW := leftFibrations_sheafArrows a b
  have hloc : IsLocalAlong (Over.homMk (strictCechNerve.augmentation f) rfl :
      Over.mk (strictCechNerve.augmentation f ≫ 𝟙 K) ⟶ Over.mk (𝟙 K)) (sheafArrows a b) := by
    refine isLocalAlong_sectionArrows_of_descends (isCoCartesianFibration_moduleFamilyProj k)
      ((sectionsAt.value_comp _).trans (sectionsAt.value_comp _).symm)
      (sectionsAt.isCoCartesianEdge_value a) (sectionsAt.isCoCartesianEdge_value b) _ (𝟙 K) ?_
    rw [Category.id_comp, show _ ≫ moduleFamilyProj k = _ from sectionsAt.value_comp a]
    exact descends_augmentation_nerveElements X F hF
  have hid : SSet.trivialFibrations (toUnit (mapOver (𝟙 K) (sheafArrows a b).hom)) := by
    refine (trivialFibrations_toUnit_iff_of_isLocalAlong hW hloc).2 ?_
    refine trivialFibrations_toUnit_desc hW (fibrePowerImage f) (𝟙 K) fun i => ?_
    let m := (AsSmall.down.obj i).unop
    let g : nerveElements (classicalPoints X) (elementFamilies F (Fin (m.len + 1))) ⟶
        Over.mk ((fibrePowerImage f).app i ≫ 𝟙 K) :=
      Over.homMk (familiesComparison (classicalPoints X) F m) (by ext d z; rfl)
    have : IsIso g :=
      have : IsIso ((Over.forget K).map g) := isIso_familiesComparison (classicalPoints X) F m
      isIso_of_reflects_iso g (Over.forget K)
    exact (trivialFibrations_toUnit_iff_of_isLocalAlong hW (isLocalAlong_of_isIso hW g)).2
      (trivialFibrations_toUnit_mapOver_nerveElements (hΦ m.len) (hT m.len) a b (h m.len))
  rw [← dgPointsMap_id, trivialFibrations_toUnit_mapOver_sheafArrows_iff,
    underlyingPullback_id] at hid
  exact hid

end SatakeTheory

end
