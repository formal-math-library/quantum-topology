import Canon.Lemmas.InfinityCat.CosieveNerve
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.InverseCoefficients
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.SmoothBaseChange
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AffineFibres
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.UniversalChart
import Canon.Lemmas.MainEquivalence.UniversalPoints.Elements

/-!
# Push-forward along morphisms with universal points

Let the points of the source of a morphism of prestacks over each point of the target be those under
a universal one. Then push-forward of crystals is read on charts: the complex of modules over the
operators at a point is the direct image of that at the universal point over it.

## Main results

* `SatakeTheory.MainEquivalence.isPullback_chartMapOver`: the points over a chart.
* `SatakeTheory.MainEquivalence.nonempty_comp_chartComplex_iso`: push-forward at charts.
* `SatakeTheory.MainEquivalence.isZero_obj_of_directImage`: push-forwards that are zero.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat DerivedGeometry
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh isPullback_dgPointsMap_of_points sheafPullback)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Vanishing

namespace SatakeTheory.MainEquivalence

section Chart

variable {k : Type u} [CommRing k] {V E : ClassicalPrestack k}
  {q : E.toBasedCategory ⥤ᵇ V.toBasedCategory} {v : V.obj} (b : StructuredArrow v q.toFunctor)

/-- The chart of a point maps to the chart of a point under its image. -/
def chartMapOver : (elementsPrestack E (coyoneda.obj (op b.right))).toBasedCategory ⥤ᵇ
    (elementsPrestack V (coyoneda.obj (op v))).toBasedCategory where
  obj z := ⟨q.obj z.1, b.hom ≫ q.map z.2⟩
  map f := ⟨q.map f.1, (Category.assoc _ _ _).trans
    (congrArg (b.hom ≫ ·) ((q.map_comp _ _).symm.trans (congrArg q.map f.2)))⟩
  map_id _ := CategoryOfElements.ext _ _ _ (q.map_id _)
  map_comp _ _ := CategoryOfElements.ext _ _ _ (q.map_comp _ _)
  w := congrArg (CategoryOfElements.π _ ⋙ ·) q.w

variable {b} in
/-- **The points over a chart** are those under the universal one. -/
theorem isPullback_chartMapOver (hq : IsDiscreteLeftFibration (pointsMap q)) (hb : IsInitial b) :
    IsPullback (pointsMap (elementsProj E (coyoneda.obj (op b.right)))) (pointsMap (chartMapOver b))
      (pointsMap q) (pointsMap (elementsProj V (coyoneda.obj (op v)))) := by
  refine isPullback_of_vertices rfl (.of_comp
    (ReducedPoints.isDiscreteLeftFibration_elements_small _)
    ((ReducedPoints.isDiscreteLeftFibration_elements_small (coyoneda.obj (op b.right))).comp hq))
    hq fun p r hpr => ?_
  change ComposableArrows E.obj 0 at p
  change ComposableArrows (coyoneda.obj (op v)).Elements 0 at r
  have h₀ : q.obj (p.obj 0) = (r.obj 0).1 :=
    congrArg (fun z : ComposableArrows V.obj 0 => z.obj 0) hpr
  obtain ⟨a, ha⟩ : ∃ a : E.obj, p.obj 0 = a := ⟨_, rfl⟩
  obtain ⟨y, f, hf⟩ : ∃ (y : V.obj) (f : v ⟶ y), r.obj 0 = ⟨y, f⟩ := ⟨_, _, rfl⟩
  obtain rfl : q.obj a = y := by rwa [hf, ha] at h₀
  let t : b ⟶ StructuredArrow.mk f := hb.to _
  refine ⟨ComposableArrows.mk₀ ⟨a, t.right⟩, ⟨ComposableArrows.ext₀ ha.symm,
    ComposableArrows.ext₀ ?_⟩, fun w hw => ?_⟩
  · exact (congrArg (Sigma.mk (q.obj a)) (StructuredArrow.w t)).trans hf.symm
  · change ComposableArrows (coyoneda.obj (op b.right)).Elements 0 at w
    obtain ⟨z, s, hs⟩ : ∃ (z : E.obj) (s : b.right ⟶ z), w.obj 0 = ⟨z, s⟩ := ⟨_, _, rfl⟩
    have h₁ : z = a := (congrArg Sigma.fst hs).symm.trans
      ((congrArg (fun z : ComposableArrows E.obj 0 => z.obj 0) hw.1).trans ha)
    subst h₁
    have h₂ : (coyoneda.obj (op v)).elementsMk (q.obj z) (b.hom ≫ q.map s) = ⟨q.obj z, f⟩ :=
      (congrArg (chartMapOver b).obj hs).symm.trans
        ((congrArg (fun z : ComposableArrows (coyoneda.obj (op v)).Elements 0 => z.obj 0)
          hw.2).trans hf)
    refine ComposableArrows.ext₀ (hs.trans (congrArg (Sigma.mk z) ?_))
    exact congrArg CommaMorphism.right
      (hb.hom_ext (StructuredArrow.homMk s (eq_of_heq (Sigma.mk.inj h₂).2)) t)

end Chart

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The identity of a point, as a point of its chart. -/
def chartPoint {X : ClassicalPrestack k} (x : X.obj) :
    (elementsPrestack X (coyoneda.obj (op x))).obj :=
  ⟨x, 𝟙 x⟩

instance {X : ClassicalPrestack k} (x : X.obj) [h : Algebra.Smooth k (X.p.obj x)] :
    Algebra.Smooth k ((elementsPrestack X (coyoneda.obj (op x))).p.obj (chartPoint x)) :=
  h

instance {X : ClassicalPrestack k} (x : X.obj) [Algebra.Smooth k (X.p.obj x)] :
    (chartComplex (chartPoint x)).IsEquivalence :=
  isEquivalence_chartComplex fun y => ⟨⟨⟨⟨y.2, Category.id_comp _⟩⟩, fun f =>
    CategoryOfElements.ext _ _ _ ((Category.id_comp _).symm.trans f.2)⟩⟩

/-- The complex of a crystal at a point is that of its inverse image on the chart. -/
theorem nonempty_chartPoint_iso {X : ClassicalPrestack k} (x : X.obj)
    [Algebra.Smooth k (X.p.obj x)] : Nonempty (pullbackCrystals
      (elementsProj X (coyoneda.obj (op x))) ⋙ chartComplex (chartPoint x) ≅ chartComplex x) := by
  obtain ⟨i⟩ := nonempty_hoPull_chartComplex_iso (elementsProj X (coyoneda.obj (op x)))
    (x := chartPoint x) (y := x) (𝟙 x) (φ := 𝟙 (X.p.obj x)) (hφ := IsHomLift.id rfl)
  obtain ⟨j⟩ := (isInverseImageAlong_derivedPullback (AlgHom.id k (X.p.obj x))).nonempty_id_iso
  exact ⟨i ≪≫ Functor.isoWhiskerLeft _ j ≪≫ Functor.rightUnitor _⟩

/-- **Push-forward from a prestack of smooth elements** at a chart is the direct image from the
chart of the universal element. -/
theorem nonempty_elementsPush_comp_chartComplex_iso {V : ClassicalPrestack k} {F : V.obj ⥤ Type u}
    (hF : HasSmoothElements F) {R : StableHomotopy (isStableCategory_qcoh
      (elementsPrestack V F).deRham) ⥤ StableHomotopy (isStableCategory_qcoh V.deRham)}
    (adj : pullbackCrystals (elementsProj V F) ⊣ R) {v : V.obj} [Algebra.Smooth k (V.p.obj v)]
    {b : StructuredArrow v (elementsProj V F).toFunctor} (hb : IsInitial b)
    [Algebra.Smooth k ((elementsPrestack V F).p.obj b.right)] :
    Nonempty (R ⋙ chartComplex v ≅
      chartComplex b.right ⋙ directImage (algebraMapOver b).hom) := by
  have := quasicategory_dgAlgebra k
  let E := elementsPrestack V F
  let T := chartComplex (chartPoint v)
  let S := chartComplex (chartPoint (X := E) b.right)
  obtain ⟨i⟩ := nonempty_chartPoint_iso v
  obtain ⟨j⟩ := nonempty_chartPoint_iso (X := E) b.right
  obtain ⟨e⟩ := nonempty_hoPull_chartComplex_iso (chartMapOver b) (x := chartPoint (X := E) b.right)
    (y := chartPoint v) ⟨b.hom, (Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg (b.hom ≫ ·) ((elementsProj V F).map_id b.right).symm))⟩ (φ := algebraMapOver b)
    (hφ := IsHomLift.of_fac' _ _ _ rfl rfl ((Category.id_comp _).trans
      ((Category.comp_id _).trans (Category.comp_id _))).symm)
  let adj' : sheafPullback (deRhamMap (chartMapOver b)) ⊣
      (S ⋙ directImage (algebraMapOver b).hom) ⋙ T.inv :=
    (T.asEquivalence.toAdjunction.comp ((directImageAdjunction (algebraMapOver b).hom).comp
      S.asEquivalence.symm.toAdjunction)).ofNatIsoLeft
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.symm S.inv ≪≫
          Functor.isoWhiskerLeft (pullbackCrystals (chartMapOver b)) S.asEquivalence.unitIso.symm ≪≫
            Functor.rightUnitor _)
  have w : deRhamMap (elementsProj E (coyoneda.obj (op b.right))) ≫ deRhamMap (elementsProj V F) =
      deRhamMap (chartMapOver b) ≫ deRhamMap (elementsProj V (coyoneda.obj (op v))) :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)
  obtain ⟨c⟩ := nonempty_pushforward_comp_sheafPullback (leftFibrations_points_deRhamMap _
      (leftFibrations_pointsMap_elementsProj V F)) (hasPointwisePushforward_elementsProj hF)
    (isPullback_dgPointsMap_of_points (isPullback_points_deRhamMap (isPullback_chartMapOver
      (ReducedPoints.isDiscreteLeftFibration_elements_small F) hb) w) w) w adj adj'
  exact ⟨Functor.isoWhiskerLeft R i.symm ≪≫ Functor.isoWhiskerRight c T ≪≫
    Functor.isoWhiskerLeft (pullbackCrystals (elementsProj E (coyoneda.obj (op b.right))) ⋙ S ⋙
      directImage (algebraMapOver b).hom) T.asEquivalence.counitIso ≪≫
    Functor.isoWhiskerRight j (directImage (algebraMapOver b).hom)⟩

/-- **Push-forward along a morphism with universal points** at a chart is the direct image from the
chart of the universal point. -/
theorem nonempty_comp_chartComplex_iso {V E : ClassicalPrestack k}
    {q : E.toBasedCategory ⥤ᵇ V.toBasedCategory} (hq : HasUniversalPoints q)
    {R : StableHomotopy (isStableCategory_qcoh E.deRham) ⥤
      StableHomotopy (isStableCategory_qcoh V.deRham)} (adj : pullbackCrystals q ⊣ R)
    {v : V.obj} [Algebra.Smooth k (V.p.obj v)]
    {b : StructuredArrow v q.toFunctor} (hb : IsInitial b) [Algebra.Smooth k (E.p.obj b.right)] :
    Nonempty (R ⋙ chartComplex v ≅
      chartComplex b.right ⋙ directImage (algebraMapOver b).hom) := by
  obtain ⟨F, u, hF, h, hu⟩ := exists_elements_of_hasUniversalPoints hq
  obtain rfl : u.comp (elementsProj V F) = q := by
    obtain ⟨q, _⟩ := q
    obtain rfl := h
    rfl
  let U := pullbackCrystals u
  have : U.IsEquivalence := isEquivalence_pullbackCrystals u
  let c : StructuredArrow v (elementsProj V F).toFunctor :=
    (StructuredArrow.pre v u.toFunctor (elementsProj V F).toFunctor).obj b
  have hc : IsInitial c := hb.isInitialObj (StructuredArrow.pre v u.toFunctor _) b
  have : Algebra.Smooth k ((elementsPrestack V F).p.obj c.right) :=
    (congrArg (fun A : CommAlgCat k => Algebra.Smooth k A) (u.w_obj b.right)).mpr ‹_›
  let φ : (elementsPrestack V F).p.obj c.right ⟶ E.p.obj b.right := eqToHom (u.w_obj b.right)
  have : (derivedPullback φ.hom).IsEquivalence := isEquivalence_derivedPullback
    (AlgEquiv.ofBijective φ.hom ((ConcreteCategory.isIso_iff_bijective φ).1 inferInstance))
  have hφ : φ.hom.comp (algebraMapOver c).hom = (algebraMapOver b).hom :=
    congrArg CommAlgCat.Hom.hom ((Category.assoc _ _ _).trans
      (congrArg (V.p.map b.hom ≫ ·) (eqToHom_trans _ _)))
  obtain ⟨e⟩ := nonempty_elementsPush_comp_chartComplex_iso hF
    ((adj.comp U.asEquivalence.symm.toAdjunction).ofNatIsoLeft
      (Functor.isoWhiskerRight (eqToIso (pullbackCrystals_comp rfl).symm) U.inv ≪≫
        Functor.isoWhiskerLeft (pullbackCrystals (elementsProj V F)) U.asEquivalence.unitIso.symm ≪≫
          Functor.rightUnitor _)) hc
  obtain ⟨i⟩ := nonempty_hoPull_chartComplex_iso u (x := b.right) (y := c.right) (𝟙 _) (φ := φ)
    (hφ := IsHomLift.of_fac' _ _ _ rfl (u.w_obj b.right) (by simp [φ]))
  let D := directImage φ.hom ⋙ directImage (algebraMapOver c).hom
  exact ⟨Functor.isoWhiskerRight U.asEquivalence.counitIso.symm (R ⋙ chartComplex v) ≪≫
    Functor.isoWhiskerLeft U.inv (e ≪≫ Functor.isoWhiskerLeft (chartComplex c.right)
      (Functor.isoWhiskerRight (asIso (directImageAdjunction φ.hom).unit) (directImage _)) ≪≫
        Functor.isoWhiskerRight i.symm D) ≪≫
    Functor.isoWhiskerRight U.asEquivalence.counitIso (chartComplex b.right ⋙ D) ≪≫
    Functor.isoWhiskerLeft (chartComplex b.right) ((directImageComp _ _).symm ≪≫
      eqToIso (congrArg directImage hφ))⟩

/-- **Push-forwards are zero** if the direct images on the universal points over a cover are. -/
theorem isZero_obj_of_directImage {V E : ClassicalPrestack k}
    {q : E.toBasedCategory ⥤ᵇ V.toBasedCategory} (hq : HasUniversalPoints q)
    {R : StableHomotopy (isStableCategory_qcoh E.deRham) ⥤
      StableHomotopy (isStableCategory_qcoh V.deRham)} (adj : pullbackCrystals q ⊣ R)
    {ι : Type (u + 1)} (v : ι → V.obj) [∀ i, Algebra.Smooth k (V.p.obj (v i))]
    (hv : ∀ x : V.obj, IsReduced (V.p.obj x) → ∀ P : PrimeSpectrum (V.p.obj x),
      ∃ (i : ι) (y : V.obj) (m : x ⟶ y), Nonempty (v i ⟶ y) ∧
        (V.p.map m).hom.toRingHom.Smooth ∧
        P ∈ Set.range (PrimeSpectrum.comap (V.p.map m).hom.toRingHom))
    {C : StableHomotopy (isStableCategory_qcoh E.deRham)}
    (h : ∀ (i : ι) (b : StructuredArrow (v i) q.toFunctor) [Algebra.Smooth k (E.p.obj b.right)],
      IsInitial b →
        IsZero ((directImage (algebraMapOver b).hom).obj ((chartComplex b.right).obj C))) :
    IsZero (R.obj C) := by
  refine isZero_of_chartModule v hv fun i n => ?_
  obtain ⟨b, ⟨hb⟩, hs⟩ := hq (v i)
  have : Algebra.Smooth k (E.p.obj b.right) := RingHom.smooth_algebraMap.1
    ((algebraMapOver b).hom.comp_algebraMap ▸ (RingHom.smooth_algebraMap.2 inferInstance).comp hs)
  obtain ⟨e⟩ := nonempty_comp_chartComplex_iso hq adj hb
  obtain ⟨e'⟩ := nonempty_chartModule_shift_iso (v i) (R.obj C) n
  exact (Functor.map_isZero _ ((h i b hb).of_iso (e.app C))).of_iso e'

end SatakeTheory.MainEquivalence

end
