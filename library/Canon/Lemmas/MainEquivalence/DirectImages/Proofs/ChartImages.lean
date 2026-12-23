import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.VanishingOn
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartScheme
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ChartSquares

/-!
# Direct images of crystals from smooth charts

Let a point `b` of a prestack in groupoids have a coproduct with every point, smooth over it.  Then
crystals on the affine scheme of `b` have direct images on the prestack, which represent the maps
from the restrictions of crystals.  On the chart of another point `x` the direct image is that along
the map from `x` to the coproduct.

## Main results

* `SatakeTheory.MainEquivalence.exists_chartImage`
-/

noncomputable section

universe u

open CategoryTheory Opposite SSet InfinityCat AlgebraicGeometry
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh isPullback_dgPointsMap_of_points sheafPullback)
open LanglandsStatement (schemeDeRham)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Vanishing

namespace SatakeTheory.MainEquivalence

section Transport

universe v

/-- **Objects that represent maps from a functor** are seen after fully faithful functors. -/
theorem nonempty_representableBy_of_arrow {A B A' B' : Type*} [Category.{v} A]
    [Category.{v} B] [Category.{v} A'] [Category.{v} B'] {P : A ⥤ B} {P' : A' ⥤ B'} {e : A ⥤ A'}
    [e.Full] [e.Faithful] {F : B ⥤ B'} [F.Full] [F.Faithful] (σ : P ⋙ F ≅ e ⋙ P') {M : A} {M' : A'}
    (i : e.obj M ≅ M') {W : B} {W' : B'} (j : F.obj W ≅ W') {ε : P'.obj M' ⟶ W'}
    (h : ∀ N, Function.Bijective fun φ : N ⟶ M' => P'.map φ ≫ ε) :
    Nonempty ((P.op ⋙ yoneda.obj W).RepresentableBy M) :=
  ⟨{ homEquiv := fun {N} => (Functor.FullyFaithful.ofFullyFaithful e).homEquiv.trans
        ((((Iso.refl _).homCongr i).trans (Equiv.ofBijective _ (h _))).trans
          (((σ.symm.app N).homCongr j.symm).trans
            (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.symm))
     homEquiv_comp := fun f g => by
      have h := σ.hom.naturality f
      dsimp at h
      exact F.map_injective (by simp [Functor.FullyFaithful.homEquiv, reassoc_of% h]) }⟩

end Transport

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

/-- The map of charts along a map of points. -/
def pointChartMap {x c : X.obj} (m : x ⟶ c) :
    (elementsPrestack X (coyoneda.obj (op c))).toBasedCategory ⥤ᵇ
      (elementsPrestack X (coyoneda.obj (op x))).toBasedCategory where
  toFunctor := CategoryOfElements.map (coyoneda.map m.op)
  w := rfl

/-- **The chart of a coproduct is the fibre product of the charts.** -/
theorem isPullback_pointChartMap {x b c : X.obj} {m : x ⟶ c} {n : b ⟶ c}
    (h : ∀ {y : X.obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g) :
    IsPullback (pointsMap (pointChartMap n)) (pointsMap (pointChartMap m))
      (pointsMap (elementsProj X (coyoneda.obj (op b))))
      (pointsMap (elementsProj X (coyoneda.obj (op x)))) := by
  refine isPullback_of_vertices rfl (.of_comp
    (ReducedPoints.isDiscreteLeftFibration_elements_small _)
    (ReducedPoints.isDiscreteLeftFibration_elements_small (coyoneda.obj (op c))))
    (ReducedPoints.isDiscreteLeftFibration_elements_small _) fun p q hpq => ?_
  change ComposableArrows (coyoneda.obj (op b)).Elements 0 at p
  change ComposableArrows (coyoneda.obj (op x)).Elements 0 at q
  have h₀ : (p.obj 0).1 = (q.obj 0).1 := congrArg (fun z : ComposableArrows X.obj 0 => z.obj 0) hpq
  obtain ⟨y, f, hf⟩ : ∃ (y : X.obj) (f : x ⟶ y), q.obj 0 = ⟨y, f⟩ := ⟨_, _, rfl⟩
  obtain ⟨y', g, hg⟩ : ∃ (y : X.obj) (g : b ⟶ y), p.obj 0 = ⟨y, g⟩ := ⟨_, _, rfl⟩
  obtain rfl : y' = y := by rwa [hf, hg] at h₀
  obtain ⟨t, ⟨ht, ht'⟩, hu⟩ := h f g
  refine ⟨ComposableArrows.mk₀ ⟨y', t⟩, ⟨ComposableArrows.ext₀ ?_, ComposableArrows.ext₀ ?_⟩,
    fun w hw => ?_⟩
  · exact (congrArg (Sigma.mk y') ht').trans hg.symm
  · exact (congrArg (Sigma.mk y') ht).trans hf.symm
  · change ComposableArrows (coyoneda.obj (op c)).Elements 0 at w
    obtain ⟨z, s, hs⟩ : ∃ (z : X.obj) (s : c ⟶ z), w.obj 0 = ⟨z, s⟩ := ⟨_, _, rfl⟩
    have h₁ : (coyoneda.obj (op b)).elementsMk z (n ≫ s) = ⟨y', g⟩ :=
      (congrArg (CategoryOfElements.map (coyoneda.map n.op)).obj hs).symm.trans
        ((congrArg (fun z : ComposableArrows (coyoneda.obj (op b)).Elements 0 => z.obj 0)
          hw.1).trans hg)
    have h₂ : (coyoneda.obj (op x)).elementsMk z (m ≫ s) = ⟨y', f⟩ :=
      (congrArg (CategoryOfElements.map (coyoneda.map m.op)).obj hs).symm.trans
        ((congrArg (fun z : ComposableArrows (coyoneda.obj (op x)).Elements 0 => z.obj 0)
          hw.2).trans hf)
    obtain rfl : z = y' := congrArg Sigma.fst h₁
    exact ComposableArrows.ext₀ (hs.trans (congrArg (Sigma.mk z)
      (hu s ⟨eq_of_heq (Sigma.mk.inj h₂).2, eq_of_heq (Sigma.mk.inj h₁).2⟩)))

/-- Charts map to the schemes of their points along maps of points. -/
theorem deRhamMap_pointChartMap_comp {x c : X.obj} (m : x ⟶ c) :
    deRhamMap (pointChartMap m) ≫ deRhamMap (chartToScheme X x) =
      deRhamMap (chartToScheme X c) ≫ pointMap m := by
  have hext {Z Z' : ClassicalPrestack k} : ∀ {F G : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory},
      F.toFunctor = G.toFunctor → F = G := by
    rintro ⟨_, _⟩ ⟨_, _⟩ rfl
    rfl
  have h : (pointChartMap m).comp (chartToScheme X x) = (chartToScheme X c).comp (ofFunctorMap
      ((Scheme.schemePoints (CommRingCat.of k)).map
        ((algSpec (CommRingCat.of k)).map (X.p.map m).op))) :=
    hext (congrArg (liftedMaps X c ⋙ ·) (Frame.mapElements_comp_sliceToScheme m (𝟙 (pointSpec x))
      (𝟙 (pointSpec c)) _ ((Category.id_comp _).trans (Category.comp_id _).symm)))
  refine Eq.trans ?_ ((congrArg deRhamMap h).trans ?_)
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (by ext d x; rfl))
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (by ext d x; rfl))

variable [CharZero k] {b : X.obj}
  (hb : ∀ x : X.obj, ∃ (c : X.obj) (m : x ⟶ c) (n : b ⟶ c), (X.p.map m).hom.toRingHom.Smooth ∧
    ∀ {y : X.obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)

include hb in
/-- **Crystals on a smooth chart have direct images**, which are read on the charts of other
points. -/
theorem exists_chartImage
    (N : StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec b)))) :
    ∃ G : StableHomotopy (isStableCategory_qcoh X.deRham),
      Nonempty (((chartRestriction b).op ⋙ yoneda.obj N).RepresentableBy G) ∧
      ∀ {x c : X.obj} (m : x ⟶ c) (n : b ⟶ c),
        (∀ {y : X.obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g) →
        Nonempty (((pointPullback m).op ⋙ yoneda.obj ((pointPullback n).obj N)).RepresentableBy
          ((chartRestriction x).obj G)) := by
  have := quasicategory_dgAlgebra k
  have := fun W : Prestack k => (isStableCategory_qcoh W).quasicategory
  have hch (x : X.obj) := isEquivalence_sheafPullback_chartToScheme X x
  have α (x : X.obj) := (areNaturallyEquivalent_chartToScheme X x).nonempty_iso_hoFunctor
  have key {x c : X.obj} (m : x ⟶ c) (n : b ⟶ c)
      (h : ∀ {y : X.obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g) :
      ∃ G : StableHomotopy (isStableCategory_qcoh X.deRham),
        Nonempty (((chartRestriction b).op ⋙ yoneda.obj N).RepresentableBy G) ∧
        Nonempty (((pointPullback m).op ⋙ yoneda.obj ((pointPullback n).obj N)).RepresentableBy
          ((chartRestriction x).obj G)) := by
    have w : deRhamMap (pointChartMap n) ≫ deRhamMap (elementsProj X (coyoneda.obj (op b))) =
        deRhamMap (pointChartMap m) ≫ deRhamMap (elementsProj X (coyoneda.obj (op x))) :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)
    obtain ⟨G, ε, h₁, h₂⟩ := exists_couniversal_of_leftFibration
      (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj X _))
      (hasPointwisePushforward_elementsProj X hb)
      (isPullback_dgPointsMap_of_points
        (isPullback_points_deRhamMap (isPullback_pointChartMap h) w) w)
      w ((sheafPullback (deRhamMap (chartToScheme X b))).obj N)
    let C (x : X.obj) : StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec x))) ⥤
      StableHomotopy (isStableCategory_qcoh (elementsPrestack X (coyoneda.obj (op x))).deRham) :=
      sheafPullback (deRhamMap (chartToScheme X x))
    have hC (x) : (C x).IsEquivalence := hch x
    let E (x : X.obj) : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤
      StableHomotopy (isStableCategory_qcoh (elementsPrestack X (coyoneda.obj (op x))).deRham) :=
      sheafPullback (deRhamMap (elementsProj X (coyoneda.obj (op x))))
    have β (x : X.obj) : Nonempty (chartRestriction x ⋙ C x ≅ E x) := by
      obtain ⟨i⟩ := α x
      exact ⟨eqToIso (StableHomotopy.map_comp (hD := isStableCategory_qcoh _) _ _).symm ≪≫ i⟩
    refine ⟨G, ?_, ?_⟩
    · exact nonempty_representableBy_of_arrow (P' := E b) (e := 𝟭 _) (F := C b) (β b).some
        (Iso.refl _) (Iso.refl _) h₁
    · let P : StableHomotopy (isStableCategory_qcoh
        (elementsPrestack X (coyoneda.obj (op x))).deRham) ⥤ StableHomotopy
          (isStableCategory_qcoh (elementsPrestack X (coyoneda.obj (op c))).deRham) :=
        sheafPullback (deRhamMap (pointChartMap m))
      have hP {x : X.obj} (m : x ⟶ c) : pointPullback m ⋙ C c =
          C x ⋙ sheafPullback (deRhamMap (pointChartMap m)) :=
        Prestack.sheafPullback_square (deRhamMap_pointChartMap_comp m).symm
      exact nonempty_representableBy_of_arrow (P' := P) (e := C x) (F := C c) (eqToIso (hP m))
        ((β x).some.app G) (eqToIso (Functor.congr_obj (hP n) N)) h₂
  obtain ⟨c, m, n, -, h⟩ := hb b
  obtain ⟨G, ⟨r⟩, -⟩ := key m n h
  refine ⟨G, ⟨r⟩, fun m n h => ?_⟩
  obtain ⟨G', ⟨r'⟩, ⟨s⟩⟩ := key m n h
  exact ⟨s.ofIsoObj ((chartRestriction _).mapIso (r.uniqueUpToIso r'))⟩

end SatakeTheory.MainEquivalence
