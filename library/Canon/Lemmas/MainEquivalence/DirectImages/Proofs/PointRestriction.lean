import Canon.Lemmas.MainEquivalence.Covectors.SplitThickenings
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SchemePoints
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ChartRestriction
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.DeepCharts

/-!
# Covectors of the restriction of a crystal to a smooth chart

Restrict a crystal on a prestack to the scheme of a smooth point. The restriction has the covectors
of the crystal: on smooth charts of the scheme both have the same modules.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_chartRestriction_chartModule_iso`: modules.
* `SatakeTheory.MainEquivalence.mem_characteristicPoints_pointInverse_iff`: covectors.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite
open LanglandsStatement (testScheme testHom)
open DerivedGeometry.Prestack
  (isStableCategory_qcoh preservesSmallColimits_underlyingPullback_field)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {W : ClassicalPrestack k} {w : W.obj}

/-- Shifts before and after a functor. -/
def shiftCompIso {𝒜 ℬ 𝒞 𝒟 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [Category* 𝒟]
    [HasShift 𝒜 ℤ] [HasShift ℬ ℤ] {S : 𝒜 ⥤ ℬ} [S.CommShift ℤ] {R : ℬ ⥤ 𝒞} {S' : 𝒜 ⥤ 𝒞}
    (e : S ⋙ R ≅ S') (T : 𝒞 ⥤ 𝒟) (i : ℤ) :
    S ⋙ shiftFunctor ℬ i ⋙ R ⋙ T ≅ shiftFunctor 𝒜 i ⋙ S' ⋙ T :=
  Functor.isoWhiskerRight (S.commShiftIso i).symm (R ⋙ T) ≪≫
    Functor.isoWhiskerLeft (shiftFunctor 𝒜 i) (Functor.isoWhiskerRight e T)

omit [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
/-- Restriction of crystals along maps of points. -/
theorem nonempty_chartRestriction_schemeInverse_iso {v : W.obj} (m : w ⟶ v) :
    Nonempty (chartRestriction w ⋙ schemeInverse (testHom (W.p.map m)) ≅ chartRestriction v) := by
  obtain ⟨e⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh W.deRham)
    (hD := isStableCategory_qcoh _) (Frame.areNaturallyEquivalent_pointRestriction m)
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _)] at e
  exact ⟨e⟩

/-- **The restriction of crystals to a point** has on the charts of the scheme of the point the
modules of the crystal. -/
theorem nonempty_chartRestriction_chartModule_iso {v : W.obj} (m : w ⟶ v)
    [Algebra.Smooth k (W.p.obj v)] (i : ℤ) :
    Nonempty (chartRestriction w ⋙ shiftFunctor _ i ⋙
        chartModule (Frame.schemePoint (testHom (W.p.map m))) ≅
      shiftFunctor _ i ⋙ chartModule v) := by
  rw [chartModule_schemePoint]
  obtain ⟨e⟩ := nonempty_chartRestriction_schemeInverse_iso m
  obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh W.deRham) (hD := isStableCategory_qcoh
      (LanglandsStatement.schemeDeRham (pointSpec w))) (F := Frame.pointRestriction W w)
    (preservesSmallColimits_underlyingPullback_field _)
  exact ⟨shiftCompIso e ((moduleCrystal k (W.p.obj v)).inv ⋙ DerivedCategory.homologyFunctor _ 0) i⟩

variable (w) in
/-- The restriction of crystals to a point, as crystals on its scheme. -/
abbrev pointInverse : StableHomotopy (isStableCategory_qcoh W.deRham) ⥤
    SchemeCrystals (testScheme (W.p.obj w)) :=
  hoPull (deRhamMap (pointFunctor W (𝟙 (testScheme (W.p.obj w)))))

variable [Algebra.Smooth k (W.p.obj w)] (hw : W.HasInfinitesimalLifting w) {A : Type u} [CommRing A]
  [Algebra k A] [IsNoetherianRing A] {F : StableHomotopy (isStableCategory_qcoh W.deRham)}
  {α : A →ₐ[k] End F} {x : W.obj} [IsDomain (W.p.obj x)] (hx : IsField (W.p.obj x)) {u : w ⟶ x}
  {χ : A →ₐ[k] W.p.obj x} {Φ : Covector x}
  (hW : ∀ ⦃a b : W.obj⦄, Algebra.Smooth k (W.p.obj a) → Algebra.Smooth k (W.p.obj b) →
    W.HasInfinitesimalLifting a → W.HasInfinitesimalLifting b → HaveSmoothCoproduct a b)
  {R : CommAlgCat.{u} k} {σ : R ⟶ W.p.obj w} {z : R ⟶ W.p.obj x} (hz : σ ≫ W.p.map u = z)
  {θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme R)) (testHom z)}
  (hθ : Agrees σ u Φ θ)

include hw hx hW hz hθ

/-- **Covectors of the restriction of a crystal** to a smooth chart. -/
theorem mem_characteristicPoints_pointInverse_iff :
    testHom (W.p.map u) ∈ characteristicPoints ((Scheme.schemePoints (.of k)).map (testHom σ))
      (((pointInverse w).mapEndAlgHom F).comp α) χ θ ↔ IsCharacteristic α χ Φ := by
  have h₀ : testHom (W.p.map u) ≫ testHom σ = testHom z :=
    ((algSpec (CommRingCat.of k)).map_comp _ _).symm.trans (congrArg testHom hz)
  obtain ⟨v, m, g, n, c, rfl, hm⟩ := exists_coordinates_near hx u
  have hv : Algebra.Smooth k (W.p.obj v) := smooth_of_smooth_map hm
  let S := testScheme (W.p.obj w)
  let a : testScheme (W.p.obj v) ⟶ S := testHom (W.p.map m)
  let y : ((Scheme.schemePoints (.of k)).obj S).Elements :=
    ⟨W.p.obj x, testHom (W.p.map (m ≫ g))⟩
  have : IsDomain ((ofFunctor ((Scheme.schemePoints (.of k)).obj S)).p.obj y) :=
    ‹IsDomain (W.p.obj x)›
  let g' : Frame.schemePoint a ⟶ y :=
    CategoryOfElements.homMk _ _ (W.p.map g)
      (((algSpec (CommRingCat.of k)).map_comp _ _).symm.trans
        (congrArg testHom (W.p.map_comp m g).symm))
  have hS : IsOpenImmersion (𝟙 S : S ⟶ S).left := inferInstanceAs (IsOpenImmersion (𝟙 S.left))
  have h₁ : (ofFunctor ((Scheme.schemePoints (.of k)).obj S)).HasInfinitesimalLifting
      (Frame.schemePoint a) :=
    hasInfinitesimalLifting_of_smooth (hasInfinitesimalLifting_of_isOpenImmersion (𝟙 S))
      (CategoryOfElements.homMk _ _ (W.p.map m) (show a ≫ 𝟙 S = a from Category.comp_id a)) hm
  let ξ : Covector (X := ofFunctor ((Scheme.schemePoints (.of k)).obj S)) y :=
    θ.comap ((Scheme.schemePoints (.of k)).map (testHom σ)) h₀
  have hc : ξ.coordinates (w := Frame.schemePoint a) c g' = Φ.coordinates c g := by
    funext l
    let D := c.tangentVector (W.p.map g).hom l
    let D₁ : tangentVectors (W.p.map (m ≫ g)).hom := ⟨_, comp_mem_tangentVectors m g D.2⟩
    let D₂ : tangentVectors z.hom := ⟨D₁.1 ∘ₗ σ.hom.toLinearMap,
      DerivedGeometry.comp_mem_tangentVectors _ D₁.2 fun r => by rw [← hz]; rfl⟩
    refine Eq.trans ?_ ((hθ D₁ D₂ fun r => rfl).symm.trans (Φ.map_comp m g D))
    let f := (Scheme.schemePoints (.of k)).map (testHom σ)
    let n' : ((Scheme.schemePoints (.of k)).obj (testScheme R)).elementsMk R (𝟙 _) ⟶
        (CategoryOfElements.map f).obj (Frame.schemePoint a) :=
      CategoryOfElements.homMk _ _ (σ ≫ W.p.map m)
        ((Category.comp_id _).trans ((algSpec (CommRingCat.of k)).map_comp _ _))
    have h : n' ≫ mapTo f h₀ g' = toPoint z := CategoryOfElements.ext _ _ _
      ((Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (W.p.map_comp m g)).symm.trans hz))
    exact (θ.toFun_eq h fun r => rfl).symm
  have h₂ := hasInfinitesimalLifting_of_smooth hw m hm
  rw [isCharacteristic_iff α χ hW hx h₂ c g Φ, ← hc]
  refine Iff.trans ⟨fun h => h.2, fun h => ⟨h₀, h⟩⟩ ((isCharacteristic_iff (x := y)
    (X := ofFunctor ((Scheme.schemePoints (.of k)).obj S)) _ χ
    (fun _ _ h₁ h₂ h₃ h₄ => haveSmoothCoproduct_scheme rfl h₃ h₄) hx h₁ c g' ξ).trans ?_)
  refine exists_congr fun i => ?_
  obtain ⟨e⟩ := nonempty_chartRestriction_chartModule_iso m i
  exact CoordinateSystem.isCharacteristic_iff_of_iso (e.app F) fun b => e.hom.naturality (α b)

end SatakeTheory.MainEquivalence

end
