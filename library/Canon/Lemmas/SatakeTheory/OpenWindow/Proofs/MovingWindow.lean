import Canon.Lemmas.LanglandsTheory.PuncturedDiscSeries
import Canon.Lemmas.SatakeTheory.OpenWindow.LandedClasses
import Canon.Lemmas.SatakeTheory.OpenWindow.Proofs.ChartedOpen
import Canon.Lemmas.SatakeTheory.PointWindow.LiftedPoints

/-!
# Points over an open of the curve cover the ambient of a level

The points of the Grassmannian of one point over an affine open with a coordinate, of level `N`, go
to the points of the open with lattices of level `N`.  They cover the closed part of the lattices of
loops smooth locally, and so do the charted points.

## Main definitions and results

* `SatakeTheory.OpenWindow.movingClass`: the classes of the points.
* `SatakeTheory.OpenWindow.openWindow`: the map to the ambient, with
  `SatakeTheory.OpenWindow.coversLocus_openWindow`.
* `SatakeTheory.OpenWindow.chartedOpenWindow`: the map from the charted points.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry
open SatakeTheory.PointFibre (pushOn ratPoint)
open SatakeTheory.OneLabel (IsLoopClass classWindow classWindow_left exists_loop_of_point)

namespace SatakeTheory.OpenWindow

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  (ρ : MatrixRealisation k H) (N : ℕ)

/-- The classes of the points over the open. -/
def movingClass : NaturalClass H (openGrassmannian H V) where
  cls a := openClass hV hs a.property
  map_cls {a b} f := (openClass_hom hV hs a.property b.property f.hom.hom).symm

variable {hV hs ρ N} in
/-- The point of the curve and the lattice of a point of the level. -/
def openPoint (a : ((movingClass hV hs).levelPart ρ N).obj) :
    testScheme a.obj.obj.obj.point.chain.algebra ⟶ openAmbient V ρ N :=
  labelledPoint a.obj.property.isDiscIn.le_preimage_point a.property

/-- **The map from the points of the level to the ambient.** -/
def openWindow : ((movingClass hV hs).levelPart ρ N).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (.of k)).obj (openAmbient V ρ N))).toBasedCategory where
  toFunctor :=
    { obj a := ⟨a.obj.obj.obj.point.chain.algebra, openPoint a⟩
      map {a b} f := ⟨f.hom.hom.hom.hom.chain.map, (map_labelledPoint_eq_iff _ _ _ _ _).2
        ⟨a.obj.property.isDiscIn.testHom_comp_point b.obj.property.isDiscIn
          (pushOn f.hom.hom.hom), (movingClass hV hs).map_cls f.hom⟩⟩ }
  w := rfl

variable {ρ N}

/-- A point of the ambient that goes to that of a point of the level. -/
theorem eq_openPoint {R : CommAlgCat.{u} k} (w : testScheme R ⟶ openAmbient V ρ N)
    {b : (grassmannianGerbe k H X 0).obj} (hb : IsLabelIn V b.obj)
    (hb' : IsLoopClass ρ N (openClass hV hs hb)) (m : R ⟶ b.obj.point.chain.algebra)
    (h : testHom m ≫ w = labelledPoint hb.isDiscIn.le_preimage_point hb') :
    testHom m ≫ w = openPoint (hV := hV) (hs := hs) (ρ := ρ) (N := N)
      (⟨⟨b, hb⟩, hb'⟩ : ((movingClass hV hs).level ρ N).FullSubcategory) :=
  h

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)

include hH P in
/-- **Points of the closed part of the ambient come from the Grassmannian smooth locally.** -/
theorem exists_eq_openPoint {R : CommAlgCat.{u} k} (hR : _root_.IsReduced R)
    (w : testScheme R ⟶ openAmbient V ρ N)
    (hw : Set.range w.left ⊆ (openCompl V ρ N : Set (openAmbient V ρ N).left)ᶜ)
    (p : PrimeSpectrum R) :
    ∃ (b : ((movingClass hV hs).levelPart ρ N).obj) (m : R ⟶ b.obj.obj.obj.point.chain.algebra),
      testHom m ≫ w = openPoint b ∧ m.hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap m.hom.toRingHom) := by
  let u : testScheme R ⟶ X := (w ≫ prod.fst) ≫ openCurveι V
  have hu : ⊤ ≤ u.left ⁻¹ᵁ V := le_preimage_openCurve _
  let z : testScheme R ⟶ ρ.latticeAmbient N k := w ≫ prod.snd
  have hz : Set.range z.left ⊆ closure (ρ.levelPoints N Set.univ) := by
    rintro _ ⟨q, rfl⟩
    exact not_not.1 (hw ⟨q, rfl⟩)
  obtain ⟨f, hf, g, hg, e⟩ := exists_loop_of_point hH P (Over.w z) hz p
  let S := CommAlgCat.of k (Localization.Away f)
  let i : R ⟶ S := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f))
  obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away f))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ f]
    exact hf
  have hui : ⊤ ≤ (testHom i ≫ u).left ⁻¹ᵁ V := le_preimage_comp i hu
  obtain ⟨A, hA, φ, hφ, ⟨r, rfl⟩, hl, -, hc⟩ := exists_point_of_loop hV hs hH (R := S) hui g q
  have hc₀ : IsLoopClass ρ N (loopTorsorClass k H S g) := ⟨g, hg, rfl⟩
  have hA' : IsLoopClass ρ N (openClass hV hs hA) := hc ▸ hc₀.map _
  have hw : testHom i ≫ w = labelledPoint hui hc₀ := by
    refine prod.hom_ext ?_ ?_
    · refine Eq.trans ?_ (prod.lift_fst _ _).symm
      refine eq_of_comp_openCurveι ?_
      rw [liftOpen_comp, Category.assoc, Category.assoc]
      exact congrArg _ (Category.assoc _ _ _).symm
    · refine Eq.trans ?_ (prod.lift_snd _ _).symm
      rw [Category.assoc]
      exact Over.OverMorphism.ext (e.symm.trans (classWindow_left hc₀ hg rfl).symm)
  have key : testHom φ ≫ testHom i ≫ w =
      labelledPoint hA.isDiscIn.le_preimage_point hA' :=
    (congrArg (testHom φ ≫ ·) hw).trans
      ((map_labelledPoint_eq_iff _ _ _ _ _).2 ⟨(hA.point_eq hl).symm, hc.symm⟩)
  let b : (grassmannianGerbe k H X 0).obj :=
    ⟨A, LanglandsTheory.Grassmannian.hasBaseChanges_point hH A⟩
  refine ⟨⟨⟨b, hA⟩, hA'⟩, i ≫ φ, ?_,
    (RingHom.smooth_algebraMap.2
      (inferInstanceAs (Algebra.Smooth R (Localization.Away f)))).comp hφ, r, rfl⟩
  rw [PuncturedDiscData.testHom_comp, Category.assoc]
  exact eq_openPoint hV hs (testHom i ≫ w) (b := b) hA hA' φ key

include hH P in
/-- **The points of the level cover the closed part of the ambient.** -/
theorem coversLocus_openWindow : CoversLocus (openWindow hV hs ρ N)
    {a | Set.range a.2.left ⊆ (openCompl V ρ N : Set (openAmbient V ρ N).left)ᶜ} where
  mem b _ := by
    obtain ⟨x⟩ := LanglandsTheory.nonempty_rationalPoint X
    obtain ⟨t, ht⟩ := LanglandsTheory.LoopFamilies.exists_uniformizer (ratPoint x)
    rintro _ ⟨q, rfl⟩
    refine not_not.2 (range_classWindow_subset hH ht b.property ⟨q, ?_⟩)
    exact (congrArg (fun f => f.left q) (prod.lift_snd (liftOpen
      b.obj.property.isDiscIn.le_preimage_point) (classWindow b.property))).symm
  exists_smooth a ha hR p := by
    obtain ⟨b, m, hm, hs, hp⟩ := exists_eq_openPoint hV hs hH P hR a.2 ha p
    exact ⟨b, ⟨m, hm⟩, hs, hp⟩

variable (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)

/-- The classes of the charted points. -/
abbrev chartedMovingClass : NaturalClass H (chartedOpen V 𝒜 F hH) :=
  (movingClass hV hs).restrict (isChartedIn.map hH)

/-- **The map from the charted points of the level to the ambient.** -/
abbrev chartedOpenWindow : ((chartedMovingClass hV hs hH 𝒜 F).levelPart ρ N).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (.of k)).obj (openAmbient V ρ N))).toBasedCategory :=
  (restrictedInclusion (isChartedIn.map hH) (movingClass hV hs).level_of_hom).comp
    (openWindow hV hs ρ N)

include P in
/-- **The charted points of the level cover the closed part of the ambient.** -/
theorem coversLocus_chartedOpenWindow :
    CoversLocus (chartedOpenWindow hV hs hH (ρ := ρ) (N := N) 𝒜 F)
      {a | Set.range a.2.left ⊆ (openCompl V ρ N : Set (openAmbient V ρ N).left)ᶜ} :=
  (coversLocus_openWindow hV hs hH P).comp
    ((holdsSmoothLocally_isChartedIn hH).coversLocus (isChartedIn.map hH)
      (movingClass hV hs).level_of_hom)

end SatakeTheory.OpenWindow

end
