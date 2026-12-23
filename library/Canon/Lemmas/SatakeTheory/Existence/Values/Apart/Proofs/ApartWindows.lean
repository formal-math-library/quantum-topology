import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.ApartMaps
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.ApartPoints
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.GluedWindows
import Canon.Lemmas.SatakeTheory.OpenWindow.Proofs.LevelWindow

/-!
# Windows of families of points of the Grassmannian with disjoint labels

Let a prestack in groupoids consist of the families of points of the Grassmannian with disjoint
labels.  Over affine opens of the curve with coordinates the part of the product of the windows
where the points of the curve are different is a window for the families.

## Main definitions and results

* `SatakeTheory.chartedPoints`: the families of charted points over opens of the curve.
* `SatakeTheory.IsApart.exists_isGluedWindow`: their windows.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement
open SatakeTheory.OpenWindow

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type}
  {Q : ClassicalPrestack k}
  (T : ι → (Q.toBasedCategory ⥤ᵇ (grassmannianGerbe k H X 0).toBasedCategory))
  (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ)

section Open

variable (V : ι → X.left.Opens)

/-- The points whose labels lie in given opens. -/
@[reducible] def openPoints : ClassicalPrestack k :=
  jointPart T (L := fun i a => IsLabelIn (V i) a.obj) fun _ _ _ f h => h.of_hom f.hom

/-- Their images. -/
@[reducible] def toOpen (i : ι) : (openPoints T V).toBasedCategory ⥤ᵇ
    (openGrassmannian H (V i)).toBasedCategory :=
  toPart T (L := fun i a => IsLabelIn (V i) a.obj) (fun _ _ _ f h => h.of_hom f.hom) i

/-- The points whose images have charts with spinors. -/
@[reducible] def chartedPoints : ClassicalPrestack k :=
  jointPart (toOpen T V) (L := fun i => isChartedIn (V i) 𝒜 F) fun _ => isChartedIn.map hH

/-- Their images. -/
@[reducible] def toCharted (i : ι) : (chartedPoints T hH 𝒜 F V).toBasedCategory ⥤ᵇ
    (chartedOpen (V i) 𝒜 F hH).toBasedCategory :=
  toPart (toOpen T V) (L := fun i => isChartedIn (V i) 𝒜 F) (fun _ => isChartedIn.map hH) i

end Open

/-- The point of the curve under a point of a window. -/
theorem toScheme_comp_label {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
    (hs : IsCoordinate X.hom s) {N : ℕ} (b : (openSchemeWindow hV hs hH 𝒜 F P hρ N).source.obj) :
    (show testScheme _ ⟶ openAmbient V ρ N from
      ((openSchemeWindow hV hs hH 𝒜 F P hρ N).toScheme.obj b).2) ≫ prod.fst ≫ openCurveι V =
        (grassmannianLabels k H X 0).point (0 : Fin 1) b.1.obj.obj.obj := by
  have h := b.1.obj.obj.property
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ openCurveι V) (prod.lift_fst _ _)).trans
    ((liftOpen_comp _).trans ?_))
  exact (h.eq_point _).symm

variable {T}

/-- The point of the curve under a point with roots. -/
theorem windowPoint_comp_label {V : ι → X.left.Opens} {s : ∀ i, Γ(X.left, V i)}
    (hV : ∀ i, IsAffineOpen (V i)) (hs : ∀ i, IsCoordinate X.hom (s i)) (N : ι → ℕ)
    (b : (windowSource (fun i => openSchemeWindow (hV i) (hs i) hH 𝒜 F P hρ (N i))
      (toCharted T hH 𝒜 F V)).obj) (i : ι) :
    windowPoint i b ≫ prod.fst ≫ openCurveι (V i) =
      (imageLabels T).point i b.1.obj.obj.obj :=
  (Category.assoc _ _ _).trans (congrArg (testHom (eqToHom ((T i).w_obj b.1.obj.obj.obj)) ≫ ·)
    (toScheme_comp_label hH 𝒜 F P hρ (hV i) (hs i) _))

variable (hT : IsApart T)

include hT in
/-- **The part of the product of windows where the points of the curve are different** is a window
for families of points with disjoint labels. -/
theorem IsApart.exists_isGluedWindow [Finite ι] {V : ι → X.left.Opens} {s : ∀ i, Γ(X.left, V i)}
    (hV : ∀ i, IsAffineOpen (V i)) (hs : ∀ i, IsCoordinate X.hom (s i)) (N : ι → ℕ)
    {Z : Over (Spec (CommRingCat.of k))} {pr : ∀ i, Z ⟶ openAmbient (V i) ρ (N i)}
    (hZ : Nonempty (IsLimit (Fan.mk Z pr))) :
    ∃ (W : Over (Spec (CommRingCat.of k))) (j : W ⟶ Z), IsOpenImmersion j.left ∧
      IsGluedWindow (fun i => openSchemeWindow (hV i) (hs i) hH 𝒜 F P hρ (N i))
        (toCharted T hH 𝒜 F V) fun i => j ≫ pr i := by
  obtain ⟨hZ⟩ := hZ
  let x (i : ι) : Z ⟶ X := pr i ≫ prod.fst ≫ openCurveι (V i)
  refine ⟨apartPart x, apartPartι x, inferInstanceAs (IsOpenImmersion (apartOpen x).ι), ?_,
    fun b => ?_, fun {R} w b φ h => ?_⟩
  · intro Y f g h
    refine Over.OverMorphism.ext ((cancel_mono (apartOpen x).ι).1 (congrArg Over.Hom.left
      (show f ≫ apartPartι x = g ≫ apartPartι x from Fan.IsLimit.hom_ext hZ _ _ fun i => ?_)))
    exact (Category.assoc _ _ _).trans ((h i).trans (Category.assoc _ _ _).symm)
  · let z := Fan.IsLimit.lift hZ fun i => windowPoint (V := fun i =>
      openSchemeWindow (hV i) (hs i) hH 𝒜 F P hρ (N i)) (T := toCharted T hH 𝒜 F V) i b
    have hz (i : ι) : z ≫ pr i = windowPoint i b := Fan.IsLimit.fac hZ _ i
    have hl (i : ι) : z ≫ x i = (imageLabels T).point i b.1.obj.obj.obj :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hz i)).trans
        (windowPoint_comp_label hH 𝒜 F P hρ hV hs N b i))
    obtain ⟨w, hw⟩ := exists_comp_apartPartι x z fun i j hij => by
      rw [hl, hl]
      exact hT.isDisjoint hij _
    exact ⟨w, fun i => (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pr i) hw).trans (hz i))⟩
  · have hl (i : ι) : testHom (φ i) ≫ (grassmannianLabels k H X 0).point (0 : Fin 1)
        (b i).1.obj.obj.obj = w ≫ apartPartι x ≫ x i := by
      have e : schemePoint (openSchemeWindow (hV i) (hs i) hH 𝒜 F P hρ (N i)).toScheme (b i) =
          ((openSchemeWindow (hV i) (hs i) hH 𝒜 F P hρ (N i)).toScheme.obj (b i)).2 :=
        Functor.map_id_apply ((Scheme.schemePoints (.of k)).obj (openAmbient (V i) ρ (N i))) _ _
      refine (congrArg (testHom (φ i) ≫ ·) (toScheme_comp_label hH 𝒜 F P hρ (hV i) (hs i)
        (b i)).symm).trans ((Category.assoc _ _ _).symm.trans ?_)
      exact (congrArg (· ≫ prod.fst ≫ openCurveι (V i)) ((congrArg (testHom (φ i) ≫ ·) e.symm).trans
        (h i))).trans ((Category.assoc _ _ _).trans
          (congrArg (w ≫ ·) (Category.assoc _ _ _)))
    obtain ⟨q, e, g, hg⟩ := hT.exists_glue (fun i => (b i).1.obj.obj.obj) φ fun i j hij =>
      (congrArg₂ (fun y z : testScheme R ⟶ X => LiesOffGraphs (fun _ : PUnit.{1} => y.left) (𝟙 _)
        z.left) (hl i) (hl j)).mpr (liesOffGraphs_apartPart x w hij)
    exact ⟨⟨⟨q, fun i => (b i).1.obj.obj.property.of_hom (g i).hom⟩, fun i =>
      isChartedIn.map hH (ObjectProperty.homMk (g i)) (b i).1.obj.property⟩, e,
      fun i => ObjectProperty.homMk (ObjectProperty.homMk (g i)), hg⟩

end SatakeTheory

end
