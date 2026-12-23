import Canon.Lemmas.LanglandsTheory.SegalLocal.DiscRestrict
import Canon.Lemmas.MainEquivalence.Hecke.PointDisc
import Canon.Lemmas.SatakeTheory.OpenWindow.MovingClass

/-!
# The disc at a moving point as a chart

The curve over an algebra is covered by the complement of the graph of a point and the disc at it.
In an affine open with a coordinate the disc is that of power series and the punctured disc that of
Laurent series.  So a torsor on the disc with a trivialisation on the punctured disc gives a point
of the affine Grassmannian, naturally, and every point comes from one such class.

## Main definitions and results

* `SatakeTheory.MainEquivalence.exists_pointCharts`: the covering.
* `SatakeTheory.MainEquivalence.seriesClass`: the point of the affine Grassmannian, with
  `SatakeTheory.MainEquivalence.bijective_seriesClass`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral SatakeTheory.OpenWindow
open BeilinsonDrinfeldGrassmannian (HasGlueCharts isPullback_of_preimage)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre (puncture allPunctured)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **The disc at a moving point and the complement of its graph are charts of the curve.** -/
theorem exists_pointCharts {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X} {I : Type u} [Fintype I]
    [Nonempty I] {y : I → (testScheme R ⟶ X)} (hy : ∀ i, y i = x)
    {b : testScheme (functionsFunctor.obj (pointDisc x)) ⟶ X ⊗ testScheme R}
    (hb : IsDiscToCurve (pointDisc x) (𝟙 R) b) :
    HasGlueCharts (graphsComplementι y) b ∧
      ∃ j : testScheme (functionsFunctor.obj (allPunctured (pointDisc x))) ⟶ graphsComplement y,
        IsPullback j (functionsTestHom X (puncture (pointDisc x))) (graphsComplementι y) b := by
  let φ : I → {p // p ∈ (pointDisc x).points} := fun _ => ⟨x, Finset.mem_singleton_self x⟩
  have hφ : Function.Surjective φ := fun p =>
    ⟨Classical.arbitrary I, Subtype.ext (Finset.mem_singleton.1 p.2).symm⟩
  obtain rfl : y = (pointDisc x).tuple ∘ φ := funext hy
  obtain ⟨i, hi, h⟩ := exists_eq_toDisc_comp hb
  rw [PuncturedDiscData.testHom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
  subst h
  have := isIso_toDisc hi rfl
  have : IsIso (PuncturedDiscData.toDisc hi) :=
    have : IsIso ((Over.forget (Spec (CommRingCat.of k))).map (PuncturedDiscData.toDisc hi)) := this
    isIso_of_reflects_iso _ (Over.forget (Spec (CommRingCat.of k)))
  refine ⟨?_, ?_⟩
  · let pU := graphsComplementUnlabel φ hφ (pointDisc x).tuple
    have : IsIso pU := ⟨graphsComplementRelabel φ _,
      graphsComplement.hom_ext (by
        rw [Category.assoc, graphsComplementRelabel_ι, graphsComplementUnlabel_ι,
          Category.id_comp]),
      graphsComplement.hom_ext (by
        rw [Category.assoc, graphsComplementUnlabel_ι, graphsComplementRelabel_ι,
          Category.id_comp])⟩
    have : IsOpenImmersion (𝟙 (X ⊗ testScheme R) : X ⊗ testScheme R ⟶ _).left := by
      rw [Over.id_left]
      infer_instance
    refine (hi.hasGlueCharts (exists_regular_equation (R := R) (pointDisc x).tuple)).of_isPullback
      (c₀ := 𝟙 _) (pU := pU) (pD := PuncturedDiscData.toDisc hi)
      (IsPullback.of_horiz_isIso ⟨?_⟩) (IsPullback.of_horiz_isIso ⟨?_⟩)
    · rw [Category.comp_id]
      exact graphsComplementUnlabel_ι φ hφ _
    · exact (Category.comp_id _).symm
  · have hp := LanglandsTheory.functionsTestHom_samePoints (puncture (pointDisc x)) rfl hi
    have hr := LanglandsTheory.opensRange_toDisc_punctured (R := R) (s := {x}) subset_rfl hi
    have : IsOpenImmersion (functionsTestHom X (puncture (pointDisc x))).left := by
      have : IsOpenImmersion ((functionsTestHom X (puncture (pointDisc x))).left ≫
          (PuncturedDiscData.toDisc hi).left) := by
        rw [← Over.comp_left, hp]
        infer_instance
      exact IsOpenImmersion.of_comp _ (PuncturedDiscData.toDisc hi).left
    let c := functionsTestHom X (puncture (pointDisc x)) ≫
      PuncturedDiscData.toDisc hi ≫ discTupleOverι i
    have hc (p) : c.left p ∈ graphsComplementOpens ((pointDisc x).tuple ∘ φ) := by
      refine graphsComplementOpens_le_comp φ _ ?_
      have h : (functionsTestHom X (puncture (pointDisc x)) ≫ PuncturedDiscData.toDisc hi).left p ∈
          i ⁻¹ᵁ graphsComplementOpens (pointDisc x).tuple := by
        rw [hp]
        exact hr.le ⟨p, rfl⟩
      exact h
    refine ⟨Over.homMk (IsOpenImmersion.lift (graphsComplementι ((pointDisc x).tuple ∘ φ)).left
      c.left ?_) ?_, (isPullback_of_preimage ?_ fun z p h => ?_).flip⟩
    · rintro _ ⟨p, rfl⟩
      exact (Set.ext_iff.1 (Scheme.Opens.range_ι _) _).2 (hc p)
    · exact (IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (Over.w c)
    · exact (Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)).symm
    · obtain ⟨p', hp'⟩ := hr.ge (show (PuncturedDiscData.toDisc hi).left z ∈
          i ⁻¹ᵁ graphsComplementOpens (pointDisc x).tuple from
        graphsComplementOpens_comp_le φ hφ _ (h ▸ p.2))
      refine ⟨p', (PuncturedDiscData.toDisc hi).left.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hp]
      exact hp'

/-- The disc at a point in the curve. -/
def pointDiscι {R : CommAlgCat.{u} k} (x : testScheme R ⟶ X) :
    testScheme (functionsFunctor.obj (pointDisc x)) ⟶ X ⊗ testScheme R :=
  (exists_isDiscToCurve (pointDisc x)).choose

theorem isDiscToCurve_pointDiscι {R : CommAlgCat.{u} k} (x : testScheme R ⟶ X) :
    IsDiscToCurve (pointDisc x) (𝟙 R) (pointDiscι x) :=
  (exists_isDiscToCurve (pointDisc x)).choose_spec

section Band

variable {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X} {I : Type u} [Fintype I] [Nonempty I]
  {y : I → (testScheme R ⟶ X)} (hy : ∀ i, y i = x)

/-- The punctured disc in the complement of the graphs of the point. -/
def pointBand : testScheme (functionsFunctor.obj (allPunctured (pointDisc x))) ⟶
    graphsComplement y :=
  (exists_pointCharts hy (isDiscToCurve_pointDiscι x)).2.choose

/-- It is the part of the disc off the point. -/
theorem isPullback_pointBand : IsPullback (pointBand hy)
    (functionsTestHom X (puncture (pointDisc x))) (graphsComplementι y) (pointDiscι x) :=
  (exists_pointCharts hy (isDiscToCurve_pointDiscι x)).2.choose_spec

end Band

section Series

variable {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  {D E : PuncturedDiscData X} (hD : IsDiscIn V D) (hE : IsDiscIn V E)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The disc at a point of an open lies in the open. -/
theorem isDiscIn_pointDisc {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
    (hx : ⊤ ≤ x.left ⁻¹ᵁ V) : IsDiscIn V (pointDisc x) where
  punctured := rfl
  card_points := Finset.card_singleton _
  le_preimage _ hq := (Finset.mem_singleton.1 hq) ▸ hx

/-- The disc of series as the disc around a point. -/
def seriesOn : discOver k D.algebra ⟶ testScheme (functionsFunctor.obj D) :=
  algHomEquivSpec (openSeries hD hV hs).toAlgHom

/-- The punctured disc of series as that around a point. -/
def seriesOff :
    puncturedDiscOver k D.algebra ⟶ testScheme (functionsFunctor.obj (allPunctured D)) :=
  algHomEquivSpec (openLaurent hD hV hs).toAlgHom

instance : IsIso (seriesOn hV hs hD) :=
  PointFibre.isIso_algHomEquivSpec (openSeries hD hV hs)

instance : IsIso (seriesOff hV hs hD) :=
  PointFibre.isIso_algHomEquivSpec (openLaurent hD hV hs)

/-- They commute with the inclusions of the punctured discs. -/
theorem seriesOff_comp : seriesOff hV hs hD ≫ functionsTestHom X (puncture D) =
    puncturedDiscInclusion k D.algebra ≫ seriesOn hV hs hD :=
  (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec
    (AlgHom.ext (openLaurent_puncture hD hV hs))).trans (algHomEquivSpec_comp _ _))

/-- The discs of series are natural in the parameters. -/
theorem seriesOn_naturality (f : D ⟶ E) :
    seriesOn hV hs hE ≫ functionsTestHom X f = discOverMap f.map ≫ seriesOn hV hs hD :=
  (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec
    (openSeries_comp hD hE hV hs f)).trans (algHomEquivSpec_comp _ _))

/-- So are the punctured discs. -/
theorem seriesOff_naturality (f : D ⟶ E) (f' : allPunctured D ⟶ allPunctured E)
    (hf : f'.map = f.map) :
    seriesOff hV hs hE ≫ functionsTestHom X f' = puncturedDiscOverMap f.map ≫ seriesOff hV hs hD :=
  (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec
    ((openLaurent_comp hD hE hV hs f f' hf).trans
      (congrArg (AlgHom.comp · (openLaurent hD hV hs).toAlgHom)
        (mapAlgHom_eq_mapCoeffAlgHom f.map.hom)))).trans (algHomEquivSpec_comp _ _))

/-- The point of the affine Grassmannian of a torsor on a disc with a section off the point. -/
def seriesClass {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (c : TrivialisedTorsor.Class G (functionsTestHom X (puncture D))) :
    (torsorGrassmannian G).obj D.algebra :=
  c.pullback (seriesOn hV hs hD) (seriesOff hV hs hD) (seriesOff_comp hV hs hD)

/-- **The point is natural in the parameters.** -/
theorem seriesClass_pullback {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (c : TrivialisedTorsor.Class G (functionsTestHom X (puncture D))) (f : D ⟶ E)
    (f' : allPunctured D ⟶ allPunctured E) (hf : f'.map = f.map)
    (w : functionsTestHom X f' ≫ functionsTestHom X (puncture D) =
      functionsTestHom X (puncture E) ≫ functionsTestHom X f) :
    seriesClass hV hs hE (c.pullback (functionsTestHom X f) (functionsTestHom X f') w) =
      (torsorGrassmannian G).map f.map (seriesClass hV hs hD c) :=
  PointFibre.pullback_pullback_eq c _ rfl (seriesOff_comp hV hs hD) (seriesOff_comp hV hs hE)
    (puncturedDiscOverMap_comp f.map) (seriesOn_naturality hV hs hD hE f)
    (seriesOff_naturality hV hs hD hE f f' hf)

/-- **Every point comes from exactly one class.** -/
theorem bijective_seriesClass {G : Over (Spec (CommRingCat.of k))} [GrpObj G] :
    Function.Bijective (seriesClass (G := G) hV hs hD) := by
  have w : inv (seriesOff hV hs hD) ≫ puncturedDiscInclusion k D.algebra =
      functionsTestHom X (puncture D) ≫ inv (seriesOn hV hs hD) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, seriesOff_comp, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  refine Function.bijective_iff_has_inverse.2 ⟨fun c => TrivialisedTorsor.Class.pullback
    (j := puncturedDiscInclusion k D.algebra) c (inv (seriesOn hV hs hD))
    (inv (seriesOff hV hs hD)) w, fun c => ?_, fun c => ?_⟩
  · exact (TrivialisedTorsor.Class.pullback_pullback _ _ _ _ _ _ _).trans
      (TrivialisedTorsor.Class.pullback_eq_self _ (IsIso.inv_hom_id _) (IsIso.inv_hom_id _) _)
  · exact (TrivialisedTorsor.Class.pullback_pullback _ _ _ _ _ _ _).trans
      (TrivialisedTorsor.Class.pullback_eq_self _ (IsIso.hom_inv_id _) (IsIso.hom_inv_id _) _)

end Series

end SatakeTheory.MainEquivalence

end
