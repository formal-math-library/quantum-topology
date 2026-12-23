import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ChartFrames
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.GerbeReduction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.OpenLoops
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Reductions

/-!
# Residue forms on two charts

The residue form of a covector of the stack of bundles on two charts is linear over the parameters
and compatible with changes of the frames and of the parameters.  It vanishes on the tangent vectors
that come from the charts, and it has all values of the covector.

## Main results

* `SatakeTheory.CoarseFunctor.ChartFrames.form_translate`
* `SatakeTheory.CoarseFunctor.ChartFrames.form_map`
* `SatakeTheory.CoarseFunctor.ChartFrames.form_disc`, `SatakeTheory.CoarseFunctor.ChartFrames.form_off`
* `SatakeTheory.CoarseFunctor.ChartFrames.exists_forall_toFun_eq`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open ClassicalLanglands.CurveBridge BunUnipotent DerivedGeometry DerivedGeometry.ClassicalPrestack
open ClassicalLanglands.Picard (TwoChartCover)

namespace SatakeTheory.CoarseFunctor.ChartFrames

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {D : TwoChartCover X.hom} {R R' : CommAlgCat.{u} k} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R)}
  {g : Points k H (overlapAlg D R)} (s : ChartFrames D E g)
  (η : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R E))

/-- The residue form is linear over the parameters. -/
theorem form_smul (a : R) (v : tangentSpace k H (overlapAlg D R)) :
    s.form η ((overlapConst D R).hom a • v) = a * s.form η v :=
  DiscCover.residueForm_smul (C := chartCover D R) (overlapConst D R) (𝟙 _)
    (chartCover_puncι_snd D R) (.ofFrame _ E s.frame₁_proj)
    (DiscCover.puncturedFrame_proj _ E s.frame₁_proj) η a v

/-- **In other frames the residue form is conjugate.** -/
theorem form_translate {g' : Points k H (overlapAlg D R)} (s' : ChartFrames D E g')
    (c : Points k H (chartAlg₁ D R)) (h : s'.frame₁ = lift s.frame₁ (groupPoint c) ≫ E.act)
    (v : tangentSpace k H (overlapAlg D R)) : s'.form η v =
      s.form η (tangentAdjoint (pointsMap k H (overlapRes₁ D R).hom c) v) :=
  DiscCover.residueForm_ofFrame_act (C := chartCover D R) (overlapConst D R) (𝟙 _)
    (chartCover_puncι_snd D R) (𝟙 _) (overlapRes₁ D R)
    ((Category.id_comp _).trans (Category.comp_id _).symm) E s.frame₁_proj s'.frame₁_proj η c
    (Category.id_comp _) h v

/-- The residue form vanishes on tangent vectors that come from the second chart. -/
theorem form_disc (v : tangentSpace k H (chartAlg₁ D R)) :
    s.form η (tangentBaseChange (overlapRes₁ D R).hom v) = 0 :=
  DiscCover.residueForm_disc (C := chartCover D R) (overlapConst D R) (𝟙 _)
    (chartCover_puncι_snd D R) (chartRight (chartAlg X.hom D.U₁) R) (u₀ := 𝟙 _)
    ((Category.id_comp _).trans (chartIncl_snd _ _).symm) (overlapRes₁ D R)
    (chartRight_chartMap _ _) ((Category.id_comp _).trans (Category.comp_id _).symm)
    (.ofFrame _ E s.frame₁_proj) (DiscCover.puncturedFrame_proj _ E s.frame₁_proj) η v

/-- The residue form vanishes on tangent vectors that come from the first chart. -/
theorem form_off (v : tangentSpace k H (chartAlg₀ D R)) :
    s.form η (tangentAdjoint g⁻¹ (tangentBaseChange (overlapRes₀ D R).hom v)) = 0 := by
  let C := chartCover D R
  let t : C.off ⟶ (E.pullback C.offι).tot := (E.isPullback_pullbackFst C.offι).lift s.frame₀ (𝟙 _)
    (s.frame₀_proj.trans (Category.id_comp _).symm)
  have ht : t ≫ (E.pullback C.offι).proj = 𝟙 _ := IsPullback.lift_snd _ _ _ _
  refine DiscCover.residueForm_off (C := C) (overlapConst D R) (𝟙 _) (chartCover_puncι_snd D R)
    (chartRight (chartAlg X.hom D.U₀) R) (.ofFrame _ E s.frame₁_proj)
    (DiscCover.puncturedFrame_proj _ E s.frame₁_proj) η (u₀ := 𝟙 _)
    ((Category.id_comp _).trans (chartIncl_snd _ _).symm) (overlapRes₀ D R)
    (chartRight_chartMap _ _) ((Category.id_comp _).trans (Category.comp_id _).symm) ht g ?_ v
  refine (E.isPullback_pullbackFst C.offι).hom_ext ?_ ?_
  · refine (IsPullback.lift_fst _ _ _ _).trans (s.transition.trans (Eq.trans ?_
      (act_lift_mapOver (MapOver.ofPullback E C.offι) _ _).symm))
    refine congrArg₂ (lift · · ≫ E.act) ?_ (Category.id_comp _).symm
    exact ((Category.assoc _ _ _).trans (congrArg (C.toOff ≫ ·) (IsPullback.lift_fst _ _ _ _))).symm
  · rw [DiscCover.puncturedFrame_proj, act_lift_proj, Category.assoc, ht, Category.comp_id]

variable {E' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R')}
  {g' : Points k H (overlapAlg D R')} (s' : ChartFrames D E' g') (φ : R ⟶ R')

/-- **The residue form is compatible with maps of the parameters**, for covectors with the same
values on the deformations over the dual numbers. -/
theorem form_map (e : MapOver (X ◁ testHom φ) E' E) (he : s'.frame₁ ≫ e.hom =
      testHom ((chartFunctor (CurveBridge.chartAlg X.hom D.U₁)).map φ) ≫ s.frame₁)
    {η' : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R' E')}
    (hη : ∀ ⦃N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme (dual R))⦄
      (n : MapOver (X ◁ testHom (dualπ R)) E N) (δ : tangentVectors (dualπ R).hom)
      (δ' : tangentVectors ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.map
        (bunHom (dualπ R) n ≫ bunHom φ e)).hom), (∀ a, δ'.1 a = φ.hom (δ.1 a)) →
        η'.toFun (bunHom (dualπ R) n ≫ bunHom φ e) δ' = φ.hom (η.toFun (bunHom (dualπ R) n) δ))
    (v : tangentSpace k H (overlapAlg D R)) :
    s'.form η' (tangentBaseChange (overlapMap D φ).hom v) = φ.hom (s.form η v) :=
  DiscCover.residueForm_map (chartCoverMap D φ) (.ofFrame _ E s.frame₁_proj)
    (DiscCover.puncturedFrame_proj _ E s.frame₁_proj) (.ofFrame _ E' s'.frame₁_proj)
    (DiscCover.puncturedFrame_proj _ E' s'.frame₁_proj) e he hη (chartCover_puncι_snd D R)
    (chartCover_puncι_snd D R') (overlapMap D φ) (chartRight_map φ)
    ((Category.id_comp _).trans (Category.comp_id _).symm) v

/-- **The values of covectors are values of their residue forms**, on the same tangent vector for
all covectors and all maps of the parameters. -/
theorem exists_forall_toFun_eq [Algebra.Smooth k H]
    {w : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).obj} (f : w ⟶ bunPoint R E)
    (δ : tangentVectors ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.map f).hom) :
    ∃ v : tangentSpace k H (overlapAlg D R),
      ∀ {R' : CommAlgCat.{u} k}
        {E' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R')}
        {g' : Points k H (overlapAlg D R')} (s' : ChartFrames D E' g') (φ : R ⟶ R')
        (e : MapOver (X ◁ testHom φ) E' E) (_ : s'.frame₁ ≫ e.hom =
          testHom ((chartFunctor (CurveBridge.chartAlg X.hom D.U₁)).map φ) ≫ s.frame₁)
        (η' : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R' E'))
        (δ' : tangentVectors ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.map
          (f ≫ bunHom φ e)).hom) (_ : ∀ a, δ'.1 a = φ.hom (δ.1 a)),
        η'.toFun (f ≫ bunHom φ e) δ' =
          s'.form η' (tangentBaseChange (overlapMap D φ).hom v) := by
  obtain ⟨d, hd, hδ⟩ := exists_dualTangent_eq (q := BunPoint.Hom.map f) δ
  let C := chartCover D R
  let N₁ := MapOver.ofPullback (BunPoint.torsor w) (X ◁ testHom d)
  let n : MapOver (X ◁ testHom (dualπ R)) E _ := N₁.lift (BunPoint.Hom.torsor f) _
    ((DiscCover.whiskerLeft_testHom_comp d _).trans (congrArg (X ◁ testHom ·) hd))
  have : IsAffine C.off.left := inferInstanceAs (IsAffine (Spec _))
  have : IsAffine C.disc.left := inferInstanceAs (IsAffine (Spec _))
  obtain ⟨v, α, ρ', hα, hρ', -, hv⟩ := DiscCover.exists_loop_of_deformation (C := C)
    (overlapConst D R) (inferInstanceAs (IsIso (𝟙 (testScheme _)))) (chartCover_puncι_snd D R) n
    s.frame₁_proj
  refine ⟨v, fun s' φ e he η' δ' hδ' ↦ Eq.trans ?_ (DiscCover.loopValue_eq_familyValue_comp
    (chartCoverMap D φ) (.ofFrame _ _ s.frame₁_proj)
    (DiscCover.puncturedFrame_proj _ _ s.frame₁_proj) (.ofFrame _ _ s'.frame₁_proj)
    (DiscCover.puncturedFrame_proj _ _ s'.frame₁_proj) e he
    (DiscCover.closed_loop _ _ _ _) (DiscCover.thick_comp_loop (chartCoverMap D φ)
      (chartCover_puncι_snd D R) (chartCover_puncι_snd D _) (overlapMap D φ) (chartRight_map φ)
      ((Category.id_comp _).trans (Category.comp_id _).symm) v)
    (T := ⟨_, α, ρ', hρ', hv⟩) (n := n) hα.symm).symm⟩
  refine (η'.toFun_congr (BunPoint.Hom.ext ?_ ?_) (LinearMap.ext fun a ↦ ?_)).trans
    (η'.map_comp (bunHom d N₁) (bunHom (dualπ R ≫ φ) _) _)
  · exact (congrArg (· ≫ φ) hd.symm).trans (Category.assoc _ _ _)
  · exact (congrArg (e.hom ≫ ·) (MapOver.lift_hom_fst N₁ _ _ _).symm).trans
      (Category.assoc _ _ _).symm
  · refine (hδ' a).trans ((congrArg (fun δ ↦ φ.hom (δ.1 a)) hδ.symm).trans ?_)
    exact ((congrArg TrivSqZeroExt.snd (dualMap_apply φ (d.hom a))).trans (zero_add _)).symm

end SatakeTheory.CoarseFunctor.ChartFrames
