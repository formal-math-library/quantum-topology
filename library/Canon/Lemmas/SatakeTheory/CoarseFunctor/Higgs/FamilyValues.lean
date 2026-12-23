import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ChartFrames

/-!
# Values of covectors on families with frames

A family of bundles with frames on an open and on a disc has a transition.  The value of a covector
on a tangent vector of the family is the value of its residue form on the derivative of the
transition.

## Main definitions

* `SatakeTheory.CoarseFunctor.dualChart`: functions on a chart, along a map to dual numbers.
* `SatakeTheory.CoarseFunctor.thickMap`: the map of two charts over the dual numbers.

## Main results

* `SatakeTheory.CoarseFunctor.DiscCover.familyValue_eq_residueForm`
* `SatakeTheory.CoarseFunctor.ChartFrames.familyValue_eq_form`: families with frames on two charts.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open ClassicalLanglands.CurveBridge BunUnipotent BunUnipotent.Cospan
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open ClassicalLanglands.Picard (TwoChartCover)
open scoped MonObj

/-- Maps of a torsor with a section are determined on the section. -/
theorem AlgebraicGeometry.SchemeTorsor.hom_eq_of_section {B : Scheme.{u}} {G Y Y' : Over B}
    [GrpObj G] {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {f : Y ⟶ Y'} {p : Y ⟶ P.tot}
    (hp : p ≫ P.proj = 𝟙 Y) {m m' : MapOver f P Q} (h : p ≫ m.hom = p ≫ m'.hom) :
    m.hom = m'.hom := by
  obtain ⟨δ, hδ, -⟩ := P.existsUnique_translation (P.proj ≫ p) (𝟙 P.tot)
    (by rw [Category.assoc, hp, Category.comp_id, Category.id_comp])
  have key (m : MapOver f P Q) : m.hom = lift (P.proj ≫ p ≫ m.hom) δ ≫ Q.act := by
    rw [← Category.assoc, ← act_lift_mapOver, hδ, Category.id_comp]
  rw [key m, key m', h]

namespace SatakeTheory.CoarseFunctor.DiscCover

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))} [QuasiCompact X.hom]
  {R A Q : CommAlgCat.{u} k} {C : DiscCover (X ⊗ testScheme R)} {C' : DiscCover (X ⊗ testScheme A)}
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R)}
  {W : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme A)}

/-- **The value of a covector on a family with frames** is that of its residue form on the
derivative of the transition. -/
theorem familyValue_eq_residueForm (r : R ⟶ Q) {u : C.punctured ⟶ testScheme Q}
    (hu : u ≫ testHom r = C.puncι ≫ snd X (testScheme R))
    (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R E))
    {s₀ : C.off ⟶ E.tot} {s₁ : C.disc ⟶ E.tot} (h₀ : s₀ ≫ E.proj = C.offι)
    (h₁ : s₁ ≫ E.proj = C.discι) {g : C.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))}
    (hg : C.toDisc ≫ s₁ = lift (C.toOff ≫ s₀) g ≫ E.act)
    {s₀' : C'.off ⟶ W.tot} {s₁' : C'.disc ⟶ W.tot} (h₀' : s₀' ≫ W.proj = C'.offι)
    (h₁' : s₁' ≫ W.proj = C'.discι) {g' : C'.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))}
    (hg' : C'.toDisc ≫ s₁' = lift (C'.toOff ≫ s₀') g' ≫ W.act)
    {q : A ⟶ R} (d : A ⟶ dual R) (hd : d ≫ dualπ R = q) (φ : Hom (X ◁ testHom d) C.thick C')
    (v : tangentSpace k H Q)
    (hv : φ.punctured ≫ g' = (C.thickFst.punctured ≫ g) * loop r u hu v)
    (n : MapOver (X ◁ testHom q) E W) (hn : s₀ ≫ n.hom = C.closed.off ≫ φ.off ≫ s₀') :
    familyValue ξ n (dualTangent d hd) =
      residueForm r u hu (.ofFrame C E h₁) (C.puncturedFrame_proj E h₁) ξ v := by
  let P := E.pullback C.offι
  let T₀ : C.Glued P (C.puncturedFrame E h₁) := .ofFrame C E h₁
  let hτ := C.puncturedFrame_proj E h₁
  obtain ⟨T, m, hm, hT⟩ : ∃ (T : C.thick.Glued (P.pullback C.thickFst.off)
      (lift (constantFrame hτ) (loop r u hu v) ≫ (P.pullback C.thickFst.off).act))
      (m : MapOver (X ◁ testHom (dualπ R)) E T.torsor),
      T₀.off.hom ≫ m.hom = (constantMap P).hom ≫ T.off.hom ∧
        residueForm r u hu T₀ hτ ξ v = deformationValue ξ m :=
    ⟨_, _, (exists_reglued_constant T₀ hτ (closed_loop r u hu v)).choose_spec.choose_spec, rfl⟩
  -- the section on the open
  let p := (E.isPullback_pullbackFst C.offι).lift s₀ (𝟙 _) (by rw [h₀, Category.id_comp])
  have hp : p ≫ E.pullbackFst C.offι = s₀ := IsPullback.lift_fst _ _ _ _
  have hp' : p ≫ P.proj = 𝟙 _ := IsPullback.lift_snd _ _ _ _
  let p₁ := (P.isPullback_pullbackFst C.thickFst.off).lift (C.thickFst.off ≫ p) (𝟙 _)
    (by rw [Category.assoc, hp', Category.comp_id, Category.id_comp])
  have hp₁ : p₁ ≫ P.pullbackFst C.thickFst.off = C.thickFst.off ≫ p := IsPullback.lift_fst _ _ _ _
  have hp₁' : p₁ ≫ (P.pullback C.thickFst.off).proj = 𝟙 _ := IsPullback.lift_snd _ _ _ _
  have hpτ : C.puncturedFrame E h₁ = lift (C.toOff ≫ p) g ≫ P.act := by
    refine (E.isPullback_pullbackFst C.offι).hom_ext ?_ ?_
    · refine Eq.trans ?_ (act_lift_mapOver (MapOver.ofPullback E C.offι) _ _).symm
      rw [Category.assoc]
      exact (IsPullback.lift_fst _ _ _ _).trans (hg.trans (by rw [← hp]; rfl))
    · rw [act_lift_proj, Category.assoc, hp', Category.comp_id]
      exact hτ
  have hcf : constantFrame hτ = lift (C.thick.toOff ≫ p₁) (C.thickFst.punctured ≫ g) ≫
      (P.pullback C.thickFst.off).act := by
    refine (P.isPullback_pullbackFst C.thickFst.off).hom_ext ?_ ?_
    · refine (constantFrame_fst hτ).trans (Eq.trans ?_
        (act_lift_mapOver (MapOver.ofPullback P C.thickFst.off) _ _).symm)
      rw [hpτ, comp_lift_assoc, ← Category.assoc, C.thickFst.punctured_comp_toOff, Category.assoc,
        ← hp₁, Category.assoc]
      rfl
    · rw [act_lift_proj, Category.assoc, hp₁', Category.comp_id]
      exact constantFrame_proj hτ
  have hcf' : constantFrame hτ ≫ T.off.hom = lift (C.thick.toOff ≫ p₁ ≫ T.off.hom)
      (C.thickFst.punctured ≫ g) ≫ T.torsor.act :=
    (congrArg (· ≫ T.off.hom) hcf).trans ((act_lift_mapOver _ _ _).trans (by rw [Category.assoc]))
  obtain ⟨e, he, -⟩ := exists_mapOver φ h₀' h₁' hg' (E' := T.torsor) (s₀' := p₁ ≫ T.off.hom)
    (s₁' := T.frame) (by rw [Category.assoc, T.off.isPullback.w, ← Category.assoc, hp₁',
      Category.id_comp]) T.frame_proj (by
      rw [← T.comp_off, act_lift_mapOver, hcf', ← T.torsor.action.act_mul, hv])
  refine Eq.trans (Eq.symm ?_) hT.symm
  refine deformationValue_eq ξ m d e hd ?_
  let m' := m.compOver e (by rw [whiskerLeft_testHom_comp, hd])
  refine congrArg MapOver.hom (T₀.map_ext (n := m') (n' := n) ?_)
  refine hom_eq_of_section hp' (m := T₀.off.comp m') (m' := T₀.off.comp n) ?_
  have h2 : p ≫ (constantMap P).hom = C.closed.off ≫ p₁ := by
    refine (P.isPullback_pullbackFst C.thickFst.off).hom_ext ?_ ?_
    · rw [Category.assoc, constantMap_fst, Category.comp_id, Category.assoc, hp₁, ← Category.assoc,
        closed_comp_thickFst.1, Category.id_comp]
    · rw [Category.assoc, (constantMap P).isPullback.w, ← Category.assoc, hp', Category.id_comp,
        Category.assoc, hp₁', Category.comp_id]
  refine (congrArg (p ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom) hm).trans
    (Category.assoc _ _ _)))).trans (Eq.trans ?_ (Category.assoc _ _ _))
  rw [reassoc_of% h2, ← Category.assoc p₁, he, ← hn]
  exact congrArg (· ≫ n.hom) hp.symm

end SatakeTheory.CoarseFunctor.DiscCover

namespace SatakeTheory.CoarseFunctor

section Chart

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {Q A R : CommAlgCat.{u} k}

/-- Points of a chart with parameters are pairs of points. -/
theorem chart_hom_ext {T : Over (Spec (CommRingCat.of k))}
    {a b : T ⟶ testScheme ((chartFunctor Q).obj A)}
    (h : a ≫ testHom (chartLeft Q A) = b ≫ testHom (chartLeft Q A))
    (h' : a ≫ testHom (chartRight Q A) = b ≫ testHom (chartRight Q A)) : a = b := by
  refine (isPullback_chartIncl (𝟙 (affineBase Q)) A).hom_ext
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) h
  · rw [Category.assoc, Category.assoc, chartIncl_fst, Category.comp_id]
    exact h
  · rw [Category.assoc, Category.assoc, chartIncl_snd]
    exact h'

variable (Q) in
/-- Functions on a chart with parameters, along a map of the parameters to dual numbers. -/
def dualChart (d : A ⟶ dual R) : (chartFunctor Q).obj A ⟶ dual ((chartFunctor Q).obj R) :=
  CommAlgCat.ofHom (Algebra.TensorProduct.lift (chartLeft Q R ≫ dualι _).hom
    (d ≫ dualMap (chartRight Q R)).hom fun _ _ => Commute.all _ _)

variable (d : A ⟶ dual R)

theorem chartLeft_dualChart : chartLeft Q A ≫ dualChart Q d = chartLeft Q R ≫ dualι _ :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.lift_comp_includeLeft _ _ fun _ _ => Commute.all _ _)

theorem chartRight_dualChart : chartRight Q A ≫ dualChart Q d = d ≫ dualMap (chartRight Q R) :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.lift_comp_includeRight _ _ fun _ _ => Commute.all _ _)

/-- The map of a deformation of a chart to a chart with parameters. -/
def chartDual {T : Over (Spec (CommRingCat.of k))} (b : T ⟶ testScheme ((chartFunctor Q).obj R))
    (e : T ⟶ testScheme (dual R)) (h : b ≫ testHom (chartRight Q R) = e ≫ testHom (dualι R)) :
    T ⟶ testScheme ((chartFunctor Q).obj A) :=
  dualPoint (chartRight Q R) b e h ≫ testHom (dualChart Q d)

variable {T : Over (Spec (CommRingCat.of k))} {b : T ⟶ testScheme ((chartFunctor Q).obj R)}
  {e : T ⟶ testScheme (dual R)} (h : b ≫ testHom (chartRight Q R) = e ≫ testHom (dualι R))

theorem chartDual_left :
    chartDual d b e h ≫ testHom (chartLeft Q A) = b ≫ testHom (chartLeft Q R) := by
  rw [chartDual, Category.assoc]
  refine (congrArg (_ ≫ ·) ((affineMap_comp _ _).symm.trans (congrArg affineMap
    (chartLeft_dualChart d)))).trans ?_
  rw [affineMap_comp, dualPoint_dualι_assoc]

theorem chartDual_right : chartDual d b e h ≫ testHom (chartRight Q A) = e ≫ testHom d := by
  rw [chartDual, Category.assoc]
  refine (congrArg (_ ≫ ·) ((affineMap_comp _ _).symm.trans (congrArg affineMap
    (chartRight_dualChart d)))).trans ?_
  rw [affineMap_comp, dualPoint_dualMap_assoc]

omit h in
/-- A deformation of a chart lies over the parameters. -/
theorem chartRight_eq {j : affineBase Q ⟶ X} {a : T ⟶ X ⊗ testScheme (dual R)}
    (ha : b ≫ chartIncl j R = a ≫ X ◁ testHom (dualι R)) :
    b ≫ testHom (chartRight Q R) = (a ≫ snd _ _) ≫ testHom (dualι R) := by
  have h1 := congrArg (· ≫ snd _ _) ha
  simp only [Category.assoc, chartIncl_snd, whiskerLeft_snd] at h1
  exact h1.trans (Category.assoc _ _ _).symm

/-- Deformations of a chart map to the chart with parameters. -/
theorem chartDual_chartIncl (j : affineBase Q ⟶ X) {a : T ⟶ X ⊗ testScheme (dual R)}
    (ha : b ≫ chartIncl j R = a ≫ X ◁ testHom (dualι R)) (he : a ≫ snd _ _ = e) :
    chartDual d b e h ≫ chartIncl j A = a ≫ X ◁ testHom d := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, chartIncl_fst, whiskerLeft_fst]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j) (chartDual_left d h)).trans ?_)
    have h1 := congrArg (· ≫ fst _ _) ha
    simp only [Category.assoc, chartIncl_fst, whiskerLeft_fst] at h1
    exact (Category.assoc _ _ _).trans h1
  · rw [Category.assoc, Category.assoc, chartIncl_snd, whiskerLeft_snd, ← Category.assoc a, he]
    exact chartDual_right d h

/-- Deformations of charts are compatible with restrictions. -/
theorem chartDual_chartMap {Q' : CommAlgCat.{u} k} (a : Q ⟶ Q')
    {T' : Over (Spec (CommRingCat.of k))} (t : T' ⟶ T)
    {b' : T' ⟶ testScheme ((chartFunctor Q').obj R)} {e' : T' ⟶ testScheme (dual R)}
    (h' : b' ≫ testHom (chartRight Q' R) = e' ≫ testHom (dualι R))
    (hb : b' ≫ testHom ((chartMap a).app R) = t ≫ b) (he : e' = t ≫ e) :
    chartDual d b' e' h' ≫ testHom ((chartMap a).app A) = t ≫ chartDual d b e h := by
  have hl (A : CommAlgCat.{u} k) : testHom ((chartMap a).app A) ≫ testHom (chartLeft Q A) =
      testHom (chartLeft Q' A) ≫ testHom a := by
    rw [← affineMap_comp, ← affineMap_comp, chartLeft_chartMap]
  refine chart_hom_ext ?_ ?_
  · rw [Category.assoc, hl, ← Category.assoc, chartDual_left, Category.assoc, ← hl,
      ← Category.assoc, hb, Category.assoc, Category.assoc, chartDual_left]
  · rw [Category.assoc, ← affineMap_comp, chartRight_chartMap, Category.assoc, chartDual_right,
      chartDual_right, he, Category.assoc]

end Chart

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (D : TwoChartCover X.hom) {A R : CommAlgCat.{u} k} (d : A ⟶ dual R)

/-- The charts over the dual numbers map to the charts with parameters. -/
def thickMap : DiscCover.Hom (X ◁ testHom d) (chartCover D R).thick (chartCover D A) where
  off := chartDual d (chartCover D R).thickFst.off ((chartCover D R).thick.offι ≫ snd _ _)
    (chartRight_eq (chartCover D R).thickFst.off_comp)
  disc := chartDual d (chartCover D R).thickFst.disc ((chartCover D R).thick.discι ≫ snd _ _)
    (chartRight_eq (chartCover D R).thickFst.disc_comp)
  punctured := chartDual d ((chartCover D R).thickFst.punctured ≫ 𝟙 _)
    ((chartCover D R).thick.puncι ≫ snd _ _)
    (DiscCover.thickFst_punctured_comp _ _ (chartCover_puncι_snd D R))
  off_comp := chartDual_chartIncl d _ _ (chartCover D R).thickFst.off_comp rfl
  disc_comp := chartDual_chartIncl d _ _ (chartCover D R).thickFst.disc_comp rfl
  punctured_comp_toOff := chartDual_chartMap d _ _ _ _ ((congrArg (· ≫ (chartCover D R).toOff)
    (Category.comp_id _)).trans (chartCover D R).thickFst.punctured_comp_toOff)
    (Category.assoc _ _ _)
  punctured_comp_toDisc := chartDual_chartMap d _ _ _ _ ((congrArg (· ≫ (chartCover D R).toDisc)
    (Category.comp_id _)).trans (chartCover D R).thickFst.punctured_comp_toDisc)
    ((congrArg (· ≫ snd _ _) (chartCover D R).thick.isPullback.w).trans (Category.assoc _ _ _))

variable {q : A ⟶ R} (hd : d ≫ dualπ R = q)

include hd in
/-- The closed fibre of the map of the charts over the dual numbers. -/
theorem closed_thickMap_off : (chartCover D R).closed.off ≫ (thickMap D d).off =
    testHom ((chartFunctor (chartAlg X.hom D.U₀)).map q) := by
  refine chart_hom_ext ((Category.assoc _ _ _).trans ?_) ((Category.assoc _ _ _).trans ?_)
  · refine (congrArg ((chartCover D R).closed.off ≫ ·) (chartDual_left d _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ testHom (chartLeft _ R))
      DiscCover.closed_comp_thickFst.1).trans ((Category.id_comp _).trans ?_))
    exact (congrArg affineMap (chartLeft_map q).symm).trans (affineMap_comp _ _)
  · refine (congrArg ((chartCover D R).closed.off ≫ ·) (chartDual_right d _)).trans ?_
    have h1 : (chartCover D R).closed.off ≫ (chartCover D R).thick.offι ≫ snd _ _ =
        testHom (chartRight _ R) ≫ testHom (dualπ R) := by
      rw [← Category.assoc, (chartCover D R).closed.off_comp, Category.assoc, whiskerLeft_snd,
        ← Category.assoc]
      exact congrArg (· ≫ _) (chartIncl_snd _ _)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ testHom d) h1).trans
      ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (_ ≫ ·) ((affineMap_comp _ _).symm.trans (congrArg affineMap hd))).trans
      ((affineMap_comp _ _).symm.trans ((congrArg affineMap (chartRight_map q).symm).trans
        (affineMap_comp _ _)))

variable {D} {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R)}
  {g : Points k H (overlapAlg D R)} (s : ChartFrames D E g)
  {W : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme A)}
  {g' : Points k H (overlapAlg D A)} (s' : ChartFrames D W g')

/-- **The value of a covector on a family with frames on two charts** is that of its residue form on
the derivative of the transition. -/
theorem ChartFrames.familyValue_eq_form
    (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R E))
    (v : tangentSpace k H (overlapAlg D R)) (hv : pointsMap k H (dualChart _ d).hom g' =
      pointsMap k H (inlAlgHom k _) g * tangentPoint v) (n : MapOver (X ◁ testHom q) E W)
    (hn : s.frame₀ ≫ n.hom =
      testHom ((chartFunctor (chartAlg X.hom D.U₀)).map q) ≫ s'.frame₀) :
    familyValue ξ n (dualTangent d hd) = s.form ξ v := by
  refine DiscCover.familyValue_eq_residueForm (overlapConst D R) (chartCover_puncι_snd D R) ξ
    s.frame₀_proj s.frame₁_proj s.transition s'.frame₀_proj s'.frame₁_proj s'.transition d hd
    (thickMap D d) v ?_ n ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((testHom_groupPoint _ g').trans
      ((congrArg groupPoint hv).trans (groupPoint_mul _ _)))).trans ?_)
    refine (MonObj.comp_mul _ _ _).trans (congrArg (· * _) ?_)
    refine (congrArg (_ ≫ ·) (testHom_groupPoint (dualι _) g).symm).trans
      ((dualPoint_dualι_assoc _ _ _ _ _).trans ?_)
    exact congrArg (· ≫ groupPoint g) (Category.comp_id _)
  · exact hn.trans ((congrArg (· ≫ s'.frame₀) (closed_thickMap_off D d hd).symm).trans
      (Category.assoc _ _ _))

end SatakeTheory.CoarseFunctor

end
