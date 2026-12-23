import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ChartCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.PointFormRules

/-!
# Bundles with frames on two charts

A bundle on a curve with parameters and frames on two charts is given by the point of the group on
their intersection by which the frames differ.  A covector of the stack of bundles has a residue
form in the frame on the second chart.

## Main definitions

* `SatakeTheory.CoarseFunctor.ChartFrames`: frames on two charts.
* `SatakeTheory.CoarseFunctor.ChartFrames.form`: the residue form of a covector.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_chartFrames`: every transition comes from a bundle.
* `SatakeTheory.CoarseFunctor.ChartFrames.exists_mapOver`: maps of bundles with frames.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open ClassicalLanglands.CurveBridge BunUnipotent DerivedGeometry DerivedGeometry.ClassicalPrestack
open ClassicalLanglands.Picard (TwoChartCover)

open scoped MonObj in
/-- Two sections of a torsor that differ by a point, and their translates. -/
theorem AlgebraicGeometry.SchemeTorsor.act_lift_translate {B : Scheme.{u}} {G Y : Over B} [GrpObj G]
    (P : SchemeTorsor G Y) {T T₀ T₁ : Over B} {a₀ : T ⟶ T₀} {a₁ : T ⟶ T₁} {s₀ : T₀ ⟶ P.tot}
    {s₁ : T₁ ⟶ P.tot} {g g' : T ⟶ G} (h : a₁ ≫ s₁ = lift (a₀ ≫ s₀) g ≫ P.act) {c₀ : T₀ ⟶ G}
    {c₁ : T₁ ⟶ G} (hc : (a₀ ≫ c₀) * g' = g * (a₁ ≫ c₁)) :
    a₁ ≫ lift s₁ c₁ ≫ P.act = lift (a₀ ≫ lift s₀ c₀ ≫ P.act) g' ≫ P.act := by
  rw [comp_lift_assoc, comp_lift_assoc, h, ← P.action.act_mul, ← P.action.act_mul, hc]

namespace SatakeTheory.CoarseFunctor

open scoped MonObj in
/-- **Maps of torsors with sections on an open and on a disc** that differ by a point of the
group. -/
theorem DiscCover.exists_mapOver {k : Type u} [Field k] {Y Y' : Over (Spec (CommRingCat.of k))}
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H] {f : Y' ⟶ Y}
    {C : DiscCover Y} {C' : DiscCover Y'} (φ : Hom f C' C)
    {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} {s₀ : C.off ⟶ E.tot}
    {s₁ : C.disc ⟶ E.tot} {g : C.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))}
    (h₀ : s₀ ≫ E.proj = C.offι) (h₁ : s₁ ≫ E.proj = C.discι)
    (h : C.toDisc ≫ s₁ = lift (C.toOff ≫ s₀) g ≫ E.act)
    {E' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y'} {s₀' : C'.off ⟶ E'.tot}
    {s₁' : C'.disc ⟶ E'.tot} (h₀' : s₀' ≫ E'.proj = C'.offι) (h₁' : s₁' ≫ E'.proj = C'.discι)
    (h' : C'.toDisc ≫ s₁' = lift (C'.toOff ≫ s₀') (φ.punctured ≫ g) ≫ E'.act) :
    ∃ e : MapOver f E' E, s₀' ≫ e.hom = φ.off ≫ s₀ ∧ s₁' ≫ e.hom = φ.disc ≫ s₁ := by
  have := flat_hopfGroup (k := k) (H := H)
  have := locallyOfFinitePresentation_hopfGroup (k := k) (H := H)
  let G := (Spec (.of H)).asOver (Spec (.of k))
  -- the torsors are glued from trivial ones
  let σ := lift (C.toOff ≫ unitSection G C.off) g ≫ (trivial G C.off).act
  let σ' := lift (C'.toOff ≫ unitSection G C'.off) (φ.punctured ≫ g) ≫ (trivial G C'.off).act
  let P : C.Glued (trivial G C.off) σ :=
    ⟨E, ofPoint E s₀ h₀, s₁, h₁, by
      rw [h, act_lift_mapOver, Category.assoc, unitSection_ofPoint]⟩
  let P' : C'.Glued (trivial G C'.off) σ' :=
    ⟨E', ofPoint E' s₀' h₀', s₁', h₁', by
      rw [h', act_lift_mapOver, Category.assoc, unitSection_ofPoint]⟩
  obtain ⟨e, he, he'⟩ := P.exists_map φ P'
    (ofPoint (trivial G C.off) (φ.off ≫ unitSection G C.off) (comp_unitSection_proj _)) 1 (by
      rw [MonObj.comp_one, (trivial G C.off).action.act_one_point, act_lift_mapOver, Category.assoc,
        unitSection_ofPoint, comp_lift_assoc, ← Category.assoc φ.punctured,
        φ.punctured_comp_toOff, Category.assoc])
    ((act_lift_proj _ _ _).trans (comp_unitSection_proj _))
  refine ⟨e, ?_, he'.trans (E.action.act_one_point _)⟩
  have h1 := unitSection G C'.off ≫= he
  rwa [← Category.assoc, unitSection_ofPoint, ← Category.assoc, unitSection_ofPoint, Category.assoc,
    unitSection_ofPoint] at h1

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (D : TwoChartCover X.hom) {R R' : CommAlgCat.{u} k} {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Frames of a torsor on two charts of a curve, with parameters, that differ by the point `g` of
the group on the intersection. -/
structure ChartFrames (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R))
    (g : Points k H (overlapAlg D R)) where
  /-- The frame on the first chart. -/
  frame₀ : (chartCover D R).off ⟶ E.tot
  /-- The frame on the second chart. -/
  frame₁ : (chartCover D R).disc ⟶ E.tot
  frame₀_proj : frame₀ ≫ E.proj = (chartCover D R).offι
  frame₁_proj : frame₁ ≫ E.proj = (chartCover D R).discι
  transition : (chartCover D R).toDisc ≫ frame₁ =
    lift ((chartCover D R).toOff ≫ frame₀) (groupPoint g) ≫ E.act

variable [Algebra.FinitePresentation k H]

/-- **Every point of the group on the intersection is a transition.** -/
theorem nonempty_chartFrames (g : Points k H (overlapAlg D R)) :
    ∃ E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R),
      Nonempty (ChartFrames D E g) := by
  let G := (Spec (.of H)).asOver (Spec (.of k))
  let τ := lift ((chartCover D R).toOff ≫ unitSection G _) (groupPoint g) ≫
    (trivial G (chartCover D R).off).act
  obtain ⟨E⟩ := DiscCover.nonempty_glued (C := chartCover D R) (P := trivial G _) (τ := τ)
    ((act_lift_proj _ _ _).trans (comp_unitSection_proj _))
  refine ⟨E.torsor, ⟨unitSection G _ ≫ E.off.hom, E.frame, ?_, E.frame_proj, ?_⟩⟩
  · rw [Category.assoc, E.off.isPullback.w, ← Category.assoc]
    exact (congrArg (· ≫ _) (lift_fst _ _)).trans (Category.id_comp _)
  · rw [← E.comp_off]
    exact (act_lift_mapOver E.off _ _).trans (by rw [Category.assoc])

namespace ChartFrames

variable {D} {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R)}
  {g : Points k H (overlapAlg D R)}
  {E' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R')}
  {g' : Points k H (overlapAlg D R')} (s : ChartFrames D E g) (s' : ChartFrames D E' g')

omit [Algebra.FinitePresentation k H] in
open scoped MonObj in
/-- Frames moved by points of the group on the charts. -/
theorem exists_translate (c₀ : Points k H (chartAlg₀ D R)) (c₁ : Points k H (chartAlg₁ D R))
    {g' : Points k H (overlapAlg D R)} (h : pointsMap k H (overlapRes₀ D R).hom c₀ * g' =
      g * pointsMap k H (overlapRes₁ D R).hom c₁) :
    ∃ s' : ChartFrames D E g', s'.frame₀ = lift s.frame₀ (groupPoint c₀) ≫ E.act ∧
      s'.frame₁ = lift s.frame₁ (groupPoint c₁) ≫ E.act :=
  ⟨⟨lift s.frame₀ (groupPoint c₀) ≫ E.act, lift s.frame₁ (groupPoint c₁) ≫ E.act,
    (E.act_lift_proj _ _).trans s.frame₀_proj, (E.act_lift_proj _ _).trans s.frame₁_proj,
    E.act_lift_translate s.transition ((congrArg (· * _) (testHom_groupPoint _ c₀)).trans
      ((groupPoint_mul _ _).symm.trans ((congrArg groupPoint h).trans ((groupPoint_mul _ _).trans
        (congrArg (_ * ·) (testHom_groupPoint _ c₁).symm)))))⟩, rfl, rfl⟩

/-- **Maps of bundles with frames**: the image of the transition is a transition. -/
theorem exists_mapOver (φ : R ⟶ R') (h : g' = pointsMap k H (overlapMap D φ).hom g) :
    ∃ e : MapOver (X ◁ testHom φ) E' E,
      s'.frame₀ ≫ e.hom = testHom ((chartFunctor (chartAlg X.hom D.U₀)).map φ) ≫ s.frame₀ ∧
      s'.frame₁ ≫ e.hom = testHom ((chartFunctor (chartAlg X.hom D.U₁)).map φ) ≫ s.frame₁ :=
  DiscCover.exists_mapOver (chartCoverMap D φ) s.frame₀_proj s.frame₁_proj s.transition
    s'.frame₀_proj s'.frame₁_proj (s'.transition.trans (congrArg (fun a ↦ lift _ a ≫ E'.act)
      ((congrArg groupPoint h).trans (testHom_groupPoint _ g).symm)))

/-- **The residue form of a covector on two charts**, in the frame on the second one. -/
def form (η : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R E)) :
    tangentSpace k H (overlapAlg D R) →+ R :=
  DiscCover.residueForm (C := chartCover D R) (overlapConst D R) (𝟙 _) (chartCover_puncι_snd D R)
    (.ofFrame _ E s.frame₁_proj) (DiscCover.puncturedFrame_proj _ E s.frame₁_proj) η

end ChartFrames

end SatakeTheory.CoarseFunctor

end
