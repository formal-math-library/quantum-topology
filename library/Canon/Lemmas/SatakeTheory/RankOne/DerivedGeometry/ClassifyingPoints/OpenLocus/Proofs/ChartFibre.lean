import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.OpenLocus.CosetChart
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.OpenLocus.FunctionExtension
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.OpenLocus.Loops
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.OpenLocus.Proofs.Universal
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.Subgroup.Fibre

/-!
# The chart in the fibre of the classifying stack of a subgroup

A model of the classifying stack of a closed subgroup `G ⊂ G'` fibred over that of `G'` has the
cosets as points of its fibre over the trivial torsor.  An invariant function `b` extends to a
function on this fibre, and where it is invertible the fibre is `Spec B` for an affine chart
`B ⟶ H'[1/b]` of the cosets.

## Main results

* `DerivedGeometry.exists_chartFibre`: the function and the strongly initial point over `B`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open MonoidalCategory CartesianMonoidalCategory SSet InfinityCat SatakeTheory.RankOne.InfinityCat
  InfinityCat.LeftLocalization
open InfinityCat.mappingFibration
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

/-- A function takes the same value at the ends of an edge over a degenerate edge. -/
theorem IsNaturalElement.apply_of_degenerate {k : Type u} [CommRing k] {X B : SSet.{u + 1}}
    {π : B ⟶ nerve (CommAlgCat.{u} k)} {p : X ⟶ B} {r : ∀ x, pointRing π p x}
    (hr : IsNaturalElement π p r) {x y : X _⦋0⦌} (d : SSet.Edge x y)
    (hd : p.app _ d.edge = B.σ 0 (p.app _ x)) {N R : CommAlgCat.{u} k} (i : N ≅ R)
    (hx : pointRing π p x = N) (hy : pointRing π p y = N) :
    (eqToHom hy ≫ i.hom).hom (r y) = (eqToHom hx ≫ i.hom).hom (r x) := by
  obtain ⟨hxy, e⟩ := exists_pointMap_eq_eqToHom π d hd
  rw [← hr d, e]
  exact congrArg (fun f => f.hom (r x))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ i.hom) (eqToHom_trans hxy hy)))

variable {k : Type u} [Field k] [Algebra ℚ k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] (π : H' →ₐc[k] H) {S W : Over (animatedAlgebras k)}
  (ηS : classifyingPoints k H' ⟶ S)
  (η' : (ClassicalPrestack.quotient (cosetAction π)).animatedPoints ⟶ W) (φ : W ⟶ S)
  (hfac : η'.left ≫ φ.left = nerveMap (cosetAction π).torsorFunctor ≫ ηS.left)
  {b : H'} (hb : (subgroupCoaction π).coact b = b ⊗ₜ[k] 1)

omit [Algebra ℚ k] in
/-- The framed point of the unit coset is carried from a coset over a degenerate edge. -/
theorem exists_edge_cosetPoints {q : pullback φ.left (sliceEnd (torsorVertex H' ηS)) ⟶
      animatedAlgebras k}
    (hq : q = pullback.snd φ.left (sliceEnd (torsorVertex H' ηS)) ≫
      sliceEnd (torsorVertex H' ηS) ≫ S.hom) (t : Coset (pointsPrecompHom π)) :
    ∃ d : SSet.Edge
      ((quotientFibreMap ηS η' φ hfac).left.app (op ⦋0⦌) (nerveEquiv.symm
        (⟨t.base, (cosetAction π).act t.base t.point⁻¹
          (QuotientGroup.mk (1 : HopfAlgebra.Points k H' t.base))⟩ :
            (cosetAction π).space.Elements)))
      ((cosetPoints (pointsPrecompHom π) (ClassicalPrestack.animatedPointsMap (toCosets π) ≫ η')
        ηS φ (toCosets_comp_fac π ηS η' φ hfac)).app (op ⦋0⦌) (nerveEquiv.symm t)),
      q.app _ d.edge = (animatedAlgebras k).σ 0 (q.app _
        ((quotientFibreMap ηS η' φ hfac).left.app (op ⦋0⦌) (nerveEquiv.symm
          (⟨t.base, (cosetAction π).act t.base t.point⁻¹
            (QuotientGroup.mk (1 : HopfAlgebra.Points k H' t.base))⟩ :
              (cosetAction π).space.Elements)))) := by
  subst hq
  let t₀ : (cosetAction π).QuotientPoint :=
    ⟨t.base, QuotientGroup.mk (1 : HopfAlgebra.Points k H' t.base)⟩
  let f := (cosetAction π).framePoint t₀ t.point
  have hu := framedFibreMap_unit ηS η' φ hfac
    ⟨t₀.base, (cosetAction π).act t₀.base t.point⁻¹ t₀.point⟩
  refine ⟨((nerve.edgeMk f).map (framedFibreMap ηS η' φ hfac).left).ofEq hu
    (cosetPoints_eq_framedFibreMap π ηS η' φ hfac t).symm, ?_⟩
  exact (app_map_edge_eq (framedFibreMap ηS η' φ hfac) (nerve.edgeMk f)
    (animatedPoints_edgeMk t₀.base _ _ f rfl)).trans
      (congrArg (fun z => (animatedAlgebras k).σ 0 ((pullback.snd φ.left
        (sliceEnd (torsorVertex H' ηS)) ≫ sliceEnd (torsorVertex H' ηS) ≫ S.hom).app _ z)) hu)

omit [Algebra ℚ k] in
/-- A function with the values of the invariant function at the cosets has those of its inverse
at the framed points of the unit coset. -/
theorem apply_cosetPoints {P : animatedAlgebras k ⟶ nerve (CommAlgCat.{u} k)}
    {c : ∀ A : CommAlgCat.{u} k, nerveEquiv (P.app (op ⦋0⦌)
        ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A))) ≅ A}
    {q : pullback φ.left (sliceEnd (torsorVertex H' ηS)) ⟶ animatedAlgebras k}
    (hq : q = pullback.snd φ.left (sliceEnd (torsorVertex H' ηS)) ≫
      sliceEnd (torsorVertex H' ηS) ≫ S.hom)
    {r : ∀ v, pointRing P q v} (hr : IsNaturalElement P q r)
    (h : ∀ s : (cosetAction π).space.Elements,
      pointRing P ((quotientFibreMap ηS η' φ hfac).left ≫ q) (nerveEquiv.symm s) =
        nerveEquiv (P.app (op ⦋0⦌)
          ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm s.1))))
    (hre : ∀ s, (eqToHom (h s) ≫ (c s.1).hom).hom
      (r ((quotientFibreMap ηS η' φ hfac).left.app (op ⦋0⦌) (nerveEquiv.symm s))) =
        cosetValue π hb s.1 s.2)
    (t : Coset (pointsPrecompHom π))
    (ht : pointRing P q ((cosetPoints (pointsPrecompHom π)
        (ClassicalPrestack.animatedPointsMap (toCosets π) ≫ η') ηS φ
        (toCosets_comp_fac π ηS η' φ hfac)).app (op ⦋0⦌) (nerveEquiv.symm t)) =
      nerveEquiv (P.app (op ⦋0⦌)
        ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm t.base)))) :
    (eqToHom ht ≫ (c t.base).hom).hom (r ((cosetPoints (pointsPrecompHom π)
        (ClassicalPrestack.animatedPointsMap (toCosets π) ≫ η') ηS φ
        (toCosets_comp_fac π ηS η' φ hfac)).app (op ⦋0⦌) (nerveEquiv.symm t))) =
      (pointAlgebraHom t.point).hom (antipodeValue b) := by
  obtain ⟨d, hd⟩ := exists_edge_cosetPoints π ηS η' φ hfac hq t
  let s : (cosetAction π).space.Elements :=
    ⟨t.base, (cosetAction π).act t.base t.point⁻¹
      (QuotientGroup.mk (1 : HopfAlgebra.Points k H' t.base))⟩
  refine ((hr.apply_of_degenerate d hd (c t.base) (h s) ht).trans (hre s)).trans ?_
  change cosetValue π hb t.base (QuotientGroup.mk
    ((show HopfAlgebra.Points k H' t.base from t.point)⁻¹ * 1)) = _
  rw [cosetValue_mk, mul_one]
  exact pointAlgebraHom_inv_apply (R := t.base) t.point

include hb in
/-- The invariant function extends to the fibre, with the values of its inverse at the framed
points of the unit coset. -/
theorem exists_chartFunction (hT : InfinityCat.IsEquivalence (toAnimated k))
    {P : animatedAlgebras k ⟶ nerve (CommAlgCat.{u} k)}
    {c : ∀ A : CommAlgCat.{u} k, nerveEquiv (P.app (op ⦋0⦌)
        ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A))) ≅ A}
    (hc : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B),
      nerve.homEquiv ((ofAlgebraEdge k f).map P) ≫ (c B).hom = (c A).hom ≫ f)
    (hη₀ : IsUniversalMapTo IsDerivedStack (quotientFibreMap ηS η' φ hfac))
    {q : pullback φ.left (sliceEnd (torsorVertex H' ηS)) ⟶ animatedAlgebras k}
    (hq : q = pullback.snd φ.left (sliceEnd (torsorVertex H' ηS)) ≫
      sliceEnd (torsorVertex H' ηS) ≫ S.hom) :
    ∃ (r : ∀ v, pointRing P q v)
      (e : ∀ t : Coset (pointsPrecompHom π), pointRing P q
        ((cosetPoints (pointsPrecompHom π) (ClassicalPrestack.animatedPointsMap (toCosets π) ≫ η')
          ηS φ (toCosets_comp_fac π ηS η' φ hfac)).app (op ⦋0⦌) (nerveEquiv.symm t)) ≅ t.base)
      (e₀ : ∀ s : (cosetAction π).space.Elements, pointRing P q
        ((quotientFibreMap ηS η' φ hfac).left.app (op ⦋0⦌) (nerveEquiv.symm s)) ≅ s.1),
      IsNaturalElement P q r ∧
      (∀ {t t' : Coset (pointsPrecompHom π)} (f : t ⟶ t'),
        pointMap P q ((nerve.edgeMk f).map (cosetPoints (pointsPrecompHom π)
            (ClassicalPrestack.animatedPointsMap (toCosets π) ≫ η') ηS φ
            (toCosets_comp_fac π ηS η' φ hfac))) ≫ (e t').hom = (e t).hom ≫ f.base) ∧
      (∀ {s s' : (cosetAction π).space.Elements} (f : s ⟶ s'),
        pointMap P q ((nerve.edgeMk f).map (quotientFibreMap ηS η' φ hfac).left) ≫ (e₀ s').hom =
          (e₀ s).hom ≫ f.1) ∧
      (∀ t : Coset (pointsPrecompHom π), (e t).hom.hom
        (r ((cosetPoints (pointsPrecompHom π) (ClassicalPrestack.animatedPointsMap (toCosets π) ≫
        η')
          ηS φ (toCosets_comp_fac π ηS η' φ hfac)).app (op ⦋0⦌) (nerveEquiv.symm t))) =
        (pointAlgebraHom t.point).hom (antipodeValue b)) ∧
      ∀ s, (e₀ s).hom.hom (r ((quotientFibreMap ηS η' φ hfac).left.app (op ⦋0⦌)
        (nerveEquiv.symm s))) = cosetValue π hb s.1 s.2 := by
  subst hq
  let F := Over.mk (pullback.snd φ.left (sliceEnd (torsorVertex H' ηS)) ≫
    sliceEnd (torsorVertex H' ηS) ≫ S.hom)
  let η₀ : (ClassicalPrestack.ofFunctor (cosetAction π).space).animatedPoints ⟶ F :=
    quotientFibreMap ηS η' φ hfac
  obtain ⟨r, h₀, hr, hre⟩ := exists_isNaturalElement_of_reading hT hc
    (X := (cosetAction π).space) (a := cosetValue π hb) (cosetValue_natural π hb)
    (η := η₀) hη₀
  obtain ⟨hX, hXnat⟩ := exists_pointRingIso hc (η₀.left ≫ F.hom) (Over.w η₀)
  obtain ⟨hC, hCnat⟩ := exists_pointRingIso hc
    (J := Coset (pointsPrecompHom π))
    (P := ActedFunctor.QuotientPoint.forget (subgroupTranslation (pointsPrecompHom π)))
    (cosetPoints (pointsPrecompHom π) (ClassicalPrestack.animatedPointsMap (toCosets π) ≫ η') ηS φ
      (toCosets_comp_fac π ηS η' φ hfac) ≫ F.hom)
    ((congrArg (_ ≫ ·) (pullback.condition_assoc (f := φ.left)
      (g := sliceEnd (torsorVertex H' ηS)) S.hom).symm).trans (cosetPoints_base _ _ _ _ _))
  exact ⟨r, fun t => eqToIso (hC t) ≪≫ c t.base, fun s => eqToIso (hX s) ≪≫ c s.1, hr,
    fun f => hCnat f, fun f => hXnat f,
    fun t => apply_cosetPoints π ηS η' φ hfac hb rfl hr h₀ hre t (hC t), hre⟩

variable {B : CommAlgCat.{u} k} (ι : B →ₐ[k] Localization.Away b)
  (hfib : ∀ (R : CommAlgCat.{u} k) (x₁ x₂ : Localization.Away b →ₐ[k] R), x₁.comp ι = x₂.comp ι ↔
    (HopfAlgebra.Points.ofAlgHom k H' (x₁.comp (IsScalarTower.toAlgHom k _ _)))⁻¹ *
      HopfAlgebra.Points.ofAlgHom k H' (x₂.comp (IsScalarTower.toAlgHom k _ _)) ∈ subgroupPoints π
        R)

include hfib in
/-- The part of a universal stack of the cosets where the invariant function is invertible is
`Spec B`. -/
theorem exists_isStronglyInitial_chartLocus (hT : InfinityCat.IsEquivalence (toAnimated k))
    {F : Over (animatedAlgebras k)}
    {η₀ : (ClassicalPrestack.ofFunctor (cosetAction π).space).animatedPoints ⟶ F}
    (hη₀ : IsUniversalMapTo IsDerivedStack η₀)
    {r : ∀ v : F.left _⦋0⦌, pointRing (animatedAlgebras.piZero k) F.hom v}
    (hr : IsNaturalElement (animatedAlgebras.piZero k) F.hom r)
    (e₀ : ∀ s : (cosetAction π).space.Elements, pointRing (animatedAlgebras.piZero k) F.hom
      (η₀.left.app (op ⦋0⦌) (nerveEquiv.symm s)) ≅ s.1)
    (he₀ : ∀ {s s' : (cosetAction π).space.Elements} (f : s ⟶ s'),
      pointMap (animatedAlgebras.piZero k) F.hom ((nerve.edgeMk f).map η₀.left) ≫ (e₀ s').hom =
        (e₀ s).hom ≫ f.1)
    (hre₀ : ∀ s, (e₀ s).hom.hom (r (η₀.left.app (op ⦋0⦌) (nerveEquiv.symm s))) =
      cosetValue π hb s.1 s.2)
    (hcover : ∀ (R : CommAlgCat.{u} k) (y : B ⟶ R), ∃ (R' : CommAlgCat.{u} k) (f : R ⟶ R')
      (x : Localization.Away b →ₐ[k] R'), f.hom.toRingHom.Etale ∧
        f.hom.toRingHom.FaithfullyFlat ∧ x.comp ι = (y ≫ f).hom) :
    ∃ x : (InfinityCat.fullSubcomplex F.left
        (unitLocus (animatedAlgebras.piZero k) F.hom r) : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial x ∧ ∀ s : (cosetLocus π hb).Elements,
        ∃ α : SSet.Edge x.1 (η₀.left.app (op ⦋0⦌)
            (nerveEquiv.symm ((FunctionLocus.locusPoints (cosetValue π hb)
              (cosetValue_natural π hb)).obj s))),
          F.hom.app _ α.edge = (ofAlgebraEdge k (chartBase π hb ι s.1 s.2)).edge := by
  have := animatedAlgebras.quasicategory k
  have hL := FunctionLocus.isUniversalMapTo_locusMap (X := (cosetAction π).space)
    (a := cosetValue π hb) (cosetValue_natural π hb) η₀ (r := r) e₀ hre₀ hT he₀ hη₀ hr
  let ηL := FunctionLocus.locusMap (X := (cosetAction π).space)
    (a := cosetValue π hb) (cosetValue_natural π hb) η₀ (r := r) e₀ hre₀
  -- the affine chart
  let X := ClassicalPrestack.ofFunctor (coyoneda.obj (op B))
  let o : X.obj := (coyoneda.obj (op B)).elementsMk B (𝟙 B)
  have ho : IsInitial o := IsInitial.ofUniqueHom
    (fun a ↦ CategoryOfElements.homMk _ a a.2 (Category.id_comp (obj := CommAlgCat.{u} k) a.2))
    fun a f ↦ CategoryOfElements.ext _ _ _
      ((Category.id_comp (obj := CommAlgCat.{u} k) f.val).symm.trans f.2)
  have hB := Prestack.isDerivedStack_spec hT ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (X.p.obj o)))
  obtain ⟨ηB, hηB, hu⟩ := X.exists_isUniversalMapTo_spec ho IsDerivedStack hB
  obtain ⟨e, he, hcomp⟩ := (isUniversalMapTo_chartToBase_comp π hb ι hfib hcover
    (fun C hC => ⟨_, _, _, hC.isAugmentedCechConerve_ofAlgebra hT⟩) hu).exists_isEquivalenceOver hL
  let L := Over.mk ((InfinityCat.fullSubcomplex F.left
    (unitLocus (animatedAlgebras.piZero k) F.hom r)).ι ≫ F.hom)
  have : InnerFibration L.hom := hL.1.innerFibration
  have : Quasicategory L.left := quasicategory_of_innerFibration L.hom
  have : InnerFibration F.hom := hη₀.1.innerFibration
  let Sp := (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (X.p.obj o)))).obj
  have : InnerFibration Sp.hom := hu.1.innerFibration
  have : Quasicategory Sp.left := quasicategory_of_innerFibration Sp.hom
  let x : L.left _⦋0⦌ := e.left.app _ (Prestack.Spec.identityPoint
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ B)))
  refine ⟨x, he.isEquivalence.isStronglyInitial_app
    (AffineOpenPoints.isStronglyInitial_identityPoint _), fun s => ?_⟩
  let p := (chartToBase π hb ι hfib).toFunctor.obj s
  let m : o ⟶ p := ho.to p
  have hm : m.1 = chartBase π hb ι s.1 s.2 :=
    (Category.id_comp (obj := CommAlgCat.{u} k) m.1).symm.trans m.2
  let G := ηB ≫ e
  let a₁ : SSet.Edge x (G.left.app _ (ComposableArrows.mk₀ p)) :=
    (((nerve.edgeMk m).map ηB.left).map e.left).ofEq (congrArg (e.left.app _) hηB) rfl
  have ha₁ : L.hom.app _ a₁.edge = (ofAlgebraEdge k
      (chartBase π hb ι s.1 s.2)).edge := by
    rw [← hm]
    exact (congrArg (fun f : X.animatedPoints.left ⟶ animatedAlgebras k =>
        f.app (op ⦋1⦌) (nerve.edgeMk m).edge) (Over.w G)).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
  obtain ⟨K, K₀, K₁, hK, -⟩ := hcomp.exists_invertibleTransformation
  obtain ⟨a₂, ha₂⟩ := exists_edge_over_of_degenerate L.hom a₁
    ((InfinityCat.componentEdge K K₀ K₁ (nerveEquiv.symm s)).ofEq
      (congrArg (G.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)) rfl)
    (app_componentEdge_eq K₀ K₁ hK (nerveEquiv.symm s))
  let z := (InfinityCat.fullSubcomplex F.left (unitLocus (animatedAlgebras.piZero k) F.hom r)).ι
  refine ⟨(a₂.map z).ofEq rfl ?_, ha₂.trans ha₁⟩
  exact (congrArg (fun f : nerve (cosetLocus π hb).Elements ⟶ F.left => f.app (op ⦋0⦌) _)
    (FunctionLocus.locusMap_ι (cosetValue_natural π hb) η₀ (r := r) e₀ hre₀)).trans
      (congrArg (η₀.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))

include hb hfib in
/-- **The fibre over the trivial torsor is `Spec B` where the function is invertible.** -/
theorem exists_chartFibre (hT : InfinityCat.IsEquivalence (toAnimated k)) (hS : IsDerivedStack S)
    (hη' : IsUniversalMapTo IsDerivedStack η') (hφ : leftFibrations φ.left)
    (hM : ∀ V : Over (animatedAlgebras k), IsDerivedStack V →
      IsDerivedStack (relativeMaps (Over.mk (sliceEnd (torsorVertex H' ηS))) V))
    (hloop : ∀ R : TrivialTorsors k H', IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H' ηS)) (arrowTarget S.left) ≫ arrowSource S.left)
      ((torsorArrows ηS).app _ (universalPair R)))
    (hcover : ∀ (R : CommAlgCat.{u} k) (y : B ⟶ R), ∃ (R' : CommAlgCat.{u} k) (f : R ⟶ R')
      (x : Localization.Away b →ₐ[k] R'), f.hom.toRingHom.Etale ∧
        f.hom.toRingHom.FaithfullyFlat ∧ x.comp ι = (y ≫ f).hom)
    {q : pullback φ.left (sliceEnd (torsorVertex H' ηS)) ⟶ animatedAlgebras k}
    (hq : q = pullback.snd φ.left (sliceEnd (torsorVertex H' ηS)) ≫
      sliceEnd (torsorVertex H' ηS) ≫ S.hom) :
    ∃ (r : ∀ v, pointRing (animatedAlgebras.piZero k) q v)
      (e : ∀ t : Coset (pointsPrecompHom π), pointRing (animatedAlgebras.piZero k) q
        ((cosetPoints (pointsPrecompHom π) (ClassicalPrestack.animatedPointsMap (toCosets π) ≫ η')
          ηS φ (toCosets_comp_fac π ηS η' φ hfac)).app (op ⦋0⦌) (nerveEquiv.symm t)) ≅ t.base),
      IsNaturalElement (animatedAlgebras.piZero k) q r ∧
      (∀ {t t' : Coset (pointsPrecompHom π)} (f : t ⟶ t'),
        pointMap (animatedAlgebras.piZero k) q
          ((nerve.edgeMk f).map (cosetPoints (pointsPrecompHom π)
            (ClassicalPrestack.animatedPointsMap (toCosets π) ≫ η') ηS φ
            (toCosets_comp_fac π ηS η' φ hfac))) ≫ (e t').hom = (e t).hom ≫ f.base) ∧
      (∀ t : Coset (pointsPrecompHom π), (e t).hom.hom (r ((cosetPoints (pointsPrecompHom π)
          (ClassicalPrestack.animatedPointsMap (toCosets π) ≫ η') ηS φ
          (toCosets_comp_fac π ηS η' φ hfac)).app (op ⦋0⦌) (nerveEquiv.symm t))) =
        (pointAlgebraHom t.point).hom (antipodeValue b)) ∧
      ∃ x : (InfinityCat.fullSubcomplex (pullback φ.left (sliceEnd (torsorVertex H' ηS)))
          (unitLocus (animatedAlgebras.piZero k) q r) : SSet.{u + 1}) _⦋0⦌,
        IsStronglyInitial x ∧
          ∀ (t : Coset (pointsPrecompHom π))
            (ht : IsUnit ((pointAlgebraHom t.point).hom (antipodeValue b))),
            ∃ α : SSet.Edge x.1 ((cosetPoints (pointsPrecompHom π)
                (ClassicalPrestack.animatedPointsMap (toCosets π) ≫ η') ηS φ
                (toCosets_comp_fac π ηS η' φ hfac)).app (op ⦋0⦌) (nerveEquiv.symm t)),
              q.app _ α.edge = (ofAlgebraEdge k
                (chartAntipode ι ≫ CommAlgCat.awayDesc (pointAlgebraHom t.point) ht)).edge := by
  subst hq
  let F := Over.mk (pullback.snd φ.left (sliceEnd (torsorVertex H' ηS)) ≫
    sliceEnd (torsorVertex H' ηS) ≫ S.hom)
  let η₀ : (ClassicalPrestack.ofFunctor (cosetAction π).space).animatedPoints ⟶ F :=
    quotientFibreMap ηS η' φ hfac
  have hη₀ : IsUniversalMapTo IsDerivedStack η₀ := isUniversalMapTo_quotientFibreMap ηS φ hfac hS
    hη' hφ (isStronglyInitial_ofAlgebraFunctor_ground k) hM hloop
  have : InnerFibration F.hom := hη₀.1.innerFibration
  obtain ⟨c, hc⟩ := exists_piZero_ofAlgebraFunctor_iso k
  obtain ⟨r, e, e₀, hr, he, he₀, hre, hre₀⟩ := exists_chartFunction π ηS η' φ hfac hb hT hc hη₀ rfl
  refine ⟨r, e, hr, he, hre, ?_⟩
  obtain ⟨x, hx, hxe⟩ := exists_isStronglyInitial_chartLocus π hb ι hfib hT (F := F) (η₀ := η₀)
    hη₀ hr e₀ he₀ hre₀ hcover
  refine ⟨x, hx, fun t ht => ?_⟩
  let g : HopfAlgebra.Points k H' t.base := t.point
  have hg : IsUnit ((pointAlgebraHom (R := t.base) g⁻¹).hom b) :=
    (congrArg IsUnit (pointAlgebraHom_inv_apply g)).mpr ht
  have hy : (cosetAction π).act t.base t.point⁻¹
      (QuotientGroup.mk (1 : HopfAlgebra.Points k H' t.base)) = QuotientGroup.mk g⁻¹ :=
    congrArg QuotientGroup.mk (mul_one _)
  let s : (cosetLocus π hb).Elements := ⟨t.base,
    ⟨(cosetAction π).act t.base t.point⁻¹ (QuotientGroup.mk (1 : HopfAlgebra.Points k H' t.base)),
      (congrArg (fun z => IsUnit (cosetValue π hb t.base z)) hy).mpr hg⟩⟩
  obtain ⟨a, ha⟩ := hxe s
  obtain ⟨d, hd⟩ := exists_edge_cosetPoints π ηS η' φ hfac (q := F.hom) rfl t
  obtain ⟨α, hα⟩ := exists_edge_over_of_degenerate F.hom a d hd
  exact ⟨α, hα.trans (ha.trans (congrArg (fun f => (ofAlgebraEdge k f).edge)
    ((chartBase_eq π hb ι hfib s.2 g⁻¹ hy hg).trans (chartAntipode_awayDesc ι g ht).symm)))⟩

end SatakeTheory.RankOne.DerivedGeometry
