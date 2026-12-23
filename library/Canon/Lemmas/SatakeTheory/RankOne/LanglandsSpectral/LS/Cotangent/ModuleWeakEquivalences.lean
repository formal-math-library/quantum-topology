import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.Layers
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MoorePoints.Points
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.NormalisedCycles
import Canon.Lemmas.SSet.ComponentSubcomplex
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.EtaleLift.PointsInvertible
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.DiagramCurry

/-!
# Quasi-isomorphisms of simplicial modules and their square-zero extensions

A map of simplicial modules that is a quasi-isomorphism on normalised chains is a Moore
equivalence, so the map of square-zero extensions is invertible among animated algebras.

## Main results

* `LanglandsSpectral.isMooreEquivalence_of_quasiIso`.
* `LanglandsSpectral.isInvertibleEdge_squareZero_of_quasiIso`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry MonoidalCategory
open AlgebraicTopology.NormalizedMooreComplex (objX)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- The simplicial group of a simplicial module. -/
abbrev moduleGroups (M : SimplicialObject (ModuleCat.{u} K)) : SimplicialObject AddCommGrpCat.{u} :=
  M ⋙ forget₂ (ModuleCat.{u} K) AddCommGrpCat

/-- The map of normalised chains is that of simplices. -/
theorem arrow_normalizedMooreComplex_map {M M' : SimplicialObject (ModuleCat.{u} K)} (f : M ⟶ M')
    (n : ℕ) : ((normalizedMooreComplex (ModuleCat.{u} K)).map f).f n ≫ (objX M' n).arrow =
      (objX M n).arrow ≫ f.app (op ⦋n⦌) := by
  simp only [normalizedMooreComplex, NormalizedMooreComplex.map_f]
  exact Subobject.factorThru_arrow _ _ _

/-- A simplex without faces is a normalised cycle. -/
theorem exists_cycle_arrow_eq (M : SimplicialObject (ModuleCat.{u} K)) {n : ℕ}
    {x : (moduleGroups M) _⦋n⦌} (hx : HasNoFaces x) :
    ∃ c, ((normalizedMooreComplex (ModuleCat.{u} K)).obj M).d n
      ((ComplexShape.down ℕ).next n) c = 0 ∧ (objX M n).arrow.hom c = x := by
  cases n with
  | zero =>
    refine (((ModuleCat.epi_iff_surjective (⊤ : Subobject (M _⦋0⦌)).arrow).1 inferInstance) x).imp
      fun c hc => ⟨?_, hc⟩
    rw [HomologicalComplex.shape _ _ _ (by simp)]
    rfl
  | succ p =>
    obtain ⟨c, hc⟩ := exists_objX_arrow_eq M p x fun i => hx i.succ
    refine ⟨c, ?_, hc⟩
    rw [ChainComplex.next_nat_succ]
    exact ((ModuleCat.mono_iff_injective (objX M p).arrow).1 inferInstance)
      ((congr($(arrow_normalizedMooreComplex_d M p) c)).trans
        ((congrArg (M.δ 0).hom hc).trans ((hx 0).trans (map_zero _).symm)))

/-- A normalised cycle has no faces. -/
theorem hasNoFaces_arrow (M : SimplicialObject (ModuleCat.{u} K)) {n : ℕ} (c : _)
    (hc : ((normalizedMooreComplex (ModuleCat.{u} K)).obj M).d n
      ((ComplexShape.down ℕ).next n) c = 0) :
    HasNoFaces (A := moduleGroups M) ((objX M n).arrow.hom c) := by
  cases n with
  | zero => trivial
  | succ p =>
    intro l
    rw [ChainComplex.next_nat_succ] at hc
    cases l using Fin.cases with
    | zero =>
      exact (congr($(arrow_normalizedMooreComplex_d M p) c)).symm.trans
        ((congrArg (objX M p).arrow.hom hc).trans (map_zero _))
    | succ i => exact δ_succ_objX_arrow M p i c

/-- The boundary of a normalised chain is null. -/
theorem isMooreNull_arrow_d (M : SimplicialObject (ModuleCat.{u} K)) {n : ℕ} (y : _) :
    IsMooreNull (A := moduleGroups M) ((objX M n).arrow.hom
      (((normalizedMooreComplex (ModuleCat.{u} K)).obj M).d (n + 1) n y)) :=
  ⟨(objX M (n + 1)).arrow.hom y, (congr($(arrow_normalizedMooreComplex_d M n) y)).symm,
    fun j hj => by
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
      exact δ_succ_objX_arrow M n i y⟩

/-- **A quasi-isomorphism on normalised chains is a Moore equivalence.** -/
theorem isMooreEquivalence_of_quasiIso {M M' : SimplicialObject (ModuleCat.{u} K)} (f : M ⟶ M')
    (hf : QuasiIso ((normalisedChains K).map f)) :
    IsMooreEquivalence (Functor.whiskerRight f (forget₂ (ModuleCat.{u} K) AddCommGrpCat) :
      moduleGroups M ⟶ moduleGroups M') := by
  have hN : QuasiIso ((normalizedMooreComplex (ModuleCat.{u} K)).map f) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ natDegrees).1 hf
  have h := fun n => (HomologicalComplex.moduleCat_quasiIsoAt_iff
    ((normalizedMooreComplex (ModuleCat.{u} K)).map f) (n + 1) n _ (ChainComplex.prev ℕ n) rfl).1
      (hN.quasiIsoAt n)
  refine ⟨fun n a ha hnull => ?_, fun n b hb => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := exists_cycle_arrow_eq M ha
    obtain ⟨w, hw₀, hw⟩ := hnull
    obtain ⟨z, rfl⟩ := exists_objX_arrow_eq M' n w fun i => hw i.succ (Fin.succ_ne_zero i)
    obtain ⟨y, rfl⟩ := (h n).2 c z hc (((ModuleCat.mono_iff_injective (objX M' n).arrow).1
      inferInstance) ((congr($(arrow_normalizedMooreComplex_map f n) c)).trans
        (hw₀.symm.trans (congr($(arrow_normalizedMooreComplex_d M' n) z)).symm)))
    exact isMooreNull_arrow_d M y
  · obtain ⟨z, hz, rfl⟩ := exists_cycle_arrow_eq M' hb
    obtain ⟨c, w, hc, rfl⟩ := (h n).1 z hz
    refine ⟨(objX M n).arrow.hom c, hasNoFaces_arrow M c hc, ?_⟩
    have he : (objX M' n).arrow.hom ((((normalizedMooreComplex (ModuleCat.{u} K)).map f).f n) c) =
        f.app (op ⦋n⦌) ((objX M n).arrow.hom c) :=
      congr($(arrow_normalizedMooreComplex_map f n) c)
    convert isMooreNull_arrow_d M' w using 1
    exact (congrArg (· - f.app (op ⦋n⦌) ((objX M n).arrow.hom c))
      (((objX M' n).arrow.hom.map_add _ _).trans (congrArg (· + _) he))).trans
        (add_sub_cancel_left _ _)

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

/-- The square-zero extension of a simplicial module. -/
abbrev squareZeroSimplicial (K : CommAlgCat.{u} k) :
    SimplicialObject (ModuleCat.{u} K) ⥤ SimplicialObject (CommAlgCat.{u} k) :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule K)

/-- **The extensions by a Moore equivalence are a Moore equivalence.** -/
theorem isMooreEquivalence_squareZero {M M' : SimplicialObject (ModuleCat.{u} K)} (f : M ⟶ M')
    (hf : IsMooreEquivalence (Functor.whiskerRight f (forget₂ (ModuleCat.{u} K) AddCommGrpCat) :
      moduleGroups M ⟶ moduleGroups M')) :
    IsMooreEquivalence (algebraGroupMap ((squareZeroSimplicial K).map f)) := by
  let inr (N : SimplicialObject (ModuleCat.{u} K)) :
      moduleGroups N ⟶ additiveGroups ((squareZeroSimplicial K).obj N) :=
    { app := fun d => AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun x : N.obj d => (TrivSqZeroExt.inr x : TrivSqZeroExt K (N.obj d)))
          fun x y => TrivSqZeroExt.inr_add _ x y)
      naturality := fun d d' θ => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
        (TrivSqZeroExt.map_inr (N.map θ).hom (show N.obj d from x)).symm) }
  let aug (N : SimplicialObject (ModuleCat.{u} K)) :
      additiveGroups ((squareZeroSimplicial K).obj N) ⟶
        additiveGroups (constantSimplicialAlgebra K) :=
    algebraGroupMap ((simplicialAugmentation K).app N)
  have hker : ∀ (N : SimplicialObject (ModuleCat.{u} K)) d
      (x : (additiveGroups ((squareZeroSimplicial K).obj N)).obj d),
      (aug N).app d x = 0 ↔ ∃ y, (inr N).app d y = x := fun N d x =>
    ⟨fun h => ⟨(show TrivSqZeroExt K (N.obj d) from x).snd,
      TrivSqZeroExt.ext (h : (show TrivSqZeroExt K (N.obj d) from x).fst = 0).symm rfl⟩,
      fun ⟨y, e⟩ => e ▸ TrivSqZeroExt.fst_inr K (show N.obj d from y)⟩
  refine IsMooreEquivalence.of_exact (inr M) (aug M) (inr M') (aug M')
    (fun d => TrivSqZeroExt.inr_injective) (fun d => TrivSqZeroExt.inr_injective)
    (fun d x => ⟨(TrivSqZeroExt.inl x : TrivSqZeroExt K (M.obj d)), rfl⟩)
    (fun d x => ⟨(TrivSqZeroExt.inl x : TrivSqZeroExt K (M'.obj d)), rfl⟩)
    (hker M) (hker M') ?_ ?_ hf
    (IsMooreEquivalence.of_bijective (f := 𝟙 _) fun _ => Function.bijective_id)
  · ext d x
    exact (TrivSqZeroExt.map_inr (f.app d).hom (show M.obj d from x)).symm
  · ext d x
    exact TrivSqZeroExt.fst_map (f.app d).hom (show TrivSqZeroExt K (M.obj d) from x)

/-- The extensions by a quasi-isomorphism are a weak equivalence of simplicial algebras. -/
theorem simplicialWeakEquivalences_squareZero {M M' : SimplicialObject (ModuleCat.{u} K)}
    (f : M ⟶ M') (hf : QuasiIso ((normalisedChains K).map f)) :
    ProductDiagram.simplicialWeakEquivalences k ((squareZeroSimplicial K).map f) := fun a => by
  have h := ((isMooreEquivalence_squareZero f (isMooreEquivalence_of_quasiIso f hf)).powerGroupMap
    (Fin a.unop.arity)).isWeakEquivalence_underlyingSetMap
  have := (((ProductDiagram.ofSimplicialAlgebra k).obj ((squareZeroSimplicial K).obj M)).obj.obj a)
    |>.property
  have := (((ProductDiagram.ofSimplicialAlgebra k).obj ((squareZeroSimplicial K).obj M')).obj.obj a)
    |>.property
  exact InfinityCat.isHomotopyEquivalence_of_isWeakEquivalence h

/-- An edge is invertible when it is invertible between its ends. -/
theorem isInvertibleEdge_of_mk' {A : SSet.{u}} {x y : A _⦋0⦌} (f : SSet.Edge x y)
    (h : InfinityCat.IsInvertibleEdge (SSet.Edge.mk' f.edge)) : InfinityCat.IsInvertibleEdge f :=
  InfinityCat.isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' f.edge) rfl h

/-- **Quasi-isomorphic modules give equivalent extensions.** -/
theorem isInvertibleEdge_squareZero_of_quasiIso {M M' : SimplicialObject (ModuleCat.{u} K)}
    (f : M ⟶ M') (hf : QuasiIso ((normalisedChains K).map f)) :
    InfinityCat.IsInvertibleEdge ((nerve.edgeMk ((squareZeroSimplicial K).map f)).map
      (animatedAlgebras.ofSimplicialAlgebraFunctor k)) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  let E := ((nerve.edgeMk ((squareZeroSimplicial K).map f)).map
    (animatedAlgebras.ofSimplicialAlgebraFunctor k)).edge
  refine isInvertibleEdge_of_mk' _
    (InfinityCat.isInvertibleEdge_fullSubcomplex E ((InfinityCat.isInvertibleEdge_iff_edge _).2 ?_))
  have e : MonoidalClosed.curry (simplicialPointsMap k) =
      nerveMap (simplicialPoints k) ≫ kanPresheaves (PolynomialAlgebraCat k) := by
    rw [← curry_diagramsToSpaces, ← MonoidalClosed.curry_natural_left]
    refine congrArg MonoidalClosed.curry ?_
    ext d p
    rfl
  refine cast (congrArg _ ?_) (isInvertibleEdge_kanPresheaves
    ((simplicialPoints k).map ((squareZeroSimplicial K).map f))
    (simplicialWeakEquivalences_squareZero f hf))
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋1⦌)) _).symm
  exact congrArg ((kanPresheaves _).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
    ((Category.comp_id _).symm.trans (Category.id_comp _).symm))

end SatakeTheory.RankOne.LanglandsSpectral

end
