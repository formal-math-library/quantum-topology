import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.UnitCrystal
import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.PointSigns
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.IdleLocus
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.GrassmannianCrystals
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.UnitModification
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.PrestackWindow

/-!
# Restriction of a trivial crystal to the Grassmannian

Let the crystal at a colour of a half-twisted sheaf on the local Hecke spaces vanish off the chains
whose bundles all agree, and let it be the structure sheaf on the trivial chains.  Then its
restriction to the Beilinson–Drinfeld Grassmannian vanishes off the unit locus, is the structure
sheaf along the unit section and is negated by the sign of the roots.

## Main results

* `SatakeTheory.LocalHecke.mem_zeroCrystals_grassmannianRestriction`: the unit locus;
* `SatakeTheory.LocalHecke.nonempty_unitSection_grassmannianRestriction_iso`: the unit section;
* `SatakeTheory.LocalHecke.negatedCrystals_grassmannianRestriction`: the sign.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial
  DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

section Crystals

variable {k : Type u} [Field k] [CharZero k] {E P : ClassicalPrestack k}
  {G : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {M : (Prestack.QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}
  {N : (Prestack.QCoh E.deRham : SSet.{u + 1}) _⦋0⦌} (e : hoObj N ≅ (hoPullback G).obj (hoObj M))

include e

/-- Supports of crystals that are pullbacks. -/
theorem mem_zeroCrystals_of_hoPullback_iso {S : Set P.obj}
    (hS : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ S → b ∈ S) {S' : Set E.obj}
    (hS' : ∀ e, G.obj e ∈ S → e ∈ S')
    (hM : M ∈ Kashiwara.zeroCrystals P (Kashiwara.avoiding P S)) :
    N ∈ Kashiwara.zeroCrystals E (Kashiwara.avoiding E S') :=
  (OneLabel.mem_zeroCrystals_iff (M := hoObj N)).2 fun y hy =>
    OneLabel.ZeroOver.of_iso (OneLabel.ZeroOver.pullback G hS
      ((OneLabel.mem_zeroCrystals_iff (M := hoObj M)).1 hM)) e.symm y
        fun b φ hb hb' => hy b φ hb (hS' b hb')

/-- A pullback of a crystal that is the structure sheaf along a second map is the structure sheaf
along maps that factor through it. -/
theorem nonempty_structureSheaf_iso_of_square {E' Q : ClassicalPrestack k}
    {s : E'.toBasedCategory ⥤ᵇ E.toBasedCategory} {c : E'.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    {t : Q.toBasedCategory ⥤ᵇ P.toBasedCategory} (α : s.comp G ⟶ c.comp t)
    (h : Nonempty ((hoPullback t).obj (hoObj M) ≅ hoObj (Prestack.structureSheaf Q.deRham))) :
    Nonempty ((hoPullback s).obj (hoObj N) ≅ hoObj (Prestack.structureSheaf E'.deRham)) := by
  have := Prestack.quasicategory_qcoh E'.deRham
  have := Prestack.quasicategory_qcoh P.deRham
  obtain ⟨i⟩ := h
  obtain ⟨j⟩ := (areNaturallyEquivalent_underlyingPullback_deRhamMap α).nonempty_iso_hoFunctor
  have e₁ := eqToIso (CategoryTheory.Functor.congr_obj (hoPullback_comp s G) (hoObj M))
  have e₂ := eqToIso (CategoryTheory.Functor.congr_obj (hoPullback_comp c t) (hoObj M))
  have e₃ := eqToIso (Prestack.mapHomotopyCategory_structureSheaf (ClassicalPrestack.deRhamMap c))
  exact ⟨(hoPullback s).mapIso e ≪≫ e₁ ≪≫ j.app (hoObj M) ≪≫ e₂.symm ≪≫
    (hoPullback c).mapIso i ≪≫ e₃⟩

end Crystals

open LanglandsTheory.UnitSection in
/-- The map from free roots over one run to free roots that multiply, of a morphism of chains that
pushes scalars to their images. -/
def freeToMultiplicative {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    {s : ∀ D : RootSet A.operation, A.RunDet D →ₗ[A.algebra] A.algebra}
    {hs : ∀ D, Function.Bijective (s D)}
    (hns : ∀ D₁ D₂ D₃ : RootSet A.operation, ¬ RootSet.IsSplit D₁ D₂ D₃)
    {s' : ∀ D : RootSet B.operation, B.RunDet D →ₗ[B.algebra] B.algebra}
    {hs' : ∀ D, Function.Bijective (s' D)}
    {hmul : ∀ {D₁ D₂ D₃ : RootSet B.operation} (h : RootSet.IsSplit D₁ D₂ D₃) a₁ a₂ a₃,
      s' D₃ a₃ = s' D₁ a₁ * s' D₂ a₂ → B.IsRunComposite h a₁ a₂ a₃} (f : ChainPoint.Hom A B)
    (hpush : ∀ {D : RootSet A.operation} {D' : RootSet B.operation}
      (h : RootSet.IsComap f.operation D D') (ω : A.RunDet D),
      ∃ ω', ChainPoint.IsRunPushed f h ω ω')
    (hscalar : ∀ {D : RootSet A.operation} {D' : RootSet B.operation}
      (h : RootSet.IsComap f.operation D D') (ω : A.RunDet D) (ω' : B.RunDet D'),
      ChainPoint.IsRunPushed f h ω ω' → s' D' ω' = f.map.hom (s D ω)) :
    freeRooted A s hs hns ⟶ multiplicativeRoots B s' hs' hmul where
  chain := f
  root _ :=
    { toFun := fun a => f.map.hom a
      map_add' := map_add f.map.hom
      map_smul' := map_mul f.map.hom }
  span_root _ := top_unique fun b _ => by
    have h : (b • (f.map.hom 1) : B.algebra) = b := by rw [map_one, smul_eq_mul, mul_one]
    exact h ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1 : A.algebra), rfl⟩)
  root_square h a b := isRunPushed_freeSquare A s hs B s' hs' f h (hpush h) (hscalar h) a b
  root_mul _ _ _ h := (hns _ _ _ h).elim

namespace LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {n : ℕ}

variable (X n) in
/-- All tuples of points are tuples of the colour with one cluster. -/
def toColourTuples : (pointsStack X (ULift.{u} (Fin (n + 1)))).toBasedCategory ⥤ᵇ
    (ofFunctor (colourTuples X (heckeColour.{u} n))).toBasedCategory :=
  ofFunctorMap
    { app _ := ↾fun x => ⟨fun i => x ⟨i⟩, fun _ _ h => (h trivial).elim⟩
      naturality _ _ _ := rfl }

open LanglandsTheory.UnitSection in
/-- Over one run the free roots of a trivial chain map to those of square one along morphisms. -/
def trivialRootedToRoots {R : CommAlgCat.{u} k} (ρ : FactorisationOperation.{u + 1})
    (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x)
    (hns : ∀ D₁ D₂ D₃ : RootSet (trivialChain H ρ x hx).operation, ¬ RootSet.IsSplit D₁ D₂ D₃)
    (f : ChainPoint.Hom (trivialChain H ρ x hx) (trivialChain H ρ x hx)) :
    trivialRooted H hH ρ x hx hns ⟶ trivialRoots ρ x hx hH :=
  freeToMultiplicative (s := fun D => runScalar H ρ x hx D) (s' := fun D => runScalar H ρ x hx D)
    (hs := fun D => runScalar_bijective hH ρ x hx D)
    (hs' := fun D => runScalar_bijective hH ρ x hx D) hns
    (hmul := fun h _ _ _ e => isRunComposite_of_runScalar_eq_mul ρ x hx hH h e) f
    (exists_isRunPushed_trivialChain ρ x hx hH ρ x hx f)
    (runScalar_of_isRunPushed hH ρ x hx ρ x hx f)

open LanglandsTheory.UnitSection in
/-- **The unit point maps to the trivial chain**, whose roots multiply. -/
def unitToTrivial {R : CommAlgCat.{u} k} (x : Fin (n + 1) → (testScheme R ⟶ X)) :
    unitRooted hH x ⟶ trivialRoots (wholeIdentity.{u} n) x (disjoint_tuple x) hH :=
  trivialRootedToRoots hH (wholeIdentity.{u} n) x (disjoint_tuple x) (fun _ _ _ => not_isSplit)
    (𝟙 (unitChain H x))

/-- The map from the unit point to the trivial chain, at the values of two functors. -/
private def unitArrow (e : (pointsStack X (ULift.{u} (Fin (n + 1)))).obj) :
    (((UnitSection.unitSection hH).comp (grassmannianChains hL n)).obj e).1 ⟶
      (((toColourTuples X n).comp
        (trivialFibre hL hH (FactorisationOperation.identity (heckeColour.{u} n)))).obj e).1 :=
  unitToTrivial hH fun i => e.2 ⟨i⟩

/-- **The unit section consists of the trivial chains.** -/
theorem nonempty_unitSection_chains :
    Nonempty ((UnitSection.unitSection hH (X := X) (n := n)).comp (grassmannianChains hL n) ⟶
      (toColourTuples X n).comp
        (trivialFibre hL hH (FactorisationOperation.identity (heckeColour.{u} n)))) := by
  refine ⟨{ app := fun e => ⟨unitArrow hL hH e, IsHomLift.of_fac' _ _ _ rfl rfl ?_⟩
            naturality := fun e e' φ => ?_
            isHomLift' := fun e => ?_ }⟩
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine Subtype.ext (RootedChainPoint.Hom.ext' ?_ fun {D D'} h h' a => ?_)
    · let g := UnitSection.unitChainMap (H := H) (fun i => e.2 ⟨i⟩) φ.1 (fun i => e'.2 ⟨i⟩)
        fun i => (congrFun φ.2 ⟨i⟩).symm
      exact (ChainPoint.Hom.comp_id g).trans (ChainPoint.Hom.id_comp g).symm
    · obtain rfl := UnitSection.rootSet_eq (n := n) D D'
      refine (RootedChainPoint.Hom.comp_root _ (unitArrow hL hH e') h
        (RootSet.isComap_id_iff.2 rfl) (RootSet.isComap_id_iff.2 rfl) a).trans
          (Eq.trans ?_ (RootedChainPoint.Hom.comp_root (unitArrow hL hH e) _ h'
            (RootSet.isComap_id_iff.2 rfl) (RootSet.isComap_id_iff.2 rfl) a).symm)
      rfl
  · exact IsHomLift.of_fac' _ _ _ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
  (automorphicPoints.toAlgebras k H X))]
  {x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))
      (nerveEquiv.symm (FactorisationOperad.single (heckeColour.{u} n))) : SSet.{u + 1}) _⦋0⦌}
  (hx : x.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n)))

omit [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- **The restriction of a crystal that vanishes off the agreeing chains** vanishes off the unit
locus. -/
theorem mem_zeroCrystals_grassmannianRestriction
    (h : (colourCrystal hL hH (FactorisationOperad.single (heckeColour.{u} n))
      (alone (heckeColour.{u} n))).app _ x ∈
        Kashiwara.zeroCrystals _ (Kashiwara.avoiding _ (agreeing hL Set.univ))) :
    grassmannianRestriction x.1 hx ∈
      Kashiwara.zeroCrystals _ (Kashiwara.avoiding _ (UnitLocus.unitLocus k H X n)) := by
  obtain ⟨e⟩ := nonempty_grassmannianRestriction_iso hL hH x hx
  refine mem_zeroCrystals_of_hoPullback_iso e (S := agreeing hL Set.univ)
    (fun φ ha => mem_agreeing_of_hom hL φ ha) (fun A hA => ?_) h
  have hn := LoopFamilies.nodeAt_endNodes A.obj.operation_eq.symm rfl A.obj.isHecke
  have h := hA (ChainPoint.startNode rfl, ChainPoint.endNode rfl) trivial
  exact UnitLocus.isTrivialModification_of_cutsExtend (hn.1 ▸ hn.2 ▸ h)

/-- **The restriction of a crystal that is the structure sheaf on the trivial chains** is the
structure sheaf along the unit section. -/
theorem nonempty_unitSection_grassmannianRestriction_iso
    (h : Nonempty ((hoPullback (trivialFibre hL hH (FactorisationOperation.identity
      (heckeColour.{u} n)))).obj (hoObj ((colourCrystal hL hH (FactorisationOperad.single
        (heckeColour.{u} n)) (alone (heckeColour.{u} n))).app _ x)) ≅
      hoObj (Prestack.structureSheaf (ofFunctor (colourTuples X (heckeColour.{u} n))).deRham))) :
    Nonempty ((hoPullback (UnitSection.unitSection hH)).obj
      (hoObj (grassmannianRestriction x.1 hx)) ≅
        hoObj (Prestack.structureSheaf (pointsStack X (ULift.{u} (Fin (n + 1)))).deRham)) := by
  obtain ⟨e⟩ := nonempty_grassmannianRestriction_iso hL hH x hx
  obtain ⟨α⟩ := nonempty_unitSection_chains hL hH (n := n) (X := X)
  exact nonempty_structureSheaf_iso_of_square e α h

omit [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom] in
attribute [local instance] preadditiveCrystals in
include hL hH in
/-- **The restriction of a half-twisted sheaf** is negated by the sign of the roots. -/
theorem negatedCrystals_grassmannianRestriction (hT : IsHalfTwisted x.1) :
    negatedCrystals ((grassmannianGerbe k H X n).hoCentre (grassmannianSign k H X n))
      (hoObj (grassmannianRestriction x.1 hx)) := by
  obtain ⟨e⟩ := nonempty_grassmannianRestriction_iso hL hH x hx
  let P := localFibre hL (FactorisationOperation.identity (heckeColour.{u} n))
  have := Prestack.quasicategory_qcoh (grassmannianGerbe k H X n).deRham
  have : Quasicategory (Prestack.QCoh P.deRham : SSet.{u + 1}) :=
    Prestack.quasicategory_qcoh P.deRham
  let γ : P.baseCenter := colourCentre hL (Y := FactorisationOperad.single (heckeColour.{u} n))
    (r := alone (heckeColour.{u} n)) rfl
  have h₁ : negatedCrystals (P.hoCentre γ) (hoObj ((colourCrystal hL hH
      (FactorisationOperad.single (heckeColour.{u} n)) (alone (heckeColour.{u} n))).app _ x)) :=
    (ClassicalPrestack.hoCentre_app_eq_neg_iff P γ (colourCentre_mul_self hL rfl) _).2
      ((isHalfTwisted_iff_colourCrystal hL hH _ x).1 hT (alone (heckeColour.{u} n)) rfl)
  have h₂ := negatedCrystals_hoPullback (grassmannianChains hL n) (β := grassmannianSign k H X n)
    (γ := γ) (fun A => Functor.Fiber.hom_ext rfl) h₁
  exact (negatedCrystals _).prop_of_iso e.symm h₂

end LocalHecke

end SatakeTheory

end
