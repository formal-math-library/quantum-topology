import Canon.Lemmas.MainEquivalence.Hecke.Proofs.DiscLabels
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.ColourRuns
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.DiscGerbe

/-!
# The restriction of a chain to the disc of its colour

A colour with several labels acts in a chain with roots on the curve.  The chain restricts to the
disc of the colour, naturally, and the bundles before and after the run of the disc are those at the
start and at the end of the chain.

## Main definitions

* `SatakeTheory.HeckeTransport.labelsCrossDisc`: the restriction.

## Main results

* `SatakeTheory.HeckeTransport.isUnder_labelsDiscRun`: the parts of the chain under the run.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
open LanglandsTheory.Hecke LanglandsSpectral SSet
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence
open LanglandsStatement.FactorisationOperation (Label labelMap)

namespace SatakeTheory.HeckeTransport

section Over

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category* B] {C : Type (u + 1)}
  [Category.{u} C] {D : Type*} [Category* D]

/-- Maps over maps of operations to values of equal functors. -/
theorem isMapOver_comp_eqToHom {p : C ⥤ B × CommAlgCat.{u} k} {ρ σ : B} {f : ρ ⟶ σ}
    {F G G' : D ⥤ C} {α : F ⟶ G} (h : G = G') {c : D} (hm : IsMapOver p f (α.app c)) :
    IsMapOver p f ((α ≫ eqToHom h).app c) := by
  subst h
  rwa [eqToHom_refl, Category.comp_id]

end Over

/-- The labels of a disc over the identity of a colour. -/
theorem exists_listing {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {n s : ℕ} {B : ColourChain.{u, u + 1} X G}
    (hB : B.operation = labelsColour.{u} n s)
    (h : B.chain.operation = ColourOperation.toFactorisation.obj (labelsColour.{u} n s)) :
    ∃ j : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj B.operation),
      HEq j (id : Fin (n + 1) → Fin (n + 1)) ∧
        (fun i => labelMap (eqToHom h) i) = fun i => B.label (j i) := by
  obtain ⟨τ, ⟨op, R, p, hp, tor, r, r₁, r₂⟩, e'⟩ := B
  dsimp only at e' hB h ⊢
  subst e' hB
  exact ⟨id, HEq.rfl, funext fun i => congrArg (labelMap · i) (eqToHom_refl _ h)⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ} {e : Fin (n + 1) → Fin s}

/-- The disc of the colour of a chain. -/
abbrev labelsColourDisc (c : (labelsActionFibre L e).obj) : RootedColourChain.{u, u + 1} k H X :=
  (labelsDiscPoint hG n s).obj ((labelsChainColour hG e).obj c)

/-- The restrictions of the chains to these discs. -/
def labelsToDisc : (chainInclusion hG (mapOperation (colourAction.{u + 1} n e))).toFunctor ⋙
      Functor.Fiber.fiberInclusion ⟶
    (labelsChainColour hG e).toFunctor ⋙ labelsDiscPoint hG n s ⋙ colourChainInclusion χ hχ :=
  Functor.whiskerLeft _ (transportTransformation (HeckeChain.toBase χ hχ)
    (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
    (toColourPart.{u} e)) ≫
      eqToHom (congrArg ((labelsChainColour hG e).toFunctor ⋙ ·) (labelsDiscPoint_comp hG n s).symm)

/-- **The restriction of a chain to the disc of its colour.** -/
def labelsCrossDisc (c : (labelsActionFibre L e).obj) :
    RootedCrossChain χ c.1 (labelsColourDisc hG c) :=
  (labelsToDisc hG).app c

/-- It is natural. -/
theorem labelsCrossDisc_naturality {c c' : (labelsActionFibre L e).obj} (g : c ⟶ c') :
    (labelsCrossDisc hG c).postcomp hχ
        ((labelsDiscPoint hG n s).map ((labelsChainColour hG e).map g)) =
      (labelsCrossDisc hG c').precomp g.1 hχ :=
  ((labelsToDisc hG).naturality g).symm

/-- It lies over the map from the action to its colour and is the identity of algebras. -/
theorem labelsCrossDisc_operation (c : (labelsActionFibre L e).obj) :
    HEq (labelsCrossDisc hG c).chain.operation (toColourPart.{u} e) ∧
      ∃ h, (labelsCrossDisc hG c).chain.map = eqToHom h := by
  obtain ⟨_, _, h, hm⟩ : IsMapOver (HeckeChain.toBase χ hχ) (toColourPart.{u} e)
      ((labelsToDisc hG).app c) :=
    isMapOver_comp_eqToHom (congrArg ((labelsChainColour hG e).toFunctor ⋙ ·)
      (labelsDiscPoint_comp hG n s).symm) (isMapOver_transportHom
        (exists_isHomLift_of_leftFibrations hG) (toColourPart.{u} e)
        ((chainInclusion hG (mapOperation (colourAction.{u + 1} n e))).obj c))
  exact ⟨(heq_of_eq (congrArg Prod.fst hm)).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)), h, congrArg Prod.snd hm⟩

/-- The run of the disc. -/
abbrev labelsDiscRun (c : (labelsActionFibre L e).obj) :
    RootSet (labelsColourDisc hG c).colourChain.chain.operation :=
  runAt (forgetObj ((labelsChainDisc hL hG e).obj c))
    (colourRun (Y := FactorisationOperad.single.{u + 1} (heckeColour n)) (r := (0 : Fin 1)) rfl)

/-- Its labels. -/
abbrev labelsDiscLabel (c : (labelsActionFibre L e).obj) (i : Fin (n + 1)) :
    Label (labelsColourDisc hG c).colourChain.chain.operation :=
  chainLabel (forgetObj ((labelsChainDisc hL hG e).obj c)) i

theorem range_labelsDiscLabel (c : (labelsActionFibre L e).obj) :
    Set.range (labelsDiscLabel hL hG c) = (labelsDiscRun hL hG c).labels :=
  range_chainLabel (forgetObj ((labelsChainDisc hL hG e).obj c))
    (Set.range_id.trans (labels_colourRun (Y := FactorisationOperad.single.{u + 1} (heckeColour n))
      (r := (0 : Fin 1)) rfl).symm)

/-- **The parts of a chain under the run of its disc.** -/
theorem isUnder_labelsDiscRun (c : (labelsActionFibre L e).obj) :
    ∃ j : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj
        (labelsColourDisc hG c).operation),
      HEq j (id : Fin (n + 1) → Fin (n + 1)) ∧
      labelsDiscLabel hL hG c = (fun i => (labelsColourDisc hG c).colourChain.label (j i)) ∧
      IsUnder (labelsCrossDisc hG c).chain.operation (labelsDiscRun hL hG c) j
        (cutAt ((forgetCurveRoots L _).obj c) (GlobalCut.start _))
        (cutAt ((forgetCurveRoots L _).obj c) (finish _))
        (nodeAt ((forgetCurveRoots L _).obj c) (HeckeKernel.offNode (actionLabels.{u} e)))
        fun i => labelAt ((forgetCurveRoots L _).obj c) (actionLabels.{u} e i) := by
  have hB := labelsDiscPoint_obj_operation hG ((labelsChainColour hG e).obj c)
  obtain ⟨j, hj, hj'⟩ := exists_listing (B := (labelsColourDisc hG c).colourChain) hB
    (labelsDiscPoint_operation hG _)
  exact ⟨j, hj, hj', ((isColourRun_toColourPart e).isUnder hB (isStep_colourAction e)
    ((forgetCurveRoots L _).obj c) (labelsCrossDisc_operation hG c).1 (labelsDiscRun hL hG c) hj).2⟩

theorem cutBefore_labelsDiscRun (c : (labelsActionFibre L e).obj) :
    (labelsCrossDisc hG c).chain.cutBefore (labelsDiscRun hL hG c) =
      cutAt ((forgetCurveRoots L _).obj c) (GlobalCut.start _) :=
  have ⟨_, _, _, h⟩ := isUnder_labelsDiscRun hL hG c
  Subtype.ext h.before

theorem cutAfter_labelsDiscRun (c : (labelsActionFibre L e).obj) :
    (labelsCrossDisc hG c).chain.cutAfter (labelsDiscRun hL hG c) =
      cutAt ((forgetCurveRoots L _).obj c) (finish _) :=
  have ⟨_, _, _, h⟩ := isUnder_labelsDiscRun hL hG c
  Subtype.ext h.after

end SatakeTheory.HeckeTransport

end
