import Canon.Lemmas.MainEquivalence.InducedRoots.LoopDegrees
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ChainDegrees
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CurveDiscs
import Canon.Lemmas.MainEquivalence.Parabolic.ExtremalDegrees
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.FramedLoops
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourDetection

/-!
# The loops of chains whose bundles differ by a given degree

Let the first bundle of a chain on the curve, over the action of one colour, have degree `d` more
than the last one along a character.  Then the loop of the disc of the colour has degree `d`.

## Main results

* `MainEquivalence.hasDegree_pointLoops_of_losesDegree`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory SatakeTheory.OneLabel
  SatakeTheory.MainEquivalence SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.ModuleFibre
open ClassicalLanglands hiding schemePrestack
open LanglandsTheory.Hecke (forgetCurveRoots)
open LanglandsStatement.FactorisationOperation (colour Label)
open scoped TensorProduct

namespace MainEquivalence

/-- The whole disc at the start and at the end of a chain over an operation. -/
theorem aroundAll_cutAt {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {ρ : FactorisationOperation.{u + 1}} (b : (chainsOver k H X ρ).obj)
    (h : (colour ρ).isHecke = true) (h' : (colour b.1.operation).isHecke = true) :
    aroundAll (OneLabel.cutAt (ChainPoint.startNode h) b) ∅ =
        (ChainPoint.startNode h').around Set.univ ∧
      aroundAll (OneLabel.cutAt (ChainPoint.endNode h) b) ∅ =
        (ChainPoint.endNode h').around Set.univ := by
  obtain ⟨b, rfl⟩ := b
  exact ⟨rfl, rfl⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {x : H} (hx : IsGroupLikeElem k x) {d : ℤ}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ}
  (e : Fin 1 → Fin s) {W : FDComod.{u, u} k H} (hW₁ : Module.finrank k W = 1)
  (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] x)

include hx hW₁ hW

/-- **The loops of a chain on the curve that loses the degree `d`** have degree `d`. -/
theorem hasDegree_pointLoops_of_losesDegree
    (z : (spinorPoints hH 𝒜 F hasOneLabel_discOperation hL
      ((losesDegreeι L e W d).comp (curveToDisc hL hG e))).obj)
    (hz : IsField ((spinorPoints hH 𝒜 F hasOneLabel_discOperation hL
      ((losesDegreeι L e W d).comp (curveToDisc hL hG e))).p.obj z)) :
    LoopChain.hasDegree x d (1 : Fin 2) 0 ((pointLoops hH 𝒜 F hasOneLabel_discOperation hL startEnd
      ((losesDegreeι L e W d).comp (curveToDisc hL hG e))).obj z) := by
  let a : (actionFibre L e).obj := z.obj.obj
  let b := (pointChains hL (hasSpinorChart_of_hom hH (𝒜 := 𝒜) (F := F) hasOneLabel_discOperation)
    ((losesDegreeι L e W d).comp (curveToDisc hL hG e))).obj z
  have := hasOneLabel_discOperation.{u + 1}.subsingleton
  let P : ChartedChain.{u, 0, u + 1} X H (Fin 2) := (toCharted startEnd rfl).obj
    ⟨b.obj, isCharted_of_hasSpinorChart startEnd b.property⟩
  change LoopChain.hasDegree x d (1 : Fin 2) 0 (ChartedChain.toLoops.obj P)
  have hP : IsField P.chain.algebra :=
    ((((losesDegreeι L e W d).comp (curveToDisc hL hG e)).w_obj z.obj).symm ▸ hz :)
  obtain ⟨l, hl⟩ :=
    LoopChain.exists_hasDegree (P := ChartedChain.toLoops.obj P) hP hx (1 : Fin 2) 0
  -- the last bundle has a degree
  obtain ⟨q, hq⟩ : ∃ q, HasFibreDegree
      (((labelsLast L e).obj a).fst.point.torsor.associatedBundle W) q := by
    let p : (rootedTuples L s).toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory :=
      (ClassicalPrestack.fiberProductFst (squareRootGerbe L).toFinal
        (pointsStack X (ULift.{u} (Fin s))).toFinal).comp (squareRootGerbeProj L)
    obtain ⟨n, E, D, hE, hD⟩ := exists_degree_idempotents_obj hW₁ ((labelsLast L e).comp p) a
    have : IsDomain ((labelsActionFibre L e).p.obj a) := IsField.isDomain hz
    obtain ⟨i, hi⟩ := hE.exists_map_eq_one (RingHom.id _)
    refine ⟨D i, (hD (𝟙 a) inferInstance i ?_ _).2 rfl⟩
    rw [CategoryTheory.Functor.map_id]
    exact hi
  have hq' := z.obj.property (𝟙 a) hz q hq
  -- the chain on the disc comes from the curve
  obtain ⟨hB, y, hy⟩ := exists_crossChain hG a
    (colourChainInclusion_obj_discPoint hG s ((chainColour hG e).obj a)).symm
  obtain ⟨e₀, e₁⟩ := lift_colourNodes ((forgetCurveRoots L _).obj a) y hB hy P.isHecke
  obtain ⟨n₀, n₁⟩ := aroundAll_cutAt b.obj rfl P.isHecke
  have : Nontrivial P.chain.algebra := hP.nontrivial
  have : Subsingleton (Label P.chain.operation) := by
    rw [show P.chain.operation = discOperation from b.obj.2]
    exact hasOneLabel_discOperation.subsingleton
  have ha : IsField a.1.chain.algebra := hz
  have : IsDomain a.1.chain.algebra := ha.isDomain
  have : IsReduced (testScheme a.1.chain.algebra).left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of a.1.chain.algebra)))
  have : Subsingleton (testScheme a.1.chain.algebra).left :=
    let := ha.toField
    inferInstanceAs (Subsingleton (PrimeSpectrum a.1.chain.algebra))
  let g : GroupLike k H := ⟨x, hx⟩
  have hg : groupLikeHom g (AddMonoidAlgebra.single 1 1) = x :=
    (groupLikeHom_single g 1).trans (congrArg GroupLike.val (zpow_one g))
  have iso (c) := nonempty_characterLine_iso_of_coact (cutWhole a.1.chain c) hW₁ (g := g) hW
  have h := degree_eq_add_of_hasDegree P y (i := 1) (j := 0)
    (e₁.ge.trans (congrArg (fun n => y.operation.lift (ColourChain.node _ n)) n₁).ge)
    (e₀.ge.trans (congrArg (fun n => y.operation.lift (ColourChain.node _ n)) n₀).ge)
    (groupLikeHom g) (hg.symm ▸ hl)
    (hq.of_iso (iso _).some.symm) (hq'.of_iso (iso _).some.symm)
  rwa [add_left_cancel h]

end MainEquivalence
