import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.ClassMoves
import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.MovesNear
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.DiscColour
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledDisc
import Canon.Lemmas.MainEquivalence.Isogeny.LastParts

/-!
# The moves of a chain over the action of a colour

A colour acts on a bundle on the curve by a modification at its labels.  If this has the class of a
loop at the point with a label, then the loop is a move near this label of the chain on the disc of
the colour.

## Main results

* `MainEquivalence.exists_stepBundle_hom`, `MainEquivalence.paramTuple_stepPoints`: the bundle and
  the points of the modification.
* `MainEquivalence.exists_labelsCross`: the chain on the disc of the colour.
* `MainEquivalence.isMoveNear_labelsDiscChain`: the loop is a move.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry SSet
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry LanglandsStatement.ModuleOperation LanglandsStatement.HeckeActionOperad
open LanglandsStatement.FactorisationOperation (colour)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory SatakeTheory.ModuleFibre SatakeTheory.LocalHecke SatakeTheory.HeckeKernel
open SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow SatakeTheory.MainEquivalence
open SatakeTheory.PointFibre (puncture allPunctured)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence

/-- The node of the last part that a colour reaches is off its labels. -/
theorem lift_reachedNode_le {n s : ℕ} (e : Fin (n + 1) → Fin s) :
    (reachedNode (mapOperation (colourAction.{u + 1} n e))).lift (toLastPart _) ≤
      offNode (actionLabels.{u} e) := by
  obtain ⟨a, ha, hl⟩ := (isStep_colourAction.{u} e).exists_actingInputs
  have h {b} (hb : b ∈ actingInputs (mapOperation (colourAction.{u + 1} n e))) {j}
      (hj : Reaches _ b j) : j ∈ Set.range (actionLabels.{u} e) := by
    obtain rfl : b = a := by rwa [ha] at hb
    exact (hl j).1 hj
  refine ⟨?_, fun b hb j hj => h ?_ hj⟩
  · rw [punctured_lift_toLastPart]
    exact fun j ⟨b, hb, hj⟩ => h hb hj
  · rw [inputs_lift_toLastPart] at hb
    exact by_contra fun h' => hb (iff_of_false h' fun h => h.elim)

section Steps

variable {ρ ρ' : ModuleOperation.{u + 1}} {o : ρ ⟶ ρ'} {k : Type u} [Field k]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))}
  [GrpObj G] {v : (curveFibre X G ρ').obj}

/-- **The bundle of the part maps to that of the whole** at the start of the part. -/
theorem exists_stepBundle_hom (y : (sliceTotal (curveTransport X G o) v).obj) :
    ∃ q : stepBundle v ⟶ (stepChain y).1.cutBundle
        (cutAt (stepChain y) ((GlobalCut.start ρ').lift o)).1
        (cutAt (stepChain y) ((GlobalCut.start ρ').lift o)).2,
      q ≫ GlobalChain.cutMap (stepSource y)
          (congrArg Subtype.val (cutAt_transportHom o (GlobalCut.start ρ') (stepChain y))).le =
        GlobalChain.cutMap (stepTarget y).1
          (congrArg Subtype.val (cutAt_lift (stepTarget y) (GlobalCut.start ρ'))).le ∧
      BunPoint.Hom.map q = stepParam y := by
  have := isIso_transportCut o (GlobalCut.start ρ') (stepChain y)
  have h := (Category.assoc (GlobalChain.cutMap (stepTarget y).1
    (congrArg Subtype.val (cutAt_lift (stepTarget y) (GlobalCut.start ρ'))).le)
      (inv (transportCut o (GlobalCut.start ρ') (stepChain y)))
        (transportCut o (GlobalCut.start ρ') (stepChain y))).trans
          ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))
  exact ⟨_, h, (IsIso.eq_comp_inv _).2 (congrArg BunPoint.Hom.map h)⟩

/-- **The points of the modification** are those with the same labels in the chain. -/
theorem paramTuple_stepPoints (y : (sliceTotal (curveTransport X G o) v).obj) {N : GlobalNode ρ'}
    (i : StepLabel N v) : paramTuple (stepPoints N v) (stepParam y).hom i =
      (stepChain y).1.points (labelAt (stepChain y)
        (labelMap o (labelMap (eqToHom (operation_eq v).symm) i.down.1))) := by
  let U := (curveTransport X G o).obj (stepChain y)
  let j := labelMap (eqToHom (operation_eq v).symm) i.down.1
  have hj : labelAt v j = i.down.1 :=
    congrArg (fun f => labelMap f i.down.1) ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))
  have h₀ : (stepSource y).operation =
      eqToHom (operation_eq (stepChain y)) ≫ o ≫ eqToHom (operation_eq U).symm :=
    congrArg Prod.fst (map_transportHom (curveBase X G) curveBase_exists_lift o (stepChain y))
  have h₁ : labelMap (stepSource y).operation (labelAt U j) =
      labelAt (stepChain y) (labelMap o j) := by
    rw [h₀]
    exact congrArg (fun f => labelMap f j) (eqToHom_conj_comp_eqToHom o
      (operation_eq (stepChain y)) (operation_eq (stepChain y)) (operation_eq U).symm
        (operation_eq U))
  have h₂ : testHom (stepSource y).map ≫ (stepChain y).1.points
      (labelAt (stepChain y) (labelMap o j)) =
        testHom (GlobalChain.Hom.map (stepTarget y).1) ≫ v.1.points i.down.1 :=
    ((congrArg (fun i => testHom (stepSource y).map ≫ (stepChain y).1.points i) h₁).symm.trans
      ((stepSource y).points_eq (labelAt U j)).symm).trans (((stepTarget y).1.points_eq
        (labelAt U j)).trans (congrArg (fun i => _ ≫ v.1.points i)
          ((labelAt_eq (stepTarget y) j).symm.trans hj)))
  have h₃ : testHom (stepSource y).map ≫ testHom (stepParam y) =
      testHom (GlobalChain.Hom.map (stepTarget y).1) :=
    (PuncturedDiscData.testHom_comp _ _).symm.trans (congrArg testHom (stepParam_comp y))
  have : IsIso (testHom (stepSource y).map) :=
    inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map (stepSource y).map.op))
  refine (cancel_epi (testHom (stepSource y).map)).1 (Eq.trans ?_ h₂.symm)
  rw [paramTuple, algHomEquivSpec_eq_testHom, ← h₃, Category.assoc]

end Steps

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ} {e : Fin (n + 1) → Fin s}

omit [IsAlgClosed k] in
/-- **The disc of a chain on the curve** over the action of a colour sees the start and the end of
the chain and the part off its labels. -/
theorem exists_labelsCross (c : (labelsActionFibre L e).obj) :
    ∃ (f : CrossChain c.1.chain
        ((labelsDiscPoint hG n s).obj ((labelsChainColour hG e).obj c)).colourChain)
      (h : c.1.chain.algebra =
        ((labelsDiscPoint hG n s).obj ((labelsChainColour hG e).obj c)).point.chain.algebra)
      (hh : (colour ((labelsDiscPoint hG n s).obj
        ((labelsChainColour hG e).obj c)).point.chain.operation).isHecke = true),
      Nonempty (FactorisationOperation.Label ((labelsDiscPoint hG n s).obj
        ((labelsChainColour hG e).obj c)).point.chain.operation) ∧
      f.map ≫ eqToHom h.symm = 𝟙 _ ∧
      f.operation.lift (ColourChain.node _ ((ChainPoint.startNode hh).around Set.univ)) =
        (cutAt ((forgetCurveRoots L _).obj c) (GlobalCut.start _)).1 ∧
      f.operation.lift (ColourChain.node _ ((ChainPoint.endNode hh).around Set.univ)) =
        (cutAt ((forgetCurveRoots L _).obj c) (finish _)).1 ∧
      nodeAt ((forgetCurveRoots L _).obj c) (offNode (actionLabels.{u} e)) ≤
        f.operation.lift (ColourChain.node _ ((ChainPoint.endNode hh).offPoints Set.univ)) ∧
      ∀ i, testHom (eqToHom h.symm) ≫ LocalHecke.labelPoint hL i
          ((labelsDiscChain hL hG n s).obj ((labelsChainColour hG e).obj c)) =
        c.1.chain.points (labelAt ((forgetCurveRoots L _).obj c) (e i)) := by
  have ht := isMapOver_transportHom (exists_isHomLift_of_leftFibrations hG) (toColourPart.{u} e)
    ((chainInclusion hG (mapOperation (colourAction.{u + 1} n e))).obj c)
  obtain ⟨B, hB, hB', f, hf, h', hf'⟩ := exists_crossChain_of_isMapOver ht (A := c.1) rfl
  obtain rfl : B = (labelsDiscPoint hG n s).obj ((labelsChainColour hG e).obj c) :=
    Sum.inl.inj (Collage.right.inj (hB.trans
      (colourChainInclusion_obj_labelsDiscPoint hG ((labelsChainColour hG e).obj c)).symm))
  let B := (labelsDiscPoint hG n s).obj ((labelsChainColour hG e).obj c)
  have hh : (colour B.colourChain.chain.operation).isHecke = true := by
    rw [B.colourChain.operation_eq, show B.colourChain.operation = _ from hB']
    rfl
  obtain ⟨h₀, h₁, h₂⟩ := lift_labelsNodes (B := B.colourChain) hB'
    ((forgetCurveRoots L _).obj c) hf hh
  obtain ⟨φ, -, -, hl, hφ⟩ := exists_discLabels (B := B.colourChain) (e := e) hB'
  have hψ : f.map ≫ eqToHom h'.symm = 𝟙 _ :=
    (congrArg (· ≫ _) hf').trans (eqToHom_trans _ _)
  refine ⟨f, h', hh, ⟨B.colourChain.label (φ 0)⟩, hψ, h₀, h₁, h₂.ge.trans (f.operation.lift_mono
    (B.colourChain.node_mono (n := topNode hh)
      ⟨subset_rfl, fun _ hj _ => hj, fun _ _ _ _ _ => trivial⟩)
    (B.colourChain.node_support_nonempty (n := (ChainPoint.endNode hh).offPoints Set.univ)
      ⟨B.colourChain.label (φ 0), trivial⟩)), fun i => ?_⟩
  · refine (congrArg (fun l => testHom (eqToHom h'.symm) ≫ B.colourChain.chain.points l)
      (hl (labelsDiscPoint_operation hG _) i)).trans ?_
    refine (congrArg (testHom (eqToHom h'.symm) ≫ ·) ((f.points_eq (φ i)).trans
      (congrArg (fun j => testHom f.map ≫ c.1.chain.points j)
        (hφ ((forgetCurveRoots L _).obj c) hf i)))).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((PuncturedDiscData.testHom_comp _ _).symm.trans ((congrArg testHom hψ).trans
        (PuncturedDiscData.testHom_id _)))).trans (Category.id_comp _))

/-- **The loops of the modification by a colour are moves** near the labels of the colour. -/
theorem isMoveNear_labelsDiscChain {c : (labelsActionFibre L e).obj}
    {v : (curveFibre X (hopfGroup k H) (lastPart (mapOperation (colourAction.{u + 1} n e)))).obj}
    {y : (sliceTotal (curveTransport X (hopfGroup k H)
      (toLastPart (mapOperation (colourAction.{u + 1} n e)))) v).obj}
    (hy : y.1 = (forgetCurveRoots L _).obj c) (hR : IsField (stepChain y).1.algebra)
    {F : FramedPoint (stepBundle v)} {l : LoopGroup k H (stepChain y).1.algebra}
    (hF : F.HasClass (stepModification rfl (isLeastOverStart_reachedNode _).start_le y)
      (loopTorsorClass k H _ l)) {i : Fin (n + 1)}
    (hi : (stepChain y).1.points (labelAt (stepChain y) (e i)) =
      movedPoint (A := (stepChain y).1.algebra) F.point (stepParam y).hom) :
    IsMoveNear hL (movedPoint (A := (stepChain y).1.algebra) F.point (stepParam y).hom) i
      ((labelsDiscChain hL hG n s).obj ((labelsChainColour hG e).obj c))
        (discLoop F.isAffineOpen F.isCoordinate (F.isDiscIn (stepParam y).hom) l) := by
  obtain ⟨x₀, g⟩ := y
  dsimp only at hy
  subst hy
  obtain ⟨f, h, hh, hne, hψ, h₀, h₁, h₂, hp⟩ := exists_labelsCross hL hG c
  let y : (sliceTotal (curveTransport X (hopfGroup k H)
    (toLastPart (mapOperation (colourAction.{u + 1} n e)))) v).obj := ⟨_, g⟩
  obtain ⟨⟨D, hD⟩, D', hD'⟩ := exists_toPointDisc hh hR ((hp i).trans hi)
  obtain ⟨q, hq, hq'⟩ := exists_stepBundle_hom y
  have := isIso_stepSource_map y
  have hs : (GlobalCut.start _).lift (toLastPart (mapOperation (colourAction.{u + 1} n e))) =
      finish _ := Subtype.ext (GlobalNode.ext (inputs_lift_toLastPart _ _) (Set.image_empty _))
  have hU := (nodeAt_transportHom (toLastPart _) (stepChain y) (reachedNode _)).ge.trans
    ((GlobalNode.lift_monotone _ (lift_reachedNode_le e)).trans h₂)
  refine ⟨eqToHom h.symm, inferInstance, (hp i).trans hi, ?_⟩
  exact hF.isChainMove f hh h₀.ge ((congrArg (fun d => (cutAt (stepChain y) d).1) hs).trans
    h₁.symm).le hU Set.univ_nonempty (start_le_lift_node _ rfl) hq hq' hψ hD hD'

end MainEquivalence

end
