import Canon.Lemmas.MainEquivalence.Hecke.LoopSections
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ActionPoint
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LastSlice
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SectionMoves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.Proofs.ActionRoots
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourDetection
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourLabels

/-!
# The class of a chain on the disc of its colour

Let the last bundle of a chain come from one with a section on the disc at a moving point, and let
the chain change it by a loop there.  Then the first bundle has a section on the disc, and in this
section the chain has the class of the inverse loop in the affine Grassmannian.

## Main definitions and results

* `SatakeTheory.MainEquivalence.slicePoint`: a chain whose last bundle comes from a given one.
* `SatakeTheory.MainEquivalence.actingPoint_eq_chainPoint`: the moving point of the chain.
* `SatakeTheory.MainEquivalence.exists_actionPoint_class`: the class of the inverse loop.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsStatement.ModuleOperation
open LanglandsSpectral InfinityCat DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.HeckeActionOperad
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor
open SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (puncture allPunctured)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.MainEquivalence

section Nodes

variable {s : ℕ} {e : Fin 1 → Fin s} {a : Fin (besideColour.{u + 1} s).points.index.card}
  (ha : actingInputs (mapOperation (colourAction.{u + 1} 0 e)) = {a})

include ha in
/-- The node of the last bundle off the points of the colour. -/
theorem lift_endNode_le (h : (FactorisationOperation.colour (ColourOperation.toFactorisation.obj
      (actingColour.{u} s))).isHecke = true) :
    (endNode (colourAction.{u + 1} 0 e) a).lift (toEnd (colourAction.{u + 1} 0 e)) ≤
      CrossMap.lift (toActing.{u} e) ((ChainPoint.endNode h).offPoints Set.univ) := by
  have h₁ := congrArg GlobalNode.inputs (lift_toActing (e := e) h).2
  have h₂ : ((endNode (colourAction.{u + 1} 0 e) a).lift
      (toEnd (colourAction.{u + 1} 0 e))).inputs =
        actingInputs (mapOperation (colourAction.{u + 1} 0 e)) := inputsOver_toEnd _
  refine ⟨?_, fun x hx => absurd (iff_of_eq (congrArg (x ∈ ·) (h₂.trans h₁.symm))) hx⟩
  rintro j ⟨i, hi, rfl⟩
  obtain ⟨a', ha', hr⟩ := (isStep_colourAction.{u} e).exists_actingInputs
  obtain rfl : a = a' := Set.singleton_eq_singleton_iff.1 (ha.symm.trans ha')
  obtain ⟨l, hl⟩ := (hr i).1 hi
  refine ⟨l.down, Set.mem_univ _, ?_⟩
  rw [labelMap_toActing]
  exact hl

include ha in
/-- **Off the points** of a colour both bundles of a chain over its action agree. -/
theorem nodeAt_endNode_le {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (c : (curveFibre X G (mapOperation (colourAction.{u + 1} 0 e))).obj)
    {B : ColourChain.{u, u + 1} X G} (x : CrossChain c.1 B)
    (hB : B.operation = actingColour.{u} s) (hx : HEq x.operation (toActing.{u} e))
    (h : (FactorisationOperation.colour B.chain.operation).isHecke = true) :
    nodeAt c ((endNode (colourAction.{u + 1} 0 e) a).lift (toEnd (colourAction.{u + 1} 0 e))) ≤
      x.operation.lift (B.node ((ChainPoint.endNode h).offPoints Set.univ)) := by
  obtain ⟨τ, ⟨op, R, p, hp, tor, r, r₁, r₂⟩, e'⟩ := B
  dsimp only at e' hB
  subst e' hB
  obtain ⟨⟨ρ, R', p', tor', r', r₁', r₂'⟩, hA⟩ := c
  obtain ⟨o, φ, hpts, res, hnat⟩ := x
  dsimp only at hx ⊢
  revert o
  change ρ = _ at hA
  subst hA
  intro o hpts res hnat hx
  obtain rfl := eq_of_heq hx
  exact (GlobalNode.lift_id _).trans_le (lift_endNode_le ha h)

end Nodes

section Chains

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {s : ℕ} {e : Fin 1 → Fin s}
  {v : (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} s))).obj}
  {c : (actionFibre L e).obj}

/-- A chain whose last bundle comes from a given one. -/
abbrev slicePoint (n : v ⟶ (lastChain L (colourAction.{u + 1} 0 e)).obj
    ((toRootedTarget (toEnd (colourAction.{u + 1} 0 e))).obj c)) :
    (lastSlice (colourAction.{u + 1} 0 e) v).obj :=
  ⟨(toRootedTarget (toEnd (colourAction.{u + 1} 0 e))).obj c, n⟩

/-- The bundle of the chain after the modification. -/
abbrev endCut (c : (actionFibre L e).obj) : GlobalCut c.1.chain.operation :=
  cutAt ((forgetCurveRoots L _).obj c)
    ((GlobalCut.start (identityOperation (moduleObject.{u + 1} s))).lift
      (toEnd (colourAction.{u + 1} 0 e)))

variable {a : Fin (besideColour.{u + 1} s).points.index.card}
  (ha : actingInputs (mapOperation (colourAction.{u + 1} 0 e)) = {a})
  (n : v ⟶ (lastChain L (colourAction.{u + 1} 0 e)).obj
    ((toRootedTarget (toEnd (colourAction.{u + 1} 0 e))).obj c))

/-- The node of the part of the last bundle at which both bundles agree. -/
abbrev partNode (c : (actionFibre L e).obj) (a : Fin (besideColour.{u + 1} s).points.index.card) :=
  nodeAt ((curveTransport X (hopfGroup k H) (toEnd (colourAction.{u + 1} 0 e))).obj
    ((forgetCurveRoots L _).obj c)) (endNode (colourAction.{u + 1} 0 e) a)

variable {x : testScheme (stepBundle ((forgetCurveRoots L _).obj v)).algebra ⟶ X}
  (hy : ∀ i, stepPoints (endNode (colourAction.{u + 1} 0 e) a) ((forgetCurveRoots L _).obj v) i = x)

/-- The moving point of the modification of a chain. -/
abbrev chainPoint : testScheme c.1.chain.algebra ⟶ X :=
  movedPoint (A := c.1.chain.algebra) (P := stepBundle ((forgetCurveRoots L _).obj v)) x
    (lastModification ha (slicePoint n)).map

include ha in
/-- The label of the colour is that of a modified point. -/
theorem mem_punctured_endNode : labelAt ((forgetCurveRoots L _).obj v) (e 0) ∈
    (nodeAt ((forgetCurveRoots L _).obj v) (endNode (colourAction.{u + 1} 0 e) a)).punctured := by
  obtain ⟨a', ha', hr⟩ := (isStep_colourAction.{u} e).exists_actingInputs
  obtain rfl : a = a' := Set.singleton_eq_singleton_iff.1 (ha.symm.trans ha')
  exact ⟨e 0, (hr _).2 ⟨⟨0⟩, rfl⟩, rfl⟩

include hy in
/-- **The moving point of the chain** is that of the given bundle. -/
theorem actingPoint_eq_chainPoint : actingPoint c = chainPoint (x := x) ha n := by
  let o := toEnd (colourAction.{u + 1} 0 e)
  let y := (lastStep _ v).obj (slicePoint n)
  let U := (curveTransport X (hopfGroup k H) o).obj (stepChain y)
  have h₀ : (stepSource y).operation =
      eqToHom (operation_eq (stepChain y)) ≫ o ≫ eqToHom (operation_eq U).symm :=
    congrArg Prod.fst (map_transportHom (curveBase X (hopfGroup k H)) curveBase_exists_lift o
      (stepChain y))
  have h₁ : ModuleOperation.labelMap (stepSource y).operation (labelAt U (e 0)) =
      labelAt ((forgetCurveRoots L _).obj c) (e 0) := by
    rw [h₀]
    exact (congrArg (fun f => ModuleOperation.labelMap f (e 0)) (eqToHom_conj_comp_eqToHom o
      (operation_eq (stepChain y)) (operation_eq (stepChain y)) (operation_eq U).symm
        (operation_eq U))).trans rfl
  have h₂ : testHom (stepSource y).map ≫ actingPoint c =
      testHom (GlobalChain.Hom.map (stepTarget y).1) ≫ x :=
    ((congrArg (fun i => testHom (stepSource y).map ≫ c.1.chain.points i) h₁).symm.trans
      ((stepSource y).points_eq (labelAt U (e 0))).symm).trans
        (((stepTarget y).1.points_eq (labelAt U (e 0))).trans (congrArg (_ ≫ ·)
          ((congrArg v.1.chain.points (labelAt_eq (stepTarget y) (e 0)).symm).trans
            (hy ⟨⟨_, mem_punctured_endNode ha⟩⟩))))
  have h₃ : testHom (stepSource y).map ≫ testHom (stepParam y) =
      testHom (GlobalChain.Hom.map (stepTarget y).1) :=
    (PuncturedDiscData.testHom_comp _ _).symm.trans (congrArg testHom (stepParam_comp y))
  have : IsIso (testHom (stepSource y).map) :=
    inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map (stepSource y).map.op))
  exact (cancel_epi (testHom (stepSource y).map)).1
    (h₂.trans ((congrArg (· ≫ x) h₃).symm.trans (Category.assoc _ _ _)))

end Chains

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {v : (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} s))).obj}
  {c : (actionFibre L e).obj}
  {a : Fin (besideColour.{u + 1} s).points.index.card}
  (ha : actingInputs (mapOperation (colourAction.{u + 1} 0 e)) = {a})
  (n : v ⟶ (lastChain L (colourAction.{u + 1} 0 e)).obj
    ((toRootedTarget (toEnd (colourAction.{u + 1} 0 e))).obj c))
  {x : testScheme (stepBundle ((forgetCurveRoots L _).obj v)).algebra ⟶ X}
  (σ : PointSection (stepBundle ((forgetCurveRoots L _).obj v)) x)
  (hy : ∀ i, stepPoints (endNode (colourAction.{u + 1} 0 e) a) ((forgetCurveRoots L _).obj v) i = x)
  {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t)
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
  [Nonempty (StepLabel (endNode (colourAction.{u + 1} 0 e) a) ((forgetCurveRoots L _).obj v))]

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The moving point under the first bundle. -/
theorem actingPoint_id {x' : testScheme c.1.chain.algebra ⟶ X} (h : actingPoint c = x') :
    actingPoint c = testHom ((squareRootGerbeProj L).map
      (𝟙 ((rootFunctor L (GlobalCut.start _)).obj c))).map ≫ x' :=
  h.trans ((Category.id_comp x').symm.trans
    (congrArg (· ≫ x') (PuncturedDiscData.testHom_id _).symm))

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The given bundle maps to the last one of the chain. -/
theorem exists_endMap : ∃ q : stepBundle ((forgetCurveRoots L _).obj v) ⟶
      c.1.chain.cutBundle (endCut c).1 (endCut c).2,
    q ≫ GlobalChain.cutMap (stepSource ((lastStep _ v).obj (slicePoint n)))
        (congrArg Subtype.val (cutAt_transportHom (toEnd (colourAction.{u + 1} 0 e))
          (GlobalCut.start _) ((forgetCurveRoots L _).obj c))).le =
      GlobalChain.cutMap (stepTarget ((lastStep _ v).obj (slicePoint n))).1
        (congrArg Subtype.val (cutAt_lift (stepTarget ((lastStep _ v).obj (slicePoint n)))
          (GlobalCut.start _))).le := by
  have := isIso_transportCut (toEnd (colourAction.{u + 1} 0 e)) (GlobalCut.start _)
    ((forgetCurveRoots L _).obj c)
  exact ⟨_ ≫ inv (transportCut (toEnd (colourAction.{u + 1} 0 e)) (GlobalCut.start _)
    ((forgetCurveRoots L _).obj c)), (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (IsIso.inv_hom_id _)).trans (Category.comp_id _))⟩

omit [IsAlgClosed k] in
/-- The point of the disc. -/
theorem mem_colourDisc {x' : testScheme c.1.chain.algebra ⟶ X} (h : actingPoint c = x') :
    testHom (crossDisc hG c).chain.map ≫ x' ∈
      ((colourDisc hG c).point.chain.discOn Set.univ).points := by
  obtain ⟨i⟩ : Nonempty (FactorisationOperation.Label (colourDisc hG c).point.chain.operation) := by
    rw [colourDisc_operation hG c]
    exact ⟨(0 : Fin 1)⟩
  exact (ChainNode.mem_pointsAt _).2 ⟨i, trivial, (colourDisc_points_eq hG c i).trans
    (congrArg (_ ≫ ·) h)⟩

omit [IsAlgClosed k] in
/-- It is the only one. -/
theorem eq_of_mem_points {x' : testScheme c.1.chain.algebra ⟶ X} (h : actingPoint c = x') :
    ∀ q ∈ ((colourDisc hG c).point.chain.discOn Set.univ).points,
      q = testHom (crossDisc hG c).chain.map ≫ x' := by
  intro q hq
  obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
  exact (colourDisc_points_eq hG c i).trans (congrArg (_ ≫ ·) h)

/-- The punctured disc. -/
def discOff {x' : testScheme c.1.chain.algebra ⟶ X} (h : actingPoint c = x') :
    allPunctured (pointDisc x') ⟶ allPunctured ((colourDisc hG c).point.chain.discOn Set.univ) :=
  pointOffHom (D := (colourDisc hG c).point.chain.discOn Set.univ) (crossDisc hG c).chain.map
    (eq_of_mem_points hG h) (mem_colourDisc hG h)

/-- The section of the first bundle on the disc, in the curve. -/
theorem actionFrame_comp {x' : testScheme c.1.chain.algebra ⟶ X}
    (τ : PointSection ((squareRootGerbeProj L).obj ((rootFunctor L (GlobalCut.start _)).obj c)) x')
    (hm : actingPoint c = x') : actionFrame hG τ (actingPoint_id hm) ≫
      (discToCut (crossDisc hG c).chain (discStart hG c) (lift_discStart hG c).ge).hom =
        functionsTestHom X (pointDiscHom (D := (colourDisc hG c).point.chain.discOn Set.univ)
          (crossDisc hG c).chain.map (eq_of_mem_points hG hm)) ≫ τ.hom := by
  have h := τ.frame_hom (D := (colourDisc hG c).point.chain.discOn Set.univ)
    (fun _ hq => eq_of_mem_colourDisc hG (actingPoint_id hm) hq)
    (startMapOver hG (𝟙 ((rootFunctor L (GlobalCut.start _)).obj c)))
    (isDiscToCurve_startMapOver hG (𝟙 ((rootFunctor L (GlobalCut.start _)).obj c)))
  have h₁ : (startMapOver hG (𝟙 ((rootFunctor L (GlobalCut.start _)).obj c))).hom =
      (discToCut (crossDisc hG c).chain (discStart hG c) (lift_discStart hG c).ge).hom :=
    Category.comp_id _
  refine (congrArg (_ ≫ ·) h₁.symm).trans (h.trans (congrArg (· ≫ τ.hom) ?_))
  exact ChainPoint.functionsTestHom_congr (Category.id_comp _)

omit [IsAlgClosed k] in
variable (c) in
/-- Off the point both bundles on the disc restrict. -/
theorem startNode_le_offPoints : discStart hG c ≤
    (ChainPoint.endNode (colourDisc_isHecke hG c)).offPoints Set.univ :=
  ⟨subset_rfl, fun _ hj => hj.elim, fun _ _ _ _ _ => trivial⟩

/-- **The loop of the modification** moves the sections on the disc of the chain. -/
theorem exists_isMove_action {q : stepBundle ((forgetCurveRoots L _).obj v) ⟶
      c.1.chain.cutBundle (endCut c).1 (endCut c).2}
    (hq : q ≫ GlobalChain.cutMap (stepSource ((lastStep _ v).obj (slicePoint n)))
        (congrArg Subtype.val (cutAt_transportHom (toEnd (colourAction.{u + 1} 0 e))
          (GlobalCut.start _) ((forgetCurveRoots L _).obj c))).le =
      GlobalChain.cutMap (stepTarget ((lastStep _ v).obj (slicePoint n))).1
        (congrArg Subtype.val (cutAt_lift (stepTarget ((lastStep _ v).obj (slicePoint n)))
          (GlobalCut.start _))).le)
    (hxc : actingPoint c = chainPoint (x := x) ha n)
    (τ : PointSection ((squareRootGerbeProj L).obj ((rootFunctor L (GlobalCut.start _)).obj c))
        (chainPoint (x := x) ha n))
    {b : testScheme (functionsFunctor.obj (allPunctured (pointDisc (chainPoint (x := x) ha n)))) ⟶
      hopfGroup k H}
    (hτ : lift (functionsTestHom X (puncture (pointDisc (chainPoint (x := x) ha n))) ≫ τ.hom) b ≫
        (lastModification ha (slicePoint n)).source.act =
      σ.bandSection (P := stepBundle ((forgetCurveRoots L _).obj v))
        (A := c.1.chain.algebra) hy (lastModification ha (slicePoint n)).map ≫
          (lastModification ha (slicePoint n)).off.hom) :
    ∃ (r : ChainMoves.Disc (colourDisc hG c).point.chain
          ((ChainPoint.endNode (colourDisc_isHecke hG c)).around Set.univ) ⟶
        ((colourDisc hG c).point.chain.torsor _).tot)
      (hr : r ≫ ((colourDisc hG c).point.chain.torsor _).proj = 𝟙 _),
      ChainMoves.IsMove (C := (colourDisc hG c).point.chain) (startNode_le_offPoints hG c)
        ((ChainPoint.endNode (colourDisc_isHecke hG c)).around_le_offPoints Set.univ)
          (actionFrame_proj hG τ (actingPoint_id hxc)) hr
            (functionsTestHom X (discOff hG hxc) ≫ b) := by
  have hh := colourDisc_isHecke hG c
  obtain ⟨hB, ho⟩ := operation_crossDisc hG c
  have hd' : (endCut c).1 ≤ (crossDisc hG c).chain.operation.lift
      ((colourDisc hG c).colourChain.node ((ChainPoint.endNode hh).around Set.univ)) := by
    refine Eq.le (Eq.trans ?_ (lift_colourNodes ((forgetCurveRoots L _).obj c)
      (crossDisc hG c).chain hB ho hh).2.symm)
    exact congrArg (fun d => (cutAt ((forgetCurveRoots L _).obj c) d).1)
      (Tori.start_lift_toEnd (colourAction.{u + 1} 0 e))
  have hU : (partNode c a).lift (GlobalChain.Hom.operation (stepSource ((lastStep _ v).obj
      (slicePoint n)))) ≤ (crossDisc hG c).chain.operation.lift
        ((colourDisc hG c).colourChain.node ((ChainPoint.endNode hh).offPoints Set.univ)) :=
    (nodeAt_transportHom (toEnd (colourAction.{u + 1} 0 e)) ((forgetCurveRoots L _).obj c)
      (endNode (colourAction.{u + 1} 0 e) a)).ge.trans (nodeAt_endNode_le ha
        ((forgetCurveRoots L _).obj c) (crossDisc hG c).chain hB ho hh)
  have hm : BunPoint.Hom.map q = stepParam ((lastStep _ v).obj (slicePoint n)) := by
    have h₁ : BunPoint.Hom.map q ≫ (stepSource ((lastStep _ v).obj (slicePoint n))).map =
      GlobalChain.Hom.map (stepTarget ((lastStep _ v).obj (slicePoint n))).1 :=
      congrArg BunPoint.Hom.map hq
    exact (IsIso.eq_comp_inv _).2 h₁
  exact exists_isMove_of_sections (f := stepSource ((lastStep _ v).obj (slicePoint n)))
    (g := (stepTarget ((lastStep _ v).obj (slicePoint n))).1)
    (d := cutAt ((forgetCurveRoots L _).obj c) (GlobalCut.start _)) (d' := endCut c)
    (c := cutAt ((forgetCurveRoots L _).obj v) (GlobalCut.start _)) (N := partNode c a)
    (h₁ := stepStart_le rfl _) (h₂ := wholeStart_le (isLeastOverStart_endNode ha).start_le _)
    (φ := stepParam ((lastStep _ v).obj (slicePoint n))) (hφ := stepParam_comp _)
    (x := stepPoints (endNode (colourAction.{u + 1} 0 e) a) ((forgetCurveRoots L _).obj v))
    (hN := stepPoints_mem _) (c₁ := cutAt ((curveTransport X (hopfGroup k H)
      (toEnd (colourAction.{u + 1} 0 e))).obj ((forgetCurveRoots L _).obj c)) (GlobalCut.start _))
    (q := q) (C := (colourDisc hG c).point.chain) (r := actionFrame hG τ (actingPoint_id hxc))
    (b := b) (o := (colourDisc hG c).operation) (crossDisc hG c).chain
    (startNode_le_offPoints hG c)
    ((ChainPoint.endNode (colourDisc_isHecke hG c)).around_le_offPoints Set.univ) Set.univ_nonempty
    (lift_discStart hG c).ge hd' hU (actionFrame_proj hG τ (actingPoint_id hxc)) hy σ
    (start_le_lift_node _ rfl) hq hm τ hτ (eq_of_mem_points hG hxc) (eq_of_mem_points hG hxc)
    (discOff hG hxc) rfl (actionFrame_comp hG τ hxc)

variable [Algebra.FinitePresentation k H] in
/-- **The class of the inverse loop**: a chain which changes its last bundle by a loop has the class
of the inverse loop for a section of its first bundle on the disc. -/
theorem exists_actionPoint_class {g : LoopGroup k H
      ((lastSlice (colourAction.{u + 1} 0 e) v).p.obj (slicePoint n))}
    (hM : ((isModifications_lastSlice (colourAction.{u + 1} 0 e) v ha).naturalClass hy σ hV ht
      hx).cls (slicePoint n) = loopTorsorClass k H _ g) :
    ∃ τ : PointSection ((squareRootGerbeProj L).obj ((rootFunctor L (GlobalCut.start _)).obj c))
        (chainPoint (x := x) ha n),
      ∀ hA : IsLabelIn V (actionPoint hG τ (actingPoint_id (actingPoint_eq_chainPoint ha n hy))),
        openClass hV ht hA = loopTorsorClass k H _
          ((loopGroupPresheaf k H).map (crossDisc hG c).chain.map g⁻¹) := by
  have hxc := actingPoint_eq_chainPoint ha n hy
  obtain ⟨τ, hτ⟩ := σ.exists_section_of_class (P := stepBundle ((forgetCurveRoots L _).obj v))
    (y := stepPoints (endNode (colourAction.{u + 1} 0 e) a) ((forgetCurveRoots L _).obj v))
      (M := lastModification ha (slicePoint n))
        (A := (lastSlice (colourAction.{u + 1} 0 e) v).p.obj (slicePoint n)) hV ht hy hx hM
  obtain ⟨q, hq⟩ := exists_endMap n
  obtain ⟨r, hr, hmove⟩ := exists_isMove_action hG ha n σ hy hq hxc τ hτ
  refine ⟨τ, fun hA => ?_⟩
  have h₁ := openClass_eq_loopTorsorClass hV ht hA (t := r) (ht := hr) hmove
  have h₂ := pointMap_discLoop (H := H) hV ht (D := pointDisc (chainPoint (x := x) ha n))
    (isDiscIn_pointDisc fun _ _ => hx trivial) hA.isDiscIn
    (pointDiscHom (D := (colourDisc hG c).point.chain.discOn Set.univ) (crossDisc hG c).chain.map
      (eq_of_mem_points hG hxc)) (discOff hG hxc) rfl g⁻¹
  exact h₁.trans (congrArg (loopTorsorClass k H _) h₂)

end SatakeTheory.MainEquivalence

end
