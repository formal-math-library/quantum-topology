import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.NestedPaths
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.FilledMarking
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.CollapseOfArcs

/-!
# Two levels of filled markings collapse onto the composite

A diagram cut into pieces that are cut in turn has the marking filled from those filled in the
pieces, and, along the composite arc diagram, one filled from the inner markings alone. The first
collapses onto the second: a mark between the levels goes onto the point where its path starts.

## Main definitions

* `Nested.collapse`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.Nested

open ArcCode BarNatan CutMarking

variable {d : ℕ} {k : Fin d → ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
  {A : ArcCode k 0} {E : ∀ i, ArcCode (k' i) (k i)}
  {S : ∀ i j, VirtualTangleDiagram (k' i j)} {T : ∀ i, VirtualTangleDiagram (k i)}
  {D : LinkDiagram} {cA : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
  {cE : ∀ i, Cut (E i) (S i) (T i)}
  {cC : Cut (A.comp E) (flatPieces S) (VirtualTangleDiagram.ofLinkDiagram D)}
  {hA : A.IsDirected (fun i => (T i).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {hE : ∀ i, (E i).IsDirected (fun j => (S i j).isInward) (T i).isInward}
  {hC : (A.comp E).IsDirected (fun p => (flatPieces S p).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {ρ : ∀ i j, Marking (S i j)}

/-- The markings of the pieces of two levels, listed level by level. -/
abbrev flatMarkings (ρ : ∀ i j, Marking (S i j)) (p : Fin (∑ i, d' i)) :
    Marking (flatPieces S p) :=
  ρ (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2

variable (Fi : ∀ i, FilledMarking (cE i) (hE i) (ρ i))
  (F : FilledMarking cA hA fun i => (Fi i).marking)
  (G : FilledMarking cC hC (flatMarkings ρ))

/-- The mark of a name inside a piece of the coarser level. -/
def innerMark (i : Fin d) (m : Name (E i) (ρ i)) : F.marking.InternalMark :=
  F.mark (.inr (.inr ⟨i, (Fi i).mark m⟩))

/-- The mark at a point of the two levels. -/
def pointMark : NestPoint k' k 0 → F.marking.InternalMark
  | .inl ⟨i, .inl y⟩ => innerMark Fi F i (.inl y)
  | .inl ⟨i, .inr o⟩ => F.mark (.inl ⟨i, o⟩)
  | .inr (.inl y) => F.mark (.inl y)
  | .inr (.inr o) => o.elim0

/-- The composite's name of a start of a path. -/
def startName (A : ArcCode k 0) (E : ∀ i, ArcCode (k' i) (k i))
    (S : ∀ i j, VirtualTangleDiagram (k' i j)) (T : ∀ i, VirtualTangleDiagram (k i))
    (D : LinkDiagram) (ρ : ∀ i j, Marking (S i j)) (z : NestPoint k' k 0) :
    Name (A.comp E) (flatMarkings ρ) :=
  Sum.elim (Sum.elim (fun y => .inl y) fun o => o.elim0)
    (fun L => .inr (.inl ((A.compFreeEquiv E).symm (.inr L)))) (pathStart A E S T D z)

/-- The composite's name to which a name of a piece of the coarser level goes. -/
def innerRetract (A : ArcCode k 0) (i : Fin d) :
    Name (E i) (ρ i) → Name (A.comp E) (flatMarkings ρ)
  | .inl y => .inl ((flatEquiv fun i j => Fin (k' i j)).symm ⟨i, y⟩)
  | .inr (.inl g) => .inr (.inl ((A.compFreeEquiv E).symm (.inl (.inr ⟨i, g⟩))))
  | .inr (.inr x) => .inr (.inr ((flatEquiv fun i j => (ρ i j).InternalMark).symm ⟨i, x⟩))

/-- The composite's name to which a name of the two levels goes. -/
def retractName : Name A (fun i => (Fi i).marking) → Name (A.comp E) (flatMarkings ρ)
  | .inl y => startName A E S T D ρ (.inr (.inl y))
  | .inr (.inl a) => .inr (.inl ((A.compFreeEquiv E).symm (.inl (.inl a))))
  | .inr (.inr p) => innerRetract A p.1 ((Fi p.1).mark.symm p.2)

/-- The composite's mark to which a mark goes. -/
def retract (m : F.marking.InternalMark) : G.marking.InternalMark :=
  G.mark (retractName (D := D) Fi (F.mark.symm m))

lemma retract_mark (n : Name A fun i => (Fi i).marking) :
    retract Fi F G (F.mark n) = G.mark (retractName (D := D) Fi n) := by
  rw [retract, Equiv.symm_apply_apply]

lemma retract_innerMark (i : Fin d) (m : Name (E i) (ρ i)) :
    retract Fi F G (innerMark Fi F i m) = G.mark (innerRetract A i m) := by
  rw [innerMark, retract_mark]
  show G.mark (innerRetract A i ((Fi i).mark.symm ((Fi i).mark m))) = _
  rw [Equiv.symm_apply_apply]

lemma retract_pointMark_compPoint (y : Σ p, Fin (compHoles k' p)) :
    retract Fi F G (pointMark Fi F (compPoint k' k 0 (.inl y))) = G.mark (.inl y) := by
  rw [compPoint_inl]
  show retract Fi F G (innerMark Fi F _ (.inl _)) = _
  rw [retract_innerMark]
  exact congrArg (fun u => G.mark (.inl u))
    ((flatEquiv fun i j => Fin (k' i j)).symm_apply_apply y)

include hA hE in
/-- A point where a segment leaves, and any between the levels, goes onto the start of its path. -/
lemma retract_pointMark {z : NestPoint k' k 0}
    (h : leavesAt S T D z = true ∨ ∀ a, compPoint k' k 0 a ≠ z) :
    retract Fi F G (pointMark Fi F z) = G.mark (startName A E S T D ρ z) := by
  have outer : ∀ y : Σ i, Fin (k i), retract Fi F G (F.mark (.inl y)) =
      G.mark (startName A E S T D ρ (.inr (.inl y))) := fun y => retract_mark Fi F G _
  rcases z with ⟨i, y | o⟩ | y | o
  · obtain ⟨u, hu⟩ := exists_compPoint_eq (k' := k') (k := k) y
    have hl : leavesAt S T D (compPoint k' k 0 (.inl u)) = true := by
      rw [hu]
      exact h.resolve_right fun hne => hne _ hu
    rw [← hu, retract_pointMark_compPoint, startName,
      pathStart_of_leaves S T D hC hl (.refl _)]
    rfl
  · refine (outer ⟨i, o⟩).trans (congrArg G.mark ?_)
    unfold startName
    exact congrArg (Sum.elim _ _) (pathStart_congr hC (.rel _ _ (.inr rfl)))
  · exact outer y
  · exact o.elim0

/-! ### The marks -/

/-- A mark of the composite among those of the two levels. -/
def mark : G.marking.InternalMark → F.marking.InternalMark :=
  fun m => match G.mark.symm m with
    | .inl y => pointMark Fi F (compPoint k' k 0 (.inl y))
    | .inr (.inl q) => Sum.elim
        (Sum.elim (fun a => F.mark (.inr (.inl a))) fun p => innerMark Fi F p.1 (.inr (.inl p.2)))
        (fun L => pointMark Fi F L.point) (A.compFreeEquiv E q)
    | .inr (.inr p) =>
        innerMark Fi F _ (.inr (.inr (flatEquiv (fun i j => (ρ i j).InternalMark) p).2))

include hA hE in
lemma retract_mark_mark (m : G.marking.InternalMark) :
    retract Fi F G (mark Fi F G m) = m := by
  obtain ⟨n, rfl⟩ := G.mark.surjective m
  simp only [mark, Equiv.symm_apply_apply]
  rcases n with y | q | p
  · exact retract_pointMark_compPoint Fi F G y
  · obtain ⟨c, rfl⟩ := (A.compFreeEquiv E).symm.surjective q
    simp only [Equiv.apply_symm_apply]
    rcases c with (a | ⟨i, g⟩) | L
    · exact retract_mark Fi F G _
    · exact retract_innerMark Fi F G i _
    · refine (retract_pointMark Fi F G (.inr fun a e => L.not_arcPaths_compPoint a ?_)).trans ?_
      · rw [e]
      · simp only [startName, pathStart_loop (z := L.point) (.refl _)]
        rfl
  · rw [retract_innerMark]
    exact congrArg (fun u => G.mark (.inr (.inr u)))
      ((flatEquiv fun i j => (ρ i j).InternalMark).symm_apply_apply p)

lemma rename_piecePoint (p : Fin (∑ i, d' i)) (q : (flatMarkings ρ p).Ring) :
    rename (retract Fi F G) (F.piecePoint (finSigmaFinEquiv.symm p).1
      ((Fi _).piecePoint (finSigmaFinEquiv.symm p).2 q)) = G.piecePoint p q := by
  suffices h : ((rename (retract Fi F G)).toRingHom.comp
      ((F.piecePoint (finSigmaFinEquiv.symm p).1).comp
        ((Fi _).piecePoint (finSigmaFinEquiv.symm p).2))) = G.piecePoint p from
    RingHom.congr_fun h q
  refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
  · suffices h : (((rename (retract Fi F G)).toRingHom.comp
        ((F.piecePoint (finSigmaFinEquiv.symm p).1).comp
          ((Fi _).piecePoint (finSigmaFinEquiv.symm p).2))).comp MvPolynomial.C) =
        (G.piecePoint p).comp MvPolynomial.C from RingHom.congr_fun h r
    refine MvPolynomial.ringHom_ext (fun s => ?_) fun j => ?_
    · exact RingHom.congr_fun (Subsingleton.elim
        ((((rename (retract Fi F G)).toRingHom.comp
          ((F.piecePoint (finSigmaFinEquiv.symm p).1).comp
            ((Fi _).piecePoint (finSigmaFinEquiv.symm p).2))).comp
              MvPolynomial.C).comp MvPolynomial.C)
        (((G.piecePoint p).comp MvPolynomial.C).comp MvPolynomial.C)) s
    · show rename (retract Fi F G) (F.piecePoint _ ((Fi _).piecePoint _ (MvPolynomial.C (X j)))) =
        G.piecePoint p (MvPolynomial.C (X j))
      rw [FilledMarking.piecePoint_C_X, FilledMarking.piecePoint_X,
        FilledMarking.piecePoint_C_X, rename_X]
      refine congrArg X ((retract_innerMark Fi F G _ _).trans ?_)
      exact congrArg (fun u => G.mark (.inl u))
        ((flatEquiv fun i j => Fin (k' i j)).symm_apply_apply ⟨p, j⟩)
  · show rename (retract Fi F G) (F.piecePoint _ ((Fi _).piecePoint _ (X x))) =
      G.piecePoint p (X x)
    rw [FilledMarking.piecePoint_X, FilledMarking.piecePoint_X, FilledMarking.piecePoint_X,
      rename_X]
    refine congrArg X ((retract_innerMark Fi F G _ _).trans ?_)
    exact congrArg (fun u => G.mark (.inr (.inr u)))
      ((flatEquiv fun i j => (ρ i j).InternalMark).symm_apply_apply ⟨p, x⟩)

/-! ### The arcs -/

/-- A segment of the two levels: it leaves at its point. -/
abbrev Segment (S : ∀ i j, VirtualTangleDiagram (k' i j)) (T : ∀ i, VirtualTangleDiagram (k i))
    (D : LinkDiagram) : Type :=
  {z : NestPoint k' k 0 // leavesAt S T D z = true}

/-- An arc of the two levels: in an inner piece, a segment, or closed. -/
abbrev LevelArc (A : ArcCode k 0) (E : ∀ i, ArcCode (k' i) (k i))
    (T : ∀ i, VirtualTangleDiagram (k i))
    (D : LinkDiagram) (ρ : ∀ i j, Marking (S i j)) : Type :=
  (Σ i, Σ j, Fin (ρ i j).arcs.length) ⊕ Segment S T D ⊕ A.NestFree E

/-- The arcs of the two levels. -/
def levelArcEquiv : LevelArc A E T D ρ ≃ Fin F.marking.arcs.length :=
  ({  toFun := fun
        | .inl ⟨i, a⟩ => .inl ⟨i, .inl a⟩
        | .inr (.inl ⟨.inl ⟨i, x⟩, h⟩) => .inl ⟨i, .inr (.inl ⟨x, h⟩)⟩
        | .inr (.inl ⟨.inr z, h⟩) => .inr (.inl ⟨z, h⟩)
        | .inr (.inr (.inl a)) => .inr (.inr a)
        | .inr (.inr (.inr ⟨i, g⟩)) => .inl ⟨i, .inr (.inr g)⟩
      invFun := fun
        | .inl ⟨i, .inl a⟩ => .inl ⟨i, a⟩
        | .inl ⟨i, .inr (.inl ⟨x, h⟩)⟩ => .inr (.inl ⟨.inl ⟨i, x⟩, h⟩)
        | .inl ⟨i, .inr (.inr g)⟩ => .inr (.inr (.inr ⟨i, g⟩))
        | .inr (.inl ⟨z, h⟩) => .inr (.inl ⟨.inr z, h⟩)
        | .inr (.inr a) => .inr (.inr (.inl a))
      left_inv := by rintro (⟨i, a⟩ | ⟨⟨i, x⟩ | z, h⟩ | a | ⟨i, g⟩) <;> rfl
      right_inv := by rintro (⟨i, a | ⟨x, h⟩ | g⟩ | ⟨z, h⟩ | a) <;> rfl } :
    LevelArc A E T D ρ ≃ (Σ i, FilledMarking.ArcName (E i) (T i) (ρ i)) ⊕
      {z : Point k 0 // leaves (T := T) (VirtualTangleDiagram.ofLinkDiagram D) (.inr z) = true} ⊕
        Fin A.numFreeCircles).trans
    ((((Equiv.sigmaCongrRight fun i => (Fi i).arcEquiv).sumCongr (Equiv.refl _)) :
      _ ≃ FilledMarking.ArcName A (VirtualTangleDiagram.ofLinkDiagram D)
        fun i => (Fi i).marking).trans F.arcEquiv)

lemma piecePoint_codePoint (i : Fin d) (x : Point (k' i) (k i)) :
    F.piecePoint i ((Fi i).codePoint x) = X (pointMark Fi F (.inl ⟨i, x⟩)) := by
  rcases x with y | o
  · exact F.piecePoint_X i _
  · exact F.piecePoint_C_X i o

lemma get_segment (t : Segment S T D) :
    F.marking.arcs.get (levelArcEquiv Fi F (.inr (.inl t))) =
      (X (pointMark Fi F (A.glueArc (fun i => (E i).arc) t.1)), X (pointMark Fi F t.1)) := by
  obtain ⟨⟨i, x⟩ | z, h⟩ := t
  · refine (F.get_arcEquiv (.inl ⟨i, (Fi i).arcEquiv (.inr (.inl ⟨x, h⟩))⟩)).trans ?_
    show Prod.map (F.piecePoint i) (F.piecePoint i) ((Fi i).marking.arcs.get _) = _
    rw [(Fi i).get_arcEquiv]
    exact Prod.ext (piecePoint_codePoint Fi F i _) (piecePoint_codePoint Fi F i _)
  · refine (F.get_arcEquiv (.inr (.inl ⟨z, h⟩))).trans (Prod.ext ?_ ?_)
    · show F.codePoint (A.arc z) = X (pointMark Fi F (.inr (A.arc z)))
      rcases A.arc z with y | o
      · rfl
      · exact o.elim0
    · show F.codePoint z = X (pointMark Fi F (.inr z))
      rcases z with y | o
      · rfl
      · exact o.elim0

include hA hE hC in
/-- The segment that ends where an arc of the composite ends. -/
lemma leavesAt_lastSegment {z : Point (compHoles k') 0}
    (hz : leaves (T := flatPieces S) (VirtualTangleDiagram.ofLinkDiagram D) (.inr z) = true) :
    leavesAt S T D
      (A.glueArc (fun i => (E i).arc) (compPoint k' k 0 ((A.comp E).arc z))) = true := by
  have hj := leaves_joined (T := flatPieces S) hC (.inr z)
  rw [hz] at hj
  rw [leavesAt_glueArc hE hA, leavesAt_compPoint]
  exact congrArg (!·) hj

open scoped Classical in
/-- A segment for each arc of the composite: the last of its path, or one on its loop. -/
def segmentOf (hA : A.IsDirected (fun i => (T i).isInward)
      (VirtualTangleDiagram.ofLinkDiagram D).isInward)
    (hE : ∀ i, (E i).IsDirected (fun j => (S i j).isInward) (T i).isInward)
    (hC : (A.comp E).IsDirected (fun p => (flatPieces S p).isInward)
      (VirtualTangleDiagram.ofLinkDiagram D).isInward) :
    {z : Point (compHoles k') 0 //
        leaves (T := flatPieces S) (VirtualTangleDiagram.ofLinkDiagram D) (.inr z) = true} ⊕
      A.ArcLoop E → Segment S T D :=
  Sum.elim (fun z => ⟨_, leavesAt_lastSegment (hA := hA) (hE := hE) (hC := hC) z.2⟩) fun L =>
    if h : leavesAt S T D L.point = true then ⟨L.point, h⟩
    else ⟨A.glueArc (fun i => (E i).arc) L.point, by
      rw [leavesAt_glueArc hE hA]
      simpa using h⟩

lemma arcPaths_segmentOf_loop (L : A.ArcLoop E) :
    A.arcPaths E L.point (segmentOf hA hE hC (.inr L)).1 := by
  simp only [segmentOf, Sum.elim_inr]
  split
  · exact .refl _
  · exact .rel _ _ (.inl rfl)

lemma arcPaths_segmentOf_path
    (z : {z : Point (compHoles k') 0 //
      leaves (T := flatPieces S) (VirtualTangleDiagram.ofLinkDiagram D) (.inr z) = true}) :
    A.arcPaths E (compPoint k' k 0 z.1) (segmentOf hA hE hC (.inl z)).1 :=
  .trans _ _ _ (A.compPoint_compArc E z.1) (.rel _ _ (.inl rfl))

lemma segmentOf_injective : Function.Injective (segmentOf hA hE hC) := by
  rintro (z | L) (z' | L') h
  · have h' := (A.glueArc_involutive fun i => (E i).arc_arc).injective (congrArg Subtype.val h)
    rw [Subtype.ext ((A.comp E).arc.injective
      ((compPointEquiv k' 0).symm.injective (remainingIncl_injective h')))]
  · refine absurd ?_ (L'.not_arcPaths_compPoint z.1)
    exact .trans _ _ _ (congrArg Subtype.val h ▸ arcPaths_segmentOf_loop (hC := hC) L')
      (.symm _ _ (arcPaths_segmentOf_path z))
  · refine absurd ?_ (L.not_arcPaths_compPoint z'.1)
    exact .trans _ _ _ ((congrArg Subtype.val h).symm ▸ arcPaths_segmentOf_loop (hC := hC) L)
      (.symm _ _ (arcPaths_segmentOf_path z'))
  · exact congrArg Sum.inr (ArcLoop.eq_of_arcPaths (.trans _ _ _
      (congrArg Subtype.val h ▸ arcPaths_segmentOf_loop (hC := hC) L :)
      (.symm _ _ (arcPaths_segmentOf_loop L'))))

/-- The arcs of the composite, by kind. -/
def compositeArcEquiv :
    FilledMarking.ArcName (A.comp E) (VirtualTangleDiagram.ofLinkDiagram D) (flatMarkings ρ) ≃
      (Σ i, Σ j, Fin (ρ i j).arcs.length) ⊕
        ({z : Point (compHoles k') 0 //
            leaves (T := flatPieces S) (VirtualTangleDiagram.ofLinkDiagram D) (.inr z) = true} ⊕
          A.ArcLoop E) ⊕ A.NestFree E :=
  (((flatEquiv fun i j => Fin (ρ i j).arcs.length).sumCongr
    ((Equiv.refl _).sumCongr ((A.compFreeEquiv E).trans (Equiv.sumComm _ _)))).trans
      ((Equiv.refl _).sumCongr (Equiv.sumAssoc _ _ _).symm))

/-- The arc of the two levels that becomes an arc of the composite. -/
def arc : Fin G.marking.arcs.length → Fin F.marking.arcs.length :=
  levelArcEquiv Fi F ∘ Sum.map id (Sum.map (segmentOf hA hE hC) id) ∘
    compositeArcEquiv ∘ G.arcEquiv.symm

lemma injective_arc : Function.Injective (arc Fi F G) :=
  (levelArcEquiv Fi F).injective.comp ((Sum.map_injective.2 ⟨Function.injective_id,
    Sum.map_injective.2 ⟨segmentOf_injective, Function.injective_id⟩⟩).comp
      (compositeArcEquiv.injective.comp G.arcEquiv.symm.injective))

lemma rename_pointMark_compPoint (a : Point (compHoles k') 0) :
    rename (retract Fi F G) (X (pointMark Fi F (compPoint k' k 0 a)) : F.marking.Ring) =
      G.codePoint a := by
  rcases a with y | o
  · rw [rename_X, retract_pointMark_compPoint]
    rfl
  · exact o.elim0

lemma arc_retract_path (z : {z : Point (compHoles k') 0 //
      leaves (T := flatPieces S) (VirtualTangleDiagram.ofLinkDiagram D) (.inr z) = true}) :
    Prod.map (rename (retract Fi F G)) (rename (retract Fi F G))
      (F.marking.arcs.get (levelArcEquiv Fi F (.inr (.inl (segmentOf hA hE hC (.inl z)))))) =
      (G.codePoint ((A.comp E).arc z.1), G.codePoint z.1) := by
  rw [get_segment]
  obtain ⟨z, hz⟩ := z
  have hl := leavesAt_lastSegment (hA := hA) (hE := hE) (hC := hC) hz
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (rename_pointMark_compPoint Fi F G ((A.comp E).arc z))
    exact congrArg (fun w => rename (retract Fi F G) (X (pointMark Fi F w)))
      (A.glueArc_involutive (fun i => (E i).arc_arc) _)
  · show rename (retract Fi F G) (X (pointMark Fi F _)) = G.codePoint z
    refine Eq.trans ?_ (rename_pointMark_compPoint Fi F G z)
    rw [rename_X, rename_X]
    refine congrArg X ?_
    have hz' : leavesAt S T D (compPoint k' k 0 z) = true := by
      rw [leavesAt_compPoint]
      exact hz
    refine ((retract_pointMark Fi F G (.inl hl)).trans ?_).trans
      (retract_pointMark Fi F G (.inl hz')).symm
    exact congrArg G.mark (congrArg (Sum.elim _ _) (pathStart_congr hC
      (.symm _ _ (arcPaths_segmentOf_path (hA := hA) (hE := hE) (hC := hC) ⟨z, hz⟩))))

lemma arc_retract_loop (L : A.ArcLoop E) :
    Prod.map (rename (retract Fi F G)) (rename (retract Fi F G))
      (F.marking.arcs.get (levelArcEquiv Fi F (.inr (.inl (segmentOf hA hE hC (.inr L)))))) =
      (X (G.mark (.inr (.inl ((A.compFreeEquiv E).symm (.inr L))))),
        X (G.mark (.inr (.inl ((A.compFreeEquiv E).symm (.inr L)))))) := by
  rw [get_segment]
  have hp := arcPaths_segmentOf_loop (hA := hA) (hE := hE) (hC := hC) L
  have key : ∀ w, A.arcPaths E L.point w →
      rename (retract Fi F G) (X (pointMark Fi F w) : F.marking.Ring) =
        X (G.mark (.inr (.inl ((A.compFreeEquiv E).symm (.inr L))))) := fun w hw => by
    rw [rename_X, retract_pointMark Fi F G (.inr fun a e =>
      L.not_arcPaths_compPoint a (e ▸ hw)), startName, pathStart_loop hw]
    rfl
  exact Prod.ext (key _ (.trans _ _ _ hp (.rel _ _ (.inl rfl)))) (key _ hp)

lemma arc_retract (j : Fin G.marking.arcs.length) :
    Prod.map (rename (retract Fi F G)) (rename (retract Fi F G))
      (F.marking.arcs.get (arc Fi F G j)) = G.marking.arcs.get j := by
  obtain ⟨r, rfl⟩ := G.arcEquiv.surjective j
  rw [G.get_arcEquiv]
  simp only [arc, Function.comp_apply, Equiv.symm_apply_apply]
  rcases r with ⟨p, a⟩ | z | q
  · show Prod.map _ _ (F.marking.arcs.get
      (F.arcEquiv (.inl ⟨_, (Fi _).arcEquiv (.inl ⟨(finSigmaFinEquiv.symm p).2, a⟩)⟩))) = _
    rw [F.get_arcEquiv]
    show Prod.map _ _ (Prod.map (F.piecePoint _) (F.piecePoint _)
      ((Fi _).marking.arcs.get _)) = _
    rw [(Fi _).get_arcEquiv]
    exact Prod.ext (rename_piecePoint Fi F G p _) (rename_piecePoint Fi F G p _)
  · exact arc_retract_path Fi F G z
  · obtain ⟨c, rfl⟩ := (A.compFreeEquiv E).symm.surjective q
    rcases c with (a | ⟨i, g⟩) | L
    · simp only [compositeArcEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.apply_symm_apply]
      show Prod.map _ _ (F.marking.arcs.get (F.arcEquiv (.inr (.inr a)))) = _
      rw [F.get_arcEquiv]
      have e : rename (retract Fi F G) (X (F.mark (.inr (.inl a))) : F.marking.Ring) =
          X (G.mark (.inr (.inl ((A.compFreeEquiv E).symm (.inl (.inl a)))))) := by
        rw [rename_X, retract_mark]
        rfl
      exact Prod.ext e e
    · simp only [compositeArcEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.apply_symm_apply]
      show Prod.map _ _ (F.marking.arcs.get
        (F.arcEquiv (.inl ⟨i, (Fi i).arcEquiv (.inr (.inr g))⟩))) = _
      rw [F.get_arcEquiv]
      show Prod.map _ _ (Prod.map (F.piecePoint i) (F.piecePoint i)
        ((Fi i).marking.arcs.get _)) = _
      rw [(Fi i).get_arcEquiv]
      have e : rename (retract Fi F G) (F.piecePoint i (X ((Fi i).mark (.inr (.inl g))))) =
          X (G.mark (.inr (.inl ((A.compFreeEquiv E).symm (.inl (.inr ⟨i, g⟩)))))) := by
        rw [F.piecePoint_X, rename_X]
        exact congrArg X (retract_innerMark Fi F G i (.inr (.inl g)))
      exact Prod.ext e e
    · simp only [compositeArcEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.apply_symm_apply]
      exact arc_retract_loop Fi F G L

lemma arc_retract_of_notMem (j : Fin F.marking.arcs.length) (hj : j ∉ Set.range (arc Fi F G)) :
    rename (retract Fi F G) (F.marking.arcs.get j).1 =
      rename (retract Fi F G) (F.marking.arcs.get j).2 := by
  obtain ⟨w, rfl⟩ := (levelArcEquiv Fi F).surjective j
  have hex : ∀ r, levelArcEquiv Fi F (Sum.map id (Sum.map (segmentOf hA hE hC) id) r) ∈
      Set.range (arc Fi F G) := fun r =>
    ⟨G.arcEquiv (compositeArcEquiv.symm r), by simp [arc]⟩
  rcases w with p | t | q
  · exact absurd (hex (.inl p)) hj
  · rw [get_segment, rename_X, rename_X]
    have hne : ∀ a, compPoint k' k 0 a ≠ A.glueArc (fun i => (E i).arc) t.1 := by
      intro a e
      have hl : leavesAt S T D (compPoint k' k 0 a) = false := by
        rw [e, leavesAt_glueArc hE hA, t.2]
        rfl
      have hz : leaves (T := flatPieces S) (VirtualTangleDiagram.ofLinkDiagram D)
          (.inr ((A.comp E).arc a)) = true := by
        rw [leavesAt_compPoint] at hl
        have hj := leaves_joined (T := flatPieces S) hC (.inr a)
        rw [hl] at hj
        exact hj
      refine hj ?_
      convert hex (.inr (.inl (.inl ⟨_, hz⟩)))
      refine congrArg (fun s => Sum.inr (Sum.inl s)) (Subtype.ext ?_)
      show t.1 = A.glueArc (fun i => (E i).arc)
        (compPoint k' k 0 ((A.comp E).arc ((A.comp E).arc a)))
      rw [(A.comp E).arc_arc, e, A.glueArc_involutive fun i => (E i).arc_arc]
    rw [retract_pointMark Fi F G (.inl t.2), retract_pointMark Fi F G (.inr hne), startName,
      startName]
    rw [pathStart_congr hC (A := A) (E := E) (z := A.glueArc (fun i => (E i).arc) t.1) (z' := t.1)
      (.symm _ _ (.rel _ _ (.inl rfl)))]
  · exact absurd (hex (.inr (.inr q))) hj

/-- The marking of two levels collapses onto that of the composite, if the crossings are the same
and on each free circle a mark stays on the circle. -/
def collapse
    (hcross : ∀ p a, cC.crossing ⟨p, a⟩ = cA.crossing ⟨(finSigmaFinEquiv.symm p).1,
      (cE (finSigmaFinEquiv.symm p).1).crossing ⟨(finSigmaFinEquiv.symm p).2, a⟩⟩)
    (hcircle : ∀ f, ∃ x, LinkMarking.toMark F.marking x = .inr f ∧
      LinkMarking.toMark G.marking (retract Fi F G x) = .inr f) :
    LinkMarking.Collapse G.marking F.marking :=
  LinkMarking.Collapse.ofArcs (mark Fi F G) (retract Fi F G) (arc Fi F G)
    (retract_mark_mark Fi F G)
    (fun y => by
      obtain ⟨x, s⟩ := y
      obtain ⟨⟨p, a⟩, rfl⟩ := cC.crossing.surjective x
      rw [G.slotVariable_crossing, hcross, F.slotVariable_crossing, (Fi _).slotVariable_crossing,
        rename_piecePoint])
    (injective_arc Fi F G) (arc_retract Fi F G) (arc_retract_of_notMem Fi F G) hcircle

end Canon.LinkHomology.KhovanovRozansky.Nested

end
