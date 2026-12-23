import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Refinement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.CutSuccessor

/-!
# Directed paths through two levels of arc diagrams

Where both levels and the composite of arc diagrams are directed, every path of arcs leaves at one
of its two ends in the innermost holes. So each point between the levels belongs to that end, or to
the loop of arcs through it, and the segment at the other end stands for the arc of the composite.

## Main definitions

* `Nested.leavesAt`: a segment leaves at a point of the two levels;
* `Nested.pathStart`: the end where a path starts, or the loop.

## Main results

* `Nested.pathStart_congr`, `Nested.pathStart_of_leaves`, `Nested.pathStart_loop`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.Nested

open ArcCode BarNatan CutMarking

variable {d : ℕ} {k : Fin d → ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
  {A : ArcCode k 0} {E : ∀ i, ArcCode (k' i) (k i)}

/-- A family over the holes of a composite is one over the holes of the two levels. -/
def flatEquiv (X : ∀ i, Fin (d' i) → Type) :
    (Σ p : Fin (∑ i, d' i), X (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) ≃
      Σ i, Σ j, X i j :=
  (Equiv.sigmaCongrLeft (β := fun q : Σ i, Fin (d' i) => X q.1 q.2) finSigmaFinEquiv.symm).trans
    (Equiv.sigmaAssoc X)

lemma flatEquiv_mk {X : ∀ i, Fin (d' i) → Type} (p : Fin (∑ i, d' i))
    (x : X (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) :
    flatEquiv X ⟨p, x⟩ = ⟨(finSigmaFinEquiv.symm p).1, (finSigmaFinEquiv.symm p).2, x⟩ :=
  rfl

lemma compPoint_inl (y : Σ p, Fin (compHoles k' p)) :
    compPoint k' k 0 (.inl y) =
      .inl ⟨(finSigmaFinEquiv.symm y.1).1, .inl ⟨(finSigmaFinEquiv.symm y.1).2, y.2⟩⟩ :=
  rfl

lemma exists_compPoint_eq {i : Fin d} (x : Σ j, Fin (k' i j)) :
    ∃ y : Σ p, Fin (compHoles k' p), compPoint k' k 0 (.inl y) = .inl ⟨i, .inl x⟩ := by
  obtain ⟨⟨p, r⟩, hp⟩ := (flatEquiv fun i j => Fin (k' i j)).surjective ⟨i, x⟩
  rw [flatEquiv_mk] at hp
  exact ⟨⟨p, r⟩, congrArg (fun z : Σ i, Σ j, Fin (k' i j) =>
    (Sum.inl ⟨z.1, .inl z.2⟩ : NestPoint k' k 0)) hp⟩

section Leaves

variable (S : ∀ i j, VirtualTangleDiagram (k' i j)) (T : ∀ i, VirtualTangleDiagram (k i))
  (D : LinkDiagram)

/-- A segment leaves at this point of the two levels. -/
def leavesAt : NestPoint k' k 0 → Bool
  | .inl ⟨i, x⟩ => leaves (T := S i) (T i) (.inr x)
  | .inr z => leaves (T := T) (VirtualTangleDiagram.ofLinkDiagram D) (.inr z)

lemma leavesAt_compPoint (a : Point (compHoles k') 0) :
    leavesAt S T D (compPoint k' k 0 a) =
      leaves (T := flatPieces S) (VirtualTangleDiagram.ofLinkDiagram D) (.inr a) := by
  rcases a with ⟨p, r⟩ | o
  · rfl
  · exact o.elim0

variable {S T D} (hE : ∀ i, (E i).IsDirected (fun j => (S i j).isInward) (T i).isInward)
  (hA : A.IsDirected (fun i => (T i).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward)

include hE hA in
lemma leavesAt_glueArc (z : NestPoint k' k 0) :
    leavesAt S T D (A.glueArc (fun i => (E i).arc) z) = !leavesAt S T D z := by
  rcases z with ⟨i, x⟩ | z
  · exact leaves_joined (hE i) (.inr x)
  · exact leaves_joined hA (.inr z)

variable (hC : (A.comp E).IsDirected (fun p => (flatPieces S p).isInward)
  (VirtualTangleDiagram.ofLinkDiagram D).isInward)

include hC in
/-- A path leaves at one end only. -/
lemma eq_of_leaves {a a' : Point (compHoles k') 0}
    (ha : leavesAt S T D (compPoint k' k 0 a) = true)
    (ha' : leavesAt S T D (compPoint k' k 0 a') = true)
    (h : A.arcPaths E (compPoint k' k 0 a) (compPoint k' k 0 a')) : a' = a := by
  refine (A.eq_or_eq_arc_of_arcPaths E h).resolve_right fun e => ?_
  subst e
  rw [leavesAt_compPoint] at ha ha'
  have hj := leaves_joined (T := flatPieces S) hC (.inr a)
  rw [ha] at hj
  exact Bool.false_ne_true (hj.symm.trans ha')

variable (A E S T D) in
open scoped Classical in
/-- The end of a path where it leaves, or the loop of arcs at the point. -/
def pathStart (z : NestPoint k' k 0) : Point (compHoles k') 0 ⊕ A.ArcLoop E :=
  if h : ∃ a, leavesAt S T D (compPoint k' k 0 a) = true ∧ A.arcPaths E z (compPoint k' k 0 a)
    then .inl h.choose
  else if h' : A.glueClass (fun i => (E i).arc) z ∈ A.loops fun i => (E i).arc
    then .inr ⟨_, h'⟩
  else .inl ((A.exists_arcPaths E z).resolve_right fun ⟨C, hC⟩ => h' (by
    convert C.2 using 1
    refine Finset.ext fun w => ?_
    rw [C.mem_iff, A.mem_glueClass_iff fun i => (E i).arc_arc]
    exact ⟨fun hw => .trans _ _ _ hC hw, fun hw => .trans _ _ _ (.symm _ _ hC) hw⟩)).choose

variable (S T D) in
include hC in
/-- A path with a leaving end starts there. -/
lemma pathStart_of_leaves {z : NestPoint k' k 0} {a : Point (compHoles k') 0}
    (ha : leavesAt S T D (compPoint k' k 0 a) = true) (h : A.arcPaths E z (compPoint k' k 0 a)) :
    pathStart A E S T D z = .inl a := by
  have he : ∃ a, leavesAt S T D (compPoint k' k 0 a) = true ∧
      A.arcPaths E z (compPoint k' k 0 a) := ⟨a, ha, h⟩
  rw [pathStart, dif_pos he]
  exact congrArg Sum.inl (eq_of_leaves hC ha he.choose_spec.1
    (.trans _ _ _ (.symm _ _ h) he.choose_spec.2))

include hC in
/-- A point of a path or loop starts at the leaving end or the loop. -/
lemma exists_start (z : NestPoint k' k 0) :
    (∃ a, leavesAt S T D (compPoint k' k 0 a) = true ∧ A.arcPaths E z (compPoint k' k 0 a)) ∨
      ∃ L : A.ArcLoop E, A.arcPaths E L.point z := by
  refine (A.exists_arcPaths E z).imp_left fun ⟨a, ha⟩ => ?_
  cases hl : leavesAt S T D (compPoint k' k 0 a)
  · refine ⟨(A.comp E).arc a, ?_, .trans _ _ _ ha (A.compPoint_compArc E a)⟩
    rw [leavesAt_compPoint] at hl ⊢
    have hj := leaves_joined (T := flatPieces S) hC (.inr a)
    rw [hl] at hj
    exact hj
  · exact ⟨a, hl, ha⟩

/-- A point of a loop starts at the loop. -/
lemma pathStart_loop {z : NestPoint k' k 0} {L : A.ArcLoop E} (h : A.arcPaths E L.point z) :
    pathStart A E S T D z = .inr L := by
  have hne : ¬∃ a, leavesAt S T D (compPoint k' k 0 a) = true ∧
      A.arcPaths E z (compPoint k' k 0 a) := fun ⟨a, _, ha⟩ =>
    L.not_arcPaths_compPoint a (.trans _ _ _ h ha)
  have hcl : A.glueClass (fun i => (E i).arc) z = L.1 := Finset.ext fun w => by
    rw [L.mem_iff, A.mem_glueClass_iff fun i => (E i).arc_arc]
    exact ⟨fun hw => .trans _ _ _ h hw, fun hw => .trans _ _ _ (.symm _ _ h) hw⟩
  have hl : A.glueClass (fun i => (E i).arc) z ∈ A.loops fun i => (E i).arc := hcl.symm ▸ L.2
  rw [pathStart, dif_neg hne, dif_pos hl]
  exact congrArg Sum.inr (Subtype.ext hcl)

include hC in
/-- The start is that of the path. -/
lemma pathStart_congr {z z' : NestPoint k' k 0} (h : A.arcPaths E z z') :
    pathStart A E S T D z =
      pathStart A E S T D z' := by
  rcases exists_start hC z (T := T) with ⟨a, ha, h'⟩ | ⟨L, hL⟩
  · rw [pathStart_of_leaves S T D hC ha h',
      pathStart_of_leaves S T D hC ha (.trans _ _ _ (.symm _ _ h) h')]
  · rw [pathStart_loop hL, pathStart_loop (.trans _ _ _ hL h)]

end Leaves

end Canon.LinkHomology.KhovanovRozansky.Nested

end
