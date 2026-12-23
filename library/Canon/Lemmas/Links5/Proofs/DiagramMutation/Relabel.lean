/-
A mutation in a disc does not depend on the labels of the codes.
-/
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Graph.PlaneFrontier
import Canon.Lemmas.Khovanov.Mutation.DiscMutation

/-!
# Relabelled codes that differ by a mutation in a disc

If two diagram codes differ by turning over a disc, so do all codes that differ from them by a
relabelling.

## Main definition

* `Links5.DiagramMutation.relabel`.
-/

namespace Links5.DiagramMutation

open Diagram CombinatorialMapB

variable {D D' E E' : PD} {e : E.Crossing ≃ D.Crossing} {r : E.Crossing → ZMod 4}
  {e' : E'.Crossing ≃ D'.Crossing} {r' : E'.Crossing → ZMod 4}

/-- Chains of arcs go to chains of arcs. -/
theorem reflTransGen_relabel (h : E.IsIsoVia D e r) {a b : D.Dart}
    (hab : Relation.ReflTransGen (fun c c' => ∃ i, (E.edge (c, i)).1 = c')
      (h.dartEquiv.symm a).1 (h.dartEquiv.symm b).1) :
    Relation.ReflTransGen (fun c c' => ∃ i, (D.edge (c, i)).1 = c') a.1 b.1 := by
  have hab : Relation.ReflTransGen (fun c c' => ∃ i, (D.edge (c, i)).1 = c')
      (h.dartEquiv (h.dartEquiv.symm a)).1 (h.dartEquiv (h.dartEquiv.symm b)).1 :=
    hab.lift e fun a _ ⟨i, hi⟩ =>
      ⟨i + r a, (congrArg Prod.fst (h.edge_dartEquiv (a, i))).trans (congrArg e hi)⟩
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hab

/-- Faces go to faces. -/
theorem sameCycle_relabel (h : E.IsIsoVia D e r) {a b : D.Dart}
    (hab : (D.rotPerm * D.edgePerm).SameCycle a b) :
    (E.rotPerm * E.edgePerm).SameCycle (h.dartEquiv.symm a) (h.dartEquiv.symm b) := by
  refine sameCycle_of_injective h.dartEquiv h.dartEquiv.injective (σ := D.rotPerm * D.edgePerm)
    (fun d => ?_) (by simpa using hab)
  show h.dartEquiv (E.rot (E.edge d)) = D.rot (D.edge (h.dartEquiv d))
  rw [h.edge_dartEquiv, h.rot_dartEquiv]

/-- Arcs come from arcs. -/
theorem edge_symm_dartEquiv (h : E.IsIsoVia D e r) (d : D.Dart) :
    E.edge (h.dartEquiv.symm d) = h.dartEquiv.symm (D.edge d) := by
  rw [Equiv.eq_symm_apply, ← h.edge_dartEquiv, Equiv.apply_symm_apply]

/-- Two codes that differ by turning over a disc may be relabelled. -/
def relabel (M : D.DiscMutation D') (h : E.IsIsoVia D e r) (h' : E'.IsIsoVia D' e' r') :
    E.DiscMutation E' where
  crossing := e.trans (M.crossing.trans e'.symm)
  dart := h.dartEquiv.trans (M.dart.trans h'.dartEquiv.symm)
  inside c := M.inside (e c)
  innerEnd k := h.dartEquiv.symm (M.innerEnd k)
  outerEnd k := h.dartEquiv.symm (M.outerEnd k)
  perm := M.perm
  reverses := M.reverses
  axis := M.axis
  dart_fst d := congrArg e'.symm (M.dart_fst (h.dartEquiv d))
  dart_rot d := by
    show h'.dartEquiv.symm (M.dart (h.dartEquiv (E.rot d))) =
      if M.inside (h.dartEquiv d).1 && M.reverses then _ else _
    rw [← h.rot_dartEquiv, M.dart_rot]
    split_ifs
    · exact Prod.ext rfl (sub_right_comm _ _ _)
    · rw [Equiv.symm_apply_eq, ← h'.rot_dartEquiv]
      simp
  isOver_dart d := by
    show E'.isOver (h'.dartEquiv.symm (M.dart (h.dartEquiv d))) = _
    rw [← h'.isOver_dartEquiv, Equiv.apply_symm_apply, M.isOver_dart, h.isOver_dartEquiv]
    rfl
  innerEnd_injective := h.dartEquiv.symm.injective.comp M.innerEnd_injective
  inside_innerEnd k := (congrArg (fun d : D.Dart => M.inside d.1)
    (h.dartEquiv.apply_symm_apply _)).trans (M.inside_innerEnd k)
  inside_outerEnd k := (congrArg (fun d : D.Dart => M.inside d.1)
    (h.dartEquiv.apply_symm_apply _)).trans (M.inside_outerEnd k)
  edge_innerEnd k := by rw [edge_symm_dartEquiv, M.edge_innerEnd]
  edge_crossing d hd := by
    simp only [Equiv.eq_symm_apply]
    refine M.edge_crossing (h.dartEquiv d) ?_
    rw [h.edge_dartEquiv]
    exact hd
  edge_dart_innerEnd k := by
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, edge_symm_dartEquiv,
      M.edge_dart_innerEnd]
  edge_dart d hd := by
    simp only [Equiv.trans_apply, edge_symm_dartEquiv, ← h.edge_dartEquiv]
    refine congrArg _ (M.edge_dart (h.dartEquiv d) ?_)
    rw [h.edge_dartEquiv]
    exact hd
  exists_colouring := by
    obtain ⟨χ, h1, h2, h3⟩ := M.exists_colouring
    refine ⟨χ ∘ h.dartEquiv, fun d => ?_, fun d => ?_, fun k => ?_⟩
    · simp only [Function.comp, ← h.rot_dartEquiv, ← h.edge_dartEquiv, h1]
    · simp only [Function.comp, ← h.edge_dartEquiv, h2]
    · simp only [Function.comp, Equiv.apply_symm_apply, h3]
  sameFace k :=
    (M.sameFace k).imp (sameCycle_relabel h) fun hn hr => hn (reflTransGen_relabel h hr)
  sameFace_dart k := by
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact (M.sameFace_dart k).imp (sameCycle_relabel h')
      fun hn hr => hn (reflTransGen_relabel h' hr)
  loops_eq := h'.loops_eq.trans (M.loops_eq.trans h.loops_eq.symm)

end Links5.DiagramMutation
