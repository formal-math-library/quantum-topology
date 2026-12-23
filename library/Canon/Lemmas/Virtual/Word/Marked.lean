/-
Oriented codes in which some crossings are made virtual.
-/
import Canon.Virtual.DiagramMoves

/-!
# Oriented codes in which some crossings are made virtual

An oriented code and a set of its crossings make a virtual link diagram, in which these crossings
are virtual and the others keep their over and under strands.  Relabellings of codes give isotopies
of such diagrams, and erasing crossings of codes erases them in the diagrams.

## Main definitions and results

* `Virtual.marked`: the diagram.
* `Virtual.isPlanarIsotopic_marked`: every virtual link diagram is of this form.
* `Virtual.marked_isPlanarIsotopic`: a relabelling is an isotopy.
* `Virtual.marked_erases`: erasing crossings.
-/

open Diagram

namespace Virtual

variable {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}

/-- The oriented code `D` as a virtual link diagram in which the crossings marked by `V` are
virtual. -/
def marked (D : PD) (o : D.Orientation) (V : D.Crossing → Bool) : OrientedDiagram where
  code :=
    { D with
      isOver := PD.overOfOdd fun c => !V c && D.oddOver c
      isOver_rot := PD.overOfOdd_rot _ }
  isVirtual := V
  oddOver_of_isVirtual c h := by
    change PD.overOfOdd (fun c => !V c && D.oddOver c) (c, 1) = false
    simp [PD.overOfOdd, show V c = true from h]
  orientation := ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩

variable {V : D.Crossing → Bool} {V' : D'.Crossing → Bool}

/-- The over strands at the other crossings are those of the code. -/
theorem marked_isOver {c : D.Crossing} (h : V c = false) (i : ZMod 4) :
    (marked D o V).code.isOver (c, i) = D.isOver (c, i) := by
  rw [D.isOver_eq]
  change PD.overOfOdd (fun c => !V c && D.oddOver c) (c, i) = _
  simp [PD.overOfOdd, h]

/-- Pulling strands straight depends on the arcs alone. -/
theorem marked_straightened (cs : List D.Crossing) :
    (marked D o V).code.straightened cs = D.straightened cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg (fun e => detach (detach e (c, 0) (c, 2)) (c, 1) (c, 3)) ih

/-- So does the number of strands that close up. -/
theorem marked_closedStrands (cs : List D.Crossing) :
    (marked D o V).code.closedStrands cs = D.closedStrands cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    exact congrArg₂ (fun n (e : D.Dart → D.Dart) => n + (if e (c, 0) = (c, 2) then 1 else 0) +
      (if detach e (c, 0) (c, 2) (c, 1) = (c, 3) then 1 else 0)) ih (marked_straightened cs)

/-- A relabelling that keeps the virtual crossings, the over strands at the classical ones and the
directions is an isotopy. -/
theorem marked_isPlanarIsotopic (hl : D.loops = D'.loops) (e : D.Crossing ≃ D'.Crossing)
    (r : D.Crossing → ZMod 4)
    (hedge : ∀ c i, D'.edge (e c, i + r c) =
      (e (D.edge (c, i)).1, (D.edge (c, i)).2 + r (D.edge (c, i)).1))
    (hV : ∀ c, V' (e c) = V c)
    (hover : ∀ c i, V c = false → D'.isOver (e c, i + r c) = D.isOver (c, i))
    (ho : ∀ c i, o'.out (e c, i + r c) = o.out (c, i)) :
    (marked D o V).IsPlanarIsotopic (marked D' o' V') :=
  ⟨hl, e, r, hedge, hV, fun c i h =>
    (marked_isOver (D := D') (o := o') (V := V') ((hV c).trans h) _).trans
      ((hover c i h).trans (marked_isOver (D := D) (o := o) (V := V) h i).symm), ho⟩

/-- Every virtual link diagram comes from its code. -/
theorem isPlanarIsotopic_marked (X : OrientedDiagram) :
    X.IsPlanarIsotopic (marked X.code X.orientation X.isVirtual) := by
  refine ⟨rfl, Equiv.refl _, fun _ => 0, fun c i => ?_, fun _ => rfl, fun c i h => ?_,
    fun c i => ?_⟩
  · change X.code.edge (c, i + 0) = ((X.code.edge (c, i)).1, (X.code.edge (c, i)).2 + 0)
    rw [add_zero, add_zero]
  · rw [add_zero]
    exact marked_isOver h i
  · change X.orientation.out (c, i + 0) = X.orientation.out (c, i)
    rw [add_zero]

/-- Erasing crossings of the codes erases them in the diagrams. -/
theorem marked_erases {cs : List D'.Crossing} {f : D.Crossing → D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D'.ErasesVia cs D f r) (hV : ∀ c, V' (f c) = V c)
    (ho : ∀ c i, o'.out (f c, i + r c) = o.out (c, i)) :
    (marked D' o' V').Erases cs (marked D o V) := by
  obtain ⟨hl, hf, hcs, hedge, hover⟩ := h
  refine ⟨?_, f, r, hf, hcs, fun c i => ?_, hV, fun c i h => ?_, ho⟩
  · rw [marked_closedStrands]
    exact hl
  · rw [marked_straightened]
    exact hedge c i
  · exact (marked_isOver (D := D') (o := o') (V := V') ((hV c).trans h) _).trans
      ((hover c i).trans (marked_isOver (D := D) (o := o) (V := V) h i).symm)

end Virtual
