import Canon.Other.Proofs.Lemmas.Knot.KnotDiagramOrientation
import Canon.Other.Proofs.Lemmas.Knot.SmallDiagramUnknot
import Canon.Other.Proofs.Lemmas.Knot.TwistKnot.Mirror

/-!
# The trivial twist knots

`J(2, 0)`, `J(2, 1)` and their mirror images are diagrams of the unknot: from a point before the
lower visits they are ascending.

## Main result

* `Canon.TwistKnot.isUnknot_of_isDoubleTwist`
-/

noncomputable section

namespace Canon

open LinkDiagram SkeinState

/-- A knot whose code has an ascending orientation is the unknot. -/
theorem UnorientedDiagram.Represents.isUnknot_of_isAscending {D : UnorientedDiagram}
    {D₀ : LinkDiagram} {L : Link} (h : D.Represents L) (hL : L.IsKnot)
    (h₀ : D₀.toUnorientedDiagram.IsIso D) {ts : List (List (Fin D₀.numCrossings × Bool))}
    (hts : IsTraversal D₀.visitPerm ts)
    (hasc : IsAscending Finset.univ D₀.upperVisit ts.flatten) : L.IsUnknot := by
  have key : ∀ M : Link, M.IsKnot → D₀.Represents M → M.IsUnknot := fun M hM ⟨M', hiso, hP⟩ => by
    have hu := hP.isUnlink_of_isAscending hts hasc
    rw [Link.IsUnlink, ← hiso.numComponents_eq, hM] at hu
    exact Link.IsIsotopicUnoriented.trans (Link.IsIsotopic.isIsotopicUnoriented hiso) hu
  rcases h.represents_or_represents_reverse hL h₀ with h' | h'
  · exact key _ hL h'
  · exact Link.IsIsotopicUnoriented.trans L.isIsotopicUnoriented_reverse (key L.reverse hL h')

/-- A code carried by a renumbering is carried by it after the crossings are switched. -/
theorem UnorientedDiagram.IsIso.mirror {D D' : UnorientedDiagram} (h : D.IsIso D') :
    D.mirror.IsIso D'.mirror := by
  obtain ⟨hf, e, r, he⟩ := h
  refine ⟨hf, e, r, fun (x : Fin D.numCrossings × Fin 4) => ?_⟩
  have h' := he (x.1, x.2 + 1)
  simp only [Prod.ext_iff] at h'
  show (e (D.edge (x.1, x.2 + 1)).1, (D.edge (x.1, x.2 + 1)).2 - 1 +
      if r (D.edge (x.1, x.2 + 1)).1 then 2 else 0) =
    ((D'.edge (e x.1, (x.2 + if r x.1 then 2 else 0) + 1)).1,
      (D'.edge (e x.1, (x.2 + if r x.1 then 2 else 0) + 1)).2 - 1)
  rw [add_right_comm x.2, ← h'.1, ← h'.2]
  exact Prod.ext rfl (sub_add_eq_add_sub ..)

/-- An unoriented code represents the mirror images with its crossings switched. -/
theorem UnorientedDiagram.Represents.mirror {D : UnorientedDiagram} {L : Link}
    (h : D.Represents L) : D.mirror.Represents L.mirror := by
  obtain ⟨E, hE, r, hr⟩ := h
  refine ⟨E.mirror, UnorientedDiagram.IsIso.trans ?_ hE.mirror, r,
    Link.mirror_reverseComponents L r ▸ hr.mirror⟩
  refine ⟨rfl, Equiv.refl _, fun c => E.isPositive c,
    fun (x : Fin E.numCrossings × Fin 4) => ?_⟩
  have e : ∀ b : Bool, (if b then (3 : Fin 4) else 1) = 1 + if b then 2 else 0 := by decide
  have e' : ∀ a j : Fin 4, a - (1 + j) + j = a - 1 := by decide
  let y := E.edge (x.1, x.2 + if E.isPositive x.1 then 3 else 1)
  show (y.1, y.2 - (if E.isPositive y.1 then 3 else 1) + if E.isPositive y.1 then 2 else 0) =
    ((E.edge (x.1, (x.2 + if E.isPositive x.1 then 2 else 0) + 1)).1,
      (E.edge (x.1, (x.2 + if E.isPositive x.1 then 2 else 0) + 1)).2 - 1)
  simp only [y, e, e']
  rw [← add_assoc, add_right_comm x.2]

/-- The mirror image of the unknot is the unknot. -/
theorem Link.IsUnknot.mirror {L : Link} (h : L.IsUnknot) : L.mirror.IsUnknot := by
  refine (Link.IsIsotopicUnoriented.mirror h).trans (Link.IsIsotopic.isIsotopicUnoriented ?_)
  refine ⟨Equiv.refl _, .refl, fun _ => .id, ?_⟩
  show ∀ (i : Fin 1) (t : ℝ),
    zReflection (Link.unitCircleAt (i : ℝ) t) = Link.unitCircleAt (i : ℝ) t
  intro i t
  ext k; fin_cases k <;> simp [Link.zReflection, Link.unitCircleAt]

namespace TwistKnot

/-- An orientation of the code `J(2, 0)`: two crossings, each with a loop. -/
def zeroTwistEdge (x : Fin 2 × Fin 4) : Fin 2 × Fin 4 :=
  ![![(1, 3), (0, 2), (0, 1), (1, 0)], ![(0, 3), (1, 2), (1, 1), (0, 0)]] x.1 x.2

/-- The diagram of `J(2, 0)` in which the first lower visit is first. -/
def zeroTwist : LinkDiagram where
  numCrossings := 2
  numFreeCircles := 0
  edge := ⟨zeroTwistEdge, zeroTwistEdge, by unfold Function.LeftInverse; decide,
    by unfold Function.RightInverse Function.LeftInverse; decide⟩
  edge_edge := by decide
  edge_ne := by decide
  isPositive _ := false
  edge_outgoing := by decide

/-- A knot with the code `J(2, 0)` is the unknot. -/
theorem isUnknot_two_zero {L : Link} (hL : L.IsKnot) (h : (doubleTwistDiagram 2 0).Represents L) :
    L.IsUnknot := by
  refine h.isUnknot_of_isAscending hL (D₀ := zeroTwist)
    ⟨by decide +kernel, Equiv.refl (Fin 2), fun c : Fin 2 => decide (c = 0), by decide +kernel⟩
    (ts := [[((0 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), true)]])
    ⟨fun b hb => ?_, by decide, by decide⟩ (by unfold IsAscending; decide)
  obtain rfl : b = _ := List.mem_singleton.1 hb
  exact ⟨by simp, ((0 : Fin 2), false), by
    unfold IsPath IsPath IsPath IsPath IsPath; decide +kernel⟩

/-- An orientation of the code `J(2, 1)`. -/
def oneTwistEdge (x : Fin 3 × Fin 4) : Fin 3 × Fin 4 :=
  ![![(1, 2), (1, 1), (2, 0), (2, 3)], ![(2, 1), (0, 1), (0, 0), (2, 2)],
    ![(0, 2), (1, 0), (1, 3), (0, 3)]] x.1 x.2

/-- The diagram of `J(2, 1)` with the crossing of the band negative. -/
def oneTwist : LinkDiagram where
  numCrossings := 3
  numFreeCircles := 0
  edge := ⟨oneTwistEdge, oneTwistEdge, by unfold Function.LeftInverse; decide,
    by unfold Function.RightInverse Function.LeftInverse; decide⟩
  edge_edge := by decide
  edge_ne := by decide
  isPositive c := decide (c ≠ 0)
  edge_outgoing := by decide

/-- A knot with the code `J(2, 1)` is the unknot. -/
theorem isUnknot_two_one {L : Link} (hL : L.IsKnot) (h : (doubleTwistDiagram 2 1).Represents L) :
    L.IsUnknot := by
  refine h.isUnknot_of_isAscending hL (D₀ := oneTwist)
    ⟨by decide +kernel, Equiv.refl (Fin 3), fun _ : Fin 3 => true, by decide +kernel⟩
    (ts := [[((1 : Fin 3), true), ((0 : Fin 3), false), ((2 : Fin 3), true), ((1 : Fin 3), false),
      ((0 : Fin 3), true), ((2 : Fin 3), false)]])
    ⟨fun b hb => ?_, by decide, by decide⟩ (by unfold IsAscending; decide)
  obtain rfl : b = _ := List.mem_singleton.1 hb
  exact ⟨by simp, ((1 : Fin 3), true), by
    unfold IsPath IsPath IsPath IsPath IsPath IsPath IsPath; decide +kernel⟩

/-- `J(± 2, 0)`, `J(2, 1)` and `J(-2, -1)` are the unknot. -/
theorem isUnknot_of_isDoubleTwist {L : Link} (hL : L.IsKnot) {k l : ℤ}
    (h : L.IsDoubleTwist k l) (hk : k = 2 ∧ (l = 0 ∨ l = 1) ∨ k = -2 ∧ (l = 0 ∨ l = -1)) :
    L.IsUnknot := by
  rcases hk with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact isUnknot_two_zero hL h
  · exact isUnknot_two_one hL h
  all_goals rw [← Link.mirror_mirror L]; refine Link.IsUnknot.mirror ?_
  · exact isUnknot_two_zero hL ((UnorientedDiagram.Represents.mirror h).of_isIso
      ⟨by decide +kernel, Equiv.refl (Fin 2), fun _ : Fin 2 => true, by decide +kernel⟩)
  · exact isUnknot_two_one hL ((UnorientedDiagram.Represents.mirror h).of_isIso
      ⟨by decide +kernel, Equiv.refl (Fin 3), fun _ : Fin 3 => true, by decide +kernel⟩)

end TwistKnot

end Canon

end
