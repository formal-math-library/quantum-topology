/-
Reidemeister moves of mirror images.
-/
import Canon.BarNatan.OrientedTangle.Sanity
import Canon.Models.FurtherTheory.CobordismDual.Tangle

/-!
# Reidemeister moves of mirror images

A Reidemeister move of a diagram is one of its mirror image.  The curl and the triangle become
pictures of the same kind.  The two strands that cross twice become the picture with the other
strand on top, which is the same picture in a disk turned by a half turn.

## Main definitions

* `FurtherTheory.ColouredLink.halfTurn`: the turned disk.

## Main results

* `FurtherTheory.ColouredLink.rMove_mirror`: the moves of the mirror image.
-/

namespace FurtherTheory

namespace ColouredLink

open BarNatan CobordismDual OrientedTangleDiagram OrientedTangleDiagramSanity

variable {s : List Bool} {T T' : OrientedTangleDiagram s}

/-- Two records of one diagram have mirror images that are records of one diagram. -/
theorem iso_mirror (h : T.Iso T') : (mirror T).Iso (mirror T') := by
  obtain ⟨e, r, eL, eR, h₁, h₂, h₃⟩ := h
  refine ⟨e, r, eL, eR, h₁, fun c => ?_, h₃⟩
  change (!T'.oddOver (e c)) = ((!T.oddOver c) != _)
  rw [h₂ c]
  exact (show ∀ a b : Bool, (!(a != b)) = ((!a) != b) by decide) _ _

/-- The disk with four ends and one hole, turned by a half turn. -/
def halfTurn (a c : Bool) : OrientedPlanarArcCode (Fin 1) (fun _ => [!c, !a, !!a, !!c])
    [a, c, !c, !a] :=
  .mk turn4.toPlanarArcCode Fin.elim0 (fun l => l.elim0) (by cases a <;> cases c <;> decide)

set_option maxRecDepth 100000 in
/-- Two strands that cross twice become their mirror image when they are turned by a half turn. -/
theorem exists_isActOriented_halfTurn_bigon (a c : Bool) :
    ∃ U, (halfTurn a c).IsActOriented (fun _ => bigon (!c) (!a)) U ∧
      U.Iso (mirror (bigon a c)) := by
  cases a <;> cases c <;>
  refine ⟨_, ⟨.mk (planarCode turnBigonCode) Fin.elim0 (fun l => l.elim0) (by decide),
    ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 4 => (![2, 3, 0, 1] : Fin 4 → Fin 5) a)
        (fun y : (_ : Fin 1) × Fin 5 => y.2),
      ⟨fun r : Fin 5 => ⟨Sum.inr ⟨(0 : Fin 1), r⟩, rfl⟩, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel⟩, by
        unfold OrientedPlanarArcCode.IsLeftGluing
        decide +kernel⟩, rfl⟩,
    Equiv.swap (0 : Fin 2) (1 : Fin 2), fun _ => 2, Equiv.refl (Fin 0),
    (⟨![2, 3, 0, 1, 4], ![2, 3, 0, 1, 4], by decide, by decide⟩ : Fin 5 ≃ Fin 5),
    by decide +kernel⟩

set_option maxRecDepth 100000 in
/-- Two parallel strands stay parallel when they are turned by a half turn. -/
theorem exists_isActOriented_halfTurn_parallel (a c : Bool) :
    ∃ U, (halfTurn a c).IsActOriented (fun _ => parallel (!c) (!a)) U ∧ U.Iso (parallel a c) := by
  cases a <;> cases c <;>
  refine ⟨_, ⟨.mk (planarCode TangleDiagram.parallel) Fin.elim0 (fun l => l.elim0) (by decide),
    ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 4 => (![0, 1, 0, 2] : Fin 4 → Fin 3) a)
        (fun y : (_ : Fin 1) × Fin 3 => (![0, 2, 1] : Fin 3 → Fin 3) y.2),
      ⟨by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel⟩, by
        unfold OrientedPlanarArcCode.IsLeftGluing
        decide +kernel⟩, rfl⟩,
    Equiv.refl (Fin 0), Fin.elim0, Equiv.refl (Fin 0), Equiv.refl (Fin 3), by decide +kernel⟩

/-- The second move with the other strand on top. -/
theorem rMove_mirror_bigon (a c : Bool) : RMove (mirror (bigon a c)) (parallel a c) := by
  obtain ⟨U, hU, hiso⟩ := exists_isActOriented_halfTurn_bigon a c
  obtain ⟨U', hU', hiso'⟩ := exists_isActOriented_halfTurn_parallel a c
  have h : RMove U U' := .act_of_isActOriented (halfTurn a c) (fun _ => bigon (!c) (!a))
    (fun _ => parallel (!c) (!a)) 0 U U' hU hU' (.r2 (!c) (!a))
      fun j hj => absurd (Subsingleton.elim j 0) hj
  exact ((h.relabel hiso').symm.relabel hiso).symm

/-- The mirror image, given its upper strands. -/
theorem mirror_eq {o : Fin T.numCrossings → Bool} (h : ∀ i, (!T.oddOver i) = o i) :
    mirror T = { T with oddOver := o } :=
  congrArg (fun o => ({ T with oddOver := o } : OrientedTangleDiagram s)) (funext h)

/-- **A Reidemeister move of a diagram is one of its mirror image.** -/
theorem rMove_mirror (h : RMove T T') : RMove (mirror T) (mirror T') := by
  induction h with
  | r1 b a =>
    rw [show mirror (strand a) = strand a from mirror_eq (T := strand a) fun i => i.elim0]
    exact .r1 (!b) a
  | r2 a c =>
    rw [show mirror (parallel a c) = parallel a c from
      mirror_eq (T := parallel a c) fun i => i.elim0]
    exact rMove_mirror_bigon a c
  | r3 h a b c =>
    -- the heights are reversed
    have key : ∀ i j, i ≠ j →
        (!decide (h i < h j)) = decide ((h.trans Fin.revPerm) i < (h.trans Fin.revPerm) j) := by
      intro i j hij
      have := h.injective.ne hij
      simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev, ← decide_not, not_lt]
      exact decide_eq_decide.2 ⟨fun h => lt_of_le_of_ne h this.symm, le_of_lt⟩
    have h' : ∀ i, (!(triangle h a b c).oddOver i) =
        (triangle (h.trans Fin.revPerm) a b c).oddOver i := by
      intro i
      change Fin 3 at i
      fin_cases i
      · exact key 0 1 (by decide)
      · exact key 0 2 (by decide)
      · exact key 1 2 (by decide)
    rw [show mirror (triangle h a b c) = triangle (h.trans Fin.revPerm) a b c from
        mirror_eq (T := triangle h a b c) h',
      show mirror (triangle' h a b c) = triangle' (h.trans Fin.revPerm) a b c from
        mirror_eq (T := triangle' h a b c) h']
    exact .r3 _ a b c
  | symm _ ih => exact ih.symm
  | relabel _ h ih => exact ih.relabel (iso_mirror h)
  | act D T T' i J ν hJ J' ν' hJ' _ h ih =>
    exact .act D (fun i => mirror (T i)) (fun i => mirror (T' i)) i J ν hJ J' ν' hJ' ih
      fun j hj => congrArg mirror (h j hj)

end ColouredLink

end FurtherTheory
