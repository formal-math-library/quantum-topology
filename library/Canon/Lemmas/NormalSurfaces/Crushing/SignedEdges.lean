/-
Signed gluings reverse no edge.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Rim
import Canon.Lemmas.Topology.TetrahedralGluing.EndPair

/-!
# Signed gluings reverse no edge

Without deleted tetrahedra the circles of rim labels go round the edges: the label `(t, e)` names
the edge from `e 1` to `e 3` and the face `e 2` to cross next, and the flip of a label is the
edge reversed.  As no circle contains the flip of one of its labels, a gluing with signs, finite
or not, reverses no edge.

## Main results

* `NormalSurfaces.edgeEnds`, `NormalSurfaces.edgeWalk`: the walk round the edges.
* `NormalSurfaces.edgeEnds_rimFlip`: the flip reverses the edge.
* `NormalSurfaces.exists_sameCycle_of_endPair_eq`: the labels of one edge lie on one circle.
* `NormalSurfaces.hasNoReversedEdge_of_isSigning`: signed gluings reverse no edge.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {μ : τ → ZMod 2}

/-- The directed edge of a label. -/
def edgeEnds (L : RimLabel τ) : τ × Fin 4 × Fin 4 := (L.1, L.2 1, L.2 3)

/-- The walk of the rim labels when no tetrahedron is deleted. -/
abbrev edgeWalk (hμ : IsSigning g μ) : Perm (PositiveLabel μ) := rimWalk g (fun _ => none) hμ

/-- A step round an edge crosses the face opposite the third place of the label. -/
theorem coe_edgeWalk (hμ : IsSigning g μ) (L : PositiveLabel μ) :
    (edgeWalk hμ L).1 = ((g.partner (L.1.1, L.1.2 2)).1,
      g.vertexMap (L.1.1, L.1.2 2) * (L.1.2 * swap 0 2)) := by
  simp [edgeWalk, rimWalk, rimAlong, rimAcross]

/-- The flip names the edge in the other direction and keeps the two faces, exchanged. -/
theorem coe_rimFlip_none (L : PositiveLabel μ) :
    (rimFlip (fun _ => none) L).1 = (L.1.1, L.1.2 * swap 1 3 * swap 0 2) := rfl

/-- The flip reverses the edge. -/
theorem edgeEnds_rimFlip (L : PositiveLabel μ) :
    edgeEnds (rimFlip (fun _ => none) L).1 = (L.1.1, L.1.2 3, L.1.2 1) := by
  simp [coe_rimFlip_none, edgeEnds, swap_apply_of_ne_of_ne]

/-- One positive label at each edge with a direction. -/
theorem exists_positiveLabel (t : τ) {i j : Fin 4} (h : i ≠ j) :
    ∃ L : PositiveLabel μ, edgeEnds L.1 = (t, i, j) := by
  have key : ∀ i j : Fin 4, i ≠ j → ∀ b : ZMod 2,
      ∃ e : Perm (Fin 4), e 1 = i ∧ e 3 = j ∧ b + signBit e = 0 := by decide
  obtain ⟨e, h0, h1, hb⟩ := key i j h (μ t)
  exact ⟨⟨(t, e), hb⟩, by simp [edgeEnds, h0, h1]⟩

/-- There is no second positive label at an edge with a direction. -/
theorem eq_of_edgeEnds_eq {L M : PositiveLabel μ} (h : edgeEnds L.1 = edgeEnds M.1) : L = M := by
  obtain ⟨⟨t, e⟩, hL⟩ := L
  obtain ⟨⟨u, e'⟩, hM⟩ := M
  simp only [edgeEnds, Prod.mk.injEq] at h
  obtain ⟨rfl, h0, h1⟩ := h
  have key : ∀ e e' : Perm (Fin 4), e 1 = e' 1 → e 3 = e' 3 → signBit e = signBit e' → e = e' := by
    decide
  obtain rfl := key e e' h0 h1 (add_left_cancel (hL.trans hM.symm))
  rfl

/-- Glued end pairs have their labels on one circle. -/
theorem exists_sameCycle_of_pairGlued (hμ : IsSigning g μ) {a b : τ × Fin 4 × Fin 4}
    (h : g.PairGlued a b) {L : PositiveLabel μ} (hL : edgeEnds L.1 = a) :
    ∃ M, (edgeWalk hμ).SameCycle L M ∧ edgeEnds M.1 = b := by
  obtain ⟨c, hc0, hc1, rfl⟩ := h
  subst hL
  obtain ⟨⟨t, e⟩, hpos⟩ := L
  have key : ∀ (e : Perm (Fin 4)) (c : Fin 4), c ≠ e 1 → c ≠ e 3 → c = e 2 ∨ c = e 0 := by decide
  rcases key e c hc0 hc1 with rfl | rfl
  · exact ⟨_, ⟨1, rfl⟩, by simp [edgeEnds, rimWalk, rimAlong, rimAcross, swap_apply_of_ne_of_ne]⟩
  · exact ⟨_, ⟨-1, rfl⟩,
      by simp [edgeEnds, rimWalk, rimAlong, rimAcross, swap_apply_of_ne_of_ne]⟩

/-- The labels of one directed edge lie on one circle. -/
theorem exists_sameCycle_of_endPair_eq (hμ : IsSigning g μ) {L : PositiveLabel μ}
    {b : τ × Fin 4 × Fin 4} (h : g.endPair (edgeEnds L.1) = g.endPair b) :
    ∃ M, (edgeWalk hμ).SameCycle L M ∧ edgeEnds M.1 = b := by
  have hQ : ∀ a b, Relation.EqvGen g.PairGlued a b →
      (∀ L : PositiveLabel μ, edgeEnds L.1 = a →
        ∃ M, (edgeWalk hμ).SameCycle L M ∧ edgeEnds M.1 = b) ∧
      (∀ L : PositiveLabel μ, edgeEnds L.1 = b →
        ∃ M, (edgeWalk hμ).SameCycle L M ∧ edgeEnds M.1 = a) := by
    intro a b hab
    induction hab with
    | rel a b h =>
      refine ⟨fun L hL => exists_sameCycle_of_pairGlued hμ h hL, fun L hL => ?_⟩
      obtain ⟨c, hc0, hc1, rfl⟩ := h
      refine exists_sameCycle_of_pairGlued hμ ⟨(g.partner (a.1, c)).2, ?_, ?_, ?_⟩ hL
      · rw [← g.vertexMap_self (a.1, c)]; exact (g.vertexMap (a.1, c)).injective.ne hc0
      · rw [← g.vertexMap_self (a.1, c)]; exact (g.vertexMap (a.1, c)).injective.ne hc1
      · rw [Prod.mk.eta, g.partner_partner, g.vertexMap_partner]; simp
    | refl a => exact ⟨fun L hL => ⟨L, .refl _ _, hL⟩, fun L hL => ⟨L, .refl _ _, hL⟩⟩
    | symm a b _ ih => exact ⟨ih.2, ih.1⟩
    | trans a b c _ _ ih ih' =>
      constructor
      · intro L hL
        obtain ⟨M, hM, hMb⟩ := ih.1 L hL
        obtain ⟨N, hN, hNc⟩ := ih'.1 M hMb
        exact ⟨N, hM.trans hN, hNc⟩
      · intro L hL
        obtain ⟨M, hM, hMb⟩ := ih'.2 L hL
        obtain ⟨N, hN, hNa⟩ := ih.2 M hMb
        exact ⟨N, hM.trans hN, hNa⟩
  exact (hQ _ _ (Quot.eqvGen_exact h)).1 L rfl

/-- **A gluing with signs reverses no edge.** -/
theorem hasNoReversedEdge_of_isSigning (hμ : IsSigning g μ) : g.HasNoReversedEdge := by
  intro t i j hij heq
  obtain ⟨L, hL⟩ := exists_positiveLabel (μ := μ) t hij
  obtain ⟨M, hM, hMe⟩ := exists_sameCycle_of_endPair_eq hμ (L := L) (b := (t, j, i)) (hL ▸ heq)
  have hR : M = rimFlip (fun _ => none) L := eq_of_edgeEnds_eq <| by
    simp only [edgeEnds, Prod.mk.injEq] at hL
    rw [hMe, edgeEnds_rimFlip, hL.1, hL.2.1, hL.2.2]
  exact not_sameCycle_rimFlip hμ L (hR ▸ hM)

end NormalSurfaces
