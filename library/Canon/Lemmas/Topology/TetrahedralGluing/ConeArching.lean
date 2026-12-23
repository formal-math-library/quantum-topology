/-
Arches at the new point of a 1–4 move.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.FourMoves
import Canon.Lemmas.Topology.TetrahedralGluing.ThickeningArching

/-!
# Arches undo 1–4 moves

An arch from the new point of a 1–4 move to a corner gives the thickening of the tetrahedron, so,
when the tetrahedron leads to another one, the gluing before the move, up to moves.
-/

open Equiv

namespace TetrahedralGluing

namespace Patch

/-- The numbering with the first of four tetrahedra arched. -/
def coneArchEquiv : {a : Fin 4 // a ≠ 0} ⊕ Fin 3 ≃ Fin 6 where
  toFun := Sum.elim (fun a => ⟨a.1 + 2, by omega⟩) fun k => k.castLE (by decide)
  invFun k := if h : k.val < 3 then .inr ⟨k, h⟩
    else .inl ⟨⟨k - 2, by omega⟩, fun e => absurd (congrArg Fin.val e) (by simp; omega)⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- A permutation of the corners carries the cones to themselves. -/
theorem isCarriedTo_coneTetrahedra (s : Perm (Fin 4)) :
    coneTetrahedra.IsCarriedTo coneTetrahedra s (fun _ => s) s (cornerFrame s) := by
  revert s
  decide +kernel

/-- Tables certifying that an arch at the new point gives the thickening. -/
theorem moveEquivalent_of_coneTables {τ σ : Type} {j : Fin 4} {ρ : Perm (Fin 4)}
    {T U I : List ℕ} {s : List MoveCode} (hρ : ρ 0 = 0 ∧ ρ j = 1)
    (hT : IsTable 6 4 T) (hU : IsTable 3 4 U) (h : IsPath 4 6 T s 3 U I)
    (hP : coneTetrahedra.IsArchedAt (ofTable 6 4 T hT) 0 ρ coneArchEquiv)
    (hQ : thickTetrahedron.IsCarriedTo (ofTable 3 4 U hU) (.refl _) (fun _ => 1) (.refl _)
      fun _ => 1)
    {C : Context τ (Fin 4)} {L : TetrahedralGluing σ}
    (hL : (coneTetrahedra.assemble C).IsArching (.inr 0, 0, j) L) :
    L.MoveEquivalent (thickTetrahedron.assemble C) := by
  refine ((hL.moveEquivalent (hP.isArching C hρ.1 hρ.2)).trans
    (h.moveEquivalent hT hU _ _)).trans (TetrahedralGluing.MoveEquivalent.of_isIso (IsIso.symm ?_))
  simpa [carryContext_refl] using hQ.isIso_assemble (fun _ => rfl) C (.refl τ) fun _ => 1

/-- An arch from the new point of a 1–4 move gives the thickening of the tetrahedron. -/
theorem moveEquivalent_arching_cone {τ σ : Type} (C : Context τ (Fin 4)) {a j : Fin 4}
    (haj : a ≠ j) {L : TetrahedralGluing σ}
    (hL : (coneTetrahedra.assemble C).IsArching (.inr a, a, j) L) :
    L.MoveEquivalent (thickTetrahedron.assemble C) := by
  obtain ⟨s, hs, hj⟩ : ∃ s : Perm (Fin 4), IsThickSymmetry s ∧
      s a = 0 ∧ (s j = 1 ∨ s j = 2) := by
    clear hL
    revert a j
    decide +kernel
  have hL' := hL.relabel ((Equiv.refl τ).sumCongr s) (Sum.elim (fun _ => 1) fun _ => s)
  rw [(isCarriedTo_coneTetrahedra s).relabel_assemble (cornerFrame_three s)] at hL'
  simp only [pairMap, sumCongr_apply, Sum.map_inr, Sum.elim_inr, hj.1] at hL'
  refine TetrahedralGluing.MoveEquivalent.trans ?_ (TetrahedralGluing.MoveEquivalent.of_isIso
    ((isCarriedTo_thickTetrahedron hs).isIso_assemble (cornerFrame_three s) C (.refl τ)
      fun _ => 1).symm)
  rcases hj.2 with e | e <;> rw [e] at hL'
  · exact moveEquivalent_of_coneTables (ρ := 1) ⟨rfl, rfl⟩ (by decide +kernel) (by decide +kernel)
      cone_axisEdge_isPath (by decide +kernel) (by decide +kernel) hL'
  · exact moveEquivalent_of_coneTables (ρ := swap 1 2) (by decide) (by decide +kernel)
      (by decide +kernel) cone_crossEdge_isPath (by decide +kernel) (by decide +kernel) hL'

end Patch

/-- An arch from the new point of a 1–4 move of a tetrahedron that leads to another gives back
the gluing before the move up to moves. -/
theorem moveEquivalent_arching_oneFour {τ σ : Type} (C : Context τ (Fin 4))
    (h : ∃ b, (C.partner (.inr b)).isLeft) {a j : Fin 4} (haj : a ≠ j) {L : TetrahedralGluing σ}
    (hL : (Patch.coneTetrahedra.assemble C).IsArching (.inr a, a, j) L) :
    L.MoveEquivalent (Patch.tetrahedron.assemble C) :=
  (Patch.moveEquivalent_arching_cone C haj hL).trans (Patch.moveEquivalent_thick C h).symm

end TetrahedralGluing
