import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.Collapse

/-!
# Collapses read off the arcs

A map of marks that keeps slots and takes arcs to arcs or loops keeps edges: along an edge it
starts at the mark of its slot and every arc keeps the edge. On a circle it keeps the circle if it
does so at one mark.

## Main definitions

* `LinkMarking.Collapse.ofArcs`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.LinkMarking.Collapse

variable {D : LinkDiagram} {μ ν : LinkMarking D} (mark : μ.InternalMark → ν.InternalMark)
  (retract : ν.InternalMark → μ.InternalMark) (arc : Fin μ.arcs.length → Fin ν.arcs.length)

/-- The collapse of maps of marks and arcs that keep slots and arcs and, at one mark of each
circle, the circle. -/
def ofArcs (retract_mark : ∀ m, retract (mark m) = m)
    (slotVariable_retract : ∀ y, rename retract (ν.slotVariable y) = μ.slotVariable y)
    (injective_arc : Function.Injective arc)
    (arc_retract : ∀ j,
      Prod.map (rename retract) (rename retract) (ν.arcs.get (arc j)) = μ.arcs.get j)
    (arc_retract_of_notMem : ∀ j, j ∉ Set.range arc →
      rename retract (ν.arcs.get j).1 = rename retract (ν.arcs.get j).2)
    (hcircle : ∀ f, ∃ x, ν.toMark x = .inr f ∧ μ.toMark (retract x) = .inr f) :
    Collapse μ ν where
  mark := mark
  retract := retract
  retract_mark := retract_mark
  slotVariable_retract := slotVariable_retract
  arc := arc
  injective_arc := injective_arc
  arc_retract := arc_retract
  arc_retract_of_notMem := arc_retract_of_notMem
  toMark_retract := by
    -- the ends of an arc stay on one edge or circle
    have hstep : ∀ l, ν.HasArc l →
        μ.toMark (retract (ν.neighbour l)) = μ.toMark (retract l) := by
      intro l hl
      obtain ⟨j, hj⟩ := ν.exists_get_eq_arcOfMark hl
      by_cases hmem : j ∈ Set.range arc
      · obtain ⟨i, rfl⟩ := hmem
        have h := arc_retract i
        obtain ⟨a, b, e, hab⟩ := μ.exists_arc_eq i
        rw [hj, e] at h
        rcases l with l | l <;>
          simp only [arcOfMark, Prod.map_apply, rename_X, Prod.ext_iff, X_inj] at h
        · rw [h.1, h.2, hab]
        · rw [h.1, h.2, hab]
      · have h := arc_retract_of_notMem j hmem
        rw [hj] at h
        rcases l with l | l <;> simp only [arcOfMark, rename_X, X_inj] at h
        · rw [h]
        · rw [h]
    have hedge : ∀ x (k : Fin (ν.edgeMarks x)), μ.toMark (retract (.inl ⟨x, k⟩)) =
        μ.toMark (retract (.inl ⟨x, ⟨0, ν.edgeMarks_pos_of_link x⟩⟩)) := by
      rintro x ⟨k, hk⟩
      induction k with
      | zero => rfl
      | succ k ih =>
        exact (hstep (.inl ⟨x, ⟨k + 1, hk⟩⟩) (Nat.succ_ne_zero k)).symm.trans (ih (by omega))
    have hcirc : ∀ f (k : Fin (ν.circleMarks f)), μ.toMark (retract (.inr ⟨f, k⟩)) =
        μ.toMark (retract (.inr ⟨f, ⟨0, k.pos⟩⟩)) := by
      rintro f ⟨k, hk⟩
      induction k with
      | zero => rfl
      | succ k ih =>
        refine Eq.trans ?_ ((hstep (.inr ⟨f, ⟨k, by omega⟩⟩) trivial).trans (ih (by omega)))
        refine congrArg (fun i => μ.toMark (retract (.inr ⟨f, i⟩))) (Fin.ext ?_)
        exact (Nat.mod_eq_of_lt hk).symm
    rintro (⟨⟨y | i, hy⟩, k⟩ | ⟨f, k⟩)
    · have h := slotVariable_retract y
      rw [ν.slotVariable_of_isSource hy, μ.slotVariable_of_isSource hy, rename_X] at h
      rw [hedge _ k, X_injective h]
      rfl
    · exact i.elim0
    · obtain ⟨x, hx, hx'⟩ := hcircle f
      rcases x with ⟨⟨y | i, hy⟩, k'⟩ | ⟨f', k'⟩
      · exact absurd hx Sum.inl_ne_inr
      · exact i.elim0
      · obtain rfl : f' = f := Sum.inr.inj hx
        exact (hcirc f' k).trans ((hcirc f' k').symm.trans hx')

end Canon.LinkHomology.KhovanovRozansky.LinkMarking.Collapse

end
