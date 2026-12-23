import Canon.Other.Proofs.Lemmas.Knot.GridCable.Basic

/-!
# A diagram code reflected in a line of the plane

Reflecting the plane, with overcrossings kept, reverses the order of the slots round each crossing
and changes every sign.
-/

namespace Canon.LinkDiagram

/-- The diagram reflected in a line of the plane, the upper strands staying upper. -/
def reflect (D : LinkDiagram) : LinkDiagram where
  toUnorientedDiagram := D.toUnorientedDiagram.reflect
  isPositive c := !D.isPositive c
  edge_outgoing x := by
    obtain ⟨c, s⟩ := x
    have h := D.edge_outgoing (c, Equiv.swap 1 3 s)
    change (![false, !D.isPositive (D.edge (c, Equiv.swap 1 3 s)).1, true,
        !!D.isPositive (D.edge (c, Equiv.swap 1 3 s)).1]
          (Equiv.swap (1 : Fin 4) 3 (D.edge (c, Equiv.swap 1 3 s)).2)) =
      !(![false, !D.isPositive c, true, !!D.isPositive c] s)
    generalize D.edge (c, Equiv.swap 1 3 s) = y at h ⊢
    obtain ⟨c', s'⟩ := y
    simp only at h ⊢
    generalize D.isPositive c = p at h ⊢
    generalize D.isPositive c' = p' at h ⊢
    revert h
    revert s s' p p'
    decide

/-- The slots of the reflected diagram run the other way round. -/
lemma reflect_edge (D : LinkDiagram) (x : Fin D.numCrossings × Fin 4) :
    D.reflect.edge x = Prod.map id (fun s => -s) (D.edge (Prod.map id (fun s => -s) x)) := by
  have hs : ∀ s : Fin 4, Equiv.swap 1 3 s = -s := by decide
  show Prod.map id (Equiv.swap 1 3) (D.edge (Prod.map id (Equiv.swap 1 3) x)) = _
  simp [Prod.map, hs]

end Canon.LinkDiagram
