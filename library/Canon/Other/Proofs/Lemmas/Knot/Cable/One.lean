import Canon.Other.Proofs.Lemmas.Knot.Cable.Grid

/-!
# The cable with one parallel

One parallel of every component gives back the diagram.
-/

namespace Canon.LinkDiagram

variable (D : LinkDiagram)

/-- The cable with one parallel on every component is the diagram itself, renumbered. -/
theorem isIso_cable_one :
    (D.cable fun _ => 1).toUnorientedDiagram.IsIso D.toUnorientedDiagram := by
  obtain ⟨hfree, φ, hport, -, -⟩ := D.isGridCable_cable 1
  refine ⟨by rw [hfree, one_mul],
    φ.trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodUnique (Fin 1) (Fin 1))).trans
      (Equiv.prodUnique _ _)), fun _ => false, fun x => ?_⟩
  have hy : Prod.map φ id x = UnorientedDiagram.gridPort ((φ x.1).1, x.2) (0 : Fin 1) := by
    simp [UnorientedDiagram.gridPort, Prod.ext_iff]
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have h := hport ((φ x.1).1, x.2) 0 x hy
  simp only [UnorientedDiagram.gridPort, Prod.map_apply', id_eq, Prod.ext_iff] at h
  refine Prod.ext ?_ ?_
  · simpa using h.1.1
  · simpa using h.2

/-- The cable with one parallel on every component is the oriented diagram itself, renumbered. -/
theorem isIso_cable_one_oriented : (D.cable fun _ => 1).IsIso D := by
  obtain ⟨hfree, -⟩ := D.isGridCable_cable 1
  set C := D.cable fun _ => 1
  let u : Fin D.numCrossings × Fin 1 × Fin 1 ≃ Fin D.numCrossings :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodUnique (Fin 1) (Fin 1))).trans (Equiv.prodUnique _ _)
  let e := (D.gridEquiv 1).trans u
  refine ⟨hfree.trans (one_mul _), e, fun c => rfl, ?_⟩
  have key : ∀ x, D.isOutgoing (Prod.map e id x) = true →
      Prod.map e id (C.edge x) = D.edge (Prod.map e id x) := by
    intro x hx
    have hy : Prod.map (D.gridEquiv 1) id x = UnorientedDiagram.gridPort (Prod.map e id x) (0 : Fin 1) := by
      simp [UnorientedDiagram.gridPort, Prod.ext_iff, e, u]
      exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    have h := D.edge_gridPort_of_isOutgoing 1 hx 0 x hy
    simp only [UnorientedDiagram.gridPort, Prod.map_apply', id_eq, Prod.ext_iff] at h
    exact Prod.ext (by simpa [e, u, Prod.map] using h.1.1) h.2
  intro x
  cases hx : D.isOutgoing (Prod.map e id x)
  · obtain ⟨z, hz⟩ : ∃ z, Prod.map e id z = D.edge (Prod.map e id x) :=
      ⟨Prod.map e.symm id (D.edge (Prod.map e id x)), by simp [Prod.map]⟩
    have h := key z (by rw [hz, isOutgoing_edge, hx]; rfl)
    rw [hz, D.edge_edge] at h
    have : C.edge z = x := ((e.prodCongr (Equiv.refl (Fin 4))).injective h)
    rw [← this, C.edge_edge, hz, h]
  · exact key x hx

end Canon.LinkDiagram
