import Canon.Other.Proofs.Knot.Tangle.ArcDiagramAction
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NestedGluing

/-!
# Filling with diagrams whose ends lead to slots

If every end of every diagram put into the holes of an arc diagram leads to a slot of one of its
crossings, the filled diagram joins these slots as the arcs join the holes, and no curve closes up.
-/

namespace Canon.ArcCode

open Function Sum

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l)
  (T : ∀ i, UnorientedVirtualTangleDiagram (k i))
  (σ : ∀ i, Fin (k i) → Fin (T i).numCrossings × Fin 4)

/-- A marked point of the arc diagram as the slot behind it, or as the point of the rim. -/
def slotPlace : Point k l → Remaining l fun i => Fin (T i).numCrossings × Fin 4 :=
  Sum.map (fun y => ⟨y.1, σ y.1 y.2⟩) id

variable {σ} (hσ : ∀ i j, (T i).edge (inr j) = inl (σ i j))

include hσ in
/-- The filled diagram joins the slots behind the ends as the arcs join the holes. -/
theorem fillEdge_slotPlace (x : Point k l) :
    D.fillEdge T (fillPlaceEquiv _ l (slotPlace T σ x)) =
      fillPlaceEquiv _ l (slotPlace T σ (D.arc x)) := by
  have he := fun i => (T i).edge_edge
  have hto : ∀ z, D.glueSetoid (fun i => (T i).edge)
      (remainingIncl k (slotPlace T σ z)) (inr z) := by
    rintro (⟨i, j⟩ | o)
    · refine .trans _ _ _ (.rel _ (inl ⟨i, inr j⟩) (.inl ?_)) (.rel _ _ (.inr rfl))
      simp [glueArc, remainingIncl, slotPlace, ← hσ i j, he]
    · exact .refl _
  have hinj : ∀ y z : Point k l, slotPlace T σ y = slotPlace T σ z → y = z := by
    rintro (⟨i, j⟩ | o) (⟨i', j'⟩ | o') h <;> simp [slotPlace] at h
    · obtain ⟨rfl, h⟩ := h
      obtain rfl : j = j' := inr_injective ((T i).edge.injective
        ((hσ i j).trans ((congrArg inl (eq_of_heq h)).trans (hσ i j').symm)))
      rfl
    · rw [h]
  rw [fillEdge_apply]
  refine congrArg _ ((D.pathPartner_eq_iff he fun i => (T i).edge_ne).2 ?_)
  refine ⟨fun h => D.arc_ne x (hinj _ _ h).symm, (D.mem_glueClass_iff he).2 ?_⟩
  exact .trans _ _ _ (hto x) (.trans _ _ _ (.rel _ (inr (D.arc x)) (.inl rfl))
    (.symm _ _ (hto (D.arc x))))

include hσ in
/-- No curve closes up. -/
theorem card_loops_eq_zero_of_slots : (D.loops fun i => (T i).edge).card = 0 := by
  have he := fun i => (T i).edge_edge
  rw [Finset.card_eq_zero]
  refine Finset.eq_empty_of_forall_notMem fun S hS => ?_
  simp only [loops, Finset.mem_filter, Finset.mem_image] at hS
  obtain ⟨⟨x, -, rfl⟩, hfree⟩ := hS
  suffices ∃ a, D.glueSetoid (fun i => (T i).edge) x (remainingIncl k a) from
    this.elim fun a ha => hfree a ((D.mem_glueClass_iff he).2 ha)
  rcases x with ⟨i, a | j⟩ | ⟨i, j⟩ | o
  · exact ⟨inl ⟨i, a⟩, .refl _⟩
  · exact ⟨inl ⟨i, σ i j⟩, .rel _ _ (.inl (by simp [glueArc, remainingIncl, hσ]))⟩
  · exact ⟨inl ⟨i, σ i j⟩, .trans _ (inl ⟨i, inr j⟩) _ (.rel _ _ (.inr rfl))
      (.rel _ _ (.inl (by simp [glueArc, remainingIncl, hσ])))⟩
  · exact ⟨inr o, .refl _⟩

end Canon.ArcCode
