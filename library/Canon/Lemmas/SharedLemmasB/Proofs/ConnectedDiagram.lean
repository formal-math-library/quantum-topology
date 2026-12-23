/-
Connected Jacobi diagrams in the two parts of the library.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.JacobiDiagram
import Canon.Topology.ThreeManifold.HomologySphere.Vogel

/-!
# Connected Jacobi diagrams

A uni-trivalent graph gives a Jacobi diagram without skeleton (`JacobiDiagram.ofGraph`), and one of
the other part of the library (`Jacobi.Diagram.toLegged`).  The two diagrams are connected together.

## Main results

* `SharedLemmasB.isConnected_toLegged_iff`: the comparison.
-/

open Relation

namespace SharedLemmasB

/-- An injective map whose image is closed under a relation keeps chains of related elements. -/
theorem forall_reflTransGen_iff {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} {f : α → β}
    (hf : f.Injective) (h : ∀ a y, s (f a) y ↔ ∃ b, f b = y ∧ r a b) :
    (∀ x ∈ Set.range f, ∀ y ∈ Set.range f, ReflTransGen s x y) ↔ ∀ a b, ReflTransGen r a b := by
  refine ⟨fun hs a b => ?_, fun hr => ?_⟩
  · have key : ∀ y, ReflTransGen s (f a) y → ∃ b, f b = y ∧ ReflTransGen r a b := fun y hy => by
      induction hy with
      | refl => exact ⟨a, rfl, .refl⟩
      | tail _ h' ih =>
        obtain ⟨b, rfl, hb⟩ := ih
        obtain ⟨c, rfl, hc⟩ := (h b _).1 h'
        exact ⟨c, rfl, hb.tail hc⟩
    obtain ⟨b', hb, h'⟩ := key _ (hs _ ⟨a, rfl⟩ _ ⟨b, rfl⟩)
    rwa [hf hb] at h'
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact (hr a b).lift f fun a b hab => (h a _).2 ⟨b, rfl, hab⟩

/-- The diagrams of a uni-trivalent graph in the two parts of the library are connected together. -/
theorem isConnected_toLegged_iff {n m : ℕ} {Y : Type*} (e : Fin m → Y)
    (D : Jacobi.Diagram (Fin n) (Fin m)) :
    D.toLegged.toDiagram.IsConnected ↔ (JacobiDiagram.ofGraph e D).IsConnected := by
  let r : Jacobi.HalfEdge (Fin n) (Fin m) → Jacobi.HalfEdge (Fin n) (Fin m) → Prop := fun a b =>
    D.pair a = b ∨ ∃ v i j, a = .inl (v, i) ∧ b = .inl (v, j)
  have h1 := forall_reflTransGen_iff (r := r) (s := D.toLegged.toDiagram.Adj)
    (endsEquiv D).injective fun a y => by
      rw [Canon.FiniteType.JacobiDiagram.Adj, mate_endsEquiv]
      constructor
      · rintro (h | ⟨w, i, j, h, rfl⟩)
        · exact ⟨_, h, .inl rfl⟩
        · obtain ⟨v, k⟩ | l := a
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inl_injective h)
            exact ⟨.inl (v, j), rfl, .inr ⟨v, k, j, rfl, rfl⟩⟩
          · cases h
      · rintro ⟨b, rfl, h | ⟨v, i, j, rfl, rfl⟩⟩
        · exact .inl (congrArg _ h)
        · exact .inr ⟨Fintype.equivFin _ v, i, j, rfl, rfl⟩
  have h2 := forall_reflTransGen_iff (r := r) (s := fun a b =>
    b = (JacobiDiagram.ofGraph e D).pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k')
      (JacobiDiagram.ofGraphHalfEdge n e).injective fun a y => by
      rw [JacobiDiagram.ofGraph_pair_apply]
      constructor
      · rintro (rfl | ⟨w, i, j, h, rfl⟩)
        · exact ⟨_, rfl, .inl rfl⟩
        · obtain ⟨v, k⟩ | l := a
          · simp only [JacobiDiagram.ofGraphHalfEdge_inl, JacobiDiagram.HalfEdge.inner.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨.inl (v, j), rfl, .inr ⟨v, k, j, rfl, rfl⟩⟩
          · cases h
      · rintro ⟨b, rfl, h | ⟨v, i, j, rfl, rfl⟩⟩
        · exact .inl (congrArg _ h.symm)
        · exact .inr ⟨v, i, j, rfl, rfl⟩
  have h3 : ∀ x, x ∈ (JacobiDiagram.ofGraph e D).ends ↔
      x ∈ Set.range (JacobiDiagram.ofGraphHalfEdge n e) := fun x => JacobiDiagram.mem_ends_ofGraph
  refine and_congr ?_ ?_
  · rw [← (endsEquiv D).nonempty_congr]
    exact ⟨fun ⟨a⟩ => ⟨_, (h3 _).2 ⟨a, rfl⟩⟩, fun ⟨x, hx⟩ => ⟨((h3 x).1 hx).choose⟩⟩
  · simp only [h3]
    rw [h2, ← h1, (endsEquiv D).range_eq_univ]
    simp [Canon.FiniteType.JacobiDiagram.Reach]

end SharedLemmasB
