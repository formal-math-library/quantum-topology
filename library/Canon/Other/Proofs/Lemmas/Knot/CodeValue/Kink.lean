import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Erased
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.SlotVertex

/-!
# The value under the first move

Closing the loop of a kink leaves one strand, which may be deleted.
-/

namespace Canon

open SlicedTangle CodeValue

namespace LinkDiagram

variable {D D' : LinkDiagram} {κ : Type} [D.Colouring κ] [D'.Colouring κ] {w w' : Word κ}
  {c : Fin D.numCrossings} {s : Fin 4} {e : Fin D'.numCrossings → Fin D.numCrossings}

/-- Planar codes on the two sides of a first move that keeps the colours have isotopic values. -/
theorem HasValue.kink (hP : D.IsPlanar) (hP' : D'.IsPlanar) (hk : D.IsKink c s)
    (hD : D.IsColouredErasure {c} D' e) (hw : D.HasValue w) (hw' : D'.HasValue w') :
    PlainIsotopic [] [] w w' := by
  have he := hD.isErasure
  have j : ∀ j : Fin 4, j + 2 + 3 = j + 1 ∧ j + 2 + 2 = j ∧ j + 2 + 1 = j + 3 ∧ j + 1 + 2 = j + 3 ∧
      j + 3 + 2 = j + 1 := by decide
  obtain ⟨j₁, j₂, j₃, j₄, j₅⟩ := j s
  have cases4 : ∀ i t : Fin 4, t = i ∨ t = i + 1 ∨ t = i + 2 ∨ t = i + 3 := by decide
  have ne4 : ∀ i : Fin 4,
      i + 2 ≠ i ∧ i + 2 ≠ i + 1 ∧ i + 3 ≠ i ∧ i + 3 ≠ i + 1 ∧ i + 2 ≠ i + 3 := by
    decide
  obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := ne4 s
  have hk' : D.edge (c, s + 1) = (c, s) :=
    (congrArg D.edge (show D.edge (c, s) = (c, s + 1) from hk)).symm.trans (D.edge_edge _)
  -- the vertex at the kink, closed, is a strand
  have hmid : D.slotEnd (c, s + 2) = D.slotEnd (c, s + 1) := by
    rw [D.slotEnd_opposite, ← hk', D.slotEnd_edge, TangleEnd.flip_flip]
  have hsl : (D.slotVertex c (s + 2)).slots =
      [(c, s + 2)] ++ (c, s + 1) :: D.codeEdges.partner (c, s + 1) :: [(c, s + 3)] := by
    simp only [slotVertex, codeEdges, j₁, j₂, j₃, hk']
    rfl
  have hends : D.slotEnd (c, s + 3) = (D.slotEnd (c, s + 2)).flip := by
    rw [hmid, ← D.slotEnd_opposite, j₄]
  have i : ((D.slotVertex c (s + 2)).close [(c, s + 2)] (c, s + 1)
      (D.codeEdges.partner (c, s + 1)) [(c, s + 3)] hsl (D.codeEdges.flip _)).cls =
      (Vertex.strand (c, s + 2) (c, s + 3) hends).cls := by
    refine Vertex.Iso.cls_eq ⟨rfl, ?_⟩
    have := plainIsotopic_curlWord (D.slotEnd (c, s + 2)) (((s + 2 : Fin 4) : ℕ) % 2 == 0)
    simpa [Vertex.close, slotVertex, slotWord, j₁, hends, hmid, Vertex.strand] using this
  have hG := codeState_isGood hP
  have hcs : D.codeState = (D.slotVertex c (s + 2)).cls ::ₘ D.restState {c} := by
    rw [D.codeState_eq {c}, ← D.cls_crossingVertex]
    simp
  have hc : Contract D.codeEdges (c, s + 1) D.codeState
      ((Vertex.strand (c, s + 2) (c, s + 3) hends).cls ::ₘ D.restState {c}) := by
    rw [hcs, ← i]
    exact .close _ _ _ hsl _
  have hT := hG.of_contract hc
  obtain ⟨w₁, hw₁⟩ := hT.exists_value
  -- deleting the strand
  have hn := hT.nodup
  rw [stateSlots_cons, Multiset.nodup_add] at hn
  have hmem : ∀ t : Fin 4, (c, t) ∉ stateSlots (D.restState {c}) := fun t ht =>
    D.fst_notMem_of_mem_restState _ ht (Finset.mem_singleton_self c)
  have hd := Value.delete_strand hends hn.2.1 (hmem _) (hmem _) hw₁
  have hu : ∀ t, D.codeEdges.partner (c, t) = (c, s) → (c, t) = (c, s + 1) := fun t ht => by
    rw [← (show D.edge (D.edge (c, t)) = (c, t) from D.edge_edge _)]
    exact (congrArg D.edge ht).trans hk
  have hedge : ∀ z, D.throughSetoid {c} z (D.edge z) := fun z => .rel _ _ (Or.inl rfl)
  have hpass : ∀ t, D.throughSetoid {c} (c, t) (c, t + 2) := fun t =>
    .rel _ _ (Or.inr (by simp [UnorientedDiagram.passThrough, UnorientedDiagram.opposite]))
  have h₂₀ : D.throughSetoid {c} (c, s + 2) (c, s) :=
    Setoid.symm' _ (hpass s)
  have h₂₁ : D.throughSetoid {c} (c, s + 2) (c, s + 1) :=
    Setoid.trans' _ h₂₀ ((show D.edge (c, s) = (c, s + 1) from hk) ▸ hedge (c, s))
  have h₂₃ : D.throughSetoid {c} (c, s + 2) (c, s + 3) :=
    Setoid.trans' _ h₂₁ (j₄ ▸ hpass (s + 1))
  have hclass : ∀ x, x.1 ∈ ({c} : Finset _) → D.throughSetoid {c} x (c, s + 2) := by
    rintro ⟨d, t⟩ hd
    obtain rfl : d = c := Finset.mem_singleton.1 hd
    rcases cases4 s t with h | h | h | h <;> subst t
    exacts [Setoid.symm' _ h₂₀, Setoid.symm' _ h₂₁, Setoid.refl' _ _, Setoid.symm' _ h₂₃]
  refine (hw.unique hP (.step _ hc hw₁)).trans (HasValue.unique hP' ?_ hw')
  have hG' : ∀ z, D.throughSetoid {c} z
      ((D.codeEdges.bypass (c, s + 2) (c, s + 3) hends).partner z) :=
    Edges.bypass_rel _ hends _ hedge h₂₃
  have hS : ∀ z, z.1 ∈ ({c} : Finset _) →
      ((D.codeEdges.bypass (c, s + 2) (c, s + 3) hends).partner z).1 ∈ ({c} : Finset _) := by
    rintro ⟨d, t⟩ hd
    obtain rfl : d = c := Finset.mem_singleton.1 hd
    rw [Finset.mem_singleton]
    rcases cases4 s t with h | h | h | h <;> subst t
    · rw [Edges.bypass_apply _ hends (by simp [n₁.symm]) (by simp [n₃.symm])]
      simp [codeEdges, show D.edge (d, s) = (d, s + 1) from hk, n₂.symm, n₄.symm]
    · rw [Edges.bypass_apply _ hends (by simp [n₂.symm]) (by simp [n₄.symm])]
      simp [codeEdges, hk', n₁.symm, n₃.symm]
    · rw [Edges.bypass_left]
    · exact congrArg Prod.fst ((congrArg _ (Edges.bypass_left _ hends).symm).trans
        (Edges.partner_partner _ _))
  by_cases hloop : D.codeEdges.partner (c, s + 2) = (c, s + 3)
  · rw [if_pos hloop, D.cls_loop hends] at hd
    have hlost : D.lostColours {c} e = {D.colour (c, s + 2)} := by
      refine lostColours_eq_singleton he
        (he.notMem_class_of_closed (·.1 = c) (fun x hx => Finset.mem_singleton.2 hx) ?_
          (fun x hx => hx) rfl) fun x hx => Or.inl (hclass x hx)
      rintro ⟨d, t⟩ (rfl : d = c)
      rcases cases4 s t with h | h | h | h <;> subst t
      · rw [show D.edge (d, s) = (d, s + 1) from hk]
      · rw [hk']
      · rw [show D.edge (d, s + 2) = (d, s + 3) from hloop]
      · rw [← show D.edge (d, s + 2) = (d, s + 3) from hloop, D.edge_edge]
    refine HasValue.of_erasure hD hG' hS ?_
    rw [hlost, Multiset.map_singleton, add_comm (D.restState _), Multiset.singleton_add]
    exact hd
  · rw [if_neg hloop] at hd
    have hlost : D.lostColours {c} e = 0 := by
      refine lostColours_eq_zero he fun x hx => ?_
      have hout : (D.edge (c, s + 2)).1 ∉ ({c} : Finset _) := fun hm => by
        obtain ⟨t, ht⟩ : ∃ t, D.edge (c, s + 2) = (c, t) :=
          ⟨_, Prod.ext (Finset.mem_singleton.1 hm) rfl⟩
        rcases cases4 s t with h | h | h | h <;> subst t
        · exact n₂ (Prod.mk.inj (hu _ ht)).2
        · have := congrArg D.edge ht
          rw [D.edge_edge, hk'] at this
          exact n₁ (Prod.mk.inj this).2
        · exact D.edge_ne _ ht
        · exact hloop ht
      obtain ⟨y, hy⟩ := (he.mem_range_map _).2 hout
      exact ⟨y, hy ▸ Setoid.trans' _ (hclass x hx) (hedge _)⟩
    refine HasValue.of_erasure hD hG' hS ?_
    rw [hlost, Multiset.map_zero, add_zero]
    exact hd

end LinkDiagram

end Canon
