import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Flip
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Removal

/-!
# One more edge at a vertex to be removed

When an edge opposite a vertex has a second face that has no corner at the vertex, exchanging it
gives the vertex one more edge and keeps it joined to the points that stay.

## Main results

* `Canon.IdealTriangulation.IsRemovalSite.exists_raise`
* `Canon.IdealTriangulation.IsRemovalSite.exists_raise_of_rim`
-/

noncomputable section

open Set Function

namespace Canon.IdealTriangulation.IsRemovalSite

variable {S : MarkedSurface} {V : Finset S.carrier} {T : IdealTriangulation (S.withMarked V)}
  {M : Finset S.carrier} {v : S.carrier}

/-- Exchanging an edge opposite a corner at the vertex for the one from the vertex to the far
corner of the other face there. -/
theorem exists_raise (h : T.IsRemovalSite M v) {c q : Fin T.numFaces × Fin 3}
    (hc : T.cornerPoint c = v) (hq : T.side q.1 q.2 = T.side c.1 (c.2 + 2))
    (hqv : ∀ n, T.cornerPoint (q.1, n) ≠ v) :
    ∃ T' : IdealTriangulation (S.withMarked V),
      T'.IsRemovalSite M v ∧ (T'.edgesAt v).ncard = (T.edgesAt v).ncard + 1 := by
  have ha : T.side c.1 (c.2 + 2) ∉ T.edgesAt v := side_add_two_notMem_edgesAt h.not_loop hc
  obtain ⟨T', e, he, h0, h1⟩ := T.exists_exchange (p := (c.1, c.2 + 2)) (q := q)
    (fun e => hqv c.2 (by rw [← e]; exact hc)) hq.symm
  have h0' : T'.edge (e (.inr ())) 0 = v := by
    rw [h0, ← hc, cornerPoint, show c.2 + 2 + 2 = c.2 + 1 by rw [add_assoc]; rfl]
  have h1' : T'.edge (e (.inr ())) 1 ≠ v := by
    rw [h1]
    have := hqv (q.2 + 1)
    rwa [cornerPoint, show q.2 + 1 + 1 = q.2 + 2 by rw [add_assoc]; rfl] at this
  refine ⟨T', ⟨h.mem, h.notMem, fun x hx => ?_, ?_⟩, ?_⟩
  · obtain ⟨i | u, rfl⟩ := e.surjective x
    · rw [he] at hx ⊢
      exact h.loop i.1 hx
    · exact absurd (hx.symm.trans h0') h1'
  · obtain ⟨i, hi⟩ := h.adj
    refine ⟨e (.inl ⟨i, fun e' => ha ?_⟩), by rw [he]; exact hi⟩
    rw [show T.side c.1 (c.2 + 2) = i from e'.symm]
    exact hi.imp And.left And.left
  · have key : T'.edgesAt v =
        e '' (Sum.inl '' (Subtype.val ⁻¹' T.edgesAt v) ∪ {.inr ()}) := by
      refine subset_antisymm (fun x hx => ?_) ?_
      · obtain ⟨i | u, rfl⟩ := e.surjective x
        · refine mem_image_of_mem e (.inl ⟨i, ?_, rfl⟩)
          simpa only [edgesAt, mem_preimage, mem_ofPred_eq, he] using hx
        · exact mem_image_of_mem e (.inr rfl)
      · rintro _ ⟨y, ⟨i, hi, rfl⟩ | rfl, rfl⟩
        · simpa only [edgesAt, mem_preimage, mem_ofPred_eq, he] using hi
        · exact .inl h0'
    rw [key, ncard_image_of_injective _ e.injective, union_singleton,
      ncard_insert_of_notMem (by simp) (toFinite _), ncard_image_of_injective _ Sum.inl_injective,
      ← ncard_image_of_injective _ Subtype.val_injective, image_preimage_eq_of_subset]
    intro x hx
    exact ⟨⟨x, fun e => ha (e ▸ hx :)⟩, rfl⟩

/-- An interior edge opposite one corner at the vertex and no other can be exchanged. -/
theorem exists_raise_of_rim (h : T.IsRemovalSite M v) {k : ℕ}
    {c : ℕ → Fin T.numFaces × Fin 3} (hrun : T.IsRunAt v k c) {j : ℕ} (hj : j < k)
    (hI : ¬T.gluing.IsBoundaryEdge (T.side (c j).1 ((c j).2 + 2)))
    (hone : ∀ l < k, T.side (c l).1 ((c l).2 + 2) = T.side (c j).1 ((c j).2 + 2) → l = j) :
    ∃ T' : IdealTriangulation (S.withMarked V),
      T'.IsRemovalSite M v ∧ (T'.edgesAt v).ncard = (T.edgesAt v).ncard + 1 := by
  obtain ⟨d, hd⟩ := T.gluing.exists_nextCorner (k := ((c j).1, (c j).2 + 2)) hI
  refine h.exists_raise (q := (d.1, d.2 + 1)) (hrun.point j hj) hd.1 fun n hn => ?_
  -- a corner at the vertex in that face would have the edge opposite it
  obtain ⟨l, hl, hlc⟩ := hrun.all _ hn
  have hf : (c l).1 = d.1 := (congrArg Prod.fst hlc :)
  have hd1 : T.side d.1 (d.2 + 1) = T.side (c j).1 ((c j).2 + 2) := hd.1
  have hnot : T.side d.1 (d.2 + 1) ∉ T.edgesAt v :=
    hd1 ▸ side_add_two_notMem_edgesAt h.not_loop (hrun.point j hj)
  have hmem := T.side_mem_edgesAt (c l)
  rw [hrun.point l hl, hf] at hmem
  have hcov : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
  rcases hcov (c l).2 (d.2 + 1) with e | e | e
  · exact hnot (e ▸ hmem.1)
  · exact hnot (e ▸ hmem.2)
  · have hlj := hone l hl (by rw [hf, ← e]; exact hd1)
    subst hlj
    exact hd.2 (Prod.ext hf.symm e)

end Canon.IdealTriangulation.IsRemovalSite

end
