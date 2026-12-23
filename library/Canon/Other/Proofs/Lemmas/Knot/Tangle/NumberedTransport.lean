import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedReversal

/-!
# Numbered diagrams of isotopic framed links

An isotopy of framed links that names the components of the second by those of the first turns a
numbered diagram of the first into one of the second, the numbers renamed.

## Main result

* `Canon.SlicedTangle.IsNumberedDiagram.colourStrands_of_isIsotopicVia`
-/

noncomputable section

namespace Canon.SlicedTangle

/-- A numbered diagram with the numbers renamed along an isotopy is a numbered diagram of the
isotopic framed link. -/
theorem IsNumberedDiagram.colourStrands_of_isIsotopicVia {G F : SpatialFramedLink}
    {d : SlicedTangle (Fin G.numComponents) (NoCoupon (Fin G.numComponents)) [] []}
    (h : d.IsNumberedDiagram) {σ : Fin G.numComponents ≃ Fin F.numComponents}
    (hσ : G.IsIsotopicVia F σ) :
    IsNumberedDiagram (F := F)
      (d.colourStrands σ : SlicedTangle _ (NoCoupon (Fin F.numComponents)) [] []) := by
  obtain ⟨L, hgen, strand, e, hvia, hiso, hlab, hocc⟩ := h
  rw [colourStrands_eq_redirect]
  obtain ⟨E, hE, hfree, hsign, hedge⟩ := linkDiagram_redirect σ (fun _ => false) d
    (fun c => e (strand (c, true)).1) (fun c => e (strand (c, false)).1) hlab
  let V := (hvia.visits hgen).renumber
    (D' := (d.redirect σ fun _ => false).linkDiagram) E hfree
    (fun c => by simpa using hsign c) fun x => by simpa [Prod.map] using (hedge x).symm
  refine ⟨L, hgen, V.strand, e.trans σ, V.isProjectionVia, hiso.trans hσ, fun c => ?_,
    fun i => ?_⟩
  · obtain ⟨c, rfl⟩ := E.surjective c
    rw [crossingLabels_redirect, List.getElem?_map, hE, hlab]
    simp [V, LinkDiagram.Visits.renumber, LinkDiagram.IsProjectionVia.visits]
  · obtain ⟨x, hx, a, ha, hai⟩ := hocc (σ.symm i)
    have := List.mem_map_of_mem (f := redirectEnd σ fun _ => false) ha
    rw [List.map_append, ← Slice.src_redirect, ← Slice.tgt_redirect] at this
    exact ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, _, this, by simp [redirectEnd, hai]⟩

end Canon.SlicedTangle
