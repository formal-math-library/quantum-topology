import Canon.Bridge.Proofs.NormalSurface.Coordinates

/-!
# How an elementary disc meets the faces of its tetrahedron

An elementary disc meets an edge of its tetrahedron in one point if its type separates the ends of
the edge, and else in none; it meets every face in a connected set; and it separates the vertices
on its two sides.

## Main results

* `Published3.Links.PatternCoordinates.Disc.edge`, `Disc.isPreconnected_inter` and `Disc.separates`
-/

open Set AbstractSimplicialComplex NormalSurface

namespace Published3.Links.PatternCoordinates

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
  {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {k : Fin 7} {δ : Set X}

/-- An elementary disc meets an edge exactly when its type separates the ends of the edge, and then
in one point. -/
theorem Disc.edge (h : T.IsElementaryDisc s k δ) {u v : Fin T.numVertices} (hu : u ∈ s.1)
    (hv : v ∈ s.1) (huv : u ≠ v) :
    ((δ ∩ T.simplex {u, v}).Nonempty ↔ ¬ (u ∈ discCut s.1 k ↔ v ∈ discCut s.1 k)) ∧
      (δ ∩ T.simplex {u, v}).Subsingleton := by
  obtain ⟨φ, c, -, hinj, hface, hneg, hpos, hδ⟩ := h
  replace hδ : δ = T.toHomeomorph '' (Subtype.val ⁻¹' (φ '' flatSection s.1 c)) := hδ
  have hsuv : ({u, v} : Finset (Fin T.numVertices)) ⊆ s.1 := by
    simp [Finset.insert_subset_iff, hu, hv]
  have hsign : ∀ w ∈ s.1, (w ∈ discCut s.1 k → c w < 0) ∧ (w ∉ discCut s.1 k → 0 < c w) :=
    fun w hw => ⟨hneg w, fun hn => hpos w (Finset.mem_sdiff.2 ⟨hw, hn⟩)⟩
  have hne : ∀ w ∈ s.1, c w ≠ 0 := fun w hw => by
    by_cases hd : w ∈ discCut s.1 k
    exacts [((hsign w hw).1 hd).ne, ((hsign w hw).2 hd).ne']
  have hsub : φ '' flatSection s.1 c ∩ closedFace {u, v} ⊆ T.complex.stdRealization := fun x hx =>
    closedFace_subset_realization _ s.2.1 (closedFace_mono hsuv hx.2)
  rw [hδ, image_preimage_inter_simplex]
  constructor
  · refine (image_preimage_nonempty_iff T hsub).trans ((image_flatSection_inter_pair_nonempty_iff hu
      hv huv hinj (hface _ hsuv) (hne u hu) (hne v hv)).trans ?_)
    obtain ⟨hu₁, hu₂⟩ := hsign u hu
    obtain ⟨hv₁, hv₂⟩ := hsign v hv
    by_cases hud : u ∈ discCut s.1 k <;> by_cases hvd : v ∈ discCut s.1 k <;>
      simp only [hud, hvd, not_true, iff_true, iff_false, not_false_iff]
    · exact (mul_pos_of_neg_of_neg (hu₁ hud) (hv₁ hvd)).not_gt
    · exact mul_neg_of_neg_of_pos (hu₁ hud) (hv₂ hvd)
    · exact mul_neg_of_pos_of_neg (hu₂ hud) (hv₁ hvd)
    · exact (mul_pos (hu₂ hud) (hv₂ hvd)).not_gt
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact congrArg _ (Subtype.ext (image_flatSection_inter_pair_subsingleton hu hv huv hinj
      (hface _ hsuv) (hne u hu) hp hq))

/-- An elementary disc meets every face of its tetrahedron in a connected set. -/
theorem Disc.isPreconnected_inter (h : T.IsElementaryDisc s k δ) {t : Finset (Fin T.numVertices)}
    (ht : t ⊆ s.1) : IsPreconnected (δ ∩ T.simplex t) := by
  obtain ⟨φ, c, hφ, hinj, hface, -, -, hδ⟩ := h
  replace hδ : δ = T.toHomeomorph '' (Subtype.val ⁻¹' (φ '' flatSection s.1 c)) := hδ
  rw [hδ, image_preimage_inter_simplex, image_flatSection_inter_closedFace ht hinj (hface t ht)]
  refine isPreconnected_image_preimage T ?_ ((convex_flatSection t c).isPreconnected.image _
    (hφ.mono fun x hx => closedFace_mono ht hx.1))
  rintro _ ⟨x, hx, rfl⟩
  exact closedFace_subset_realization _ s.2.1 (closedFace_mono ht
    ((hface t ht).subset (mem_image_of_mem φ hx.1)))

/-- An elementary disc separates the vertices on its marked side from the others. -/
theorem Disc.separates (h : T.IsElementaryDisc s k δ) {u v : Fin T.numVertices}
    (hu : u ∈ discCut s.1 k) (hv : v ∈ s.1 \ discCut s.1 k) {G : Set X} (hG : IsPreconnected G)
    (hGs : G ⊆ T.simplex s.1) (hGu : (G ∩ T.simplex {u}).Nonempty)
    (hGv : (G ∩ T.simplex {v}).Nonempty) : (G ∩ δ).Nonempty := by
  obtain ⟨φ, c, hφ, hinj, hface, hneg, hpos, rfl⟩ := h
  have hus : ({u} : Finset (Fin T.numVertices)) ⊆ s.1 := by
    simpa using discCut_subset _ _ hu
  have hvs : ({v} : Finset (Fin T.numVertices)) ⊆ s.1 := by
    simpa using (Finset.mem_sdiff.1 hv).1
  set G' : Set (Fin T.numVertices → ℝ) := (fun x => (T.toHomeomorph.symm x).1) '' G with hG'
  have hback : ∀ {t : Finset (Fin T.numVertices)} {x : X}, x ∈ T.simplex t →
      (T.toHomeomorph.symm x).1 ∈ closedFace t := by
    rintro t _ ⟨p, hp, rfl⟩
    rwa [Homeomorph.symm_apply_apply]
  have key := inter_image_flatSection_nonempty hφ hinj hface hus hvs (by simpa using hneg u hu)
    (by simpa using hpos v hv) (G := G') (hG.image _
      (continuous_subtype_val.comp T.toHomeomorph.symm.continuous).continuousOn)
    (by rintro _ ⟨x, hx, rfl⟩; exact hback (hGs hx))
    (by obtain ⟨x, hx, hxu⟩ := hGu; exact ⟨_, ⟨x, hx, rfl⟩, hback hxu⟩)
    (by obtain ⟨x, hx, hxv⟩ := hGv; exact ⟨_, ⟨x, hx, rfl⟩, hback hxv⟩)
  obtain ⟨_, ⟨x, hx, rfl⟩, hxδ⟩ := key
  exact ⟨x, hx, T.toHomeomorph.symm x, hxδ, T.toHomeomorph.apply_symm_apply x⟩

end Published3.Links.PatternCoordinates
