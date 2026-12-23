/-
Trivalent graphs in the disc are drawn by layers.
-/
import Canon.Lemmas.Skein.Spider.A2.DiskGraph
import Canon.Lemmas.Skein.Spider.Drawing.DiscIsotopy
import Canon.Lemmas.Skein.Spider.Drawing.Edges
import Canon.Lemmas.Skein.Spider.PlaneGraph.Arcs
import Canon.Lemmas.Skein.Spider.StarGraph.Drawn
import Canon.Lemmas.Skein.Spider.StarGraph.Legs

/-!
# Trivalent graphs in the disc are drawn by layers

## Main results

* `Kuperberg.IsTrivalentDiskGraph.exists_layers`
-/

open Set Metric Topology Skein Skein.PlanarWebSignature Skein.WebDrawing

namespace Kuperberg

/-- **Layers of a trivalent graph.** The closed disc less a point of the rim is a half plane. A
trivalent graph in the disc is isotopic to the drawing of a layered web in the half plane. -/
theorem IsTrivalentDiskGraph.exists_layers {G : Set ℂ} (hG : IsTrivalentDiskGraph G)
    {φ : OpenPartialHomeomorph ℂ ℂ} {p : ℂ} {n : ℕ} (hs : {z | z.im ≤ 0} ⊆ φ.source) (hp : ‖p‖ = 1)
    (hi : φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p})
    (hr : ∀ z, z.im ≤ 0 → (‖φ z‖ = 1 ↔ z.im = 0)) (hpG : p ∉ G)
    (hE : ∀ x, ‖x‖ = 1 → (x ∈ G ↔ ∃ k < n, φ (k : ℕ) = x)) :
    ∃ d : plainSignature.Web [] (List.replicate n ()), (numbers d).IsTrivalent ∧
      IsIsotopicRelBoundary G (φ '' drawing d.1) := by
  have hc := hG.isCompact
  have hm : ∀ x ∈ G, x ∈ φ.target ∧ (φ.symm x).im ≤ 0 ∧ φ (φ.symm x) = x := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hi.ge ⟨hG.1 hx, fun h => hpG (h ▸ hx)⟩
    rw [φ.left_inv (hs hz)]
    exact ⟨φ.map_source (hs hz), hz, rfl⟩
  have hcont : ContinuousOn φ.symm G := φ.symm.continuousOn.mono fun x hx => (hm x hx).1
  have hinj : InjOn φ.symm G := φ.symm.injOn.mono fun x hx => (hm x hx).1
  have hn : ∀ x ∈ G, ‖x‖ = 1 ↔ (φ.symm x).im = 0 := fun x hx => by
    rw [← hr _ (hm x hx).2.1, (hm x hx).2.2]
  set G₀ := φ.symm '' G with hG₀
  have hφG : φ '' G₀ = G := by
    rw [hG₀, ← image_comp]
    exact (image_congr fun x hx => (hm x hx).2.2).trans (image_id' _)
  have h0 : G₀ ⊆ {z | z.im ≤ 0} := image_subset_iff.2 fun x hx => (hm x hx).2.1
  have hc₀ : IsCompact G₀ := hc.image_of_continuousOn hcont
  let V : Set ℂ := {z | ∃ γ : Fin 3 → ℝ → ℂ, IsStar G₀ z γ}
  have hst : ∀ z ∈ G₀, ∃ (m : ℕ) (γ : Fin m → ℝ → ℂ), (z ∉ V → z.im < 0 → m = 2) ∧
      (z.im = 0 → m = 1) ∧ IsStar G₀ z γ := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, γ, h₁, h₂, h⟩ := hG.exists_isStar hx
    refine ⟨m, _, fun hV h0 => h₁ (fun hv => hV ?_) ?_, fun h0 => h₂ ((hn x hx).2 h0),
      h.image hc hcont hinj⟩
    · obtain ⟨δ, hδ⟩ := exists_isStar_of_mem_vertices hv
      exact ⟨_, hδ.image hc hcont hinj⟩
    · exact (mem_closedBall_zero_iff.1 (hG.1 hx)).lt_of_ne fun h => h0.ne ((hn x hx).1 h)
  have hV0 : ∀ z ∈ V, z.im < 0 := fun z ⟨γ, hγ⟩ => (h0 hγ.mem).lt_of_ne fun h => by
    obtain ⟨m, δ, -, hm, hδ⟩ := hst z hγ.mem
    exact absurd ((hγ.card_eq hδ).trans (hm h)) (by norm_num)
  have hend : ∀ z : ℂ, z.im = 0 → (z ∈ G₀ ↔ ∃ k < n, z = (k : ℕ)) := fun z hz => by
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨k, hk, rfl⟩ := (hE x ((hn x hx).2 hz)).1 hx
      exact ⟨k, hk, φ.left_inv (hs (by simp))⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨φ k, (hE _ ((hr k (by simp)).2 (by simp))).2 ⟨k, hk, rfl⟩, φ.left_inv (hs (by simp))⟩
  obtain ⟨Λ, _, a, c, f, h, hU⟩ := exists_isStarGraph (V := V) (n := n) hc₀ h0
    (fun z hz => hz.choose_spec.mem) (finite_setOf_isStar hc₀ (fun z hz => (hst z hz).imp
      fun _ h => h.imp fun _ h => h.2.2) (by norm_num)) hV0 hend fun z hz => (hst z hz).imp
        fun _ h => h.imp fun _ ⟨h₁, h₂, h⟩ => ⟨h₁, h₂, fun i => ⟨h.continuousOn i, h.injOn i,
          h.zero i, h.mapsTo i⟩, fun _ _ => h.inter_subset, h.mem_nhdsWithin⟩
  obtain ⟨d, hd, ψ, hψ, hψG, hψV⟩ :=
    IsStarGraph.isDrawn (s := List.replicate n ()) (by simpa using h)
  rw [hU] at hψG
  refine ⟨⟨d, hd⟩, fun j hj => ?_, ?_⟩
  · have hx : d[j]? = some d[j] := List.getElem?_eq_getElem hj
    generalize d[j] = x at hx
    obtain ⟨l, q, r⟩ := x
    have hl : (numbers ⟨d, hd⟩).lower j = q.dom.length := by simp [numbers, hx]
    have hu : (numbers ⟨d, hd⟩).upper j = q.cod.length := by simp [numbers, hx]
    rcases q with e | e | k
    · exact .inl ⟨hl, hu⟩
    · exact .inr (.inl ⟨hl, hu⟩)
    · refine .inr (.inr ⟨hl, ?_⟩)
      have hp : (numbers ⟨d, hd⟩).point j ∈ nodes d :=
        (mem_nodes_iff ⟨d, hd⟩).2 ⟨j, _, k, hx, rfl, rfl⟩
      obtain ⟨δ, hδ⟩ := Numbers.exists_isStar_point hj hl
      rw [← hψV] at hp
      obtain ⟨z, ⟨γ', hγ'⟩, hz⟩ := hp
      have h₁ := hγ'.image hc₀ ψ.continuous.continuousOn ψ.injective.injOn
      rw [hψG, hz, drawing_eq ⟨d, hd⟩] at h₁
      exact hδ.card_eq h₁
  · rw [← hφG, isIsotopicRelBoundary_image_iff hs hp hi hr h0 fun z => im_nonpos_of_mem_drawing]
    exact ⟨ψ, hψ, hψG⟩

end Kuperberg
