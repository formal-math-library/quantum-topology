/-
Completions over oriented manifolds with boundary are oriented.
-/
import Canon.Lemmas.Duality.OrientationPullback
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.CompletionManifold
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.CompletionOrientation
import Canon.Lemmas.TopologicalTheories.CG.CapModel.Orientation
import Canon.Lemmas.TopManifold.OrientationChains

/-!
# Orientations of completions over manifolds with boundary

A totally branched covering of the complement of a proper surface in an oriented four-manifold
with boundary is dense in the interior of its completion and meets the charts at the branch set
in connected sets, so the completion is oriented.

## Main results

* `FarTopology.CG.IsTotallyBranched.nonempty_orientation`: the completion is oriented.
-/

open Set Topology CassonGordon AlgebraicTopology TopManifold

noncomputable section

namespace FarTopology.CG

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {Z : Set X} {E : Type}
  [TopologicalSpace E] {p : E → ↥Zᶜ} {T : E ≃ₜ E} {n : ℕ}

/-- **The completion over an oriented manifold is oriented.** -/
theorem IsTotallyBranched.nonempty_orientation (h : IsTotallyBranched p T) (hp : IsCoveringMap p)
    (hn : 0 < n) (hcard : ∀ y, Nat.card (p ⁻¹' {y}) = n) (hX : IsTopologicalManifold 4 X)
    (hS : IsProperSubmanifold 4 2 Z) (μ : Orientation 4 X) :
    Nonempty (Orientation 4 (Completion p)) := by
  have := hX.t2Space
  have hV := h.isTopologicalManifold hp hn hcard hX hS
  have := hV.t2Space
  obtain ⟨O, hO, -⟩ := μ.exists_isOrientation hX
  let U : Set E := (fun a => (p a : X)) ⁻¹' manifoldInterior 4 X
  have hp' : Continuous fun a => (p a : X) := continuous_subtype_val.comp hp.continuous
  have hU : IsOpen U := hX.isOpen_manifoldInterior.preimage hp'
  have hmem : ∀ a : E, Completion.ofCover (p := p) a ∈ manifoldInterior 4 (Completion p) ↔
      a ∈ U := fun a =>
    have e := h.mem_boundary_iff hp hn hcard hX hS (Completion.ofCover a)
    ⟨fun hv {_} hb => hv (e.2 hb), fun ha {_} hb => ha (e.1 hb)⟩
  let q : C(↥U, ↥(manifoldInterior 4 X)) :=
    ⟨fun a => ⟨p a.1, a.2⟩, (hp'.comp continuous_subtype_val).subtype_mk _⟩
  have hUv : IsLocalHomeomorph (Subtype.val : ↥U → E) :=
    hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hIv : IsLocalHomeomorph (Subtype.val : ↥(manifoldInterior 4 X) → X) :=
    hX.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hq : IsLocalHomeomorph q :=
    IsLocalHomeomorph.of_comp (g := (Subtype.val : ↥(manifoldInterior 4 X) → X)) (f := ⇑q)
      ((isOpenEmbedding_cover hS.2.1 hp).comp hUv) hIv q.continuous
  let j : C(↥U, ↥(manifoldInterior 4 (Completion p))) :=
    ⟨fun a => ⟨Completion.ofCover a.1, (hmem _).2 a.2⟩,
      ((Completion.isOpenEmbedding_ofCover hp.continuous).continuous.comp
        continuous_subtype_val).subtype_mk _⟩
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.of_comp j hV.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
      ((Completion.isOpenEmbedding_ofCover hp.continuous).comp hU.isOpenEmbedding_subtypeVal)
  have hd : DenseRange j := fun u => mem_closure_iff_nhds.2 fun W hW => by
    obtain ⟨W', hW', hW'o, huW'⟩ := mem_nhds_iff.1 hW
    obtain ⟨a, u', hu', ha⟩ := h.denseRange_ofCover.exists_mem_open
      (hV.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.isOpenMap _ hW'o) ⟨u.1, u, huW', rfl⟩
    have haU : a ∈ U := (hmem a).1 (ha ▸ u'.2)
    have he : j ⟨a, haU⟩ = u' := Subtype.ext ha.symm
    exact ⟨_, he ▸ hW' hu', mem_range_self _⟩
  obtain ⟨O', hO', -⟩ := exists_orientation_extension (n := 4) (by norm_num) hj hd (hO.pullback hq)
    fun u hu => by
    have huZ : Completion.proj u.1 ∈ Z := by
      rcases Completion.exists_eq u.1 with ⟨a, ha⟩ | ⟨z, hz⟩
      · exact absurd ⟨⟨a, (hmem a).1 (ha.symm ▸ u.2)⟩, Subtype.ext ha⟩ hu
      · rw [← hz]
        exact z.2
    have hub : Completion.proj u.1 ∉ boundary 4 X :=
      fun hb => u.2 ((h.mem_boundary_iff hp hn hcard hX hS u.1).2 hb)
    obtain ⟨Φ, hx, hΦ⟩ : HasFlatChartAt 4 2 Z (Completion.proj u.1) :=
      (hS.2.2 _ huZ).resolve_right fun hb =>
        hub (hb.mem_boundary)
    obtain ⟨b, Φ', -, hsrc, -, -, hpc⟩ := h.exists_chart hp hn hcard
      (fun b _ hr => ⟨(convex_ball b _).contractibleSpace ⟨b, Metric.mem_ball_self hr⟩,
        Metric.isOpen_ball.locallyPathConnectedSpace⟩)
      planeTubeCoordinates planeTubeCoordinates_mem_coordPlane Φ hx hΦ huZ
    rw [← Completion.eq_ofBranch_of_proj_mem huZ] at hsrc
    refine ⟨Φ'.subtypeRestr (s := ⟨_, hV.isOpen_manifoldInterior⟩) ⟨u⟩, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact hsrc
    · rw [OpenPartialHomeomorph.subtypeRestr_source]
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      convert hpc.isConnected.isPreconnected using 1
      ext v
      constructor
      · rintro ⟨w, ⟨hw, a, ha⟩, rfl⟩
        exact ⟨hw, a.1, congrArg Subtype.val ha⟩
      · rintro ⟨hv, a, rfl⟩
        have hi : Completion.ofCover (p := p) a ∈ manifoldInterior 4 (Completion p) :=
          notMem_boundary_of_mem_source Φ' hv
        exact ⟨⟨_, hi⟩, ⟨hv, ⟨a, (hmem a).1 hi⟩, rfl⟩, rfl⟩
  exact nonempty_orientation_of_isOrientation hV hO'

end FarTopology.CG
