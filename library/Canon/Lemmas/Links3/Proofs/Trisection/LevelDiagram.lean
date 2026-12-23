import Canon.Lemmas.Manifold3.SmoothHeegaard
import Canon.Trisection.Proofs.DiagramPieces
import Canon.Trisection.Proofs.Standard.Start

/-!
# The diagram of a trisection in the proofs

A trisection diagram is recognised in a manifold by a thickened surface. The proofs name this data
in dimension four, and in dimension three for the first two of the three colours.

## Main results

* `Published3.Links.TrisectionLevel.isDiagramOf_iff`: dimension four.
* `Published3.Links.TrisectionLevel.isLevelConfiguration_iff`: dimension three, where the first two
  colours are a Heegaard diagram.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published3.Links.TrisectionLevel

open HandleCalculus

/-- **Dimension four.** A trisection diagram is one of an oriented four-manifold exactly when some
thickened surface and three pieces of the manifold have the properties of the proofs. -/
theorem isDiagramOf_iff (T : Trisection.Diagram) (X : Manifold.OrientedManifold.{0} (𝓡 4)) :
    Trisection.IsDiagramOf T X ↔ ∃ Φ piece, IsDiagramTube T X Φ piece :=
  ⟨exists_isDiagramTube, fun ⟨Φ, piece, h⟩ => ⟨Φ, piece, h.isOpenEmbedding, h.isLocalDiffeomorph,
    h.preserves, h.iUnion_eq, h.preimage_eq, h.inter_eq,
    fun c => ⟨h.pieceMap c, h.face c, h.disc c⟩⟩⟩

/-- The image of a surface cut along curves, under an injective map. -/
private theorem range_sdiff {S X ι : Type*} {f : S → X} (hf : Function.Injective f)
    (γ : ι → Circle → S) :
    range f \ ⋃ i, range (fun z => f (γ i z)) = f '' (⋃ i, range (γ i))ᶜ := by
  rw [compl_eq_univ_sdiff, image_sdiff hf, image_univ, image_iUnion]
  simp only [← range_comp]
  rfl

/-- A surface cut along curves is connected in one space when it is in another. -/
private theorem isConnected_of_embedding {S X Y ι : Type*} [TopologicalSpace S]
    [TopologicalSpace X] [TopologicalSpace Y] {j : S → X} {s : S → Y} (hj : IsEmbedding j)
    (hs : IsEmbedding s) {γ : ι → Circle → S}
    (h : IsConnected (range j \ ⋃ i, range fun z => j (γ i z))) :
    IsConnected (range s \ ⋃ i, range fun z => s (γ i z)) := by
  rw [range_sdiff hj.injective] at h
  rw [range_sdiff hs.injective]
  exact ⟨h.nonempty.of_image.image s,
    hs.isInducing.isPreconnected_image.2 (hj.isInducing.isPreconnected_image.1 h.isPreconnected)⟩

variable {T : Trisection.Diagram} {Y : Canon.ClosedOrientedManifold 3}
  {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → Y.carrier} {H : Fin 2 → Set Y.carrier}

/-- The curves of the first two colours are a Heegaard diagram on the surface in the
three-manifold. -/
theorem isHeegaardDiagram (h : IsLevelConfiguration T Y c H) :
    Manifold3.IsHeegaardDiagram T.genus (H 0) (H 1) (fun i z => c (T.curve 0 i z, 0))
      fun i z => c (T.curve 1 i z, 0) := by
  obtain ⟨j, H₁, H₂, hj, hr, hd⟩ := T.isTrisectionDiagram 0
  have hs : IsEmbedding fun x => c (x, 0) :=
    h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hsub (γ : Circle → T.surface.carrier) : range (fun z => c (γ z, 0)) ⊆ H 0 ∩ H 1 := by
    rw [h.inter_eq]
    exact range_comp_subset_range γ fun x => c (x, 0)
  have hdisj {γ δ : Circle → T.surface.carrier} (hγ : Disjoint (range (j ∘ γ)) (range (j ∘ δ))) :
      Disjoint (range fun z => c (γ z, 0)) (range fun z => c (δ z, 0)) := by
    rw [range_comp, range_comp, disjoint_image_iff hj.injective] at hγ
    have := (disjoint_image_iff hs.injective).2 hγ
    rwa [← range_comp, ← range_comp] at this
  have hconn {γ : Fin T.genus → Circle → T.surface.carrier}
      (hγ : IsConnected ((H₁ ∩ H₂) \ ⋃ i, range (j ∘ γ i))) :
      IsConnected ((H 0 ∩ H 1) \ ⋃ i, range fun z => c (γ i z, 0)) := by
    rw [h.inter_eq]
    exact isConnected_of_embedding hj hs (hr ▸ hγ)
  have hemb (a : Fin 3) (i : Fin T.genus) : IsEmbedding fun z => c (T.curve a i z, 0) :=
    hs.comp (T.isSmoothEmbedding a i).isEmbedding
  refine ⟨h.isSmoothHeegaardSplitting.symm.isHeegaardSplitting, hemb 0, hemb 1,
    fun i => hsub _, fun i => hsub _, fun i i' hi => hdisj (hd.lower_disjoint hi),
    fun i i' hi => hdisj (hd.upper_disjoint hi), fun i => ?_, fun i => ?_,
    hconn hd.lower_connected, hconn hd.upper_connected⟩
  · obtain ⟨F, hF, hFH, hFS, hFc⟩ := h.exists_disc 0 i
    refine ⟨F, hF, hFH, fun z => ?_, hFc⟩
    rw [← hFS, ← h.inter_eq, mem_inter_iff, and_iff_right (hFH (mem_range_self z))]
  · obtain ⟨F, hF, hFH, hFS, hFc⟩ := h.exists_disc 1 i
    refine ⟨F, hF, hFH, fun z => ?_, hFc⟩
    rw [← hFS, ← h.inter_eq, mem_inter_iff, and_iff_left (hFH (mem_range_self z))]

/-- **Dimension three.** A thickened surface in a closed oriented three-manifold realises the first
two colours of a trisection diagram, in the sense of the proofs, exactly when it is smooth and
positive between two smooth handlebodies, in the boundary of the first piece, and the curves of the
two colours form a Heegaard diagram there. -/
theorem isLevelConfiguration_iff : IsLevelConfiguration T Y c H ↔
    (Nonempty (Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (PieceSplitting.boundary (T.k 0)).carrier) ∧
      IsOpenEmbedding c ∧ IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ c ∧
      (T.surface.orientation.prod (Manifold.Orientation.euclidean 1)).Preserves
        (Manifold.Orientation.ofOther Y.orientation) c ∧
      H 0 ∩ H 1 = range (fun x => c (x, 0)) ∧
      (∀ x w, c (x, w) ∈ H 0 ↔ 0 ≤ w 0) ∧ (∀ x w, c (x, w) ∈ H 1 ↔ w 0 ≤ 0) ∧
      ∀ a, Manifold3.IsSmoothHandlebody T.genus (H a)) ∧
    Manifold3.IsHeegaardDiagram T.genus (H 0) (H 1) (fun i z => c (T.curve 0 i z, 0))
      fun i z => c (T.curve 1 i z, 0) := by
  refine ⟨fun h => ⟨⟨h.nonempty_diffeomorph, h.isOpenEmbedding, h.isLocalDiffeomorph, h.preserves,
    h.inter_eq, h.mem_zero_iff, h.mem_one_iff, h.isSmoothHandlebody⟩, isHeegaardDiagram h⟩, ?_⟩
  rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hd⟩
  refine ⟨h1, h2, h3, h4, hd.isHeegaardSplitting.union_eq_univ, h5, h6, h7, h8, fun a i => ?_⟩
  fin_cases a
  · obtain ⟨F, hF, hFH, hFS, hFc⟩ := hd.lower_bounds i
    refine ⟨F, hF, hFH, fun z => ?_, hFc⟩
    rw [← hFS, ← h5, mem_inter_iff, and_iff_right (hFH (mem_range_self z))]
  · obtain ⟨F, hF, hFH, hFS, hFc⟩ := hd.upper_bounds i
    refine ⟨F, hF, hFH, fun z => ?_, hFc⟩
    rw [← hFS, ← h5, mem_inter_iff, and_iff_left (hFH (mem_range_self z))]

end Published3.Links.TrisectionLevel
