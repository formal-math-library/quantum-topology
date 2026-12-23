import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.LiftExtension
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Neighbourhood
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The projection of a cut surface is proper

The interior of the pieces lies over no cut and is dense, so a sequence of points of the pieces
whose images converge accumulates over the limit: the projection is closed with finite fibres.

## Main results

* `Canon.SurfaceGluing.isProperMap_proj`: the projection of all pieces is proper.
-/

noncomputable section

open Set Function Filter
open scoped Manifold Topology

namespace Canon

/-- A marked surface, being compact, is second countable. -/
theorem MarkedSurface.secondCountableTopology_carrier (S : MarkedSurface) :
    SecondCountableTopology S.carrier :=
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier

namespace SurfaceGluing

variable {S : MarkedSurface} (G : SurfaceGluing S)

/-- Interior points of the pieces lie over no cut. -/
lemma proj_mem_offCut_of_isInteriorPoint {k : Fin G.numPieces} {z : (G.piece k).punctured}
    (hz : (𝓡∂ 2).IsInteriorPoint z) : G.proj k z ∈ G.offCut := fun c hc =>
  ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hz
    (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2
      ((G.fibre_cut _ ⟨c, hc⟩).2 ⟨k, z⟩ rfl))

/-- Over a point lie finitely many points of all pieces. -/
lemma finite_fibre_sigma (y : S.punctured) :
    ((fun z : (Σ k, (G.piece k).punctured) => G.proj z.1 z.2) ⁻¹' {y}).Finite :=
  (finite_iUnion fun k => (G.finite_fibre k y).image (Sigma.mk k)).subset
    fun z hz => mem_iUnion.2 ⟨z.1, z.2, hz, rfl⟩

/-- The projection of all pieces maps closed sets to closed sets. -/
theorem isClosedMap_proj : IsClosedMap fun z : (Σ k, (G.piece k).punctured) => G.proj z.1 z.2 := by
  classical
  set q := fun z : (Σ k, (G.piece k).punctured) => G.proj z.1 z.2
  have hqc : Continuous q := continuous_sigma fun k => (G.proj_contMDiff k).continuous
  intro A hA
  refine isClosed_of_closure_subset fun y hy => ?_
  by_contra hyA
  set P := q ⁻¹' {y}
  have hP : P.Finite := G.finite_fibre_sigma y
  have := S.secondCountableTopology_carrier
  have hPA : Disjoint P A := disjoint_left.2 fun z hz hzA => hyA ⟨z, hzA, hz⟩
  -- closed neighbourhood of the fibre off `A`
  have hW : ∃ W, IsOpen W ∧ P ⊆ W ∧ Disjoint (closure W) A := by
    have h : ∀ p ∈ P, ∃ U, IsOpen U ∧ p ∈ U ∧ Disjoint (closure U) A := by
      rintro ⟨k, p⟩ hp
      obtain ⟨V, hV, hVc, hVA⟩ := exists_mem_nhds_isClosed_subset
        ((hA.preimage continuous_sigmaMk).isOpen_compl.mem_nhds
          (show p ∈ (Sigma.mk k ⁻¹' A)ᶜ from disjoint_left.1 hPA hp))
      refine ⟨Sigma.mk k '' interior V, isOpenMap_sigmaMk _ isOpen_interior,
        mem_image_of_mem _ (mem_interior_iff_mem_nhds.2 hV), ?_⟩
      rw [Topology.IsClosedEmbedding.sigmaMk.closure_image_eq]
      refine disjoint_left.2 ?_
      rintro _ ⟨v, hv', rfl⟩ hvA
      exact hVA (closure_minimal interior_subset hVc hv') hvA
    choose! U hUo hpU hUA using h
    refine ⟨⋃ p ∈ P, U p, isOpen_biUnion hUo, fun p hp => mem_biUnion hp (hpU p hp), ?_⟩
    rw [hP.closure_biUnion]
    exact disjoint_iUnion₂_left.2 hUA
  obtain ⟨W, hWo, hPW, hWA⟩ := hW
  -- near `y` the points off the cuts come from `W`
  have hnear : ∀ᶠ w in 𝓝 y, ∀ z, q z = w → w ∈ G.offCut → z ∈ W := by
    by_contra hnot
    obtain ⟨w, hwy, hw⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
    push Not at hw
    choose z hzw hoff hzW using hw
    have hlim : Tendsto (fun n => q (z n)) atTop (𝓝 y) := by simpa only [hzw] using hwy
    have hc : IsClosed (range z) := by
      refine isClosed_of_closure_subset fun v hv => ?_
      have h1 : q v ∈ insert y (range fun n => q (z n)) := by
        refine hlim.isCompact_insert_range.isClosed.closure_subset_iff.2 subset_rfl
          (map_mem_closure hqc hv ?_)
        rintro _ ⟨n, rfl⟩
        exact Or.inr ⟨n, rfl⟩
      rcases h1 with h1 | ⟨n, hn⟩
      · obtain ⟨_, hvW, n, rfl⟩ := mem_closure_iff.1 hv W hWo (hPW h1)
        exact absurd hvW (hzW n)
      · exact ⟨n, G.eq_of_proj_eq hn (show q (z n) ∈ G.offCut from (hzw n).symm ▸ hoff n)⟩
    have hsat : q ⁻¹' (q '' range z) = range z := by
      refine Subset.antisymm ?_ (subset_preimage_image q _)
      rintro v ⟨_, ⟨n, rfl⟩, hv⟩
      exact ⟨n, G.eq_of_proj_eq hv (show q (z n) ∈ G.offCut from (hzw n).symm ▸ hoff n)⟩
    have hcl : IsClosed (q '' range z) := G.isQuotientMap.isClosed_preimage.1 (hsat.symm ▸ hc)
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hcl.mem_of_tendsto hlim
      (Eventually.of_forall fun n => mem_image_of_mem q (mem_range_self n))
    exact hzW n (hPW hn)
  obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 hnear
  obtain ⟨_, hwO, ⟨k, z⟩, hzA, rfl⟩ := mem_closure_iff.1 hy O hOo hyO
  refine disjoint_left.1 hWA ?_ hzA
  have hz : z ∈ closure ((G.proj k ⁻¹' O) ∩ (𝓡∂ 2).interior (G.piece k).punctured) :=
    (hOo.preimage (G.proj_contMDiff k).continuous).inter_closure ⟨hwO, mem_closure_interior z⟩
  refine map_mem_closure continuous_sigmaMk hz fun v hv => ?_
  exact hO _ hv.1 ⟨k, v⟩ rfl (G.proj_mem_offCut_of_isInteriorPoint hv.2)

/-- The projection of all pieces is proper. -/
theorem isProperMap_proj : IsProperMap fun z : (Σ k, (G.piece k).punctured) => G.proj z.1 z.2 := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨continuous_sigma fun k => (G.proj_contMDiff k).continuous, G.isClosedMap_proj, fun y => ?_⟩
  exact (G.finite_fibre_sigma y).isCompact

end SurfaceGluing

end Canon

end
