import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# The interior of a topological manifold is dense

A manifold with non-empty boundary has an interior which is not compact.
-/

noncomputable section

namespace Canon

open Set Topology Filter

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- Every point of a topological manifold with boundary is a limit of interior points. -/
theorem IsTopologicalManifoldWithBoundary.dense_manifoldInterior
    (h : IsTopologicalManifoldWithBoundary n M) : Dense (manifoldInterior n M) := by
  refine fun x => mem_closure_iff.2 fun O hO hxO => ?_
  obtain ⟨e, he⟩ := h.exists_chart x
  obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1
    (e.isOpen_image_of_subset_source (hO.inter e.open_source) inter_subset_right)
  have hx : (e x).val ∈ V := by
    have : e x ∈ Subtype.val ⁻¹' V := hVe ▸ mem_image_of_mem e ⟨hxO, he⟩
    exact this
  let line : ℝ → EuclideanSpace ℝ (Fin n) := fun t => (e x).val + t • EuclideanSpace.single 0 1
  have hline : Tendsto line (𝓝[>] 0) (𝓝 (e x).val) := by
    have hc : Continuous line := by fun_prop
    simpa [line] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, htV, ht⟩ :=
    ((hline.eventually (hV.mem_nhds hx)).and self_mem_nhdsWithin).exists
  have hpos : 0 < (line t) 0 := by simpa [line] using add_pos_of_nonneg_of_pos (e x).2 ht
  let y : EuclideanHalfSpace n := ⟨line t, hpos.le⟩
  have hy : y ∈ e '' (O ∩ e.source) := hVe ▸ htV
  obtain ⟨z, ⟨hzO, hz⟩, hzy⟩ := hy
  exact ⟨z, hzO, (OpenPartialHomeomorph.mem_manifoldInterior_iff e hz).2
    (hzy ▸ mem_manifoldInterior_of_pos hpos)⟩

/-- The interior of a manifold with boundary is compact only if there is no boundary. -/
theorem IsTopologicalManifoldWithBoundary.manifoldInterior_eq_univ_of_isCompact
    (h : IsTopologicalManifoldWithBoundary n M) (hc : IsCompact (manifoldInterior n M)) :
    manifoldInterior n M = univ := by
  have := h.t2Space
  exact hc.isClosed.closure_eq ▸ h.dense_manifoldInterior.closure_eq

end Canon
