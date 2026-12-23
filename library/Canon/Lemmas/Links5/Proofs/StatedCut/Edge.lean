/-
A surface which is cut along one arc into one piece is this piece with two edges glued.
-/
import Canon.Lemmas.Links5.Proofs.StatedCut.Union
import Canon.Lemmas.Links5.Proofs.StatedTangle.Reduced
import Canon.Surface.EdgeGluing

/-!
# The edges of a cut

## Main results

* `Links5.isPuncturedBordered`: a marked surface with an ideal triangulation is a punctured bordered
  surface.
* `Links5.exists_isEdgeGluing`: a surface which is cut along one arc into one piece is this piece
  with two boundary edges glued.
-/

open Set Canon
open scoped Manifold ContDiff

noncomputable section

namespace Links5

variable {S : MarkedSurface}

/-- A marked surface with an ideal triangulation is a punctured bordered surface. -/
theorem isPuncturedBordered (T : IdealTriangulation S) [hS : Nonempty S.carrier] :
    Surface.IsPuncturedBordered (puncturedOrientation S) := by
  have hedge : ∀ i, ((T.edge i) 0 : S.carrier) ∈ S.marked := fun i => (T.edge i).zero_mem
  refine ⟨S.carrier, inferInstance, inferInstance, inferInstance, .ofOther S.orientation, S.marked,
    S.punctured, .refl _ _ _, inferInstance, inferInstance, S.marked.finite_toSet, ?_,
    fun x hx => ?_, rfl, ?_⟩
  · obtain ⟨x⟩ := hS
    rcases T.cover x with h | ⟨i, -⟩ | ⟨f, -⟩
    · exact ⟨x, h⟩
    · exact ⟨_, hedge i⟩
    · exact ⟨_, hedge (T.side f 0)⟩
  · rcases T.cover x with h | ⟨i, hi⟩ | ⟨f, z, hz, rfl⟩
    · exact ⟨x, mem_connectedComponentIn hx, h⟩
    · have hb : (T.edge i).IsBoundary := (T.edge i).isInterior_or_isBoundary.resolve_left fun h =>
        (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (h hi) hx
      have hsub : T.edge i '' Icc 0 1 ⊆ S.boundary := by
        rw [← closure_Ioo zero_ne_one]
        refine ((T.edge i).continuousOn.mono ?_).image_closure.trans
          (closure_minimal hb ((𝓡∂ 2).isClosed_boundary (n := 1) one_ne_zero))
        rw [closure_Ioo zero_ne_one]
      exact ⟨_, (isPreconnected_Icc.image _ (T.edge i).continuousOn).subset_connectedComponentIn
        (image_mono Ioo_subset_Icc_self hi) hsub
          (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)), hedge i⟩
    · exact absurd hx
        ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (T.face_mem_interior f hz))
  · exact (Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (S.orientation.isOrientationPreserving_restrict S.punctured)

attribute [local instance] FieldTheoryResults.RTDefect.sigmaChartedSpace

variable {G : SurfaceGluing S} {T : IdealTriangulation S} {Tp : ∀ k, IdealTriangulation (G.piece k)}
  {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges} {k : Fin G.numPieces}

/-- **A surface which is cut along one arc into one piece is this piece with two edges glued.** -/
theorem exists_isEdgeGluing (h : G.IsCompatible T Tp π) (hk : ∀ j, j = k) (hc : G.numCuts = 1) :
    ∃ a b : Set (G.piece k).punctured, Surface.IsEdgeGluing (puncturedOrientation (G.piece k))
      (puncturedOrientation S) a b (G.proj k) := by
  have hj := isCutMap_proj h
  have hW := isWallCurve_offCut_compl G
  set B := (𝓡∂ 2).boundary (G.piece k).punctured
  let c₀ : Fin G.numCuts := ⟨0, by omega⟩
  have hcut : ∀ w : S.punctured, w ∉ G.offCut ↔ (w : S.carrier) ∈ (G.cutArc c₀).inner := by
    intro w
    have hone : ∀ c, c = c₀ := fun c => Fin.ext (by have := c.2; simp [c₀]; omega)
    simp only [SurfaceGluing.offCut, mem_ofPred_eq, not_forall, not_not]
    exact ⟨fun ⟨c, hw⟩ => hone c ▸ hw, fun hw => ⟨c₀, hw⟩⟩
  have hone : ∀ z : Σ j, (G.piece j).punctured, ∃ x, z = ⟨k, x⟩ := by
    rintro ⟨j, x⟩
    obtain rfl := hk j
    exact ⟨x, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : S.punctured, (w : S.carrier) ∈ (G.cutArc c₀).inner := by
    obtain ⟨t, ht⟩ := nonempty_Ioo.2 (zero_lt_one (α := ℝ))
    exact ⟨⟨G.cutArc c₀ t, (G.cutArc c₀).notMem_marked t ht⟩, t, ht, rfl⟩
  obtain ⟨x, y, hxy, hset⟩ := ncard_eq_two.1 (G.fibre_cut w ⟨c₀, hw⟩).1
  obtain ⟨x, rfl⟩ := hone x
  obtain ⟨y, rfl⟩ := hone y
  have hx : G.proj k x = w := hset.symm.subset (.inl rfl)
  have hy : G.proj k y = w := hset.symm.subset (.inr rfl)
  -- a boundary edge over the cut
  have hedge : ∀ z, G.proj k z ∉ G.offCut → z ∈ B ∧
      G.proj k '' connectedComponentIn B z = G.offCutᶜ ∧
      InjOn (G.proj k) (connectedComponentIn B z) := by
    intro z hz
    have hzB : z ∈ B := (mem_boundary_piece_iff h).2 (.inr hz)
    have hsub : ∀ u ∈ connectedComponentIn B z, G.proj k u ∉ G.offCut := by
      have hc := (G.proj_contMDiff k).continuous
      refine ((isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
        (G.proj k ⁻¹' (𝓡∂ 2).boundary S.punctured) (G.proj k ⁻¹' G.offCutᶜ)
        (((𝓡∂ 2).isClosed_boundary (n := 1) one_ne_zero).preimage hc) (hW.isClosed.preimage hc)
        (fun u hu => (mem_boundary_piece_iff h).1 (connectedComponentIn_subset _ _ hu))
        ?_).resolve_left fun hs => ?_)
      · rw [← preimage_inter, hW.disjoint_boundary.symm.inter_eq, preimage_empty, inter_empty]
      · exact disjoint_left.1 hW.disjoint_boundary hz (hs (mem_connectedComponentIn hzB))
    refine ⟨hzB, Subset.antisymm (image_subset_iff.2 hsub) fun w' hw' => ?_,
      fun u hu v hv huv => ?_⟩
    · obtain ⟨z', hz', rfl⟩ := h.exists_sameBoundaryEdge_over hzB ((hcut _).1 hz) ((hcut w').1 hw')
      exact ⟨z', hz', rfl⟩
    · rw [connectedComponentIn_eq hu] at hv
      exact h.eq_of_sameBoundaryEdge hv huv (hsub u hu)
  have hxW : G.proj k x ∉ G.offCut := hx ▸ (hcut w).2 hw
  have hyW : G.proj k y ∉ G.offCut := hy ▸ (hcut w).2 hw
  obtain ⟨hxB, hxi, hxj⟩ := hedge x hxW
  obtain ⟨hyB, hyi, hyj⟩ := hedge y hyW
  have hdis : Disjoint (connectedComponentIn B x) (connectedComponentIn B y) := by
    refine disjoint_left.2 fun z hz hz' => hxy (congrArg (Sigma.mk k) ?_)
    refine h.eq_of_sameBoundaryEdge ?_ (hx.trans hy.symm) hxW
    show y ∈ connectedComponentIn B x
    rw [connectedComponentIn_eq hz, ← connectedComponentIn_eq hz']
    exact mem_connectedComponentIn hyB
  have hsurj : Function.Surjective
      (Sigma.mk (β := fun j => (G.piece j).punctured) k) := fun z =>
    let ⟨x, hx⟩ := hone z
    ⟨x, hx.symm⟩
  have hthree : ∀ u v z, G.proj k u = G.proj k v → G.proj k v = G.proj k z →
      u = v ∨ v = z ∨ u = z := fun u v z huv hvz =>
    by simpa using hj.fibre_le_two ⟨k, u⟩ ⟨k, v⟩ ⟨k, z⟩ huv hvz
  refine ⟨connectedComponentIn B x, connectedComponentIn B y, ⟨x, hxB, rfl⟩, ⟨y, hyB, rfl⟩,
    fun e => disjoint_left.1 hdis (mem_connectedComponentIn hxB) (e ▸ mem_connectedComponentIn hxB),
    G.proj_contMDiff k, (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 (G.proj_orientation k),
    G.isQuotientMap.comp (isOpenMap_sigmaMk.isQuotientMap continuous_sigmaMk hsurj),
    hxi.trans hyi.symm, hxj, hyj, fun u v huv => ?_, (G.piece k).punctured, inferInstance,
    inferInstance, inferInstance, puncturedOrientation (G.piece k), .refl _ _ _,
    isPuncturedBordered (Tp k) (hS := ⟨x⟩), Manifold.Orientation.preservesAt_id _⟩
  by_cases hu : G.proj k u ∈ G.offCut
  · exact .inl (by simpa using G.injective_off_cut ⟨k, u⟩ ⟨k, v⟩ huv hu)
  · obtain ⟨x', hx', hx''⟩ := hxi.symm.subset hu
    obtain ⟨y', hy', hy''⟩ := hyi.symm.subset hu
    have hne : x' ≠ y' := fun e => disjoint_left.1 hdis hx' (e ▸ hy')
    rcases hthree u v x' huv (huv.symm.trans hx''.symm) with h1 | rfl | rfl
    · exact .inl h1
    · rcases hthree u v y' huv (huv.symm.trans hy''.symm) with h1 | rfl | rfl
      · exact .inl h1
      · exact absurd rfl hne
      · exact .inr (.inr ⟨hy', hx'⟩)
    · rcases hthree u v y' huv (huv.symm.trans hy''.symm) with h1 | rfl | rfl
      · exact .inl h1
      · exact .inr (.inl ⟨hx', hy'⟩)
      · exact absurd rfl hne

end Links5
