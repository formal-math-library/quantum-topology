/-
The branched cover of the filling inside the completion over the trace.
-/
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.BranchedFilling
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.CompletionRestrict
import Canon.Lemmas.TopologicalTheories.CG.PieceP.CompletionPiece
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DegreePieces
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.TraceHomology

/-!
# The branched filling inside the completion over the trace

The cover of a degree on the trace off the sphere restricts to a connected cover of the filling
off the disc, whose completion is the branched filling of the knot; it is the part of the
completion over the trace that lies over the filling.

## Main results

* `FarTopology.CG.exists_sliceCover`: the restricted cover, connected.
* `FarTopology.CG.exists_sliceBranched`: the branched filling inside the completion.
-/

open scoped Manifold ContDiff unitInterval
open Set Metric Topology Function TopManifold TopManifold.SolidTorusGluing
open AlgebraicTopology SingularSimplex CassonGordon SingularHomology

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q] [CompactSpace Q]
  {e : C(Sphere₃, Q)} {D : Set Q}

omit [CompactSpace Q] in
/-- **The cover of the filling off the disc.**  The restriction of the cover of a degree to the
filling off the disc is connected when some loop near a point of the open disc has degree one. -/
theorem exists_sliceCover (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier)) [PathConnectedSpace ↥Dᶜ]
    {aS : singularCochain ↥(traceSphere T e D)ᶜ ℤ 1}
    (hmer : ∀ x ∈ traceSphere T e D, ∀ U ∈ 𝓝 x, ∃ (y : ↥(traceSphere T e D)ᶜ) (γ : Path y y),
      (∀ t, (γ t : Glued (e ∘ T.circleTubeMap) handleTorus) ∈ U) ∧ aS (ofPath γ) = 1)
    {n : ℕ} [NeZero n] (C : DegreeCover aS n) :
    ∃ (E₀ : Type) (_ : TopologicalSpace E₀) (π : E₀ → ↥Dᶜ) (τ : E₀ ≃ₜ E₀) (g : C(E₀, C.E)),
      PathConnectedSpace E₀ ∧ IsCoveringMap π ∧ (∀ y, Nat.card (π ⁻¹' {y}) = n) ∧
      (∀ a, π (τ a) = π a) ∧ (∀ a b, π a = π b → ∃ k : ℤ, (τ ^ k) a = b) ∧ IsEmbedding g ∧
      (∀ a, (C.proj (g a) : Glued (e ∘ T.circleTubeMap) handleTorus) = inlMap _ _ (π a : Q)) ∧
      (∀ a, g (τ a) = C.deck (g a)) ∧
      ∀ a y, (C.proj a : Glued (e ∘ T.circleTubeMap) handleTorus) = inlMap _ _ y →
        ∃ b, g b = a := by
  have := hQ.t2Space
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  have hs : range (e ∘ T.circleTubeMap) ⊆ boundary 4 Q :=
    (range_comp_subset_range _ _).trans heb.subset
  have hH := isTopologicalManifold_handle
  set l := inlMap (e ∘ T.circleTubeMap) handleTorus
  have hl : IsClosedEmbedding l := isClosedEmbedding_inlMap hQ hj hH isEmbedding_handleTorus
  have hlS : l ⁻¹' traceSphere T e D = D := Set.ext (inlMap_mem_traceSphere_iff he heb hD)
  obtain ⟨E₀, _, π, τ, g, hπ, hcard, hτ, htrans, hg, hgp, honto, hgτ, -⟩ :=
    exists_restrictedCover hl.isEmbedding hlS C.isCoveringMap C.proj_deck C.exists_zpow_deck_eq
      C.card_fiber
  -- a point of the open disc
  obtain ⟨d, hd⟩ := hD.2
  let z₀ : ↥D := d ⟨0, mem_closedBall_self zero_le_one⟩
  have hz₀ : (z₀ : Q) ∉ boundary 4 Q := fun h => by
    obtain ⟨q, hq, hqz⟩ := hd.superset (hD.boundary_eq_inter_boundary.superset ⟨z₀.2, h⟩)
    have h0 : q = ⟨0, mem_closedBall_self zero_le_one⟩ := d.injective (Subtype.ext hqz)
    simp [h0] at hq
  -- a loop of degree one over the filling, and the connectedness
  have ho : IsOpen (boundary 4 Q)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart hQ.exists_halfSpace_chart).isOpen_compl
  have hlo : IsOpenEmbedding fun x : ↥(boundary 4 Q)ᶜ => l x :=
    isOpenEmbedding_trace_comp hQ he heb ho.isOpenEmbedding_subtypeVal fun x => x.2
  obtain ⟨y, γ, hγ, hval⟩ := hmer _ (Or.inl ⟨z₀, z₀.2, rfl⟩) _
    (hlo.isOpen_range.mem_nhds ⟨⟨z₀, hz₀⟩, rfl⟩)
  let jD : C(↥Dᶜ, ↥(traceSphere T e D)ᶜ) :=
    ⟨fun x => ⟨l x.1, fun h => x.2 ((Set.ext_iff.1 hlS x.1).1 h)⟩,
      (l.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hB : ∀ t, γ t ∈ range jD := fun t => by
    obtain ⟨x, hx⟩ := hγ t
    exact ⟨⟨x.1, fun h => (γ t).2 (hx ▸ (Set.ext_iff.1 hlS x.1).2 h)⟩, Subtype.ext hx⟩
  obtain ⟨⟨z, hz⟩⟩ := (Nat.card_pos_iff.1 ((C.card_fiber y).symm ▸ NeZero.pos n)).1
  have hrange : range g = C.proj ⁻¹' range jD := by
    ext a
    refine ⟨?_, fun ⟨x, hx⟩ => honto a x.1 (congrArg Subtype.val hx).symm⟩
    rintro ⟨b, rfl⟩
    exact ⟨π b, Subtype.ext (hgp b).symm⟩
  have hpc : IsPathConnected (range g) := hrange ▸ isPathConnected_preimage_of_joinedIn
    C.isCoveringMap C.proj_deck C.exists_zpow_deck_eq (isPathConnected_range jD.continuous)
    (C.joinedIn_deck γ hval hB hz)
  have : PathConnectedSpace E₀ := by
    have := isPathConnected_iff_pathConnectedSpace.1 hpc
    exact hg.toHomeomorph.symm.surjective.pathConnectedSpace hg.toHomeomorph.symm.continuous
  exact ⟨E₀, ‹_›, π, τ, g, ‹_›, hπ, hcard, hτ, htrans, hg, hgp, hgτ, honto⟩

/-- **The branched filling in the completion over the trace.**  For the cover of a degree which
is one on loops near every point of the sphere: the restricted cover `E₀` of the filling off the
disc, its completion, bounded by the branched cover of the knot, and its closed embedding into
the completion over the trace onto the part over the filling. -/
theorem exists_sliceBranched (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier))
    (h1 : Subsingleton (integralH1 Q)) [PathConnectedSpace ↥Dᶜ]
    {aS : singularCochain ↥(traceSphere T e D)ᶜ ℤ 1}
    (hmer : ∀ x ∈ traceSphere T e D, ∀ U ∈ 𝓝 x, ∃ (y : ↥(traceSphere T e D)ᶜ) (γ : Path y y),
      (∀ t, (γ t : Glued (e ∘ T.circleTubeMap) handleTorus) ∈ U) ∧ aS (ofPath γ) = 1)
    {n : ℕ} [NeZero n] (C : DegreeCover aS n) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {p : M → Sphere₃}
    (hc : IsSmoothCyclicBranchedCover n L o p) :
    ∃ (E₀ : Type) (_ : TopologicalSpace E₀) (π : E₀ → ↥Dᶜ) (τ : E₀ ≃ₜ E₀) (g : C(E₀, C.E))
      (Φ : C(M, Completion π)) (J : C(Completion π, Completion C.proj)),
      PathConnectedSpace E₀ ∧ IsCoveringMap π ∧ (∀ y, Nat.card (π ⁻¹' {y}) = n) ∧
      (∀ a, π (τ a) = π a) ∧ (∀ a b, π a = π b → ∃ k : ℤ, (τ ^ k) a = b) ∧ IsEmbedding g ∧
      (∀ a, (C.proj (g a) : Glued (e ∘ T.circleTubeMap) handleTorus) = inlMap _ _ (π a : Q)) ∧
      (∀ a, g (τ a) = C.deck (g a)) ∧
      IsTotallyBranched π τ ∧ IsTopologicalManifold 4 (Completion π) ∧
      CompactSpace (Completion π) ∧
      IsEmbedding Φ ∧ range Φ = boundary 4 (Completion π) ∧
      (∀ x, Completion.proj (Φ x) = e (p x)) ∧
      IsClosedEmbedding J ∧
      range J = Completion.proj ⁻¹' range (inlMap (e ∘ T.circleTubeMap) handleTorus) ∧
      (∀ u, Completion.proj (J u) = inlMap _ _ (Completion.proj u)) ∧
      ∀ a, J (Completion.ofCover a) = Completion.ofCover (g a) := by
  have := hQ.t2Space
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  have hH := isTopologicalManifold_handle
  have hl : IsClosedEmbedding (inlMap (e ∘ T.circleTubeMap) handleTorus) :=
    isClosedEmbedding_inlMap hQ hj hH isEmbedding_handleTorus
  have := (isTopologicalManifold_glued hQ hj ((range_comp_subset_range _ _).trans heb.subset) hH
    isEmbedding_handleTorus range_handleTorus_subset).t2Space
  have hlS : inlMap (e ∘ T.circleTubeMap) handleTorus ⁻¹' traceSphere T e D = D :=
    Set.ext (inlMap_mem_traceSphere_iff he heb hD)
  obtain ⟨E₀, _, π, τ, g, _, hπ, hcard, hτ, htrans, hg, hgp, hgτ, honto⟩ :=
    exists_sliceCover hQ he heb hD hmer C
  obtain ⟨hb, hM, Φ, hΦ, hΦr, hΦp⟩ :=
    exists_branchedFilling hQ he heb hD h1 hπ (NeZero.pos n) hcard hτ htrans hc
  have hV : CompactSpace (Completion π) := compactSpace_completion hD.isProperSubmanifold.2.1 hπ
    fun x => (Nat.card_pos_iff.1 (by rw [hcard x]; exact NeZero.pos n)).2
  have : T2Space C.E := C.isCoveringMap.t2Space
  obtain ⟨J, hJ, hJr, hJp, hJc⟩ := exists_completion_embedding hl hlS hg hgp honto
  exact ⟨E₀, ‹_›, π, τ, g, Φ, J, ‹_›, hπ, hcard, hτ, htrans, hg, hgp, hgτ, hb, hM, hV, hΦ, hΦr,
    hΦp, hJ, hJr, hJp, hJc⟩

end FarTopology.CG

end
