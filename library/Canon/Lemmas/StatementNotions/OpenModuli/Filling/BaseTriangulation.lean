/-
Ideal triangulations of a compact surface without a closed part of its boundary.
-/
import Canon.Lemmas.Bordism.CompactSurfaceDiffeomorph
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.Bordered
import Canon.Lemmas.QuantumTrace.Components.Restrict
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.BoundaryRemoval
import Canon.Lemmas.Surface.CurveGraph.GluedTriangulation

/-!
# Ideal triangulations of a surface without a part of its boundary

Let `P` be a closed part of the boundary of a compact connected oriented surface that meets all
its circles and has finitely many components, three at least on a disc. Without `P` the surface
has an ideal triangulation, unless it is an open annulus.

## Main results

* `StatementNotions.OpenModuli.exists_idealTriangulation_compl`.
-/

open Set Metric Topology Manifold
open scoped ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- **Ideal triangulations of a compact surface without finitely many points.**  Let `Q` be a finite
set of a compact surface that meets every boundary circle. Without `Q` the surface has an ideal
triangulation, unless it is closed with an Euler characteristic that is not negative, or a disc with
at most two points on its boundary. -/
theorem exists_idealTriangulation_of_isOfType {K : Type*} [TopologicalSpace K] {g b : ℕ}
    (hK : Surface.IsOfType K g b 0) {Q : Set K} (hQ : Q.Finite)
    (hmeet : ∀ y ∈ TopManifold.boundary 2 K,
      (connectedComponentIn (TopManifold.boundary 2 K) y ∩ Q).Nonempty)
    (hclosed : b = 0 → 0 < Q.ncard ∧ 2 < 2 * g + Q.ncard)
    (hdisc : g = 0 → b = 1 → Q ⊆ TopManifold.boundary 2 K → 3 ≤ Q.ncard) :
    ∃ F E : Type, Nonempty (Surface.IdealTriangulation ↥Qᶜ F E) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain ⟨h0, h2⟩ := hclosed rfl
    obtain ⟨E, T, -⟩ := (hK.compl_of_closed hQ).exists_idealTriangulation_glued h0 h2
    exact ⟨_, E, ⟨T⟩⟩
  obtain ⟨W, hWc, -, ⟨e⟩⟩ := hK.exists_bordism_tensorPow
  have hbd : e '' (𝓡∂ 2).boundary W.carrier = TopManifold.boundary 2 K := by
    rw [← TopManifold.boundary_eq_modelBoundary, TopManifold.image_boundary]
  have hcard : (e ⁻¹' Q).ncard = Q.ncard := by
    rw [← e.image_symm, ncard_image_of_injective _ e.symm.injective]
  have hfin : (e ⁻¹' Q).Finite := hQ.preimage e.injective.injOn
  have hmeet' : ∀ y ∈ (𝓡∂ 2).boundary W.carrier,
      (connectedComponentIn ((𝓡∂ 2).boundary W.carrier) y ∩ e ⁻¹' Q).Nonempty := fun y hy => by
    obtain ⟨p, hp, hpQ⟩ := hmeet (e y) (hbd ▸ mem_image_of_mem e hy)
    rw [← hbd, ← e.image_connectedComponentIn hy] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨q, hq, hpQ⟩
  obtain ⟨F, E, ⟨T⟩⟩ := GarsideBaxter.DonaldsonThomas.exists_idealTriangulation_of_boundary_nonempty
    W.orientation (hK.of_homeomorph e.symm) hb hfin hmeet'
    (fun h hg hb' => hcard ▸ hdisc hg hb' (by
      rw [← hbd, ← e.image_preimage Q]
      exact image_mono h)) ⟨_, hfin.isClosed.isOpen_compl⟩ rfl
  exact ⟨F, E, ⟨T.congr (e.subtype fun _ => Iff.rfl)⟩⟩

/-- **Ideal triangulations of a compact surface without a closed part of its boundary.**  Let `P` be
a closed part of the boundary of a compact connected oriented surface that meets every circle and
has finitely many components, at least three if the surface is simply connected. Without `P` the
surface has an ideal triangulation, unless it is an annulus and `P` is its boundary. -/
theorem exists_idealTriangulation_compl {W : Type} [TopologicalSpace W] [T2Space W]
    [CompactSpace W] [ConnectedSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
    [IsManifold (𝓡∂ 2) ∞ W] (o : Manifold.Orientation (𝓡∂ 2) W) {P : Set W} (hP : IsClosed P)
    (hPb : P ⊆ (𝓡∂ 2).boundary W) (hP0 : P.Nonempty) [Finite (ConnectedComponents P)]
    (hmeet : ∀ y ∈ (𝓡∂ 2).boundary W,
      (connectedComponentIn ((𝓡∂ 2).boundary W) y ∩ P).Nonempty)
    (hdisc : SimplyConnectedSpace W → 3 ≤ Nat.card (ConnectedComponents P))
    (hann : ¬ (Surface.IsOfType W 0 2 0 ∧ P = (𝓡∂ 2).boundary W)) :
    ∃ (n : ℕ) (ι : Type), Nonempty (Surface.IdealTriangulation {x : W // x ∉ P} (Fin n) ι) := by
  obtain ⟨L, B, e, -⟩ := BordismB.exists_bordism_diffeomorph_of_compact o
  have : ConnectedSpace B.carrier :=
    e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous
  obtain ⟨x⟩ : Nonempty B.carrier := inferInstance
  obtain ⟨g, b, hW⟩ : ∃ g b, Surface.IsOfType W g b 0 :=
    ⟨_, _, (BordismB.isOfType_carrier_of_connectedSpace B
      (ConnectedComponents.mk x)).of_homeomorph e.toHomeomorph⟩
  have hsc : g = 0 → b = 1 → SimplyConnectedSpace W := by
    rintro rfl rfl
    obtain ⟨f⟩ := Surface.nonempty_homeomorph_of_isOfType hW Surface.isOfType_closedBall_complex
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
    have := f.contractibleSpace
    infer_instance
  rw [← TopManifold.boundary_eq_modelBoundary] at hPb hmeet hann
  obtain ⟨b', K, Q, hK, hQ, hcard, hb, hfull, hmeet', ⟨f⟩⟩ :=
    exists_homeomorph_compl_finite hW hP hPb hmeet
  have hpos : 0 < Nat.card (ConnectedComponents P) := by
    have : Nonempty (ConnectedComponents P) := ⟨ConnectedComponents.mk ⟨_, hP0.some_mem⟩⟩
    exact Nat.card_pos
  obtain ⟨F, E, ⟨T⟩⟩ := exists_idealTriangulation_of_isOfType hK hQ hmeet' (fun h0 => by
    have h1 : TopManifold.boundary 2 K = ∅ := hK.topManifold_boundary_eq_empty_iff.2 h0
    rw [h1, sdiff_empty, h0, zero_add] at hb
    refine ⟨hcard ▸ hpos, ?_⟩
    by_contra hlt
    obtain rfl : g = 0 := by omega
    rcases (by omega : b = 1 ∨ b = 2) with rfl | rfl
    · have := hdisc (hsc rfl rfl)
      omega
    · exact hann ⟨hW, hfull h0⟩) (fun hg h1 hQb => by
    rw [sdiff_eq_empty.2 hQb, ncard_empty, add_zero, h1] at hb
    exact hcard ▸ hdisc (hsc hg hb.symm))
  have := T.finite_faces
  obtain ⟨n, ⟨ν⟩⟩ := Finite.exists_equiv_fin F
  exact ⟨n, E, ⟨(T.reindexBoth ν.symm (Equiv.refl E)).congr f.symm⟩⟩

end StatementNotions.OpenModuli
