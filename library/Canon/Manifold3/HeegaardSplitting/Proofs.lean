/-
Existence and stable uniqueness of Heegaard splittings: proofs.
-/
import Canon.Bridge.Proofs.Heegaard.Existence
import Canon.Bridge.Proofs.Heegaard.NodeSides
import Canon.Bridge.Proofs.Heegaard.SmallModel
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Bridge.Proofs.Heegaard.Stabilise
import Canon.Bridge.Proofs.Heegaard.Stable.Assembly
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CancelIteration
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleExistence
import Canon.Lemmas.Manifold3.HandlebodyHomology
import Canon.Lemmas.Manifold3.HeegaardPieces
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.SingularHomology.SideExcision
import Canon.Lemmas.TopManifold.BoundaryClass
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.OrientationClass
import Canon.Manifold3.HeegaardSplitting.Statements

/-!
# Existence and stable uniqueness of Heegaard splittings: proofs

* `Manifold3.exists_isHeegaardSplitting_proved`: every closed connected orientable topological
  three-manifold has a Heegaard splitting.
* `Manifold3.exists_stabilisations_ambientIsotopic_proved`: the Reidemeister–Singer theorem.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- Every closed, connected, orientable topological three-manifold has a Heegaard splitting into
locally flat handlebodies.

Route: the smooth structure that the classical proof takes from Moise is
`Bridge.exists_smoothStructure`, smoothed from the straightening of handles
`Canon.Smoothing.handleStraightens`; a self-indexing Morse function with one minimum and one
maximum is `Canon.exists_heegaardFlow`, its middle level the surface of
`Canon.HeegaardFlow.nonempty_middleSurface`, and that both sides are handlebodies is
`Canon.HeegaardFlow.MiddleSurface.isHeegaardSplitting`. The opposite boundary orientations are
`∂[U₀] = -∂[U₁]`, by collar excision of the fundamental class
(`TopManifold.exists_isBoundaryClass_pair`). Departure: local flatness comes from the
collar of the middle surface (`Bridge.IsSideBicollar.isSubmanifold`). -/
theorem exists_isHeegaardSplitting_proved (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [ConnectedSpace Y] (hY : TopManifold.IsClosedManifold 3 Y)
    (hor : Nonempty (TopManifold.Orientation 3 Y)) :
    ∃ (g : ℕ) (U₀ U₁ : Set Y), IsHeegaardSplitting g U₀ U₁ ∧
      IsCompact U₀ ∧ IsCompact U₁ ∧
      TopManifold.IsSubmanifold 3 3 U₀ ∧ TopManifold.IsSubmanifold 3 3 U₁ ∧
      U₀ ∩ U₁ = frontier U₀ ∧ U₀ ∩ U₁ = frontier U₁ ∧
      TopManifold.boundary 3 U₀ = Subtype.val ⁻¹' (U₀ ∩ U₁) ∧
      TopManifold.boundary 3 U₁ = Subtype.val ⁻¹' (U₀ ∩ U₁) ∧
      Surface.IsOfType ↥(U₀ ∩ U₁) g 0 0 ∧
      ∀ o : TopManifold.Orientation 3 Y,
        ∃ s : AlgebraicTopology.relativeHomology ℤ (U₀ ∩ U₁) ∅ (Set.empty_subset _) 2,
          Submodule.span ℤ {s} = ⊤ ∧ TopManifold.IsBoundaryClass o U₀ (U₀ ∩ U₁) s ∧
            TopManifold.IsBoundaryClass o U₁ (U₀ ∩ U₁) (-s) := by
  have : CompactSpace Y := hY.compactSpace
  obtain ⟨cs, hman⟩ := Bridge.exists_smoothStructure hY.exists_chart
  have : IsManifold (𝓡 3) 1 Y := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨o⟩ : Manifold.IsOrientableB (𝓡 3) Y :=
    Manifold.isOrientableB_iff_nonempty_orientation.2
      (by rw [finrank_euclideanSpace_fin]; exact hor)
  obtain ⟨N, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace N.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨H⟩ := Canon.exists_heegaardFlow N
  obtain ⟨m⟩ := H.nonempty_middleSurface
  set e := Φ.toHomeomorph
  have h := (Bridge.isHeegaardSplitting_iff_other.2 (m.isHeegaardSplitting 0)).image e
  rw [Bridge.sideBelow_zero, Bridge.reverse_sideBelow_zero] at h
  have hU₀ := Bridge.isSideBicollar_closure_lowSide m
  have hU₁ := Bridge.isSideBicollar_compl_lowSide m
  refine ⟨_, _, _, h, h.isCompact_fst, h.isCompact_snd, hU₀.isSubmanifold.image_homeomorph e,
    hU₁.isSubmanifold.image_homeomorph e, ?_, ?_, ?_, ?_, h.isOfType_inter, fun o' => ?_⟩
  · rw [← image_inter e.injective, ← e.image_frontier, Bridge.closure_lowSide_inter_compl,
      Bridge.frontier_closure_lowSide]
  · rw [← image_inter e.injective, ← e.image_frontier, Bridge.closure_lowSide_inter_compl,
      frontier_compl]
  · rw [h.boundary_fst]
    ext y
    simp
  · rw [h.boundary_snd]
    ext y
    simp
  · have hf₀ : e '' closure m.lowSide ∩ e '' m.lowSideᶜ = frontier (e '' closure m.lowSide) := by
      rw [← image_inter e.injective, ← e.image_frontier, Bridge.closure_lowSide_inter_compl,
        Bridge.frontier_closure_lowSide]
    have hf₁ : e '' closure m.lowSide ∩ e '' m.lowSideᶜ = frontier (e '' m.lowSideᶜ) := by
      rw [← image_inter e.injective, ← e.image_frontier, Bridge.closure_lowSide_inter_compl,
        frontier_compl]
    have hc₀ : IsClosed (e '' closure m.lowSide) := h.isCompact_fst.isClosed
    have hc₁ : IsClosed (e '' m.lowSideᶜ) := h.isCompact_snd.isClosed
    have i₀ := AlgebraicTopology.relativeHomology.isIso_map_of_bicollar ℤ hc₀
      (AlgebraicTopology.closure_compl_eq_of_inter_eq_frontier h.union_eq_univ hf₀ hc₁) hf₀
      (e ∘ m.collar) (e.isOpenEmbedding.comp hU₀.isOpenEmbedding)
      (fun p t => e.injective.mem_set_image.trans (hU₀.mem_iff p t))
      (by rw [hf₀, ← e.image_frontier, hU₀.frontier_eq, ← range_comp]; rfl)
      inter_subset_left (fun _ hx => hx.2) 3
    have i₁ := AlgebraicTopology.relativeHomology.isIso_map_of_bicollar ℤ hc₁
      (AlgebraicTopology.closure_compl_eq_of_inter_eq_frontier
        ((union_comm _ _).trans h.union_eq_univ) ((inter_comm _ _).trans hf₁) hc₀) hf₁
      (e ∘ fun z => m.collar (z.1, -z.2)) (e.isOpenEmbedding.comp hU₁.isOpenEmbedding)
      (fun p t => e.injective.mem_set_image.trans (hU₁.mem_iff p t))
      (by rw [hf₁, ← e.image_frontier, hU₁.frontier_eq, ← range_comp]; rfl)
      inter_subset_right (fun _ hx => hx.1) 3
    obtain ⟨e₀, -⟩ := h.exists_homeomorph_fst
    obtain ⟨e₁, -⟩ := h.exists_homeomorph_snd
    obtain ⟨F, hspan, hF⟩ := TopManifold.exists_fundamentalClass_of_orientation o'
    exact TopManifold.exists_isBoundaryClass_pair o' inter_subset_left inter_subset_right
      h.isCompact_fst h.isCompact_snd h.isTopologicalManifold_fst h.isTopologicalManifold_snd
      h.image_boundary_fst h.image_boundary_snd subset_rfl
      (subsingleton_homology_of_homeomorph_handlebody le_rfl e₀)
      (subsingleton_homology_of_homeomorph_handlebody le_rfl e₁)
      (subsingleton_homology_of_homeomorph_handlebody (by norm_num) e₁) hspan hF

/-- **The Reidemeister–Singer theorem.**  In a closed connected orientable smooth three-manifold a
stabilisation of a Heegaard splitting is one of the next genus, and two Heegaard surfaces have
stabilisations which are ambient isotopic.

Route: a surface is the middle one of a node, a flow with one source and one sink, by
`Bridge.exists_node_of_isSmoothHeegaardSplitting`; a generic path of functions joins two nodes by
moves and bends at births (`Bridge.Stable.eqvGen_isBendEdge`), which are confluent
(`Bridge.Stable.exists_bends_isFlowMovable`); a bend is a stabilisation up to ambient isotopy
(`Bridge.Stable.exists_isStabilisation_of_isBend`) and raises the genus by one
(`Bridge.Stable.IsBend.exists_node`); conversely every stabilisation is such a bend up to isotopy,
so a splitting of the next genus (`Bridge.isSmoothHeegaardSplitting_of_isStabilisation`).
Departures: the source proves the form for diagrams, by handle calculus and Lemmas 2.3 and 2.4 on
attaching circles; for surfaces these two lemmas are not needed, since a birth changes the middle
surface by a flow or one bend (`Bridge.Stable.IsBirth.isBendStep`). The argument is run on a
diffeomorphic closed oriented manifold in `Type`
(`Bridge.exists_closedOrientedManifold_diffeomorph`) and carried back. -/
theorem exists_stabilisations_ambientIsotopic_proved
    (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡 3) M) :
    (∀ (k : ℕ) (H₁ H₂ K₁ K₂ : Set M), IsSmoothHeegaardSplitting k H₁ H₂ →
      IsStabilisation H₁ H₂ K₁ K₂ → IsSmoothHeegaardSplitting (k + 1) K₁ K₂) ∧
    ∀ (g h : ℕ) (S T : Set M), IsHeegaardSurface g S → IsHeegaardSurface h T →
      ∃ (m n : ℕ) (a : Fin (m + 1) → Set M) (b : Fin (n + 1) → Set M),
        a 0 = S ∧ b 0 = T ∧
        (∀ i : Fin m, IsSurfaceStabilisation (a i.castSucc) (a i.succ)) ∧
        (∀ j : Fin n, IsSurfaceStabilisation (b j.castSucc) (b j.succ)) ∧
        (∀ i : Fin (m + 1), IsHeegaardSurface (g + (i : ℕ)) (a i)) ∧
        (∀ j : Fin (n + 1), IsHeegaardSurface (h + (j : ℕ)) (b j)) ∧
        Skein.AmbientIsotopic (𝓡 3) (a (Fin.last m)) (b (Fin.last n)) := by
  obtain ⟨o⟩ := hM
  obtain ⟨P, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace P.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  refine ⟨fun k H₁ H₂ K₁ K₂ hs hK => Bridge.isSmoothHeegaardSplitting_of_isStabilisation o hs hK,
    fun g h S T hS hT => ?_⟩
  have node : ∀ {g : ℕ} {S : Set P.carrier}, IsHeegaardSurface g S →
      ∃ N : Canon.SplittingNode P, N.genus = g ∧
        Skein.AmbientIsotopic (𝓡 3) (frontier N.middle.lowSide) S := by
    rintro g _ ⟨H₁, H₂, hs, rfl⟩
    obtain ⟨N, hg, h₁, h₂⟩ := Bridge.exists_node_of_isSmoothHeegaardSplitting hs
    refine ⟨N, hg, ?_⟩
    rw [← h₁, ← h₂, Bridge.closure_lowSide_inter_compl]
    exact Skein.AmbientIsotopic.refl _
  obtain ⟨N, hNg, hN⟩ := node (hS.image Φ.symm)
  obtain ⟨N', hN'g, hN'⟩ := node (hT.image Φ.symm)
  obtain ⟨m, n, S', T', hm, hn, hST⟩ :=
    Bridge.Stable.exists_stabilisations_of_nodes N N' hN hN'
  obtain ⟨a, ha0, ham, hastep, hagen⟩ := hm.image Φ
  obtain ⟨b, hb0, hbn, hbstep, hbgen⟩ := hn.image Φ
  have hΦ : ∀ A : Set M, Φ '' (Φ.symm '' A) = A := fun A => by
    simp [Set.image_image]
  refine ⟨m, n, a, b, ha0.trans (hΦ S), hb0.trans (hΦ T), hastep, hbstep, hNg ▸ hagen,
    hN'g ▸ hbgen, ?_⟩
  rw [ham, hbn]
  exact hST.image Φ

end Manifold3

end
