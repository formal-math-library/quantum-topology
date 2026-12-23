import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.DiscPiece
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.NotchBody
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.NotchRank
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Transversality

/-!
# Surgery along an essential half disc

An essential half disc has a notch, and the surface cut there carves the manifold. At most one
piece of the cut is simply connected: a disc, which may be left out. So a lean carving with an
essential half disc is not one of least complexity.

## Main results

* `Canon.Carving.HalfDisc.IsEssential.exists_complexity_lt`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon.Carving

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {W : Type} [TopologicalSpace W] {K : Carving W}

/-- Leanness is kept along a homeomorphism of the surfaces. -/
private theorem isLean_of_homeomorph {X : Type} [TopologicalSpace X] (K : Carving W)
    (e : K.surface ≃ₜ X) (h : ∀ x : X, Nontrivial (FundamentalGroup X x)) : K.IsLean := fun g =>
  have := h (e g)
  (bijective_fundamentalGroup_map_homeomorph e g).2.nontrivial

/-- Left with the pieces of the cut that are not simply connected, the carving is lean and lighter
than before. -/
private theorem exists_lean_carving [T2Space W] [SecondCountableTopology W]
    (hW : IsTopologicalManifoldWithBoundary 3 W) (n : K.Notch) (hlean : K.IsLean) :
    ∃ K' : Carving W, K'.IsLean ∧ K'.complexity < K.complexity := by
  classical
  have := K.isSurface.t2Space
  obtain ⟨K₁, ⟨e⟩⟩ := n.exists_carving
  have hw := n.surfaceRankWeight_cut_lt hlean
  by_cases hall : ∀ x : n.cut, Nontrivial (FundamentalGroup n.cut x)
  · exact ⟨K₁, K₁.isLean_of_homeomorph e hall, (surfaceRankWeight_congr e).trans_lt hw⟩
  push Not at hall
  obtain ⟨x, hx⟩ := hall
  have := n.compactSpace_cut
  have hm := n.isTopologicalManifoldWithBoundary_cut
  -- the disc
  have hC := n.isClopen_connectedComponent_cut x
  set C : Set n.cut := connectedComponent x
  have := n.simplyConnectedSpace_component (x := x)
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.1.isCompact
  have hCm : IsTopologicalManifoldWithBoundary 2 C :=
    hm.of_isOpenEmbedding hC.2.isOpenEmbedding_subtypeVal
  have hcorner : n.arc (0, 2 * (faceLevel true : ℝ)) ∈ n.cutEdge true :=
    ⟨(0, _), ⟨left_mem_Icc.2 zero_le_one, rfl⟩, rfl⟩
  set y : n.cut := ⟨_, n.cutEdge_subset_cut true hcorner⟩
  have hyC : y ∈ C := n.cutEdge_subset_of_subsingleton hlean true hcorner
  have hCb : (manifoldBoundary 2 C).Nonempty := ⟨⟨y, hyC⟩,
    (mem_manifoldBoundary_iff_of_isOpenEmbedding hC.2.isOpenEmbedding_subtypeVal _).1
      ((n.mem_manifoldBoundary_cut_iff y).2 (.inr ⟨true, hcorner⟩))⟩
  obtain ⟨d⟩ := nonempty_homeomorph_closedBall_of_simplyConnected hCm hCb
  let d' : closedBall (0 : E2) 1 ≃ₜ C :=
    ((Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z : ℂ => by
      simp : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : E2) 1)).symm.trans d.symm
  let φ : closedBall (0 : E2) 1 → K₁.surface := fun z => e.symm (d' z)
  have hφ : IsEmbedding φ :=
    e.symm.isEmbedding.comp (IsEmbedding.subtypeVal.comp d'.isEmbedding)
  have hA : IsClopen (e ⁻¹' Cᶜ) := hC.compl.preimage e.continuous
  have hr : range φ = (e ⁻¹' Cᶜ)ᶜ := by
    rw [← preimage_compl, compl_compl]
    refine Subset.antisymm (range_subset_iff.2 fun z => ?_) fun g hg => ?_
    · show e (e.symm (d' z)) ∈ C
      rw [e.apply_symm_apply]
      exact (d' z).2
    · exact ⟨d'.symm ⟨e g, hg⟩, by simp [φ]⟩
  obtain ⟨K₂, ⟨e₂⟩⟩ := K₁.exists_carving_of_discPiece hA hφ hr hW
  let f : K₂.surface ≃ₜ (Cᶜ : Set n.cut) := e₂.trans (e.subtype fun _ => Iff.rfl)
  refine ⟨K₂, K₂.isLean_of_homeomorph f fun z => ?_, ?_⟩
  · obtain ⟨g⟩ := exists_fundamentalGroup_mulEquiv_of_isClopen hC.compl z
    have : Nontrivial (FundamentalGroup n.cut z) := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact z.2 (((connectedComponent_eq hyC).trans
        (connectedComponent_eq (n.cutEdge_subset_of_subsingleton hlean true hcorner :
          y ∈ connectedComponent (z : n.cut))).symm).ge mem_connectedComponent)
    exact g.toEquiv.nontrivial
  · show surfaceRankWeight K₂.surface < _
    rw [surfaceRankWeight_congr f]
    refine lt_of_le_of_lt ?_ hw
    rw [surfaceRankWeight_eq_add_of_isClopen hm hC]
    exact Nat.le_add_left _ _

/-- A lean carving with an essential half disc does not have least complexity among the lean
transverse carvings. -/
theorem HalfDisc.IsEssential.exists_complexity_lt [T2Space W] [CompactSpace W] {H : K.HalfDisc}
    (hH : H.IsEssential) (hW : IsTopologicalManifoldWithBoundary 3 W) (hlean : K.IsLean) :
    ∃ K' : Carving W, K'.IsLean ∧ K'.IsTransverse ∧ K'.complexity < K.complexity := by
  have := hW.secondCountable
  obtain ⟨n⟩ := hH.nonempty_notch
  obtain ⟨K₁, h₁, hlt⟩ := exists_lean_carving hW n hlean
  obtain ⟨K₂, h₂, -, -, -, -, hc, ht⟩ := K₁.exists_isTransverse hW
  exact ⟨K₂, h₂ h₁, ht, hc ▸ hlt⟩

end Canon.Carving

end
