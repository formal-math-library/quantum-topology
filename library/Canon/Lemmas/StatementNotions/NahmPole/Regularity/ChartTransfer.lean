/-
Changes of coordinates up to the boundary.
-/
import Canon.Lemmas.StatementNotions.NahmPole.KernelRegularity.ChartChange
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.ExpansionComp

/-!
# Changes of coordinates up to the boundary

Changes of coordinates are maps that keep the boundary `y = 0`, and a function with an expansion
there may be changed for `y = 0` alone.

## Main results

* `KapustinWitten.StatementNotions.isBoundaryMap_coordsParam`: changes of coordinates keep the
  boundary.
* `KapustinWitten.StatementNotions.isPolyhomogeneousOn_congr_upperPart`: functions equal where
  `y > 0` are polyhomogeneous together.
-/

open Set Filter Topology
open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.StatementNotions

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {N : Set W}

omit [IsManifold (𝓡∂ 4) ∞ W] [ChartedSpace (EuclideanHalfSpace 4) W] in
/-- The coordinates in a chart of an open set of the manifold are relatively open. -/
theorem openExtension_inter_eq_preimage (hψc : ContinuousOn (param ψ) (domain ψ))
    (hN : IsOpen N) :
    openExtension (domain ψ ∩ param ψ ⁻¹' N) ∩ closedUpperPart = domain ψ ∩ param ψ ⁻¹' N := by
  refine openExtension_inter_closedUpperPart ?_
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq ψ
  obtain ⟨U', hU', hUe'⟩ := continuousOn_iff'.1 hψc _ hN
  exact ⟨U' ∩ U, hU'.inter hU, by rw [inter_comm, hUe', hUe, inter_assoc]; rfl⟩

/-- **A change of coordinates is a map that keeps the boundary.** -/
theorem isBoundaryMap_coordsParam (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hN : IsOpen N) (hNφ : N ⊆ φ.source)
    {V' : Set Coord} (hV' : IsOpen V') (hNV : MapsTo (coords φ) N V') :
    IsBoundaryMap (openExtension (domain ψ ∩ param ψ ⁻¹' N)) V' (coords φ ∘ param ψ) := by
  have htr := openExtension_inter_eq_preimage (contMDiffOn_param hψ).continuousOn hN
  have hsub : openExtension (domain ψ ∩ param ψ ⁻¹' N) ∩ closedUpperPart ⊆
      domain ψ ∩ param ψ ⁻¹' φ.source := fun z hz => ⟨(htr.le hz).1, hNφ (htr.le hz).2⟩
  refine ⟨isOpen_openExtension _, hV', (contDiffOn_coords_param hψ hφ).mono hsub,
    fun z hz => ?_, fun z hz h0 => ?_, fun K hK hKV => ?_⟩
  · have hz' : z ∈ domain ψ ∩ param ψ ⁻¹' N := htr ▸ hz
    exact ⟨hNV hz'.2, nonneg_of_mem_domain (coords_mem_domain (hsub hz).2)⟩
  · obtain ⟨hd, hs⟩ := hsub ⟨hz, h0.ge⟩
    exact le_antisymm (not_lt.1 fun h => h0.not_gt ((coords_param_pos_iff hψ hφ hd hs).1 h))
      (nonneg_of_mem_domain (coords_mem_domain hs))
  · obtain ⟨a, _, ha, -, h⟩ := exists_mul_le_coords_le_mul hψ hφ
      (hK.inter_right isClosed_closedUpperPart) fun z hz => hsub ⟨hKV hz.1, hz.2⟩
    exact ⟨a, ha, fun z hz => (h z ⟨hz.1, upperPart_subset hz.2⟩).1⟩

/-- Two functions equal where `y > 0` are polyhomogeneous together. -/
theorem isPolyhomogeneousOn_congr_upperPart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V : Set Coord} (hV : IsOpen V) {f f' : Coord → E}
    (hf : IsPolyhomogeneousOn (V ∩ closedUpperPart) f) (he : EqOn f f' (V ∩ upperPart)) :
    IsPolyhomogeneousOn (V ∩ closedUpperPart) f' :=
  isPolyhomogeneousOn_of_hasExpansionTo hV
    ((hf.2.1.mono fun _ hz => ⟨⟨hz.1, upperPart_subset hz.2⟩, hz.2⟩).congr fun _ hz => (he hz).symm)
    ((HasFullExpansion.of_isPolyhomogeneousOn hV hf).congr fun _ hz => he ⟨hz.1.1, hz.2⟩)

end KapustinWitten.StatementNotions

end
