import Canon.Lemmas.Surface.EdgeGluingSection
import Canon.Lemmas.Surface.EdgeGluingWall
import Canon.Lemmas.Surface.PuncturedBoundary
import Canon.Lemmas.Skein.Wall.WallArcChart
import Canon.Lemmas.Skein.Wall.WallComponents
import Canon.Lemmas.Topology.LineOrCircle

/-!
# A compact part of a seam lies in one wall chart

The seam of an edge gluing of punctured bordered surfaces is an open arc: the glued edge is a
boundary component, and none of these is compact.  Hence every compact part of the seam lies
between two of its points, and so in the domain of one wall chart.

## Main results

* `Surface.IsEdgeGluing.not_isCompact_image`: the seam is not compact.
* `Surface.IsEdgeGluing.nonempty_homeomorph_image_real`: the seam is homeomorphic to the line.
* `Surface.IsEdgeGluing.exists_isWallChart_subset_source`: one chart for a compact part.
-/

open scoped Manifold ContDiff Topology
open Set Function

universe u

namespace Surface.IsEdgeGluing

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S}

/-- The seam of an edge gluing is not compact. -/
theorem not_isCompact_image (h : IsEdgeGluing o₀ o a b pr) : ¬ IsCompact (pr '' a) := by
  intro hc
  have := h.t2Space
  -- the edge itself is compact
  have hemb : Topology.IsClosedEmbedding (a.domRestrict pr) :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (h.isQuotientMap.continuous.comp continuous_subtype_val)
      (injOn_iff_injective.1 h.injOn_left)
      (h.isClosedMap.comp h.isClosed_left.isClosedEmbedding_subtypeVal.isClosedMap)
  have hrange : range (a.domRestrict pr) = pr '' a := by rw [Set.range_domRestrict]
  have hca : IsCompact a := by
    rw [isCompact_iff_isCompact_univ, hemb.isInducing.isCompact_iff, image_univ, hrange]
    exact hc
  obtain ⟨S', _, _, _, o', e, ⟨K, _, _, _, oK, P, U, e', _, _, hP, -, hB, hU, -⟩, -⟩ :=
    h.2.2.2.2.2.2.2.2.2.2
  have hf : Topology.IsOpenEmbedding fun x : S₀ => ((e' (e x) : U) : K) :=
    U.isOpen.isOpenEmbedding_subtypeVal.comp
      (e.toHomeomorph.trans e'.toHomeomorph).isOpenEmbedding
  have hr : range (fun x : S₀ => ((e' (e x) : U) : K)) = Pᶜ := by
    rw [← hU, show (fun x : S₀ => ((e' (e x) : U) : K)) =
      Subtype.val ∘ (e.toHomeomorph.trans e'.toHomeomorph) from rfl,
      (e.toHomeomorph.trans e'.toHomeomorph).surjective.range_comp]
    exact Subtype.range_coe
  obtain ⟨⟨x, hx, rfl⟩, -⟩ := h
  exact (forall_not_isCompact_connectedComponentIn_boundary_iff hP hf hr).2 hB x hx hca

/-- The seam of an edge gluing is homeomorphic to the line. -/
theorem nonempty_homeomorph_image_real (h : IsEdgeGluing o₀ o a b pr) :
    Nonempty (↥(pr '' a) ≃ₜ ℝ) := by
  have := h.t2Space
  have := h.secondCountableTopology
  have : ConnectedSpace ↥(pr '' a) := isConnected_iff_connectedSpace.1
    ⟨by obtain ⟨⟨x, hx, rfl⟩, -⟩ := h; exact ⟨_, x, mem_connectedComponentIn hx, rfl⟩,
      h.isPreconnected_image⟩
  refine (OpenArc.nonempty_homeomorph_real_or_circle fun z => ?_).resolve_right fun ⟨φ⟩ => ?_
  · obtain ⟨e, ψ, hψ, hze⟩ := h.isWallCurve.exists_isWallChart (by simp) o z.1 z.2
    have hin : ∀ t : ℝ, e.symm (EuclideanSpace.single (1 : Fin 2) t) ∈ e.source ∧
        e.symm (EuclideanSpace.single (1 : Fin 2) t) ∈ pr '' a := fun t => by
      have hs := e.map_target
        (hψ.isFibreChart.target_eq.symm ▸ mem_univ (EuclideanSpace.single (1 : Fin 2) t))
      refine ⟨hs, (hψ.mem_wall_iff _ hs).2 ?_⟩
      rw [e.right_inv (hψ.isFibreChart.target_eq.symm ▸ mem_univ _)]
      simp
    let g : ℝ → ↥(pr '' a) := fun t =>
      ⟨e.symm (EuclideanSpace.single (1 : Fin 2) t), (hin t).2⟩
    have hgc : Continuous g :=
      ((hψ.isFibreChart.continuous_symm).comp
        (((ContinuousLinearMap.toSpanSingleton ℝ
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).continuous).congr fun t => by
            ext i; fin_cases i <;> simp)).subtype_mk _
    let G : Set ↥(pr '' a) := Subtype.val ⁻¹' e.source
    have hG : IsOpen G := e.open_source.preimage continuous_subtype_val
    have hcont : Continuous fun w : G => e (w.1 : S) 1 := by
      have h2 : Continuous fun w : G => e (w.1 : S) :=
        e.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
          fun w => w.2
      exact (PiLp.continuous_apply 2 _ (1 : Fin 2)).comp h2
    have key : ∀ w : G, g (e (w.1 : S) 1) = w.1 := fun w => by
      refine Subtype.ext ?_
      have h0 := (hψ.mem_wall_iff _ w.2).1 w.1.2
      show e.symm (EuclideanSpace.single (1 : Fin 2) (e (w.1 : S) 1)) = _
      rw [show EuclideanSpace.single (1 : Fin 2) (e (w.1 : S) 1) = e (w.1 : S) from ?_]
      · exact e.left_inv w.2
      · ext i; fin_cases i <;> simp [h0]
    let φ : ℝ ≃ₜ G :=
      { toFun := fun t => ⟨g t, (hin t).1⟩
        invFun := fun w => e (w.1 : S) 1
        left_inv := fun t => by
          show e (e.symm (EuclideanSpace.single (1 : Fin 2) t)) 1 = t
          rw [e.right_inv (hψ.isFibreChart.target_eq.symm ▸ mem_univ _)]
          simp
        right_inv := fun w => Subtype.ext (key w)
        continuous_toFun := hgc.subtype_mk _
        continuous_invFun := hcont }
    exact ⟨g, hG.isOpenEmbedding_subtypeVal.comp φ.isOpenEmbedding,
      e (z : S) 1, key ⟨z, hze⟩⟩
  · exact h.not_isCompact_image (isCompact_iff_compactSpace.2 φ.symm.compactSpace)

/-- **A compact part of the seam lies in one wall chart.** -/
theorem exists_isWallChart_subset_source (h : IsEdgeGluing o₀ o a b pr) {L : Set S}
    (hL : IsCompact L) :
    ∃ e ψ, Skein.KRel.IsWallChart o (pr '' a) e ψ ∧ L ∩ pr '' a ⊆ e.source := by
  have := h.t2Space
  obtain ⟨φ⟩ := h.nonempty_homeomorph_image_real
  obtain ⟨M, hM⟩ := ((h.isClosed_image.isClosedEmbedding_subtypeVal.isCompact_preimage hL).image
    φ.continuous).isBounded.exists_norm_le
  set x : ↥(pr '' a) := φ.symm (-|M|) with hxd
  set y : ↥(pr '' a) := φ.symm |M| with hyd
  have hcc : connectedComponentIn (pr '' a) (x : S) = pr '' a :=
    (connectedComponentIn_subset _ _).antisymm
      (h.isPreconnected_image.subset_connectedComponentIn x.2 subset_rfl)
  obtain ⟨e, ψ, hψ, hxe, hye⟩ :=
    h.isWallCurve.exists_isWallChart_of_mem_connectedComponentIn (by simp) o x.2
      (by rw [hcc]; exact y.2)
  refine ⟨e, ψ, hψ, fun z hz => ?_⟩
  -- the part of the seam in the chart is connected, so it contains what lies between
  have himg : pr '' a ∩ e.source =
      e.symm '' {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0} := by
    ext w
    constructor
    · rintro ⟨hw, hwe⟩
      exact ⟨e w, (hψ.mem_wall_iff w hwe).1 hw, e.left_inv hwe⟩
    · rintro ⟨v, hv, rfl⟩
      have hvt : v ∈ e.target := hψ.isFibreChart.target_eq.symm ▸ mem_univ v
      refine ⟨(hψ.mem_wall_iff _ (e.map_target hvt)).2 ?_, e.map_target hvt⟩
      rw [e.right_inv hvt]
      exact hv
  have hline : IsPreconnected {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0} :=
    ((LinearMap.ker (EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap).convex).isPreconnected
  have hpre : IsPreconnected (φ '' (Subtype.val ⁻¹' e.source)) := by
    refine IsPreconnected.image ?_ _ φ.continuous.continuousOn
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_comm, himg]
    exact hline.image _ hψ.isFibreChart.continuous_symm.continuousOn
  have hb : |φ ⟨z, hz.2⟩| ≤ |M| :=
    (hM _ ⟨⟨z, hz.2⟩, hz.1, rfl⟩).trans (le_abs_self M)
  obtain ⟨w, hw, hwz⟩ := hpre.Icc_subset (a := -|M|) (b := |M|)
    ⟨x, hxe, by simp [hxd]⟩ ⟨y, hye, by simp [hyd]⟩ (abs_le.1 hb)
  rw [φ.injective hwz] at hw
  exact hw

end Surface.IsEdgeGluing
