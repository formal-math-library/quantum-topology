/-
Tubes of closed regular zero sets of codimension two over compact sets.
-/
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Tube.Chart

/-!
# Existence of tubes

The points of a tube chart are tube points, so over a compact set a closed regular zero set of
codimension two has a tube.

## Main results

* `Manifold.ConeTube.TubeChart.isTubePoint_map`: the points of a chart are tube points.
* `Manifold.ConeTube.exists_tube_of_isCompact`: the tube over a compact set.
-/

open Metric Filter Set Module
open scoped ContDiff Topology

noncomputable section

namespace Manifold.ConeTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Set E} {p : E} {k : ℕ}

namespace TubeChart

variable (c : TubeChart k S p)

/-- Near a point of the image the chart has a smooth inverse with values in the domain. -/
theorem exists_inverse {q : EuclideanSpace ℝ (Fin k) × ℂ} (hq : q ∈ ball 0 c.radius) :
    ∃ G : E → EuclideanSpace ℝ (Fin k) × ℂ, G (c.map q) = q ∧ ContDiffAt ℝ ∞ G (c.map q) ∧
      ∀ᶠ x in 𝓝 (c.map q), G x ∈ ball 0 c.radius ∧ c.map (G x) = x := by
  have hat := c.contDiffOn_map.contDiffAt (isOpen_ball.mem_nhds hq)
  let e : (EuclideanSpace ℝ (Fin k) × ℂ) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ c.map q).toLinearMap (c.bijective q hq)
      ).toContinuousLinearEquiv
  have he : HasFDerivAt c.map (e : _ →L[ℝ] E) q := (hat.differentiableAt (by simp)).hasFDerivAt
  let h := hat.toOpenPartialHomeomorph c.map he (by simp)
  have hsrc := hat.mem_toOpenPartialHomeomorph_source he (by simp)
  have hleft : h.symm (c.map q) = q := h.left_inv hsrc
  refine ⟨h.symm, hleft, h.contDiffAt_symm (h.map_source hsrc) (f₀' := e) ?_ ?_, ?_⟩
  · show HasFDerivAt c.map _ (h.symm (c.map q))
    rwa [hleft]
  · show ContDiffAt ℝ ∞ c.map (h.symm (c.map q))
    rwa [hleft]
  · have ht : c.map q ∈ h.target := h.map_source hsrc
    filter_upwards [h.open_target.mem_nhds ht, (h.continuousAt_symm ht).preimage_mem_nhds
      (isOpen_ball.mem_nhds (show h.symm (c.map q) ∈ ball 0 c.radius by rwa [hleft]))] with x hx hb
    exact ⟨hb, h.right_inv hx⟩

/-- The points of a chart are tube points. -/
theorem isTubePoint_map (hc : IsClosed S) {q : EuclideanSpace ℝ (Fin k) × ℂ}
    (hq : q ∈ ball 0 c.radius) : IsTubePoint S (c.map q) := by
  refine ⟨fun y hy y' hy' e e' => (c.eq_base q hq y hy e).trans (c.eq_base q hq y' hy' e').symm,
    ?_⟩
  obtain ⟨G, hGq, hG, hev⟩ := c.exists_inverse hq
  refine ContDiffAt.congr_of_eventuallyEq (f := fun x => c.base (G x).1) ?_ (hev.mono fun x hx => ?_)
  · exact (c.contDiffOn_base.contDiffAt (isOpen_ball.mem_nhds (by
      rw [hGq]; exact c.fst_mem hq))).comp (c.map q) hG.fst
  · conv_lhs => rw [← hx.2]
    exact (c.nearest_map hc hx.1).2

end TubeChart

/-- Every point near a closed regular zero set of codimension two is a tube point. -/
theorem exists_isOpen_isTubePoint (hS : IsRegularZeroSet S) (hc : IsClosed S) :
    ∃ O : Set E, IsOpen O ∧ S ⊆ O ∧ ∀ x ∈ O, IsTubePoint S x := by
  refine ⟨{x | ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, IsTubePoint S y},
    isOpen_iff_forall_mem_open.2 fun x ⟨U, hU, hx, h⟩ => ⟨U, fun y hy => ⟨U, hU, hy, h⟩, hU, hx⟩,
    fun p hp => ?_, fun x ⟨U, _, hx, h⟩ => h x hx⟩
  obtain ⟨U, F, -, -, -, -, hsurj⟩ := hS p hp
  obtain ⟨k, hk⟩ : ∃ k, finrank ℝ E = k + 2 := by
    refine ⟨finrank ℝ E - 2, (Nat.sub_add_cancel ?_).symm⟩
    have h := LinearMap.finrank_le_finrank_of_surjective (f := (fderiv ℝ F p).toLinearMap) hsurj
    rwa [Complex.finrank_real_complex] at h
  obtain ⟨c⟩ := nonempty_tubeChart hS hk hp
  refine ⟨c.map '' ball 0 c.radius, c.isOpen_image isOpen_ball subset_rfl,
    ⟨0, mem_ball_self c.radius_pos, by simp [TubeChart.map, c.base_zero]⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact c.isTubePoint_map hc hq

/-- Over a compact set a closed regular zero set of codimension two has a tube. -/
theorem exists_tube_of_isCompact (hS : IsRegularZeroSet S) (hc : IsClosed S) {C : Set E}
    (hC : IsCompact C) : ∃ ε > 0, ∀ x ∈ C, infDist x S < ε → IsTubePoint S x := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, one_pos, fun x _ _ => ⟨fun y hy => absurd hy (notMem_empty y), ?_⟩⟩
    exact (contDiffAt_const : ContDiffAt ℝ ∞
      (fun _ : E => Classical.epsilon fun _ : E => False) x).congr_of_eventuallyEq
      (.of_forall fun _ => by simp [nearest])
  obtain ⟨O, hO, hSO, h⟩ := exists_isOpen_isTubePoint hS hc
  rcases (C \ O).eq_empty_or_nonempty with he | hd
  · exact ⟨1, one_pos, fun x hx _ => h x (sdiff_eq_empty.1 he hx)⟩
  obtain ⟨x₀, hx₀, hmin⟩ := (hC.diff hO).exists_isMinOn hd (continuous_infDist_pt S).continuousOn
  refine ⟨infDist x₀ S, (hc.notMem_iff_infDist_pos hne).1 fun h' => hx₀.2 (hSO h'),
    fun x hx hlt => h x (by_contra fun hxO => (isMinOn_iff.1 hmin x ⟨hx, hxO⟩).not_gt hlt)⟩

end Manifold.ConeTube
