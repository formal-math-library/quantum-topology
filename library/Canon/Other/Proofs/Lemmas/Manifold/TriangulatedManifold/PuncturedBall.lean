import Canon.Other.Proofs.Lemmas.Knot.Linking.LocalMeridianTurns
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Punctured balls in a three-manifold

Every point of a topological three-manifold with boundary has arbitrarily small neighbourhoods
that stay simply connected when the point is removed: a punctured ball at an interior point, and a
half ball without a point of its bottom, which is star-shaped, at a boundary point.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.exists_isOpen_isSimplyConnected_diff`
-/

open Set Topology Metric

namespace Canon

private abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- A punctured ball of space is simply connected. -/
theorem isSimplyConnected_ball_diff (p : V3) {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (ball p r \ {p}) := by
  let e : OpenPartialHomeomorph V3 V3 := OpenPartialHomeomorph.univBall p r
  have he : e '' {v : V3 | v ≠ 0} = ball p r \ {p} := by
    have h0 : e 0 = p := OpenPartialHomeomorph.univBall_apply_zero p r
    have hs : e.source = univ := OpenPartialHomeomorph.univBall_source p r
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, fun h => hw (e.injOn (hs ▸ mem_univ w) (hs ▸ mem_univ 0) (h.trans h0.symm))⟩
      rw [← OpenPartialHomeomorph.univBall_target p hr]
      exact e.map_source (hs ▸ mem_univ w)
    · rintro ⟨hv, hne⟩
      rw [← OpenPartialHomeomorph.univBall_target p hr] at hv
      refine ⟨e.symm v, fun h => hne ?_, e.right_inv hv⟩
      exact (e.right_inv hv).symm.trans ((congrArg e h).trans h0)
  let φ : {v : V3 | v ≠ 0} ≃ₜ ↥(ball p r \ {p}) := e.homeomorphOfImageSubsetSource
    (by
      rw [show e.source = univ from OpenPartialHomeomorph.univBall_source p r]
      exact subset_univ _)
    he
  have : SimplyConnectedSpace {v : V3 | v ≠ 0} := simplyConnectedSpace_punctured
  exact φ.symm.toHomotopyEquiv.simplyConnectedSpace

/-- A half ball without its centre is simply connected, the centre being on the bottom. -/
theorem isSimplyConnected_halfBall_diff (p : V3) (hp : p 0 = 0) {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (({v : V3 | 0 ≤ v 0} ∩ ball p r) \ {p}) := by
  set c : V3 := p + EuclideanSpace.single 0 (r / 2) with hc
  have hc0 : c 0 = r / 2 := by simp [hc, hp]
  have hcr : c ∈ ball p r := by
    simp [hc, abs_of_pos hr]
    linarith
  have hstar : StarConvex ℝ c (({v : V3 | 0 ≤ v 0} ∩ ball p r) \ {p}) := by
    rintro v ⟨⟨hv0, hvr⟩, hvp⟩ a b ha hb hab
    refine ⟨⟨?_, (convex_ball p r) hcr hvr ha hb hab⟩, fun h => ?_⟩
    · simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc0]
      exact add_nonneg (mul_nonneg ha (by linarith)) (mul_nonneg hb hv0)
    · have h0 : a * (r / 2) + b * v 0 = 0 := by
        have := congrArg (fun w : V3 => w 0) (mem_singleton_iff.1 h)
        simpa [hc0, hp] using this
      have ha0 : a = 0 := by nlinarith [mul_nonneg hb hv0]
      have hb1 : b = 1 := by linarith
      exact hvp (by simpa [ha0, hb1] using h)
  have hne : (({v : V3 | 0 ≤ v 0} ∩ ball p r) \ {p}).Nonempty := by
    refine ⟨c, ⟨?_, hcr⟩, fun h => ?_⟩
    · simp only [mem_ofPred_eq, hc0]
      linarith
    · have := congrArg (fun w : V3 => w 0) (mem_singleton_iff.1 h)
      simp [hc0, hp] at this
      linarith
  have := hstar.contractibleSpace hne
  exact SimplyConnectedSpace.ofContractible _

/-- Every point of a three-manifold with boundary has arbitrarily small open neighbourhoods which
are simply connected without the point. -/
theorem IsTopologicalManifoldWithBoundary.exists_isOpen_isSimplyConnected_diff {M : Type*}
    [TopologicalSpace M] (hM : IsTopologicalManifoldWithBoundary 3 M) (x : M) {U : Set M}
    (hU : U ∈ 𝓝 x) : ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ U ∧ IsSimplyConnected (B \ {x}) := by
  obtain ⟨e, he⟩ := hM.exists_chart x
  set W := e '' (e.source ∩ interior U) with hWdef
  have hW : IsOpen W := e.isOpen_image_of_subset_source
    (e.open_source.inter isOpen_interior) inter_subset_left
  have hxW : e x ∈ W := mem_image_of_mem e ⟨he, mem_interior_iff_mem_nhds.2 hU⟩
  obtain ⟨V, hV, hVW⟩ := isOpen_induced_iff.1 hW
  rw [← hVW] at hxW
  obtain ⟨r₀, hr₀, hball'⟩ := Metric.isOpen_iff.1 hV _ hxW
  have hball : ∀ q : EuclideanHalfSpace 3, q.val ∈ ball (e x).val r₀ → q ∈ W := fun q hq =>
    hVW ▸ hball' hq
  -- a radius below the height of the point, unless it is on the boundary
  obtain ⟨r, hr, hrr₀, hsc⟩ : ∃ r, 0 < r ∧ r ≤ r₀ ∧
      IsSimplyConnected (({v : V3 | 0 ≤ v 0} ∩ ball (e x).val r) \ {(e x).val}) := by
    rcases (e x).2.eq_or_lt with h | h
    · exact ⟨r₀, hr₀, le_rfl, isSimplyConnected_halfBall_diff _ h.symm hr₀⟩
    · refine ⟨min r₀ ((e x).val 0), lt_min hr₀ h, min_le_left _ _, ?_⟩
      have hsub : {v : V3 | 0 ≤ v 0} ∩ ball (e x).val (min r₀ ((e x).val 0)) =
          ball (e x).val (min r₀ ((e x).val 0)) := by
        refine inter_eq_right.2 fun v hv => ?_
        rw [mem_ball, dist_eq_norm] at hv
        have h1 : ‖(v - (e x).val) 0‖ ≤ ‖v - (e x).val‖ := PiLp.norm_apply_le _ 0
        rw [Real.norm_eq_abs, PiLp.sub_apply] at h1
        have h2 := min_le_right r₀ ((e x).val 0)
        show 0 ≤ v 0
        linarith [abs_le.1 (h1.trans hv.le)]
      rw [hsub]
      exact isSimplyConnected_ball_diff _ (lt_min hr₀ h)
  set B := e.source ∩ e ⁻¹' (Subtype.val ⁻¹' ball (e x).val r) with hBdef
  refine ⟨B, e.isOpen_inter_preimage (isOpen_ball.preimage continuous_subtype_val),
    ⟨he, mem_ball_self hr⟩, fun y hy => ?_, ?_⟩
  · have hm : e y ∈ W := hball _ (ball_subset_ball hrr₀ hy.2)
    obtain ⟨z, hz, hzy⟩ := hm
    rw [← e.injOn hz.1 hy.1 hzy]
    exact interior_subset hz.2
  · have himg : e '' (B \ {x}) = Subtype.val ⁻¹' (ball (e x).val r \ {(e x).val}) := by
      ext q
      constructor
      · rintro ⟨y, ⟨⟨hys, hyb⟩, hyx⟩, rfl⟩
        exact ⟨hyb, fun h => hyx (e.injOn hys he (Subtype.ext h))⟩
      · rintro ⟨hq, hqx⟩
        obtain ⟨y, hy, rfl⟩ := hball _ (ball_subset_ball hrr₀ hq)
        exact ⟨y, ⟨⟨hy.1, hq⟩, fun h => hqx (congrArg (fun z => (e z).val) h)⟩, rfl⟩
    let φ₁ : ↥(B \ {x}) ≃ₜ _ := e.homeomorphOfImageSubsetSource
      (fun y hy => hy.1.1) himg
    let φ₂ := (IsEmbedding.subtypeVal (p := fun v : V3 => 0 ≤ v 0)).homeomorphImage
      (Subtype.val ⁻¹' (ball (e x).val r \ {(e x).val}))
    have hval : Subtype.val '' (Subtype.val ⁻¹' (ball (e x).val r \ {(e x).val}) :
        Set (EuclideanHalfSpace 3)) = ({v : V3 | 0 ≤ v 0} ∩ ball (e x).val r) \ {(e x).val} := by
      exact (Subtype.image_preimage_coe {v : V3 | 0 ≤ v 0} _).trans
        (inter_sdiff_assoc _ _ _).symm
    have : SimplyConnectedSpace ↥(({v : V3 | 0 ≤ v 0} ∩ ball (e x).val r) \ {(e x).val}) := hsc
    exact ((φ₁.trans φ₂).trans (Homeomorph.setCongr hval)).toHomotopyEquiv.simplyConnectedSpace

end Canon
