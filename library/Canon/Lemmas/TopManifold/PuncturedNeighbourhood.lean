/-
Punctured neighbourhoods of boundary points, and a criterion for a point not to be one.
-/
import Canon.TopManifold.Boundary
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Punctured neighbourhoods of boundary points

A boundary point of a space, seen as a manifold of dimension `n`, has arbitrarily small
neighbourhoods that stay connected when the point is removed: a half ball without a point of its
flat side is star-shaped.  So a point at which two pieces of a space meet, such as the point at
which a curve is attached to a surface, or a point of a curve, is not a boundary point of the
space in any dimension.

## Main statements

* `TopManifold.exists_nhds_isPreconnected_diff_singleton`: the punctured neighbourhoods.
* `TopManifold.notMem_boundary_of_sign`: a point near which a continuous function that vanishes
  only at the point takes both signs is not a boundary point.
* `TopManifold.exists_mem_of_continuousAt`: a curve through a point meets every neighbourhood of
  the point at small positive times.
-/

open Set Topology

namespace TopManifold

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]

/-- A half ball of the closed half-space, centred on the bounding hyperplane, stays preconnected
when its centre is removed. -/
theorem isPreconnected_halfSpace_ball_diff_singleton (v : EuclideanHalfSpace n) (hv : v.1 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    IsPreconnected ((Subtype.val ⁻¹' Metric.ball v.1 ε : Set (EuclideanHalfSpace n)) \ {v}) := by
  have hind : IsInducing (Subtype.val : EuclideanHalfSpace n → EuclideanSpace ℝ (Fin n)) :=
    IsInducing.subtypeVal
  rw [← hind.isPreconnected_image]
  set c : EuclideanSpace ℝ (Fin n) := v.1 + (ε / 2) • EuclideanSpace.single 0 (1 : ℝ) with hc
  have hc0 : c 0 = ε / 2 := by simp [hc, hv]
  have hcball : c ∈ Metric.ball v.1 ε := by
    rw [Metric.mem_ball, hc, dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single,
      norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have himage : Subtype.val '' ((Subtype.val ⁻¹' Metric.ball v.1 ε :
      Set (EuclideanHalfSpace n)) \ {v}) =
      {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0 ∧ y ∈ Metric.ball v.1 ε ∧ y ≠ v.1} := by
    ext y
    constructor
    · rintro ⟨u, ⟨hu, hne⟩, rfl⟩
      exact ⟨u.2, hu, fun h => hne (Subtype.ext h)⟩
    · rintro ⟨h0, hy, hne⟩
      exact ⟨⟨y, h0⟩, ⟨hy, fun h => hne (congrArg Subtype.val h)⟩, rfl⟩
  rw [himage]
  have hstar : StarConvex ℝ c
      {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0 ∧ y ∈ Metric.ball v.1 ε ∧ y ≠ v.1} := by
    intro y hy a b ha hb hab
    obtain ⟨hy0, hyball, hyne⟩ := hy
    have h0 : (a • c + b • y) 0 = a * (ε / 2) + b * y 0 := by simp [hc0]
    refine ⟨?_, (convex_ball v.1 ε).starConvex hcball hyball ha hb hab, fun h => ?_⟩
    · rw [h0]
      positivity
    · have h1 : a * (ε / 2) + b * y 0 = 0 := by rw [← h0, h, hv]
      have h2 : 0 ≤ b * y 0 := mul_nonneg hb hy0
      have h3 : a * (ε / 2) = 0 := by nlinarith [mul_nonneg ha (half_pos hε).le]
      have ha0 : a = 0 := by
        rcases mul_eq_zero.1 h3 with h | h
        · exact h
        · linarith
      have hb1 : b = 1 := by linarith
      rw [ha0, hb1, zero_smul, zero_add, one_smul] at h
      exact hyne h
  refine (hstar.isPathConnected ⟨?_, hcball, fun h => ?_⟩).isConnected.isPreconnected
  · rw [hc0]
    positivity
  · have h1 : c 0 = v.1 0 := by rw [h]
    rw [hc0, hv] at h1
    linarith

/-- A boundary point of a space, in any dimension, has arbitrarily small neighbourhoods that stay
preconnected when the point is removed. -/
theorem exists_nhds_isPreconnected_diff_singleton {x : X} (hx : x ∈ boundary n X) {U : Set X}
    (hU : U ∈ 𝓝 x) : ∃ W ⊆ U, W ∈ 𝓝 x ∧ IsPreconnected (W \ {x}) := by
  obtain ⟨Φ, hxs, hx0⟩ := hx
  have hvt : Φ x ∈ Φ.target := Φ.map_source hxs
  have hN : Φ.target ∩ Φ.symm ⁻¹' U ∈ 𝓝 (Φ x) := by
    refine Filter.inter_mem (Φ.open_target.mem_nhds hvt) ?_
    have hc : ContinuousAt Φ.symm (Φ x) := Φ.continuousAt_symm hvt
    exact hc.preimage_mem_nhds (by rwa [Φ.left_inv hxs])
  rw [nhds_induced, Filter.mem_comap] at hN
  obtain ⟨t, ht, hsub⟩ := hN
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 ht
  have hball : (Subtype.val ⁻¹' Metric.ball (Φ x).1 ε : Set (EuclideanHalfSpace n)) ⊆
      Φ.target ∩ Φ.symm ⁻¹' U := (preimage_mono hb).trans hsub
  have hopen : IsOpen (Subtype.val ⁻¹' Metric.ball (Φ x).1 ε : Set (EuclideanHalfSpace n)) :=
    Metric.isOpen_ball.preimage continuous_subtype_val
  have hmem : Φ x ∈ (Subtype.val ⁻¹' Metric.ball (Φ x).1 ε : Set (EuclideanHalfSpace n)) :=
    Metric.mem_ball_self hε
  refine ⟨Φ.symm '' (Subtype.val ⁻¹' Metric.ball (Φ x).1 ε), ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (hball hu).2
  · exact (Φ.isOpen_image_symm_of_subset_target hopen fun u hu => (hball hu).1).mem_nhds
      ⟨Φ x, hmem, Φ.left_inv hxs⟩
  · have himg : Φ.symm '' (Subtype.val ⁻¹' Metric.ball (Φ x).1 ε) \ {x} =
        Φ.symm '' ((Subtype.val ⁻¹' Metric.ball (Φ x).1 ε : Set (EuclideanHalfSpace n)) \
          {Φ x}) := by
      ext y
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hne⟩
        refine ⟨u, ⟨hu, fun h => hne ?_⟩, rfl⟩
        rw [mem_singleton_iff] at h ⊢
        rw [h, Φ.left_inv hxs]
      · rintro ⟨u, ⟨hu, hne⟩, rfl⟩
        refine ⟨⟨u, hu, rfl⟩, fun h => hne ?_⟩
        rw [mem_singleton_iff] at h ⊢
        rw [← Φ.right_inv (hball hu).1, h]
    rw [himg]
    exact (isPreconnected_halfSpace_ball_diff_singleton (Φ x) hx0 hε).image _
      (Φ.continuousOn_symm.mono fun u hu => (hball hu.1).1)

/-- A point `x` is not a boundary point, in any dimension, if on some neighbourhood of `x` a
continuous real function vanishes at `x` only and takes positive and negative values arbitrarily
close to `x`: removing `x` disconnects all its small neighbourhoods. -/
theorem notMem_boundary_of_sign {x : X} {U : Set X} (hU : U ∈ 𝓝 x) (g : X → ℝ)
    (hg : ContinuousOn g U) (h0 : ∀ y ∈ U, y ≠ x → g y ≠ 0)
    (hgx : g x = 0) (hpos : ∀ W ∈ 𝓝 x, ∃ y ∈ W, 0 < g y) (hneg : ∀ W ∈ 𝓝 x, ∃ y ∈ W, g y < 0) :
    x ∉ boundary n X := by
  intro hx
  obtain ⟨W, hWU, hW, hpre⟩ := exists_nhds_isPreconnected_diff_singleton hx hU
  obtain ⟨y, hyW, hy⟩ := hpos W hW
  obtain ⟨z, hzW, hz⟩ := hneg W hW
  have hy' : y ∈ W \ {x} := ⟨hyW, fun h => by
    rw [mem_singleton_iff.1 h, hgx] at hy
    exact lt_irrefl _ hy⟩
  have hz' : z ∈ W \ {x} := ⟨hzW, fun h => by
    rw [mem_singleton_iff.1 h, hgx] at hz
    exact lt_irrefl _ hz⟩
  obtain ⟨w, hw, hw0⟩ := hpre.intermediate_value hz' hy' (hg.mono (sdiff_subset.trans hWU))
    ⟨hz.le, hy.le⟩
  exact h0 w (hWU hw.1) hw.2 hw0

/-- A curve `γ` that is continuous at `0` meets every neighbourhood of `γ 0` at some time in any
interval `(0, δ)`. -/
theorem exists_mem_of_continuousAt {γ : ℝ → X} (hγ : ContinuousAt γ 0) {W : Set X}
    (hW : W ∈ 𝓝 (γ 0)) {δ : ℝ} (hδ : 0 < δ) : ∃ t, 0 < t ∧ t < δ ∧ γ t ∈ W := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hγ.preimage_mem_nhds hW)
  refine ⟨min ε δ / 2, by positivity, ?_, hball ?_⟩
  · linarith [min_le_right ε δ, lt_min hε hδ]
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith [min_le_left ε δ, lt_min hε hδ]

end TopManifold
