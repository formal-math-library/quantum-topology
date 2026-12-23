import Canon.Other.Proofs.Knot.Manifold.ProperLink
import Canon.Other.Proofs.Lemmas.Knot.HalfSpaceCurves
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Proper immersions of one-manifolds

The single conditions of a proper immersion and of a proper link, and elementary facts about
vectors tangent to the boundary: they are preserved by scaling and by maps that carry boundary to
boundary, a vector with a component across the boundary is not tangent, and in a manifold modelled
on a half-space the tangent ones are those with vanishing first coordinate.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {c a : ℕ}
  {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M}

namespace IsProperImmersionFamily

variable (h : IsProperImmersionFamily J circle arc)
include h

theorem circle_smooth : ∀ i, ContMDiff 𝓘(ℝ) J ∞ (circle i) := h.1

theorem circle_periodic : ∀ i, Function.Periodic (circle i) 1 := h.2.1

theorem circle_velocity : ∀ i t, curveVelocity J (circle i) t ≠ 0 := h.2.2.1

theorem circle_interior : ∀ i t, J.IsInteriorPoint (circle i t) := h.2.2.2.1

theorem arc_smooth : ∀ i, ContMDiffOn 𝓘(ℝ) J ∞ (arc i) (Icc 0 1) := h.2.2.2.2.1

theorem arc_velocity : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ) J (arc i) (Icc 0 1) t (1 : ℝ) ≠ 0 := h.2.2.2.2.2.1

theorem arc_boundary : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, J.IsBoundaryPoint (arc i t) ↔ t = 0 ∨ t = 1 :=
  h.2.2.2.2.2.2.1

theorem arc_transverse : ∀ i, ∀ t ∈ ({0, 1} : Set ℝ),
    ¬IsTangentToBoundary J (arc i t) (mfderivWithin 𝓘(ℝ) J (arc i) (Icc 0 1) t (1 : ℝ)) :=
  h.2.2.2.2.2.2.2

end IsProperImmersionFamily

/-- In a manifold without boundary immersed circles are a proper immersion. -/
theorem isProperImmersionFamily_of_circles [BoundarylessManifold J M]
    (hs : ∀ i, ContMDiff 𝓘(ℝ) J ∞ (circle i)) (hp : ∀ i, Function.Periodic (circle i) 1)
    (hv : ∀ i t, curveVelocity J (circle i) t ≠ 0) (arc : Fin 0 → ℝ → M) :
    IsProperImmersionFamily J circle arc :=
  ⟨hs, hp, hv, fun _ _ => BoundarylessManifold.isInteriorPoint, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

namespace IsProperLinkFamily

variable [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M]
  (h : IsProperLinkFamily J circle arc)
include h

theorem circle_smooth : ∀ i, ContMDiff 𝓘(ℝ) J ∞ (circle i) :=
  h.toIsProperImmersionFamily.circle_smooth

theorem circle_periodic : ∀ i, Function.Periodic (circle i) 1 :=
  h.toIsProperImmersionFamily.circle_periodic

theorem circle_velocity : ∀ i t, curveVelocity J (circle i) t ≠ 0 :=
  h.toIsProperImmersionFamily.circle_velocity

theorem circle_interior : ∀ i t, J.IsInteriorPoint (circle i t) :=
  h.toIsProperImmersionFamily.circle_interior

theorem arc_smooth : ∀ i, ContMDiffOn 𝓘(ℝ) J ∞ (arc i) (Icc 0 1) :=
  h.toIsProperImmersionFamily.arc_smooth

theorem arc_velocity : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ) J (arc i) (Icc 0 1) t (1 : ℝ) ≠ 0 :=
  h.toIsProperImmersionFamily.arc_velocity

theorem arc_boundary : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, J.IsBoundaryPoint (arc i t) ↔ t = 0 ∨ t = 1 :=
  h.toIsProperImmersionFamily.arc_boundary

theorem arc_transverse : ∀ i, ∀ t ∈ ({0, 1} : Set ℝ),
    ¬IsTangentToBoundary J (arc i t) (mfderivWithin 𝓘(ℝ) J (arc i) (Icc 0 1) t (1 : ℝ)) :=
  h.toIsProperImmersionFamily.arc_transverse

end IsProperLinkFamily

/-- Multiples of a tangent vector are tangent. -/
theorem IsTangentToBoundary.smul {x : M} {v : E}
    (h : IsTangentToBoundary J x v) (r : ℝ) : IsTangentToBoundary J x (r • v) := by
  obtain ⟨α, l, hl, k, d, hd, hs, hk⟩ := exists_fun_of_mem_tangentConeAt h
  have hk' := hk.const_smul r
  exact mem_tangentConeAt_of_seq l (fun n => r * k n) d hd hs (by simpa only [smul_smul] using hk')

/-- A non-zero multiple of a vector that is not tangent is not tangent. -/
theorem not_isTangentToBoundary_smul {x : M} {v : E} {r : ℝ} (hr : r ≠ 0)
    (h : ¬IsTangentToBoundary J x v) : ¬IsTangentToBoundary J x (r • v) := fun h' =>
  h (inv_smul_smul₀ hr v ▸ h'.smul r⁻¹)

/-- A vector on which a functional does not vanish is not tangent, if the functional is constant
on the frontier of the model. -/
theorem not_isTangentToBoundary_of_apply_ne_zero {x : M} {v : E} (l : E →L[ℝ] ℝ)
    (hl : ∀ y ∈ frontier (range J), l y = l (extChartAt J x x)) (hv : l v ≠ 0) :
    ¬IsTangentToBoundary J x v := fun h => by
  obtain ⟨α, L, hL, k, d, hd, hs, hk⟩ := exists_fun_of_mem_tangentConeAt h
  refine hv (tendsto_nhds_unique_of_eventuallyEq ((l.continuous.tendsto _).comp hk)
    (tendsto_const_nhds (x := (0 : ℝ))) (hs.mono fun n hn => ?_))
  have := hl _ hn
  rw [map_add, add_eq_left] at this
  simp [this]

/-- In a manifold modelled on a half-space, the vectors tangent to the boundary at a boundary
point are those with vanishing first coordinate. -/
theorem isTangentToBoundary_euclideanHalfSpace_iff {n : ℕ} [NeZero n] {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] {x : M}
    (hx : (𝓡∂ n).IsBoundaryPoint x) (v : EuclideanSpace ℝ (Fin n)) :
    IsTangentToBoundary (𝓡∂ n) x v ↔ v 0 = 0 := by
  set x₀ := extChartAt (𝓡∂ n) x x
  have h0 : x₀ 0 = 0 := by
    have : x₀ ∈ frontier (range (𝓡∂ n)) := hx
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at this
    exact this.symm
  refine ⟨fun h => by_contra fun hv => not_isTangentToBoundary_of_apply_ne_zero
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)) (fun y hy => ?_) hv h, fun hv => ?_⟩
  · rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hy
    exact hy.symm.trans h0.symm
  · refine mem_tangentConeAt_of_add_smul_mem (c := fun r : ℝ => r) (l := 𝓝[≠] 0) tendsto_id
      (Eventually.of_forall fun r => ?_)
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    show (0 : ℝ) = (x₀ + r • v) 0
    simp [h0, hv]

/-- The differential of a map that carries boundary points to boundary points carries tangent
vectors to tangent vectors. -/
theorem IsTangentToBoundary.mfderiv [IsManifold J ∞ M] {f : M → M} {x : M}
    (hf : MDifferentiableAt J J f x)
    (hb : ∀ y, J.IsBoundaryPoint y → J.IsBoundaryPoint (f y)) {v : E}
    (hv : IsTangentToBoundary J x v) : IsTangentToBoundary J (f x) (mfderiv J J f x v) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set x₀ := extChartAt J x x
  set g := writtenInExtChartAt J J x f
  have hd : HasFDerivWithinAt g (_root_.mfderiv J J f x) (range J) x₀ := hf.hasMFDerivAt.2
  set S := frontier (range J) ∩ ((extChartAt J x).target ∩
    (extChartAt J x).symm ⁻¹' (f ⁻¹' (extChartAt J (f x)).source))
  have hS : S ⊆ range J := fun y hy => J.isClosed_range.frontier_subset hy.1
  have hmap : g '' S ⊆ frontier (range J) := by
    rintro _ ⟨y, ⟨hy, hyt, hyf⟩, rfl⟩
    set p := (extChartAt J x).symm y
    have hp : p ∈ (chartAt H x).source := by
      simpa only [extChartAt_source] using (extChartAt J x).map_target hyt
    have hfp : f p ∈ (chartAt H (f x)).source := by
      simpa only [mem_preimage, extChartAt_source] using hyf
    have hpb : J.IsBoundaryPoint p := by
      rw [J.isBoundaryPoint_iff_not_isInteriorPoint,
        J.isInteriorPoint_iff_of_mem_atlas hn (chart_mem_atlas H x) hp]
      show (extChartAt J x) p ∉ _
      rw [(extChartAt J x).right_inv hyt]
      exact fun hi => hy.2 (OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ hi)
    have hfb := hb p hpb
    rw [J.isBoundaryPoint_iff_not_isInteriorPoint,
      J.isInteriorPoint_iff_of_mem_atlas hn (chart_mem_atlas H (f x)) hfp] at hfb
    refine ⟨subset_closure ?_, fun hi => hfb ?_⟩
    · exact mem_range_self _
    · exact (chartAt H (f x)).mem_interior_extend_target ((chartAt H (f x)).map_source hfp) hi
  have hnhds : 𝓝[frontier (range J)] x₀ ≤ 𝓝[S] x₀ := by
    have hU : (extChartAt J x).target ∩
        (extChartAt J x).symm ⁻¹' (f ⁻¹' (extChartAt J (f x)).source) ∈ 𝓝[range J] x₀ :=
      inter_mem (extChartAt_target_mem_nhdsWithin x) (mem_nhdsWithin_of_mem_nhds
        (extChartAt_preimage_mem_nhds (hf.continuousAt.preimage_mem_nhds
          (extChartAt_source_mem_nhds _))))
    exact le_inf inf_le_left (le_principal_iff.2 (mem_of_superset
      (inter_mem self_mem_nhdsWithin (nhdsWithin_mono x₀ J.isClosed_range.frontier_subset hU))
      fun y hy => hy))
  have h := (hd.mono hS).mapsTo_tangent_cone (tangentConeAt_mono_nhds hnhds hv)
  have hg : g x₀ = extChartAt J (f x) (f x) := by simp [g, x₀, writtenInExtChartAt]
  rw [hg] at h
  exact tangentConeAt_mono hmap h

/-- Half circles meet the edge of the half-plane transversely. -/
theorem halfPlaneArc_transverse (b : ℝ) {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    ¬IsTangentToBoundary (𝓡∂ 2) (halfPlaneArc b r t)
      (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (halfPlaneArc b r) (Icc 0 1) t (1 : ℝ)) := fun hT => by
  have hI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  exact halfPlaneArc_velocity_end b hr ht ((isTangentToBoundary_euclideanHalfSpace_iff
    ((isBoundaryPoint_halfPlaneArc b hr hI).2 ht) _).1 hT)

end Canon
