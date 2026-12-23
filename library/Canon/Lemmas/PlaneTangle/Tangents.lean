/-
Tangent vectors of plane tangles.
-/
import Canon.Lemmas.PlaneTangle.Movie

/-!
# Tangent vectors of plane tangles

The normal vectors of a framed tangle of the plane are orthogonal to the velocities of the curves
that run along it.

## Main results

* `PlaneTangle.mem_tangentSpace_of_curve`: velocities are tangent vectors.
* `PlaneTangle.eqOn_iff`: framed tangles that agree in a part of the plane.
-/

open Set Filter Topology HigherBord FurtherTheorems FurtherTheorems.FramedCurves
open scoped RealInnerProductSpace

noncomputable section

namespace PlaneTangle

variable {a b c d : List Bool} {M : FramedCurves 0 a b} {N : FramedCurves 0 c d} {z : ℂ}

/-- The velocity of a curve in the tangle is a tangent vector. -/
theorem mem_tangentSpace_of_curve {γ : ℝ → ℂ} {v : ℂ} (hγ : HasDerivAt γ v 0) (h0 : γ 0 = z)
    (hM : ∀ᶠ t in 𝓝 0, γ t ∈ pic M) : flat v ∈ tangentSpace M.carrier (point z) := by
  refine mem_tangentSpace_of_hasDerivAt (γ := fun t => point (γ t)) ?_ (congrArg point h0) hM
  exact flat.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 (hγ.add_const (1 / 2))

/-- The normal vectors are orthogonal to the tangent vectors. -/
theorem inner_nor_of_mem_tangentSpace (hz : z ∈ pic M) {v : ℂ}
    (hv : flat v ∈ tangentSpace M.carrier (point z)) : ⟪nor M z, v⟫ = 0 := by
  rw [nor, M.frameAt_eq hz, ← flat.inner_map_map, flat.apply_symm_apply, real_inner_comm]
  have h : M.framing.frame ⟨point z, hz⟩ 0 ∈ (tangentSpace M.carrier (point z))ᗮ := by
    rw [← M.framing.span_frame ⟨point z, hz⟩]
    exact Submodule.subset_span (mem_range_self _)
  exact h _ hv

/-- Where the tangle is vertical its normal vector is horizontal. -/
theorem im_nor_eq_zero (h : ∀ᶠ y in 𝓝 z.im, (⟨z.re, y⟩ : ℂ) ∈ pic M) : (nor M z).im = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => z + t * Complex.I) Complex.I 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const Complex.I).const_add z
  have h2 : ∀ t : ℝ, z + t * Complex.I = ⟨z.re, z.im + t⟩ :=
    fun t => Complex.ext (by simp) (by simp)
  have h3 : Tendsto (fun t : ℝ => z.im + t) (𝓝 0) (𝓝 z.im) :=
    (continuous_const.add continuous_id).tendsto' _ _ (add_zero _)
  have h4 := inner_nor_of_mem_tangentSpace h.self_of_nhds (mem_tangentSpace_of_curve h1 (by simp)
    ((h3.eventually h).mono fun t ht => by rwa [h2]))
  simpa [Complex.inner] using h4

/-- Framed tangles have the same basis at two points when the normal vectors are the same. -/
theorem frame_eq_iff {x y : EuclideanSpace ℝ (Fin (0 + 2))} (hx : x ∈ M.carrier)
    (hy : y ∈ N.carrier) : M.framing.frame ⟨x, hx⟩ = N.framing.frame ⟨y, hy⟩ ↔
      nor M (spot x) = nor N (spot y) := by
  rw [nor, nor, point_spot, point_spot, M.frameAt_eq hx, N.frameAt_eq hy,
    flat.symm.injective.eq_iff]
  refine ⟨fun h => congrFun h 0, fun h => funext fun j => ?_⟩
  obtain rfl : j = 0 := Fin.ext (by simp)
  exact h

/-- Framed tangles that agree in a part of the plane. -/
theorem eqOn_iff {s : Set (EuclideanSpace ℝ (Fin (0 + 2)))} : M.framing.EqOn N.framing s ↔
    ∀ z, point z ∈ s → (z ∈ pic M ↔ z ∈ pic N) ∧ (z ∈ pic M → z ∈ pic N → nor M z = nor N z) := by
  constructor
  · intro h z hz
    refine ⟨(h _ hz).1, fun h1 h2 => ?_⟩
    have := (frame_eq_iff h1 h2).1 ((h _ hz).2 h1 h2)
    rwa [spot_point] at this
  · intro h x hx
    obtain ⟨h1, h2⟩ := h (spot x) (by rwa [point_spot])
    simp only [pic, mem_ofPred_eq, point_spot] at h1 h2
    exact ⟨h1, fun h3 h4 => (frame_eq_iff h3 h4).2 (h2 h3 h4)⟩

end PlaneTangle
