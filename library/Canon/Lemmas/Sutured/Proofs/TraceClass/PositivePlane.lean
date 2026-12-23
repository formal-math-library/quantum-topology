/-
Maps of the plane to the boundary of an oriented 3-manifold.
-/
import Canon.Lemmas.FloerAnalysis.HS.CircleBand
import Canon.Lemmas.Manifold.ImmersionComposite
import Canon.Lemmas.Sutured.CollarOrientation

/-!
# Positive planes

A map of the plane to the boundary of an oriented 3-manifold is positive if it is an immersion that
respects the orientation of the boundary.  A map of the plane that lifts to it is smooth, and the
sign of its Jacobian is read in the boundary.

## Main results

* `Sutured.TraceClass.IsPositivePlane`: the positive planes.
* `Sutured.TraceClass.IsPositivePlane.lift`: the lifts are smooth and have positive Jacobian where
  the lifted map makes positive frames.
-/

open Set Function Filter Topology FloerAnalysis
open scoped Manifold ContDiff Real

noncomputable section

namespace Sutured.TraceClass

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- A map of the plane to the boundary of an oriented 3-manifold is positive: an outward vector and
the images of `1` and `i` are positive frames. -/
structure IsPositivePlane (o : Manifold.Orientation (𝓡∂ 3) M) (p : ℂ → M) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ p
  mem_boundary : ∀ z, p z ∈ (𝓡∂ 3).boundary M
  positive : ∀ z ν, Manifold.IsOutwardPointing (𝓡∂ 3) (p z) ν → IsPositiveFrame o (p z)
    ![ν, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) p z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) p z Complex.I]

namespace IsPositivePlane

variable {p : ℂ → M} (hp : IsPositivePlane o p)
include hp

/-- The derivative, as a linear map to the model space. -/
theorem frameDet_eq (z a b : ℂ) (ν : TangentSpace (𝓡∂ 3) (p z)) :
    frameDet ![ν, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) p z a, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) p z b] =
      signedArea a b * frameDet ![ν, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) p z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) p z Complex.I] := by
  let D : ℂ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) p z
  have h0 : ∀ w, D w 0 = 0 := fun w => Manifold.mfderiv_apply_zero_eq_zero
    ((hp.contMDiff z).mdifferentiableAt (by simp)) BoundarylessManifold.isInteriorPoint
    (hp.mem_boundary z) w
  have hD : ∀ w : ℂ, ∀ i, D w i = w.re * D 1 i + w.im * D Complex.I i := fun w i => by
    have : D w = w.re • D 1 + w.im • D Complex.I := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      simp
    rw [this]
    rfl
  refine (frameDet_of_apply_zero (h0 a) (h0 b)).trans ?_
  refine Eq.trans ?_ (congrArg (signedArea a b * ·) (frameDet_of_apply_zero (h0 1)
    (h0 Complex.I)).symm)
  show (show E3 from ν) 0 * (D a 1 * D b 2 - D a 2 * D b 1) =
    signedArea a b * ((show E3 from ν) 0 * (D 1 1 * D Complex.I 2 - D 1 2 * D Complex.I 1))
  rw [hD a 1, hD a 2, hD b 1, hD b 2, signedArea]
  ring

/-- A positive plane is an immersion. -/
theorem injective_mfderiv (z : ℂ) : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) p z) := by
  refine (injective_iff_map_eq_zero _).2 fun (w : ℂ) hw => ?_
  obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing (hp.mem_boundary z)
  have h1 := (isPositiveFrame_iff_det _ _).1 (hp.positive z ν hν)
  have h2 := hp.frameDet_eq z w (Complex.I * w) ν
  have h0 : frameDet ![ν, (0 : TangentSpace (𝓡∂ 3) (p z)),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) p z (Complex.I * w)] = 0 := by
    refine (frameDet_of_apply_zero (p := p z) (ν := ν) (x := 0) rfl
      (Manifold.mfderiv_apply_zero_eq_zero ((hp.contMDiff z).mdifferentiableAt (by simp))
        BoundarylessManifold.isInteriorPoint (hp.mem_boundary z) _)).trans ?_
    show _ * ((0 : ℝ) * _ - (0 : ℝ) * _) = 0
    rw [zero_mul, zero_mul, sub_zero, mul_zero]
  rw [hw, h0] at h2
  have h3 : signedArea w (Complex.I * w) = 0 := (mul_eq_zero.1 h2.symm).resolve_right fun h => by
    rw [h, mul_zero] at h1
    exact h1.false
  have h4 : w.re * w.re + w.im * w.im = 0 := by
    rw [← h3, signedArea]
    simp
  exact Complex.ext (mul_self_add_mul_self_eq_zero.1 h4).1 (mul_self_add_mul_self_eq_zero.1 h4).2

/-- A continuous lift of a smooth map is smooth, and its Jacobian is positive where the map makes
positive frames. -/
theorem lift [T2Space M] {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ g) {k : ℝ × ℝ → ℂ}
    (hkc : Continuous k) (hk : ∀ u, p (k u) = g u) : ContDiff ℝ ∞ k ∧
    ∀ u, (∀ ν, Manifold.IsOutwardPointing (𝓡∂ 3) (g u) ν → IsPositiveFrame o (g u)
        ![ν, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u ((1, 0) : ℝ × ℝ),
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u ((0, 1) : ℝ × ℝ)]) →
      0 < signedArea (fderiv ℝ k u (1, 0)) (fderiv ℝ k u (0, 1)) := by
  obtain rfl : p ∘ k = g := funext hk
  have hks := Manifold.contMDiff_of_comp_immersion hp.contMDiff hp.injective_mfderiv hkc hg
  refine ⟨hks.contDiff, fun u h => ?_⟩
  obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing (hp.mem_boundary (k u))
  have h1 := h ν hν
  have hc := mfderiv_comp u ((hp.contMDiff (k u)).mdifferentiableAt (by simp))
    ((hks u).mdifferentiableAt (by simp))
  have hk' : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) k u = fderiv ℝ k u := mfderiv_eq_fderiv
  rw [hk'] at hc
  rw [hc, isPositiveFrame_iff_det] at h1
  have h2 := (isPositiveFrame_iff_det _ _).1 (hp.positive (k u) ν hν)
  have h3 := hp.frameDet_eq (k u) (fderiv ℝ k u (1, 0)) (fderiv ℝ k u (0, 1)) ν
  replace h1 := h1.trans_eq (congrArg _ h3)
  rw [mul_left_comm] at h1
  exact (pos_iff_pos_of_mul_pos h1).2 h2

end IsPositivePlane

section Lines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → M}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A value of the derivative is the velocity along a line. -/
theorem mfderiv_line {z : E} (hh : MDifferentiableAt 𝓘(ℝ, E) (𝓡∂ 3) h z) {L : ℝ → M} {s : ℝ}
    {v : E} (hL : ∀ t, L (s + t) = h (z + t • v)) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) L s (1 : ℝ) : E3) = mfderiv 𝓘(ℝ, E) (𝓡∂ 3) h z v := by
  have hl : HasFDerivAt (fun t : ℝ => z + (t - s) • v)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v) s :=
    (((hasFDerivAt_id s).sub_const s).smul_const v).const_add z
  have e : L = h ∘ fun t : ℝ => z + (t - s) • v := funext fun t => by
    simpa using hL (t - s)
  have hh' : MDifferentiableAt 𝓘(ℝ, E) (𝓡∂ 3) h (z + (s - s) • v) := by simpa using hh
  have h1 := (hh'.hasMFDerivAt.comp s hl.hasMFDerivAt).mfderiv
  rw [← e] at h1
  rw [h1]
  show (mfderiv 𝓘(ℝ, E) (𝓡∂ 3) h (z + (s - s) • v) ((1 : ℝ) • v) : E3) = _
  rw [one_smul, sub_self, zero_smul, add_zero]

end Lines

end Sutured.TraceClass
