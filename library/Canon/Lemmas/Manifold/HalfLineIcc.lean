/-
The differential of a map from the half line to a segment.
-/
import Canon.Manifold.HalfLine
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Maps from the half line to a segment

A map `f` from the half line `EuclideanHalfSpace 1 = [0, ∞)` to a segment `Set.Icc x y` is given
by a real function `φ` of the coordinate: `f p = φ t` for the point `p` with coordinate `t`.
This file computes the differential of such a map in Mathlib's charts of the segment.  Boundary
points of the half line and both charts of the segment are covered.  Nothing here depends on
orientations.

## Main results

* `Manifold.hasMFDerivAt_halfLine_icc_of_lt`, `Manifold.hasMFDerivAt_halfLine_icc_of_le`: the
  differential of `f` at `p` is multiplication by `φ' t` when `f p` is not the right end point of
  the segment, and by `-φ' t` when it is (there the preferred chart reverses the parameter).
* `Manifold.mdifferentiableAt_halfLine_icc`: such a map is differentiable where `φ` is.
-/

open scoped Manifold Topology ContDiff
open Set

noncomputable section

namespace Manifold

variable {x y : ℝ} [h : Fact (x < y)]

/-- A real function `φ`, applied to the coordinate of the line `EuclideanSpace ℝ (Fin 1)`, has
derivative `φ' • id` as a map of the line to itself. -/
theorem hasFDerivAt_toLp_comp_apply_zero {φ : ℝ → ℝ} {u₀ : EuclideanSpace ℝ (Fin 1)} {d : ℝ}
    (hφ : HasDerivAt φ d (u₀ 0)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) => (WithLp.toLp 2 fun _ : Fin 1 => φ (u 0)))
      (d • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) u₀ := by
  have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) => u 0)
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) u₀ :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  have h2 := (hφ.comp_hasFDerivAt u₀ h1).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have e1 : (fun u : EuclideanSpace ℝ (Fin 1) => (WithLp.toLp 2 fun _ : Fin 1 => φ (u 0))) =
      fun u => (φ ∘ fun u : EuclideanSpace ℝ (Fin 1) => u 0) u •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    funext u
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp
  have e2 : d • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) =
      (d • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
    ext v i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp
  rw [e1, e2]
  exact h2

omit h in
/-- A map from the half line to a segment given by a real function of the coordinate is
continuous at the points where that function is. -/
theorem continuousAt_halfLine_icc {f : EuclideanHalfSpace 1 → Icc x y} {φ : ℝ → ℝ}
    (hf : ∀ p, (f p : ℝ) = φ (halfLineCoord p)) {p : EuclideanHalfSpace 1}
    (hφ : ContinuousAt φ (halfLineCoord p)) : ContinuousAt f p := by
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  have : (Subtype.val ∘ f) = φ ∘ halfLineCoord := funext hf
  rw [this]
  refine ContinuousAt.comp hφ ?_
  unfold halfLineCoord
  exact ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).continuousAt

/-- The inverse of the extended chart of the half line sends the vector underlying a point of
the half line back to that point. -/
theorem extChartAt_halfLine_symm_coe (p q : EuclideanHalfSpace 1) :
    (extChartAt (𝓡∂ 1) p).symm q.1 = q := by
  have : q.1 = extChartAt (𝓡∂ 1) p q := by
    rw [extChartAt_self_apply]
    rfl
  rw [this]
  exact (extChartAt (𝓡∂ 1) p).left_inv (by simp [chartAt_self_eq])

/-- The extended chart of the half line sends a point to its underlying vector. -/
theorem extChartAt_halfLine_self (p : EuclideanHalfSpace 1) :
    extChartAt (𝓡∂ 1) p p = p.1 := by
  rw [extChartAt_self_apply]
  rfl

/-- The differential of a map `f` from the half line to a segment, given by a real function `φ`
of the coordinate, at a point `p` whose image is not the right end point of the segment: it is
multiplication by the derivative of `φ`. -/
theorem hasMFDerivAt_halfLine_icc_of_lt {f : EuclideanHalfSpace 1 → Icc x y} {φ : ℝ → ℝ}
    (hf : ∀ p, (f p : ℝ) = φ (halfLineCoord p)) {p : EuclideanHalfSpace 1} {d : ℝ}
    (hφ : HasDerivAt φ d (halfLineCoord p)) (hp : (f p : ℝ) < y) :
    HasMFDerivAt (𝓡∂ 1) (𝓡∂ 1) f p
      (d • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by
  refine ⟨continuousAt_halfLine_icc hf hφ.continuousAt, ?_⟩
  have hG : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) =>
      (WithLp.toLp 2 fun _ : Fin 1 => φ (u 0) - x))
      (d • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (p.1) :=
    hasFDerivAt_toLp_comp_apply_zero (φ := fun t => φ t - x) (hφ.sub_const x)
  rw [extChartAt_halfLine_self]
  have key : ∀ q : EuclideanHalfSpace 1,
      writtenInExtChartAt (𝓡∂ 1) (𝓡∂ 1) p f q.1 =
        (WithLp.toLp 2 fun _ : Fin 1 => φ (q.1 0) - x) := by
    intro q
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_halfLine_symm_coe]
    simp only [extChartAt, Icc_chartedSpaceChartAt_of_le_top hp, OpenPartialHomeomorph.extend,
      PartialEquiv.coe_trans, OpenPartialHomeomorph.toFun_eq_coe,
      ModelWithCorners.toPartialEquiv_coe, Function.comp_apply, IccLeftChart_apply]
    show (WithLp.toLp 2 fun _ : Fin 1 => (f q : ℝ) - x) = _
    rw [hf q]
    rfl
  refine hG.hasFDerivWithinAt.congr ?_ ?_
  · intro u hu
    obtain ⟨q, rfl⟩ := hu
    exact key q
  · exact key p

/-- The differential of a map `f` from the half line to a segment, given by a real function `φ`
of the coordinate, at a point `p` whose image is the right end point of the segment: it is
multiplication by minus the derivative of `φ`, because the preferred chart at the right end
point reverses the parameter. -/
theorem hasMFDerivAt_halfLine_icc_of_le {f : EuclideanHalfSpace 1 → Icc x y} {φ : ℝ → ℝ}
    (hf : ∀ p, (f p : ℝ) = φ (halfLineCoord p)) {p : EuclideanHalfSpace 1} {d : ℝ}
    (hφ : HasDerivAt φ d (halfLineCoord p)) (hp : y ≤ (f p : ℝ)) :
    HasMFDerivAt (𝓡∂ 1) (𝓡∂ 1) f p
      ((-d) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by
  refine ⟨continuousAt_halfLine_icc hf hφ.continuousAt, ?_⟩
  have hG : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) =>
      (WithLp.toLp 2 fun _ : Fin 1 => y - φ (u 0)))
      ((-d) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (p.1) :=
    hasFDerivAt_toLp_comp_apply_zero (φ := fun t => y - φ t) (hφ.const_sub y)
  rw [extChartAt_halfLine_self]
  have key : ∀ q : EuclideanHalfSpace 1,
      writtenInExtChartAt (𝓡∂ 1) (𝓡∂ 1) p f q.1 =
        (WithLp.toLp 2 fun _ : Fin 1 => y - φ (q.1 0)) := by
    intro q
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_halfLine_symm_coe]
    simp only [extChartAt, Icc_chartedSpaceChartAt_of_top_le hp, OpenPartialHomeomorph.extend,
      PartialEquiv.coe_trans, OpenPartialHomeomorph.toFun_eq_coe,
      ModelWithCorners.toPartialEquiv_coe, Function.comp_apply, IccRightChart_apply]
    show (WithLp.toLp 2 fun _ : Fin 1 => y - (f q : ℝ)) = _
    rw [hf q]
    rfl
  refine hG.hasFDerivWithinAt.congr ?_ ?_
  · intro u hu
    obtain ⟨q, rfl⟩ := hu
    exact key q
  · exact key p

/-- A map from the half line to a segment given by a real function of the coordinate is
differentiable, as a map of manifolds, at the points where that function is. -/
theorem mdifferentiableAt_halfLine_icc {f : EuclideanHalfSpace 1 → Icc x y} {φ : ℝ → ℝ}
    (hf : ∀ p, (f p : ℝ) = φ (halfLineCoord p)) {p : EuclideanHalfSpace 1} {d : ℝ}
    (hφ : HasDerivAt φ d (halfLineCoord p)) : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) f p := by
  by_cases hp : (f p : ℝ) < y
  · exact (hasMFDerivAt_halfLine_icc_of_lt hf hφ hp).mdifferentiableAt
  · exact (hasMFDerivAt_halfLine_icc_of_le hf hφ (not_lt.1 hp)).mdifferentiableAt

end Manifold
