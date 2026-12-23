/-
The standard orientation of the closed unit ball.
-/
import Canon.Manifold.Models.ClosedBall
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.Orientation.Pullback
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The closed unit ball is orientable

The inclusion of the closed unit ball `Manifold.ClosedBall n` into `ℝⁿ` has a bijective
differential at every point, boundary points included.  The standard orientation of `ℝⁿ`
therefore induces an orientation of the ball, the only one that the inclusion carries to the
standard orientation of `ℝⁿ`.

## Main definitions and results

* `Manifold.ClosedBall.bijective_mfderiv_val`: the differential of the inclusion is bijective.
* `Manifold.ClosedBall.orientation n`: the standard orientation of the closed ball.
* `Manifold.ClosedBall.preserves_val`: the inclusion preserves the standard orientations.
* `Manifold.ClosedBall.isOrientable`: the closed ball is orientable.
-/

open scoped Manifold Topology ContDiff RealInnerProductSpace
open Set Function EuclideanGeometry Module

noncomputable section

namespace Manifold

namespace ClosedBall

variable {n : ℕ} [NeZero n]

/-- Near every point of the closed ball, the preferred extended chart at that point is the
inversion about the pole applied after a linear isometry which does not send the point to the
pole. -/
theorem extChartAt_eq_inversion (x : ClosedBall n) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), U x.val ≠ pole n ∧
      ∀ᶠ z in 𝓝 x, extChartAt (𝓡∂ n) x z = inversion (pole n) (Real.sqrt 2) (U z.val) := by
  have key : ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      chartAt (EuclideanHalfSpace n) x = chart U → x ∈ (chart U).source →
      U x.val ≠ pole n ∧
        ∀ᶠ z in 𝓝 x, extChartAt (𝓡∂ n) x z = inversion (pole n) (Real.sqrt 2) (U z.val) := by
    intro U hU hx
    refine ⟨hx, ?_⟩
    filter_upwards [(chart U).open_source.mem_nhds hx] with z hz
    rw [extChartAt_coe, comp_apply, hU]
    exact val_chart_apply U hz
  by_cases h : x.val = pole n
  · exact ⟨LinearIsometryEquiv.neg ℝ, key _ (by rw [chartAt_eq, if_pos h])
      (by simpa [h] using neg_pole_ne_pole)⟩
  · exact ⟨LinearIsometryEquiv.refl ℝ _, key _ (by rw [chartAt_eq, if_neg h]) (by simpa using h)⟩

/-- The differential of the inclusion of the closed ball into Euclidean space is injective at
every point, boundary points included. -/
theorem injective_mfderiv_val (x : ClosedBall n) :
    Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) x) := by
  obtain ⟨U, hU, hev⟩ := extChartAt_eq_inversion x
  have hΦ : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) =>
      inversion (pole n) (Real.sqrt 2) (U y)) x.val :=
    DifferentiableAt.inversion (differentiableAt_const _) (differentiableAt_const _)
      U.differentiable.differentiableAt hU
  have hval : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) x :=
    (contMDiff_val x).mdifferentiableAt (by simp)
  have hcomp : mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡∂ n) x) x =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun y : EuclideanSpace ℝ (Fin n) => inversion (pole n) (Real.sqrt 2) (U y)) x.val).comp
        (mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) x) := by
    rw [← mfderiv_comp x hΦ.mdifferentiableAt hval]
    exact Filter.EventuallyEq.mfderiv_eq hev
  intro v w hvw
  have h1 := congrArg (fun L : TangentSpace (𝓡∂ n) x →L[ℝ] EuclideanSpace ℝ (Fin n) => L v) hcomp
  have h2 := congrArg (fun L : TangentSpace (𝓡∂ n) x →L[ℝ] EuclideanSpace ℝ (Fin n) => L w) hcomp
  rw [mfderiv_extChartAt_self] at h1 h2
  have h1' : v = (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun y : EuclideanSpace ℝ (Fin n) => inversion (pole n) (Real.sqrt 2) (U y)) x.val)
        (mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) x v) := h1
  have h2' : w = (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun y : EuclideanSpace ℝ (Fin n) => inversion (pole n) (Real.sqrt 2) (U y)) x.val)
        (mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) x w) := h2
  rw [h1', h2', hvw]

/-- The differential of the inclusion of the closed ball into Euclidean space is bijective at
every point, boundary points included. -/
theorem bijective_mfderiv_val (x : ClosedBall n) :
    Bijective (mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) x) := by
  have hinj := injective_mfderiv_val x
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ v, L v = mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) x v :=
    ⟨(mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) x).toLinearMap, fun _ => rfl⟩
  have hLinj : Injective L := fun v w h => hinj (((hL v).symm.trans h).trans (hL w))
  refine ⟨hinj, fun w => ?_⟩
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.1 hLinj) w
  exact ⟨v, (hL v).symm.trans hv⟩

variable (n) in
/-- The standard orientation of the closed unit ball of `ℝⁿ`: the pull-back of the standard
orientation of `ℝⁿ` along the inclusion.  At every point, boundary points included, tangent
vectors form a positive basis exactly when their images under the differential of the inclusion
form a positive basis of `ℝⁿ`. -/
def orientation : Orientation (𝓡∂ n) (ClosedBall n) :=
  (Orientation.euclidean n).comap (val : ClosedBall n → EuclideanSpace ℝ (Fin n))
    (contMDiff_val.of_le (by simp)) bijective_mfderiv_val

/-- The inclusion of the closed ball into `ℝⁿ` preserves the standard orientations. -/
theorem preserves_val : (orientation n).Preserves (Orientation.euclidean n)
    (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) :=
  Orientation.preserves_comap _ _ _ _

/-- The orientation of the closed ball is the only one that the inclusion carries to the
standard orientation of `ℝⁿ`. -/
theorem eq_orientation_of_preserves_val {o : Orientation (𝓡∂ n) (ClosedBall n)}
    (h : o.Preserves (Orientation.euclidean n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n))) :
    o = orientation n :=
  Orientation.eq_comap_of_preserves _ _ h

/-- The closed unit ball is orientable. -/
theorem isOrientable : IsOrientableB (𝓡∂ n) (ClosedBall n) :=
  ⟨orientation n⟩

end ClosedBall

end Manifold
