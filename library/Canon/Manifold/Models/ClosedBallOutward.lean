/-
Outward pointing vectors of the closed unit ball.
-/
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Manifold.SpinBoundary
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Outward vectors of the closed ball

At a boundary point `p` of the closed unit ball `Manifold.ClosedBall n` a tangent vector points
outward, in the sense of `Manifold.IsOutwardPointing`, exactly when its image in `ℝⁿ` under the
differential of the inclusion has a positive inner product with the position vector of `p`.
The tangent vector whose image is the position vector itself is the radial vector
`Manifold.ClosedBall.outward p`.

## Main definitions and results

* `Manifold.ClosedBall.outward p`: the radial tangent vector at `p`.
* `Manifold.ClosedBall.mvfderiv_val_outward`: its image in `ℝⁿ` is the position vector.
* `Manifold.ClosedBall.isOutwardPointing_iff_inner_pos`: the criterion for outward vectors.
* `Manifold.ClosedBall.isOutwardPointing_outward`: the radial vector at a point of the boundary
  sphere points outward.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Module Set EuclideanGeometry

noncomputable section

namespace Manifold

namespace ClosedBall

variable {n : ℕ} [NeZero n]

/-- The radial tangent vector of the closed ball at the point `p`: the tangent vector whose
image in `ℝⁿ` under the differential of the inclusion is the position vector of `p`. -/
def outward (p : ClosedBall n) : TangentSpace (𝓡∂ n) p :=
  Function.surjInv (bijective_mfderiv_val p).2 p.val

/-- The differential of the inclusion of the closed ball into `ℝⁿ` sends the radial tangent
vector at `p` to the position vector of `p`. -/
theorem mvfderiv_val_outward (p : ClosedBall n) :
    mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) p (outward p) = p.val :=
  Function.surjInv_eq (bijective_mfderiv_val p).2 p.val

/-- At a point `p` of the boundary sphere, the coordinate `0` of a tangent vector `v` in the
preferred chart at `p` is a negative multiple of the inner product of the image of `v` in `ℝⁿ`
with the position vector of `p`: for a constant `c > 0`, the square of the distance to the pole
of the chart, `c * v 0 = -2 ⟪d val v, p⟫`.  The coordinate `0` of the chart is
`(1 - ‖y‖²) / ‖U y - pole‖²`, and `1 - ‖y‖²` vanishes at `p`. -/
theorem exists_pos_mul_apply_zero_eq {p : ClosedBall n} (hp : ‖p.val‖ = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : TangentSpace (𝓡∂ n) p,
      c * (@id (EuclideanSpace ℝ (Fin n)) v) 0 =
        -2 * inner ℝ (mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) p v)
          p.val := by
  obtain ⟨U, hU, hev⟩ := extChartAt_eq_inversion p
  set Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => inversion (pole n) (Real.sqrt 2) (U y)
  have hΦ : DifferentiableAt ℝ Φ p.val :=
    DifferentiableAt.inversion (differentiableAt_const _) (differentiableAt_const _)
      U.differentiable.differentiableAt hU
  have hval : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) p :=
    (contMDiff_val p).mdifferentiableAt (by simp)
  have hcomp : mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡∂ n) p) p =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Φ p.val).comp
        (mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) p) := by
    rw [← mfderiv_comp p hΦ.mdifferentiableAt hval]
    exact Filter.EventuallyEq.mfderiv_eq hev
  set D : EuclideanSpace ℝ (Fin n) → ℝ := fun y => dist (U y) (pole n) ^ 2
  have hD : DifferentiableAt ℝ D p.val := by
    have h : D = fun y => ‖U y - pole n‖ ^ 2 := by
      ext y
      simp [D, dist_eq_norm]
    rw [h]
    exact (U.differentiable.differentiableAt.sub_const _).norm_sq ℝ
  have hDpos : 0 < D p.val := by
    have := dist_pos.2 hU
    positivity
  have hΦ0 : HasFDerivAt (fun y => Φ y 0)
      ((EuclideanSpace.proj (0 : Fin n)).comp (fderiv ℝ Φ p.val)) p.val :=
    (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp p.val
      hΦ.hasFDerivAt
  have hmul := hΦ0.mul hD.hasFDerivAt
  have hev2 : (fun y => Φ y 0 * D y) =ᶠ[𝓝 p.val] fun y => 1 - ‖y‖ ^ 2 := by
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | U y ≠ pole n} :=
      isOpen_ne_fun U.continuous continuous_const
    filter_upwards [hopen.mem_nhds hU] with y hy
    have h := inner_inversion_mul norm_pole hy
    rw [inner_pole, U.norm_map] at h
    simp only [Φ, D]
    linarith
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => 1 - ‖y‖ ^ 2)
      (-(2 • innerSL ℝ p.val)) p.val :=
    ((hasStrictFDerivAt_norm_sq p.val).hasFDerivAt).const_sub 1
  have huniq := hmul.unique (hnorm.congr_of_eventuallyEq hev2)
  have hΦp : Φ p.val 0 = 0 := by
    have h := hev2.self_of_nhds
    simp only [hp, one_pow, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_right hDpos.ne'
  refine ⟨D p.val, hDpos, fun v => ?_⟩
  have h1 := congrArg (fun L : TangentSpace (𝓡∂ n) p →L[ℝ] EuclideanSpace ℝ (Fin n) => L v) hcomp
  rw [mfderiv_extChartAt_self] at h1
  have h1' : @id (EuclideanSpace ℝ (Fin n)) v = fderiv ℝ Φ p.val
      (mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) p v) := by
    rw [← mfderiv_eq_fderiv]
    exact h1
  have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
    L (mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) p v)) huniq
  simp only [hΦp, zero_smul, zero_add] at h2
  rw [h1']
  have h3 : D p.val * (fderiv ℝ Φ p.val
      (mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) p v)) 0 =
      -(2 * ⟪p.val, mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) p v⟫) := by
    simpa using h2
  rw [h3, real_inner_comm]
  ring

/-- At a point `p` of the boundary sphere, a tangent vector `v` of the closed ball points
outward exactly when its image in `ℝⁿ` has a positive inner product with the position vector
of `p`. -/
theorem isOutwardPointing_iff_inner_pos {p : ClosedBall n} (hp : ‖p.val‖ = 1)
    (v : TangentSpace (𝓡∂ n) p) :
    IsOutwardPointing (𝓡∂ n) p v ↔
      0 < inner ℝ (mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) p v) p.val := by
  have hb : (𝓡∂ n).IsBoundaryPoint p := (isBoundaryPoint_iff p).2 hp
  have h0 : extChartAt (𝓡∂ n) p p 0 = 0 := by
    have h := (ModelWithCorners.isBoundaryPoint_iff).1 hb
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
    exact h.symm
  obtain ⟨c, hc, hcv⟩ := exists_pos_mul_apply_zero_eq hp
  have key : (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
      extChartAt (𝓡∂ n) p p - t • @id (EuclideanSpace ℝ (Fin n)) v ∈
        interior (range (𝓡∂ n))) ↔ (@id (EuclideanSpace ℝ (Fin n)) v) 0 < 0 := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    change (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
      0 < (extChartAt (𝓡∂ n) p p - t • @id (EuclideanSpace ℝ (Fin n)) v) 0) ↔ _
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h0, zero_sub]
    constructor
    · rintro ⟨ε, hε, h⟩
      have := h (ε / 2) (by positivity) (by linarith)
      nlinarith
    · intro hv
      exact ⟨1, one_pos, fun t ht _ => by nlinarith⟩
  rw [IsOutwardPointing, and_iff_right hb, key]
  have h := hcv v
  constructor <;> intro h' <;> nlinarith

/-- The radial vector at a point of the boundary sphere points outward. -/
theorem isOutwardPointing_outward {p : ClosedBall n} (hp : ‖p.val‖ = 1) :
    IsOutwardPointing (𝓡∂ n) p (outward p) := by
  rw [isOutwardPointing_iff_inner_pos hp, mvfderiv_val_outward, real_inner_self_eq_norm_sq, hp]
  norm_num

end ClosedBall

end Manifold
