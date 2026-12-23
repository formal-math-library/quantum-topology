/-
Framings of the three-sphere turned about an axis.
-/
import Canon.Lemmas.Manifold.PropagatorModels.GaussForm
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Frame
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Turned framings of the three-sphere

The three-sphere is three-space with a point at infinity.  Its frame of translations, turned at the
point `x` about the third axis by the angle `-t ψ(x)²`, where `ψ` is a smooth function with value
one at the origin and zero outside the unit ball, is a smooth path of framings standard at infinity.

## Main definitions

* `Published5.turn θ`: the rotation by the angle `θ` about the third axis.
* `Published5.hill`: the function `ψ`.
* `Published5.turnedFrame t`: the turned frame.
-/

open Set Filter Module Manifold Manifold.PropagatorSanity Manifold3.KKT
open scoped ContDiff Topology

noncomputable section

namespace Published5

open PropagatorWitnesses (end₃ inv₃)
attribute [local instance] PropagatorWitnesses.chartedSpace PropagatorWitnesses.isManifold

/-- Three-space. -/
private abbrev E : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Rotations about the third axis -/

/-- The velocity of the rotations about the third axis. -/
def spin : E →L[ℝ] E :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.single 1 1) -
    (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.single 0 1)

/-- The rotation by the angle `θ` about the third axis. -/
def turn (θ : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + Real.sin θ • spin + (1 - Real.cos θ) • spin.comp spin

/-- The rotation in coordinates. -/
theorem turn_apply (θ : ℝ) (v : E) :
    turn θ v 0 = Real.cos θ * v 0 - Real.sin θ * v 1 ∧
      turn θ v 1 = Real.sin θ * v 0 + Real.cos θ * v 1 ∧ turn θ v 2 = v 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [turn, spin] <;> ring

/-- The rotation by the angle zero. -/
theorem turn_zero : turn 0 = ContinuousLinearMap.id ℝ E := by
  ext v i
  obtain ⟨h0, h1, h2⟩ := turn_apply 0 v
  fin_cases i
  · exact h0.trans (by simp)
  · exact h1.trans (by simp)
  · exact h2

/-- The rotation by the opposite angle is the inverse. -/
theorem turn_neg_turn (θ : ℝ) (v : E) : turn (-θ) (turn θ v) = v := by
  obtain ⟨h0, h1, h2⟩ := turn_apply θ v
  obtain ⟨k0, k1, k2⟩ := turn_apply (-θ) (turn θ v)
  have := Real.sin_sq_add_cos_sq θ
  ext i
  fin_cases i
  · show turn (-θ) (turn θ v) 0 = v 0
    rw [k0, h0, h1, Real.cos_neg, Real.sin_neg]
    linear_combination v 0 * this
  · show turn (-θ) (turn θ v) 1 = v 1
    rw [k1, h0, h1, Real.cos_neg, Real.sin_neg]
    linear_combination v 1 * this
  · show turn (-θ) (turn θ v) 2 = v 2
    rw [k2, h2]

/-- The rotations depend smoothly on the angle. -/
theorem contDiff_turn : ContDiff ℝ ∞ turn :=
  (contDiff_const.add (Real.contDiff_sin.smul contDiff_const)).add
    ((contDiff_const.sub Real.contDiff_cos).smul contDiff_const)

/-- The rotations preserve the volume. -/
theorem det_turn (θ : ℝ) : (turn θ).det = 1 := by
  show LinearMap.det (turn θ : E →ₗ[ℝ] E) = 1
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, turn, spin]
  have := Real.sin_sq_add_cos_sq θ
  linear_combination this

/-- A rotation sends no other vector to zero. -/
theorem turn_ne_zero (θ : ℝ) {v : E} (hv : v ≠ 0) : turn θ v ≠ 0 := fun h =>
  hv (by rw [← turn_neg_turn θ v, h, map_zero])

/-! ### The turned frames -/

/-- A smooth function on three-space with value one at the origin, zero outside the unit ball. -/
def bump : E → ℝ := (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : E))

/-- It is smooth. -/
theorem contDiff_bump : ContDiff ℝ ∞ bump := ContDiffBump.contDiff _

/-- Its value at the origin. -/
theorem bump_zero : bump 0 = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (by norm_num))

/-- It vanishes outside the unit ball. -/
theorem bump_eq_zero {x : E} (hx : 1 ≤ ‖x‖) : bump x = 0 :=
  ContDiffBump.zero_of_le_dist _ (by simpa using hx)

/-- The function on the three-sphere, zero at infinity. -/
def hill (p : S) : ℝ := p.elim 0 bump

/-- Near infinity the function is zero. -/
theorem hill_end₃ {w : E} (hw : ‖w‖ < 1) : hill (end₃ w) = 0 := by
  rcases eq_or_ne w 0 with rfl | h
  · rw [PropagatorWitnesses.end₃_zero]
    rfl
  · rw [PropagatorWitnesses.end₃_apply h]
    refine bump_eq_zero ?_
    rw [PropagatorWitnesses.norm_inv₃]
    exact (one_le_inv₀ (norm_pos_iff.2 h)).2 hw.le

/-- The function on the three-sphere is smooth. -/
theorem contMDiff_hill : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ hill := by
  intro p
  induction p using OnePoint.rec with
  | infty =>
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have h := image_ball_mem_nhds isEndParametrisation_end₃ one_pos
    rw [PropagatorWitnesses.end₃_zero] at h
    filter_upwards [h] with q hq
    obtain ⟨w, hw, rfl⟩ := hq
    exact hill_end₃ (mem_ball_zero_iff.1 hw)
  | coe x =>
    refine ((contDiff_bump.contMDiff (extChartAt (𝓡 3) (x : S) x)).comp (x : S)
      contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
    filter_upwards [OnePoint.isOpen_range_coe.mem_nhds (mem_range_self x)] with q hq
    obtain ⟨y, rfl⟩ := hq
    exact congrArg bump (PropagatorWitnesses.chartX_coe y).symm

/-- The frame of translations turned at `x` by the angle `-t ψ(x)²` about the third axis. -/
def turnedFrame (t : ℝ) : (p : S) → E ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  frameMul sphereFrame fun p => turn (-(t * (hill p * hill p)))

/-- The turned frames are standard at infinity. -/
theorem isStandardAtInfinity_turnedFrame (t : ℝ) :
    IsStandardAtInfinity PropagatorWitnesses.orientation end₃ 1 (turnedFrame t) :=
  isStandardAtInfinity_frameMul sphereFrame_isStandardAtInfinity
    (contDiff_turn.comp_contMDiff ((contMDiff_const.mul (contMDiff_hill.mul contMDiff_hill)).neg))
    (fun p => by rw [det_turn]; exact one_pos) fun w hw => by
      rw [hill_end₃ hw]
      simp [turn_zero]
      rfl

/-- The turned frame on a vector. -/
theorem turnedFrame_apply (t : ℝ) (p : S) (v : E) :
    turnedFrame t p v = turn (-(t * (hill p * hill p))) v :=
  frameMul_apply _ _ (bijective_of_det_pos (by rw [det_turn]; exact one_pos)) v

/-- At the time zero the frame is not turned. -/
theorem turnedFrame_zero : turnedFrame 0 = sphereFrame := by
  funext p
  refine LinearEquiv.ext fun v => (turnedFrame_apply 0 p v).trans ?_
  rw [zero_mul, neg_zero, turn_zero]
  rfl

/-- The coordinates of a vector in the turned frame. -/
theorem turnedFrame_symm_apply (t : ℝ) (p : S) (v : TangentSpace (𝓡 3) p) :
    (turnedFrame t p).symm v = turn (t * (hill p * hill p)) v := by
  refine (turnedFrame t p).symm_apply_eq.2 ((turnedFrame_apply t p _).trans ?_).symm
  exact turn_neg_turn _ _

/-- The turned frames depend smoothly on the time and the point. -/
theorem contMDiffOn_turnedFrame (i : Fin 3) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
      (fun q : ℝ × S =>
        (⟨q.2, turnedFrame q.1 q.2 (EuclideanSpace.single i 1)⟩ : TangentBundle (𝓡 3) S))
      {q | q.2 ≠ end₃ 0} := by
  rintro ⟨t, p⟩ hp
  rw [PropagatorWitnesses.end₃_zero] at hp
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe x =>
    refine (Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_snd, ?_⟩).contMDiffWithinAt
    have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E) ∞ fun q : ℝ × S =>
        turn (-(q.1 * (hill q.2 * hill q.2))) (EuclideanSpace.single i 1) :=
      ((contDiff_turn.clm_apply contDiff_const).comp_contMDiff
        (contMDiff_fst.mul ((contMDiff_hill.comp contMDiff_snd).mul
          (contMDiff_hill.comp contMDiff_snd))).neg)
    refine (h (t, (x : S))).congr_of_eventuallyEq ?_
    filter_upwards [(OnePoint.isOpen_range_coe.preimage continuous_snd).mem_nhds
      (show (t, (x : S)) ∈ Prod.snd ⁻¹' range ((↑) : E → S) from mem_range_self x)] with q hq
    obtain ⟨s, p⟩ := q
    obtain ⟨y, rfl⟩ := hq
    simp only [TangentBundle.trivializationAt_apply]
    exact (DFunLike.congr_fun (PropagatorWitnesses.tangentCoordChange_coe y x y) _).trans
      (turnedFrame_apply s y _)

end Published5
