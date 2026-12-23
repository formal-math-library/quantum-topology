import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Winding numbers and half angles

* `FarTopology.Excision.CircleModel.winding`: the winding number.
* `FarTopology.Excision.CircleModel.halfAngle`: the quaternion over the rotation by `t`.
* `FarTopology.Excision.CircleModel.halfAngle_re`: the real part of the half angle.
* `FarTopology.Excision.CircleModel.halfAngle_imI`: the first imaginary part of the half angle.
* `FarTopology.Excision.CircleModel.halfAngle_imJ`: the second imaginary part of the half angle
  vanishes.
* `FarTopology.Excision.CircleModel.halfAngle_imK`: the third imaginary part of the half angle
  vanishes.
* `FarTopology.Excision.CircleModel.liftsRotation_halfAngle`: the half angle lifts the rotation by
  the angle.
* `FarTopology.Excision.CircleModel.eq_or_neg_of_lifts`: two quaternions over one rotation differ
  by a sign.
-/

noncomputable section

namespace FarTopology.Excision.CircleModel

open scoped Manifold ContDiff Quaternion
open Set
open InstantonWeb InstantonWeb.FlatModel

/-- A lift of a loop of the circle to the line moves by `v`. -/
def HasWinding {x : Circle} (γ : Path x x) (v : ℝ) : Prop :=
  ∃ (a b : ℝ) (Γ : Path a b), (∀ t, Circle.exp (Γ t) = γ t) ∧ v = b - a

/-- A path in the circle lifts to the line from any lift of its start. -/
theorem exists_lift {x y : Circle} (γ : Path x y) (a : ℝ) (ha : Circle.exp a = x) :
    ∃ (b : ℝ) (Γ : Path a b), Circle.exp b = y ∧ ∀ t, Circle.exp (Γ t) = γ t := by
  have h0 : γ.toContinuousMap 0 = Circle.exp a := by rw [ha]; exact γ.source
  let G := Circle.isCoveringMap_exp.liftPath γ.toContinuousMap a h0
  have hl := congrFun (Circle.isCoveringMap_exp.liftPath_lifts γ.toContinuousMap a h0)
  exact ⟨G 1, ⟨G, Circle.isCoveringMap_exp.liftPath_zero .., rfl⟩, (hl 1).trans γ.target,
    fun t => hl t⟩

/-- A loop winds by a whole number of turns. -/
theorem exists_winding {x : Circle} (γ : Path x x) : ∃ k : ℤ, HasWinding γ (k * (2 * Real.pi)) := by
  obtain ⟨a, ha⟩ : ∃ a, Circle.exp a = x := ⟨_, Circle.exp_arg x⟩
  obtain ⟨b, Γ, hb, hΓ⟩ := exists_lift γ a ha
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hb.trans ha.symm)
  exact ⟨k, a, b, Γ, hΓ, by linarith⟩

/-- The winding number. -/
def winding {x : Circle} (γ : Path x x) : ℤ := (exists_winding γ).choose

/-- The quaternion over the rotation by `t`. -/
def halfAngle (t : ℝ) : ℍ[ℝ] := ⟨Real.cos (t / 2), Real.sin (t / 2), 0, 0⟩

/-- The real part of the half angle. -/
theorem halfAngle_re (t : ℝ) : (halfAngle t).re = Real.cos (t / 2) := rfl

/-- The first imaginary part of the half angle. -/
theorem halfAngle_imI (t : ℝ) : (halfAngle t).imI = Real.sin (t / 2) := rfl

/-- The second imaginary part of the half angle vanishes. -/
theorem halfAngle_imJ (t : ℝ) : (halfAngle t).imJ = 0 := rfl

/-- The third imaginary part of the half angle vanishes. -/
theorem halfAngle_imK (t : ℝ) : (halfAngle t).imK = 0 := rfl

/-- The half angle lifts the rotation by the angle. -/
theorem liftsRotation_halfAngle (t : ℝ) : LiftsRotation (halfAngle t) (rotation t) := by
  refine ⟨?_, fun v => ?_⟩
  · have h := Quaternion.normSq_eq_norm_mul_self (halfAngle t)
    rw [Quaternion.normSq_def'] at h
    simp only [halfAngle_re, halfAngle_imI, halfAngle_imJ, halfAngle_imK] at h
    nlinarith [Real.cos_sq_add_sin_sq (t / 2), norm_nonneg (halfAngle t)]
  · have hc : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
      rw [← Real.cos_two_mul', mul_div_cancel₀ t two_ne_zero]
    have hs : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      rw [← Real.sin_two_mul, mul_div_cancel₀ t two_ne_zero]
    have h1 := Real.cos_sq_add_sin_sq (t / 2)
    ext <;> simp [halfAngle_re, halfAngle_imI, halfAngle_imJ, halfAngle_imK, rotation,
        ofMatrix_apply, Fin.sum_univ_three, im_re, im_imI, im_imJ,
      im_imK, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hc, hs]
    all_goals first | linear_combination (v 0) * h1 | linear_combination -(v 0) * h1 | ring

/-- Two quaternions over one rotation differ by a sign. -/
theorem eq_or_neg_of_lifts {q q' : ℍ[ℝ]} {h : End3} (hq : LiftsRotation q h)
    (hq' : LiftsRotation q' h) : q = q' ∨ q = -q' := by
  have unit : ∀ {a : ℍ[ℝ]}, ‖a‖ = 1 → star a * a = 1 ∧ a * star a = 1 := fun {a} ha => by
    constructor <;>
      simp [Quaternion.star_mul_self, Quaternion.self_mul_star,
        Quaternion.normSq_eq_norm_mul_self, ha]
  obtain ⟨hu, hu'⟩ := unit hq.1
  obtain ⟨hv, hv'⟩ := unit hq'.1
  have hc : ∀ v, star q' * q * imQuaternion v = imQuaternion v * (star q' * q) := fun v => by
    have e := congrArg (fun z => star q' * z * q) ((hq.2 v).symm.trans (hq'.2 v))
    simpa only [mul_assoc, hu, hv, mul_one, ← mul_assoc (star q') q', one_mul] using e
  have a1 := congrArg QuaternionAlgebra.imJ (hc (EuclideanSpace.single 0 1))
  have a2 := congrArg QuaternionAlgebra.imK (hc (EuclideanSpace.single 0 1))
  have a3 := congrArg QuaternionAlgebra.imK (hc (EuclideanSpace.single 1 1))
  simp [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, im_re, im_imI, im_imJ,
    im_imK] at a1 a2 a3
  have hre : star q' * q = ((star q' * q).re : ℍ[ℝ]) := by
    ext <;> simp <;> linarith
  have hn : (star q' * q).re ^ 2 = 1 := by
    have := congrArg (fun z : ℍ[ℝ] => ‖z‖) hre
    simp only [norm_mul, norm_star, hq.1, hq'.1, mul_one, Quaternion.norm_coe,
      Real.norm_eq_abs] at this
    rw [← sq_abs, ← this, one_pow]
  have hqq : q = q' * (star q' * q) := by rw [← mul_assoc, hv', one_mul]
  rcases sq_eq_one_iff.1 hn with e | e <;> rw [hre, e] at hqq
  · exact Or.inl (by simpa using hqq)
  · exact Or.inr (by simpa using hqq)

end FarTopology.Excision.CircleModel

end
