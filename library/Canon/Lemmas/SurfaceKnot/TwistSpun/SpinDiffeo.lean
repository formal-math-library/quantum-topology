/-
Diffeomorphisms of four-space from diffeomorphisms supported in the ball of twist spinning.
-/
import Canon.SurfaceKnot.TwistSpin
import Canon.Lemmas.Manifold.SupportedFamily
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Spinning a diffeomorphism with two turns

A diffeomorphism `Φ` of `ℝ³` that fixes everything outside the ball gives a diffeomorphism of
`ℝ⁴`: at the angle `θ` about the plane it is `Φ` conjugated by the turn by `2θ`.  It carries the
twice twist-spun set of an arc to that of the image of the arc.

## Main results

* `SurfaceKnot.TwistSpun.axisRotation_axisRotation`, `SurfaceKnot.TwistSpun.dist_axisRotation`:
  the turn is a rotation about the centre.
* `SurfaceKnot.TwistSpun.exists_spinDiffeomorph`: the diffeomorphism of `ℝ⁴`, which preserves
  orientation.
-/

noncomputable section

open Real Set Filter Metric
open scoped Manifold ContDiff Topology

namespace SurfaceKnot.TwistSpun

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The turn about the axis of the ball with the cosine `c` and the sine `s`. -/
def axisTurn (c s : ℝ) (p : E3) : E3 :=
  !₂[p 0, c * p 1 - s * (p 2 - 2), 2 + s * p 1 + c * (p 2 - 2)]

theorem axisRotation_eq (φ : ℝ) (p : E3) : axisRotation φ p = axisTurn (cos φ) (sin φ) p := rfl

theorem axisRotation_axisRotation (φ ψ : ℝ) (p : E3) :
    axisRotation φ (axisRotation ψ p) = axisRotation (φ + ψ) p := by
  ext i
  fin_cases i <;> simp [axisRotation, cos_add, sin_add] <;> ring

theorem axisRotation_zero (p : E3) : axisRotation 0 p = p := by
  ext i
  fin_cases i <;> simp [axisRotation]

theorem axisRotation_neg_cancel (φ : ℝ) (p : E3) : axisRotation (-φ) (axisRotation φ p) = p := by
  rw [axisRotation_axisRotation, neg_add_cancel, axisRotation_zero]

/-- The turn keeps the distance to the centre of the ball. -/
theorem dist_axisRotation (φ : ℝ) (p : E3) :
    dist (axisRotation φ p) twistCentre = dist p twistCentre := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp [Fin.sum_univ_three, axisRotation, twistCentre, Real.dist_eq, sq_abs]
  linear_combination (p 1 ^ 2 + (p 2 - 2) ^ 2) * sin_sq_add_cos_sq φ

theorem axisRotation_mem_ball (φ : ℝ) (p : E3) :
    axisRotation φ p ∈ ball twistCentre 1 ↔ p ∈ ball twistCentre 1 := by
  rw [mem_ball, mem_ball, dist_axisRotation]

/-- A point whose last coordinate is at most one is outside the ball. -/
theorem notMem_ball_of_le_one {p : E3} (hp : p 2 ≤ 1) : p ∉ ball twistCentre 1 := fun h => by
  have := (PiLp.norm_apply_le (p - twistCentre) 2).trans_lt (mem_ball_iff_norm.1 h)
  simp [twistCentre] at this
  linarith [(abs_lt.1 this).1]

/-- The distance to the plane of spinning. -/
def planeDist (a : E4) : ℝ := √(a 2 ^ 2 + a 3 ^ 2)

theorem planeDist_spinPoint (θ : ℝ) {p : E3} (hp : 0 ≤ p 2) :
    planeDist (spinPoint θ p) = p 2 := by
  simp only [planeDist, spinPoint]
  simp [mul_pow, ← add_mul, cos_sq_add_sin_sq, sqrt_sq hp]

/-- The map of `ℝ⁴` that is `Φ`, conjugated by the turn by `2θ`, at the angle `θ`. -/
def spinMap (Φ : E3 → E3) (a : E4) : E4 :=
  if planeDist a = 0 then a else
    let c := a 2 / planeDist a
    let s := a 3 / planeDist a
    let q := axisTurn (c * c - s * s) (2 * s * c)
      (Φ (axisTurn (c * c - s * s) (-(2 * s * c)) !₂[a 0, a 1, planeDist a]))
    !₂[q 0, q 1, c * q 2, s * q 2]

/-- The spun map on a point at the angle `θ`. -/
theorem spinMap_spinPoint (Φ : E3 → E3) (θ : ℝ) {p : E3} (hp : 0 < p 2) :
    spinMap Φ (spinPoint θ p) =
      spinPoint θ (axisRotation (2 * θ) (Φ (axisRotation (-(2 * θ)) p))) := by
  have hd := planeDist_spinPoint θ hp.le
  have h2 : spinPoint θ p 2 / p 2 = cos θ := by simp [spinPoint, hp.ne']
  have h3 : spinPoint θ p 3 / p 2 = sin θ := by simp [spinPoint, hp.ne']
  have hc : cos θ * cos θ - sin θ * sin θ = cos (2 * θ) := by rw [cos_two_mul']; ring
  have hs : 2 * sin θ * cos θ = sin (2 * θ) := (sin_two_mul θ).symm
  have hv : !₂[spinPoint θ p 0, spinPoint θ p 1, p 2] = p := by
    ext i
    fin_cases i <;> simp [spinPoint]
  simp only [spinMap, hd, hp.ne', if_false, h2, h3, hc, hs, hv]
  rw [axisRotation_eq, axisRotation_eq, cos_neg, sin_neg]
  rfl

/-- A point off the plane of spinning is at some angle. -/
theorem exists_spinPoint_eq {a : E4} (ha : planeDist a ≠ 0) :
    ∃ θ, ∃ p : E3, p 2 = planeDist a ∧ spinPoint θ p = a := by
  refine ⟨Complex.arg ⟨a 2, a 3⟩, !₂[a 0, a 1, planeDist a], rfl, ?_⟩
  have hz : (⟨a 2, a 3⟩ : ℂ) ≠ 0 := fun e => ha (by
    simp [planeDist, Complex.ext_iff] at e ⊢
    simp [e.1, e.2])
  have hn : ‖(⟨a 2, a 3⟩ : ℂ)‖ = planeDist a := by
    rw [Complex.norm_def, planeDist, Complex.normSq_apply]
    congr 1
    ring
  ext i
  fin_cases i <;> simp [spinPoint, Complex.cos_arg hz, Complex.sin_arg, hn] <;>
    field_simp

variable {Θ : ℝ → E3 → E3}

/-- Near the plane of spinning the spun map is the identity. -/
theorem spinMap_of_lt_one (hΘ : Manifold.IsSupportedFamily (ball twistCentre 1) Θ) {a : E4}
    (ha : planeDist a < 1) : spinMap (Θ 1) a = a := by
  rcases eq_or_ne (planeDist a) 0 with h0 | h0
  · simp [spinMap, h0]
  · obtain ⟨θ, p, hp, rfl⟩ := exists_spinPoint_eq h0
    have hpos : 0 < p 2 := hp ▸ (sqrt_nonneg _).lt_of_ne' h0
    have hn := notMem_ball_of_le_one (p := p) (hp.trans_le ha.le)
    rw [spinMap_spinPoint _ _ hpos, hΘ.eq_of_notMem 1 ((axisRotation_mem_ball _ _).not.2 hn),
      axisRotation_axisRotation, add_neg_cancel, axisRotation_zero]

theorem contDiff_spinMap (hΘ : Manifold.IsSupportedFamily (ball twistCentre 1) Θ) :
    ContDiff ℝ ∞ (spinMap (Θ 1)) := by
  refine contDiff_iff_contDiffAt.2 fun a => ?_
  have hD : Continuous planeDist := by unfold planeDist; fun_prop
  rcases lt_or_ge (planeDist a) 1 with h | h
  · exact contDiffAt_id.congr_of_eventuallyEq
      (((hD.continuousAt (x := a)).eventually_lt continuousAt_const h).mono
        fun b hb => spinMap_of_lt_one hΘ hb)
  · have hne : planeDist a ≠ 0 := (zero_lt_one.trans_le h).ne'
    have hsq : a 2 ^ 2 + a 3 ^ 2 ≠ 0 := fun e => hne (by rw [planeDist, e, sqrt_zero])
    have hd : ContDiffAt ℝ ∞ planeDist a := ContDiffAt.sqrt (by fun_prop) hsq
    have hev : ∀ᶠ b in 𝓝 a, planeDist b ≠ 0 := hD.continuousAt.eventually_ne hne
    have hc : ContDiffAt ℝ ∞ (fun b : E4 => b 2 / planeDist b) a :=
      ContDiffAt.div (by fun_prop) hd hne
    have hs : ContDiffAt ℝ ∞ (fun b : E4 => b 3 / planeDist b) a :=
      ContDiffAt.div (by fun_prop) hd hne
    have hturn : ∀ (C S : E4 → ℝ) (P : E4 → E3), ContDiffAt ℝ ∞ C a → ContDiffAt ℝ ∞ S a →
        ContDiffAt ℝ ∞ P a → ContDiffAt ℝ ∞ (fun b => axisTurn (C b) (S b) (P b)) a := by
      intro C S P hC hS hP
      have h := contDiffAt_euclidean.1 hP
      refine contDiffAt_euclidean.2 fun i => ?_
      fin_cases i
      · exact h 0
      · exact (hC.mul (h 1)).sub (hS.mul ((h 2).sub contDiffAt_const))
      · exact (contDiffAt_const.add (hS.mul (h 1))).add (hC.mul ((h 2).sub contDiffAt_const))
    have hC : ContDiffAt ℝ ∞ (fun b : E4 => b 2 / planeDist b * (b 2 / planeDist b) -
        b 3 / planeDist b * (b 3 / planeDist b)) a := (hc.mul hc).sub (hs.mul hs)
    have hS : ContDiffAt ℝ ∞ (fun b : E4 => 2 * (b 3 / planeDist b) * (b 2 / planeDist b)) a :=
      (contDiffAt_const.mul hs).mul hc
    have hP : ContDiffAt ℝ ∞ (fun b : E4 => !₂[b 0, b 1, planeDist b]) a := by
      refine contDiffAt_euclidean.2 fun i => ?_
      fin_cases i
      · simp; fun_prop
      · simp; fun_prop
      · simpa using hd
    have hq := hturn _ _ _ hC hS ((hΘ.contDiff 1).contDiffAt.comp a (hturn _ _ _ hC hS.neg hP))
    have hq' := contDiffAt_euclidean.1 hq
    refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_euclidean.2 fun i => ?_)
      (hev.mono fun b hb => (by simp only [spinMap, if_neg hb] : spinMap (Θ 1) b =
        (fun b : E4 =>
          let q := axisTurn (b 2 / planeDist b * (b 2 / planeDist b) -
              b 3 / planeDist b * (b 3 / planeDist b))
            (2 * (b 3 / planeDist b) * (b 2 / planeDist b))
            (Θ 1 (axisTurn (b 2 / planeDist b * (b 2 / planeDist b) -
                b 3 / planeDist b * (b 3 / planeDist b))
              (-(2 * (b 3 / planeDist b) * (b 2 / planeDist b))) !₂[b 0, b 1, planeDist b]))
          !₂[q 0, q 1, b 2 / planeDist b * q 2, b 3 / planeDist b * q 2]) b))
    fin_cases i
    · exact hq' 0
    · exact hq' 1
    · exact hc.mul (hq' 2)
    · exact hs.mul (hq' 2)

/-- The inverse family undoes the spun map. -/
theorem spinMap_spinMap (hΘ : Manifold.IsSupportedFamily (ball twistCentre 1) Θ)
    {Θ' : ℝ → E3 → E3} (hinv : ∀ x, Θ' 1 (Θ 1 x) = x) (a : E4) :
    spinMap (Θ' 1) (spinMap (Θ 1) a) = a := by
  rcases eq_or_ne (planeDist a) 0 with h0 | h0
  · simp [spinMap, h0]
  · obtain ⟨θ, p, hp, rfl⟩ := exists_spinPoint_eq h0
    have hpos : 0 < p 2 := hp ▸ (sqrt_nonneg _).lt_of_ne' h0
    rw [spinMap_spinPoint _ _ hpos]
    set r := axisRotation (-(2 * θ)) p with hr
    have hq : 0 < axisRotation (2 * θ) (Θ 1 r) 2 := by
      by_cases hb : r ∈ ball twistCentre 1
      · by_contra hle
        exact notMem_ball_of_le_one (le_trans (not_lt.1 hle) zero_le_one)
          ((axisRotation_mem_ball _ _).2 (hΘ.mapsTo 1 hb))
      · rw [hΘ.eq_of_notMem 1 hb, hr, axisRotation_axisRotation, add_neg_cancel,
          axisRotation_zero]
        exact hpos
    rw [spinMap_spinPoint _ _ hq, axisRotation_neg_cancel, hinv, hr, axisRotation_axisRotation,
      add_neg_cancel, axisRotation_zero]

/-- **The spun diffeomorphism.**  A diffeomorphism supported in the ball gives an orientation-
preserving diffeomorphism of `ℝ⁴` that carries the twice twist-spun image of each point of the
closed half-space to that of the moved point. -/
theorem exists_spinDiffeomorph (hΘ : Manifold.IsSupportedFamily (ball twistCentre 1) Θ) :
    ∃ h : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4, IsOrientationPreserving h ∧ ∀ θ (p : E3), 0 ≤ p 2 →
      h (spinPoint θ (ballTurn (2 * θ) p)) = spinPoint θ (ballTurn (2 * θ) (Θ 1 p)) := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  let h : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4 :=
    { toFun := spinMap (Θ 1)
      invFun := spinMap (Θ' 1)
      left_inv := spinMap_spinMap hΘ fun x => (hinv 1 x).1
      right_inv := spinMap_spinMap hΘ' fun x => (hinv 1 x).2
      contMDiff_toFun := (contDiff_spinMap hΘ).contMDiff
      contMDiff_invFun := (contDiff_spinMap hΘ').contMDiff }
  refine ⟨h, fun x => ?_, fun θ p hp => ?_⟩
  · have hs := contDiff_spinMap hΘ
    have hc : Continuous fun y => (fderiv ℝ h y).det :=
      ContinuousLinearMap.continuous_det.comp (hs.continuous_fderiv (by simp))
    have hne : ∀ y, (fderiv ℝ h y).det ≠ 0 := fun y => by
      rw [← mfderiv_eq_fderiv]
      exact (h.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv.isUnit_det'.ne_zero
    have h0 : 0 < (fderiv ℝ h 0).det := by
      have hD : Continuous planeDist := by unfold planeDist; fun_prop
      have he : ⇑h =ᶠ[𝓝 (0 : E4)] id := ((hD.continuousAt (x := (0 : E4))).eventually_lt
        continuousAt_const (by simp [planeDist])).mono fun b hb => spinMap_of_lt_one hΘ hb
      rw [he.fderiv_eq, fderiv_id]
      simp [ContinuousLinearMap.det]
    by_contra hlt
    obtain ⟨y, hy⟩ := intermediate_value_univ x 0 hc ⟨not_lt.1 hlt, h0.le⟩
    exact hne y hy
  · change spinMap (Θ 1) _ = _
    rcases hp.eq_or_lt with hp0 | hp0
    · have hn : p ∉ ball twistCentre 1 := notMem_ball_of_le_one (by linarith)
      rw [hΘ.eq_of_notMem 1 hn, ballTurn, if_neg hn]
      refine spinMap_of_lt_one hΘ ?_
      rw [planeDist_spinPoint θ hp, ← hp0]
      exact one_pos
    · by_cases hb : p ∈ ball twistCentre 1
      · have hb' := (axisRotation_mem_ball (2 * θ) p).2 hb
        have hpos : 0 < axisRotation (2 * θ) p 2 := by
          by_contra hle
          exact notMem_ball_of_le_one (le_trans (not_lt.1 hle) zero_le_one) hb'
        rw [ballTurn, if_pos hb, ballTurn, if_pos (hΘ.mapsTo 1 hb), spinMap_spinPoint _ _ hpos,
          axisRotation_neg_cancel]
      · rw [hΘ.eq_of_notMem 1 hb, ballTurn, if_neg hb, spinMap_spinPoint _ _ hp0,
          hΘ.eq_of_notMem 1 ((axisRotation_mem_ball _ _).not.2 hb), axisRotation_axisRotation,
          add_neg_cancel, axisRotation_zero]

end SurfaceKnot.TwistSpun

end
