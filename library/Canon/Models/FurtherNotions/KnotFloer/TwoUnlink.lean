/-
Model: an unlink with two components in the three-sphere.
-/
import Canon.Models.FurtherNotions.KnotFloer.HandleMap

/-!
# The unlink with two components

The three-sphere arises from `S² × S¹` by taking out the sphere over `-1` and putting in two points,
its poles.  The unknot of `S² × S¹` crosses that sphere twice; what is left of it is carried to two
curves, one through each pole, on either side of the equator.

## Main definition

* `FurtherNotions.KnotFloer.HandleUnknot.unlink`: the link of these two curves.

## Main result

* `FurtherNotions.KnotFloer.HandleUnknot.preimage_carrier`: away from the sphere it is the unknot.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer Manifold3.SphereCircle
open HeegaardFloer.SphereCircleModel (Space)
open Schoenflies (sphereRetraction)

noncomputable section

namespace FurtherNotions.KnotFloer.HandleUnknot

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- How far the strand is pushed off the meridian: nothing near its pole. -/
def push (s : ℝ) : ℝ := expNegInvGlue (1 / 4 - (1 + Real.cos s) / 2)

/-- The length of the coordinates of the push and the height. -/
def size (s : ℝ) : ℝ := √(push s ^ 2 + (1 + Real.cos s) / 2)

/-- A closed curve in the half space on the side `ε` of the last coordinate. -/
def strand (ε s : ℝ) : E4 :=
  join !₂[√((1 - Real.cos s) / 2) * push s, 0, ε * (Real.sin s / 2)] (ε * size s)

/-- Near its pole the strand is not pushed. -/
theorem push_eq_zero {s : ℝ} (h : -(1 / 2) ≤ Real.cos s) : push s = 0 :=
  expNegInvGlue.zero_of_nonpos (by linarith)

/-- The square of the size is positive. -/
theorem size_arg_pos (s : ℝ) : 0 < push s ^ 2 + (1 + Real.cos s) / 2 := by
  rcases le_or_gt (-(1 / 2)) (Real.cos s) with h | h
  · have := sq_nonneg (push s)
    linarith
  · have : 0 < push s := expNegInvGlue.pos_of_pos (by linarith)
    have h1 := Real.neg_one_le_cos s
    have h2 : 0 < push s ^ 2 := by positivity
    linarith

/-- The size is positive. -/
theorem size_pos (s : ℝ) : 0 < size s := Real.sqrt_pos.2 (size_arg_pos s)

/-- The push is smooth. -/
theorem contDiff_push : ContDiff ℝ ∞ push :=
  expNegInvGlue.contDiff.comp
    (contDiff_const.sub ((contDiff_const.add Real.contDiff_cos).div_const 2))

/-- The size is smooth. -/
theorem contDiff_size : ContDiff ℝ ∞ size :=
  ((contDiff_push.pow 2).add ((contDiff_const.add Real.contDiff_cos).div_const 2)).sqrt
    fun s => (size_arg_pos s).ne'

/-- The first coordinate of the strand is smooth, also where the root is not. -/
theorem contDiff_bulge : ContDiff ℝ ∞ fun s => √((1 - Real.cos s) / 2) * push s := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases lt_or_ge (Real.cos s) 1 with h | h
  · refine ContDiffAt.mul (ContDiffAt.sqrt ?_ ?_) contDiff_push.contDiffAt
    · exact ((contDiff_const.sub Real.contDiff_cos).div_const 2).contDiffAt
    · exact (by linarith : 0 < (1 - Real.cos s) / 2).ne'
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hs : s ∈ {s | -(1 / 2) < Real.cos s} := by
      show -(1 / 2) < Real.cos s
      linarith
    filter_upwards [(isOpen_lt continuous_const Real.continuous_cos).mem_nhds hs] with t ht
    rw [push_eq_zero (le_of_lt ht), mul_zero]

/-- The strand is smooth. -/
theorem contDiff_strand (ε : ℝ) : ContDiff ℝ ∞ (strand ε) := by
  refine contDiff_join (contDiff_piLp _ |>.2 fun i => ?_) (contDiff_const.mul contDiff_size)
  fin_cases i
  · exact contDiff_bulge
  · exact contDiff_const
  · exact contDiff_const.mul (Real.contDiff_sin.div_const 2)

/-- The strand avoids the origin. -/
theorem strand_ne_zero {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (s : ℝ) : strand ε s ≠ 0 :=
  join_ne_zero (Or.inr (mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) (size_pos s).ne'))

/-- The sum of the squares of the first three coordinates. -/
theorem sum_sq_strand (s : ℝ) : (√((1 - Real.cos s) / 2) * push s) ^ 2 + (Real.sin s / 2) ^ 2 =
    (1 - Real.cos s) / 2 * size s ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by linarith [Real.cos_le_one s]), size, Real.sq_sqrt
    (size_arg_pos s).le]
  linear_combination (1 / 4) * Real.sin_sq_add_cos_sq s

/-- The coordinates of the central projection of the strand from the centre of the sphere. -/
theorem slope_strand {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (s : ℝ) :
    0 < ε * (sphereRetraction 3 (strand ε s) : E4) 3 ∧
    (sphereRetraction 3 (strand ε s) : E4) 2 / (sphereRetraction 3 (strand ε s) : E4) 3 =
        Real.sin s / (2 * size s) ∧
      ((sphereRetraction 3 (strand ε s) : E4) 0 / (sphereRetraction 3 (strand ε s) : E4) 3) ^ 2 +
        ((sphereRetraction 3 (strand ε s) : E4) 2 / (sphereRetraction 3 (strand ε s) : E4) 3) ^ 2 =
        (1 - Real.cos s) / 2 := by
  have hn : 0 < ‖strand ε s‖ := norm_pos_iff.2 (strand_ne_zero hε s)
  have hs := size_pos s
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε2
  rw [Schoenflies.coe_sphereRetraction (strand_ne_zero hε s)]
  have h0 : (‖strand ε s‖⁻¹ • strand ε s) 0 = ‖strand ε s‖⁻¹ * (√((1 - Real.cos s) / 2) * push s) :=
    rfl
  have h2 : (‖strand ε s‖⁻¹ • strand ε s) 2 = ‖strand ε s‖⁻¹ * (ε * (Real.sin s / 2)) := rfl
  have h3 : (‖strand ε s‖⁻¹ • strand ε s) 3 = ‖strand ε s‖⁻¹ * (ε * size s) := rfl
  rw [h0, h2, h3]
  refine ⟨?_, ?_, ?_⟩
  · have : ε * (‖strand ε s‖⁻¹ * (ε * size s)) = ‖strand ε s‖⁻¹ * size s := by
      linear_combination ‖strand ε s‖⁻¹ * size s * hε2
    rw [this]
    positivity
  · field_simp
  · have hn' := inv_ne_zero hn.ne'
    rw [mul_div_mul_left _ _ hn', mul_div_mul_left _ _ hn', mul_div_mul_left _ _ hε0, div_pow,
      div_pow,
      mul_pow ε, hε2, one_mul, ← add_div, sum_sq_strand, mul_div_cancel_right₀ _ (by positivity)]

/-- The side of a component. -/
def sign (c : Fin 2) : ℝ := ![1, -1] c

/-- There are two sides. -/
theorem sign_eq (c : Fin 2) : sign c = 1 ∨ sign c = -1 := by fin_cases c <;> simp [sign]

/-- The strand is a smooth curve on the sphere. -/
theorem contMDiff_strand (c : Fin 2) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s => sphereRetraction 3 (strand (sign c) s) := fun s =>
  (Manifold.contMDiffAt_sphereRetraction (strand_ne_zero (sign_eq c) s)).comp s
    (contDiff_strand _).contMDiff.contMDiffAt

/-- **The unlink with two components**: one strand on each side. -/
def unlink : Knot.Link (𝓡 3) S3 2 where
  toFun c s := sphereRetraction 3 (strand (sign c) s)
  contMDiff' := contMDiff_strand
  periodic' c s := by simp [strand, push, size]
  mfderiv_ne_zero' c s := by
    have hγ := (contMDiff_strand c s).mdifferentiableAt (by simp)
    have hι : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ fun q : S3 => (q : E4) :=
      have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
      contMDiff_coe_sphere (n := 3)
    have h3 : (sphereRetraction 3 (strand (sign c) s) : E4) 3 ≠ 0 := fun h => by
      simpa [h] using (slope_strand (sign_eq c) s).1
    have hq : ∀ i : Fin 4, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun q : S3 => (q : E4) i / (q : E4) 3)
        (sphereRetraction 3 (strand (sign c) s)) := fun i => by
      have hp (i : Fin 4) : ContDiffAt ℝ ∞ (fun q : E4 => q i)
          (sphereRetraction 3 (strand (sign c) s) : E4) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
      exact (((hp i).div (hp 3) h3).differentiableAt (by simp)).mdifferentiableAt.comp _
        ((hι _).mdifferentiableAt (by simp))
    by_cases hs : Real.sin s = 0
    · have hS := ((contDiff_size.differentiable (by simp)) s).hasDerivAt
      refine mfderiv_ne_zero (f := fun q : S3 => (q : E4) 2 / (q : E4) 3)
        (v := Real.cos s / (2 * size s)) hγ (hq 2) ?_ ?_
      · refine (((Real.hasDerivAt_sin s).div (hS.const_mul 2) (by have := size_pos s; positivity)
          ).congr_deriv ?_).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t => (slope_strand (sign_eq c) t).2.1)
        have := size_pos s
        rw [hs]
        field_simp
        ring
      · have hc : Real.cos s ≠ 0 := fun hc => by
          have := Real.sin_sq_add_cos_sq s
          simp [hs, hc] at this
        exact div_ne_zero hc (by have := size_pos s; positivity)
    · refine mfderiv_ne_zero (f := fun q : S3 => ((q : E4) 0 / (q : E4) 3) ^ 2 +
        ((q : E4) 2 / (q : E4) 3) ^ 2) (v := Real.sin s / 2) hγ ?_ ?_ (div_ne_zero hs two_ne_zero)
      · exact ((hq 0).pow 2).add ((hq 2).pow 2)
      · refine ((((Real.hasDerivAt_cos s).const_sub 1).div_const 2).congr_deriv (by ring)
          ).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t => (slope_strand (sign_eq c) t).2.2)
  injective' c d s t h := by
    have h' : sphereRetraction 3 (strand (sign c) s) = sphereRetraction 3 (strand (sign d) t) := h
    obtain ⟨h1, h2, h3⟩ := slope_strand (sign_eq c) s
    obtain ⟨k1, k2, k3⟩ := slope_strand (sign_eq d) t
    rw [h'] at h1 h2 h3
    have hcos : Real.cos s = Real.cos t := by linarith
    have hsize : size s = size t := by rw [size, size, push, push, hcos]
    have hsin : Real.sin s = Real.sin t := by
      rw [k2, hsize] at h2
      have := size_pos t
      field_simp at h2
      exact h2.symm
    refine ⟨?_, ?_⟩
    · have hpos : 0 < sign c * sign d := by
        refine pos_of_mul_pos_left ?_ (sq_nonneg
          ((sphereRetraction 3 (strand (sign d) t) : E4) 3))
        have := mul_pos h1 k1
        linarith
      fin_cases c <;> fin_cases d <;> first | rfl | (norm_num [sign] at hpos)
    · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
      exact ⟨k, by rw [hk]; ring⟩

/-- The push at twice an angle is the bend of the boundary of the disk. -/
theorem push_two_mul (t : ℝ) : push (2 * t) = bend (Real.sin t) (Real.cos t) := by
  rw [push, bend, Real.cos_two_mul, Real.sin_sq]
  ring_nf

/-- The size at twice an angle is the length of the slope. -/
theorem size_two_mul (t : ℝ) : size (2 * t) = ‖slope (Real.sin t) (Real.cos t)‖ := by
  rw [size, push_two_mul, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.cos_two_mul]
  simp only [slope, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, norm_zero,
    Real.norm_eq_abs, sq_abs]
  ring_nf

/-- The strand at twice an angle. -/
theorem strand_two_mul {ε t : ℝ} (hε : ε = 1 ∨ ε = -1) (ht : 0 ≤ ε * Real.sin t) :
    strand ε (2 * t) = join ((ε * Real.sin t) • slope (Real.sin t) (Real.cos t))
      (ε * ‖slope (Real.sin t) (Real.cos t)‖) := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h : √((1 - Real.cos (2 * t)) / 2) = ε * Real.sin t := by
    rw [← Real.sqrt_sq ht, mul_pow, hε2, Real.cos_two_mul, Real.cos_sq']
    ring_nf
  rw [strand, size_two_mul, push_two_mul, h, Real.sin_two_mul]
  congr 1
  ext i
  fin_cases i
  · rfl
  · simp [slope]
  · simp [slope]
    ring

/-- Off the belt the map carries the unknot to the unlink. -/
theorem unroll_disc {ε t : ℝ} (hε : ε = 1 ∨ ε = -1) (ht : 0 < ε * Real.sin t) :
    unroll (disc (Real.sin t) (Real.cos t)) = sphereRetraction 3 (strand ε (2 * t)) := by
  have hN : 0 < ‖slope (Real.sin t) (Real.cos t)‖ := norm_pos_iff.2 (slope_ne_zero (sq_add_sq_le t))
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [strand_two_mul hε ht.le]
  show sphereRetraction 3 (join ((1 + (cayley (Real.sin t) : ℂ).re) •
    (sphereRetraction 2 (slope (Real.sin t) (Real.cos t)) : E3)) (cayley (Real.sin t) : ℂ).im) = _
  rw [Schoenflies.coe_sphereRetraction (slope_ne_zero (sq_add_sq_le t)), re_cayley, im_cayley,
    smul_smul]
  have hpos : 0 < 2 * (ε * Real.sin t) /
    ((Real.sin t ^ 2 + 1) * ‖slope (Real.sin t) (Real.cos t)‖) := by
    positivity
  refine Eq.trans ?_ (Schoenflies.sphereRetraction_smul hpos _)
  rw [smul_join, smul_smul]
  have hne : Real.sin t ^ 2 + 1 ≠ 0 := by positivity
  congr 3
  · field_simp
    linear_combination (-2 * Real.sin t ^ 2) * hε2
  · field_simp
    linear_combination (-Real.sin t) * hε2

/-- Near its pole the strand is a diameter of the ball. -/
theorem strand_eq_ball {ε s : ℝ} (hs : |s| ≤ Real.pi / 3) :
    sphereRetraction 3 (strand ε s) = ball ε
      (EuclideanSpace.single 0 (ε * (2 * Real.sin (s / 2)))) := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  have hc : 0 < Real.cos (s / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos : Real.cos s = 2 * Real.cos (s / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have hsin : Real.sin s = 2 * Real.sin (s / 2) * Real.cos (s / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have hp : push s = 0 := push_eq_zero (by
    have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := s) (by linarith) (by linarith)
    linarith)
  have hsize : size s = Real.cos (s / 2) := by
    rw [size, hp, hcos]
    exact (congrArg Real.sqrt (by ring)).trans (Real.sqrt_sq hc.le)
  refine Eq.trans ?_ (Schoenflies.sphereRetraction_smul hc _)
  rw [smul_join, strand, hp, hsize, turn_apply, hsin]
  congr 1
  congr 1
  · ext i
    fin_cases i
    · simp
    · simp
    · simp
      ring
  · ring

/-- The component through a foot of the handle. -/
def component (u : S0) : Fin 2 := if 0 < (u : EuclideanSpace ℝ (Fin 1)) 0 then 0 else 1

/-- It lies on the side of the foot. -/
theorem sign_component (u : S0) : sign (component u) = (u : EuclideanSpace ℝ (Fin 1)) 0 := by
  rcases eq_one_or u with h | h <;> simp [component, h, sign]
  norm_num

/-- The coordinates of a point of the ball by central projection. -/
theorem ball_div {r : ℝ} (hr : r = 1 ∨ r = -1) (w : E3) (i : Fin 3) :
    (ball r w : E4) i.castSucc / (ball r w : E4) 3 = turn w i / (2 * r) := by
  have hr0 : r ≠ 0 := by rcases hr with rfl | rfl <;> norm_num
  have hn : ‖join ((1 / 2 : ℝ) • turn w) r‖ ≠ 0 := norm_ne_zero_iff.2 (join_ne_zero (Or.inr hr0))
  rw [coe_ball hr]
  have h3 : (‖join ((1 / 2 : ℝ) • turn w) r‖⁻¹ • join ((1 / 2 : ℝ) • turn w) r) 3 =
    ‖join ((1 / 2 : ℝ) • turn w) r‖⁻¹ * r := rfl
  have hi : (‖join ((1 / 2 : ℝ) • turn w) r‖⁻¹ • join ((1 / 2 : ℝ) • turn w) r) i.castSucc =
    ‖join ((1 / 2 : ℝ) • turn w) r‖⁻¹ * (1 / 2 * turn w i) := by fin_cases i <;> rfl
  rw [h3, hi]
  field_simp

/-- A side is not zero. -/
theorem sign_ne_zero (c : Fin 2) : sign c ≠ 0 := by rcases sign_eq c with h | h <;> rw [h] <;>
    norm_num

/-- The strand passes its pole at the multiples of a full turn. -/
theorem mem_poles_of_sin_eq_zero {ε s : ℝ} (hε : ε = 1 ∨ ε = -1) (h : Real.sin (s / 2) = 0) :
    sphereRetraction 3 (strand ε s) ∈ poles := by
  have hs2 : s = 2 * (s / 2) := by ring
  have hd : drop (sphereRetraction 3 (strand ε s) : E4) = 0 := by
    rw [Schoenflies.coe_sphereRetraction (strand_ne_zero hε s), strand, smul_join, drop_join]
    have h1 : Real.cos s = 1 := by
      rw [hs2, Real.cos_two_mul, Real.cos_sq', h]
      norm_num
    have h2 : Real.sin s = 0 := by rw [hs2, Real.sin_two_mul, h, mul_zero, zero_mul]
    rw [h1, h2]
    ext i
    fin_cases i <;> simp
  have h' := norm_drop_sq (sphereRetraction 3 (strand ε s))
  rw [hd, norm_zero] at h'
  show (sphereRetraction 3 (strand ε s) : E4) 3 ^ 2 = 1
  linarith

/-- The points of the unlink. -/
theorem mem_carrier_unlink {q : S3} : q ∈ unlink.carrier ↔
    ∃ c s, q = sphereRetraction 3 (strand (sign c) s) := by
  simp [Knot.Link.carrier, unlink, eq_comm]

/-- The unknot meets the belt at its two poles only. -/
theorem disc_notMem_belt {t : ℝ} (ht : Real.sin t ≠ 0) : disc (Real.sin t) (Real.cos t) ∉ belt :=
  fun h => ht (cayley_injective h)

/-- An angle with a sine other than zero has a side. -/
theorem exists_sign {t : ℝ} (ht : Real.sin t ≠ 0) : ∃ c : Fin 2, 0 < sign c * Real.sin t := by
  rcases lt_or_gt_of_ne ht with h | h
  · exact ⟨1, by simpa [sign] using h⟩
  · exact ⟨0, by simpa [sign] using h⟩

/-- Off the belt the unlink pulls back to the unknot. -/
theorem preimage_carrier : unroll ⁻¹' unlink.carrier \ belt = unknot.carrier \ belt := by
  ext p
  refine and_congr_left fun hp => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨c, s, hs⟩ := mem_carrier_unlink.1 h
    have hpole := (reroll_unroll hp).2
    rw [hs] at hpole
    have h0 : Real.sin (s / 2) ≠ 0 := fun h0 => hpole (mem_poles_of_sin_eq_zero (sign_eq c) h0)
    obtain ⟨t, ht, k, hk⟩ :
        ∃ t, 0 < sign c * Real.sin t ∧ ∃ k : ℤ, 2 * t = s + k * (2 * Real.pi) := by
      rcases lt_or_gt_of_ne (mul_ne_zero (sign_ne_zero c) h0) with h1 | h1
      · refine ⟨s / 2 + Real.pi, ?_, 1, by push_cast; ring⟩
        rw [Real.sin_add_pi]
        linarith
      · exact ⟨s / 2, h1, 0, by push_cast; ring⟩
    have hts : strand (sign c) s = strand (sign c) (2 * t) := by
      simp only [strand, push, size, hk, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    have hst : Real.sin t ≠ 0 := fun h => by simp [h] at ht
    rw [hts, ← unroll_disc (sign_eq c) ht] at hs
    rw [injOn_unroll hp (disc_notMem_belt hst) hs]
    exact mem_iUnion.2 ⟨0, t, rfl⟩
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    have hst : Real.sin t ≠ 0 := fun h => hp (congrArg cayley h)
    obtain ⟨c, hc⟩ := exists_sign hst
    exact mem_carrier_unlink.2 ⟨c, 2 * t, unroll_disc (sign_eq c) hc⟩

end FurtherNotions.KnotFloer.HandleUnknot
