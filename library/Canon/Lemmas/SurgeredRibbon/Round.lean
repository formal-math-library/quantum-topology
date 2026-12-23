/-
Round annuli with twisted framings, and closed ribbons adjoined to surgery ribbons.
-/
import Canon.SurgeredRibbon.Basic
import Canon.SurgeredRibbon.RoundBand
import Canon.Lemmas.SurgeredRibbon.Closed
import Canon.Lemmas.SurgeredRibbon.Isotopy
import Canon.Lemmas.RibbonGraph.ForkLoop
import Canon.Lemmas.SurgeredRibbon.Loop

/-!
# Round annuli with twisted framings

The round circle of centre `q` and radius `ρ` in the plane of first coordinate `q.1`, with the
framing that turns `k` times about it in the positive sense, is a ribbon diagram as soon as the
closed cube of centre `q` and half side `ρ` lies in the open cube.  Its ribbon, stripped of
colour and direction, is computed, and closed ribbons are adjoined to families of surgery
ribbons.

## Main definitions

* `RibbonGraphB.Diagram.twistLoop`: the diagram of one such annulus.

## Main results

* `RibbonGraphB.Diagram.bands_figure_twistLoop`: its stripped ribbon.
* `RibbonGraphB.Diagram.IsSurgeryLink.exists_union`: closed ribbons beside a family of surgery
  ribbons form a larger family.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The round circle is a smooth curve. -/
theorem contDiff_roundCircle (q : ℝ × ℝ × ℝ) (ρ : ℝ) : ContDiff ℝ ∞ (roundCircle q ρ) := by
  unfold roundCircle
  fun_prop

/-- The framing of the round circles with framing number `k` is smooth. -/
theorem contDiff_roundFraming (k : ℤ) : ContDiff ℝ ∞ (roundFraming k) := by
  unfold roundFraming
  fun_prop

/-- The velocity of the round circle of radius `ρ` at the parameter `s` is `2 * Real.pi * ρ` times
its unit tangent vector. -/
theorem hasDerivAt_roundCircle (q : ℝ × ℝ × ℝ) (ρ s : ℝ) :
    HasDerivAt (roundCircle q ρ) ((2 * Real.pi * ρ) • roundTangent s) s := by
  have hl : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun s : ℝ => q.2.1 + ρ * Real.cos (2 * Real.pi * s))
      (2 * Real.pi * ρ * -Real.sin (2 * Real.pi * s)) s := by
    have h := (((Real.hasDerivAt_cos _).comp s hl).const_mul ρ).const_add q.2.1
    exact h.congr_deriv (by ring)
  have h3 : HasDerivAt (fun s : ℝ => q.2.2 + ρ * Real.sin (2 * Real.pi * s))
      (2 * Real.pi * ρ * Real.cos (2 * Real.pi * s)) s := by
    have h := (((Real.hasDerivAt_sin _).comp s hl).const_mul ρ).const_add q.2.2
    exact h.congr_deriv (by ring)
  have h := (hasDerivAt_const s q.1).prodMk (h2.prodMk h3)
  have e : (2 * Real.pi * ρ) • roundTangent s =
      ((0 : ℝ), 2 * Real.pi * ρ * -Real.sin (2 * Real.pi * s),
        2 * Real.pi * ρ * Real.cos (2 * Real.pi * s)) := by
    simp [roundTangent, Prod.smul_mk]
  rw [e]
  exact h

/-- The round circle has period `1` in its parameter. -/
theorem roundCircle_periodic (q : ℝ × ℝ × ℝ) (ρ : ℝ) : Function.Periodic (roundCircle q ρ) 1 := by
  intro s
  simp only [roundCircle, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The unit tangent vector of the round circles has period `1`. -/
theorem roundTangent_periodic : Function.Periodic roundTangent 1 := by
  intro s
  simp only [roundTangent, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The framing of the round circles with framing number `k` has period `1`. -/
theorem roundFraming_periodic (k : ℤ) : Function.Periodic (roundFraming k) 1 := by
  intro s
  have h : 2 * Real.pi * k * (s + 1) = 2 * Real.pi * k * s + k * (2 * Real.pi) := by ring
  have h' : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi := by ring
  simp only [roundFraming]
  rw [h, h', Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- A function of period `1` takes the same value at a number and at its fractional part. -/
theorem periodic_fract {α : Type*} {f : ℝ → α} (hf : Function.Periodic f 1) (s : ℝ) :
    f (Int.fract s) = f s := by
  have h := hf.sub_int_mul_eq (x := s) ⌊s⌋
  rw [mul_one] at h
  exact h

/-- The circle is run through once: two parameters of `[0, 1]` give the same point only when
they are equal or are the two ends of the interval. -/
theorem roundCircle_eq_iff (q : ℝ × ℝ × ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : roundCircle q ρ s = roundCircle q ρ s') : s = s' ∨ |s - s'| = 1 := by
  have h2 : q.2.1 + ρ * Real.cos (2 * Real.pi * s) = q.2.1 + ρ * Real.cos (2 * Real.pi * s') :=
    congrArg (fun z => z.2.1) h
  have h3 : q.2.2 + ρ * Real.sin (2 * Real.pi * s) = q.2.2 + ρ * Real.sin (2 * Real.pi * s') :=
    congrArg (fun z => z.2.2) h
  have hc : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * s') :=
    mul_left_cancel₀ hρ (by linarith)
  have hsn : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * s') :=
    mul_left_cancel₀ hρ (by linarith)
  have ha : ((2 * Real.pi * s : ℝ) : Real.Angle) = ((2 * Real.pi * s' : ℝ) : Real.Angle) :=
    Real.Angle.cos_sin_inj hc hsn
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ha
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hk' : s - s' = k := by
    have : 2 * Real.pi * (s - s') = 2 * Real.pi * k := by linarith
    exact mul_left_cancel₀ hpi.ne' this
  have hk1 : (-1 : ℝ) ≤ k := by linarith [hs.1, hs'.2]
  have hk2 : (k : ℝ) ≤ 1 := by linarith [hs.2, hs'.1]
  have hk1' : (-1 : ℤ) ≤ k := by exact_mod_cast hk1
  have hk2' : k ≤ 1 := by exact_mod_cast hk2
  have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · right
    rw [hk']
    norm_num
  · left
    have : s - s' = 0 := by simpa using hk'
    linarith
  · right
    rw [hk']
    norm_num

/-- The circle lies in the closed cube of centre `q` and half side `ρ`. -/
theorem roundCircle_mem_closedBall (q : ℝ × ℝ × ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℝ) :
    roundCircle q ρ s ∈ Metric.closedBall q ρ := by
  have h1 := mul_le_of_le_one_right hρ (Real.abs_cos_le_one (2 * Real.pi * s))
  have h2 := mul_le_of_le_one_right hρ (Real.abs_sin_le_one (2 * Real.pi * s))
  rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq]
  simp only [roundCircle, Real.dist_eq, sub_self, abs_zero, add_sub_cancel_left, abs_mul,
    abs_of_nonneg hρ]
  exact max_le hρ (max_le h1 h2)

/-- The velocity of the circle and the framing that turns `k` times are independent. -/
theorem linearIndependent_twist (q : ℝ × ℝ × ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (k : ℤ) (s : ℝ) :
    LinearIndependent ℝ ![deriv (roundCircle q ρ) s, roundFraming k s] := by
  rw [(hasDerivAt_roundCircle q ρ s).deriv, LinearIndependent.pair_iff]
  intro a b hab
  simp only [roundTangent, roundFraming, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    Prod.mk_eq_zero, mul_zero, zero_add] at hab
  obtain ⟨h1, h2, h3⟩ := hab
  have e := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have e' := Real.sin_sq_add_cos_sq (2 * Real.pi * k * s)
  have hb1 : b * Real.sin (2 * Real.pi * k * s) = 0 := by
    have : b * Real.sin (2 * Real.pi * k * s) *
        (Real.sin (2 * Real.pi * s) ^ 2 + Real.cos (2 * Real.pi * s) ^ 2) = 0 := by
      linear_combination Real.cos (2 * Real.pi * s) * h2 + Real.sin (2 * Real.pi * s) * h3
    rwa [e, mul_one] at this
  have ha1 : a * (2 * Real.pi * ρ) = 0 := by
    have : a * (2 * Real.pi * ρ) *
        (Real.sin (2 * Real.pi * s) ^ 2 + Real.cos (2 * Real.pi * s) ^ 2) = 0 := by
      linear_combination -Real.sin (2 * Real.pi * s) * h2 + Real.cos (2 * Real.pi * s) * h3
    rwa [e, mul_one] at this
  have hb : b = 0 := by
    have : b * (Real.sin (2 * Real.pi * k * s) ^ 2 + Real.cos (2 * Real.pi * k * s) ^ 2) = 0 := by
      linear_combination Real.sin (2 * Real.pi * k * s) * hb1 + Real.cos (2 * Real.pi * k * s) * h1
    rwa [e', mul_one] at this
  have ha : a = 0 := by
    rcases mul_eq_zero.1 ha1 with h | h
    · exact h
    · exact absurd h (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hρ)
  exact ⟨ha, hb⟩

/-- The points of the round ribbon are the points of the round circle. -/
theorem image_fst_roundBand (q : ℝ × ℝ × ℝ) (ρ : ℝ) (k : ℤ) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' roundBand q ρ k =
      range (roundCircle q ρ) := by
  ext p
  constructor
  · rintro ⟨z, ⟨s, a, b, c, -, -, rfl⟩, rfl⟩
    exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, ⟨s, 1, 1, 0, one_ne_zero, one_pos, rfl⟩, rfl⟩

/-- The closed cube of centre `q` and half side `ρ`, by coordinates. -/
theorem mem_closedBall_space (p q : ℝ × ℝ × ℝ) (ρ : ℝ) :
    p ∈ Metric.closedBall q ρ ↔
      |p.1 - q.1| ≤ ρ ∧ |p.2.1 - q.2.1| ≤ ρ ∧ |p.2.2 - q.2.2| ≤ ρ := by
  rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff, Real.dist_eq,
    Real.dist_eq, Real.dist_eq]

/-- The points of a round ribbon lie in the closed cube around its centre with half side its
radius. -/
theorem fst_mem_closedBall_of_mem_roundBand {q : ℝ × ℝ × ℝ} {ρ : ℝ} {k : ℤ} (hρ : 0 ≤ ρ)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hz : z ∈ roundBand q ρ k) :
    z.1 ∈ Metric.closedBall q ρ := by
  obtain ⟨s, a, b, c, -, -, rfl⟩ := hz
  exact roundCircle_mem_closedBall q hρ s

/-- Where a framing vector of the round ribbon with framing number `1` lies in the plane of the
circle, it points upwards. -/
theorem pos_of_mem_roundBand_one {q : ℝ × ℝ × ℝ} {ρ : ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hz : z ∈ roundBand q ρ 1)
    (h0 : z.2.2.1 = 0) : 0 < z.2.2.2.2 := by
  obtain ⟨s, a, b, c, -, hb, rfl⟩ := hz
  simp only [roundFraming, roundTangent, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    Int.cast_one, mul_one, mul_zero, add_zero] at h0 ⊢
  have hc : Real.cos (2 * Real.pi * s) = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hb.ne'
    · exact h
  have e := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  rw [hc] at e ⊢
  have e' : Real.sin (2 * Real.pi * s) * Real.sin (2 * Real.pi * s) = 1 := by nlinarith
  rw [e']
  linarith

/-- Where a framing vector of the round ribbon with framing number `-1` lies in the plane of
the circle, it points downwards. -/
theorem neg_of_mem_roundBand_neg_one {q : ℝ × ℝ × ℝ} {ρ : ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hz : z ∈ roundBand q ρ (-1))
    (h0 : z.2.2.1 = 0) : z.2.2.2.2 < 0 := by
  obtain ⟨s, a, b, c, -, hb, rfl⟩ := hz
  have h1 : 2 * Real.pi * ((-1 : ℤ) : ℝ) * s = -(2 * Real.pi * s) := by push_cast; ring
  simp only [roundFraming, roundTangent, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, h1,
    Real.cos_neg, Real.sin_neg, mul_zero, add_zero] at h0 ⊢
  have hc : Real.cos (2 * Real.pi * s) = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hb.ne'
    · exact h
  have e := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  rw [hc] at e ⊢
  have e' : Real.sin (2 * Real.pi * s) * Real.sin (2 * Real.pi * s) = 1 := by nlinarith
  have e'' : b * (-Real.sin (2 * Real.pi * s) * Real.sin (2 * Real.pi * s)) + c * 0 = -b := by
    rw [neg_mul, e']
    ring
  rw [e'']
  linarith

/-- Where a framing vector of a round ribbon with framing number `1` or `-1` is a multiple of
the normal `(1, 0, 0)` of the plane of the circle, the point is the point of the circle at the
parameter `0` if the multiple is positive, and the opposite point if it is negative. -/
theorem fst_eq_of_mem_roundBand {q : ℝ × ℝ × ℝ} {ρ : ℝ} {k : ℤ} (hk : k = 1 ∨ k = -1)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hz : z ∈ roundBand q ρ k)
    (h2 : z.2.2.2.1 = 0) (h3 : z.2.2.2.2 = 0) :
    (0 < z.2.2.1 → z.1 = (q.1, q.2.1 + ρ, q.2.2)) ∧
      (z.2.2.1 < 0 → z.1 = (q.1, q.2.1 - ρ, q.2.2)) := by
  obtain ⟨s, a, b, c, -, hb, rfl⟩ := hz
  have hks : Real.sin (2 * Real.pi * k * s) ^ 2 = Real.sin (2 * Real.pi * s) ^ 2 ∧
      Real.cos (2 * Real.pi * k * s) = Real.cos (2 * Real.pi * s) := by
    rcases hk with rfl | rfl
    · have e1 : 2 * Real.pi * ((1 : ℤ) : ℝ) * s = 2 * Real.pi * s := by push_cast; ring
      rw [e1]
      exact ⟨rfl, rfl⟩
    · have e1 : 2 * Real.pi * ((-1 : ℤ) : ℝ) * s = -(2 * Real.pi * s) := by push_cast; ring
      rw [e1, Real.sin_neg, Real.cos_neg]
      exact ⟨by ring, rfl⟩
  simp only [roundFraming, roundTangent, roundCircle, Prod.smul_mk, smul_eq_mul,
    Prod.mk_add_mk, mul_zero, add_zero] at h2 h3 ⊢
  have e := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have hsφ : b * Real.sin (2 * Real.pi * k * s) = 0 := by
    have h : b * Real.sin (2 * Real.pi * k * s) *
        (Real.sin (2 * Real.pi * s) ^ 2 + Real.cos (2 * Real.pi * s) ^ 2) = 0 := by
      linear_combination Real.cos (2 * Real.pi * s) * h2 + Real.sin (2 * Real.pi * s) * h3
    rwa [e, mul_one] at h
  have hφ0 : Real.sin (2 * Real.pi * k * s) = 0 := (mul_eq_zero.1 hsφ).resolve_left hb.ne'
  have hθ0 : Real.sin (2 * Real.pi * s) = 0 := by
    have h := hks.1
    rw [hφ0] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [← h]; norm_num)
  have hc2 : Real.cos (2 * Real.pi * s) ^ 2 = 1 := by
    rw [hθ0] at e
    simpa using e
  rw [hks.2, hθ0]
  constructor
  · intro hpos
    have hcpos : 0 < Real.cos (2 * Real.pi * s) := by
      by_contra hn
      exact absurd hpos (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hb.le (not_lt.1 hn)))
    have hc1 : Real.cos (2 * Real.pi * s) = 1 := by nlinarith
    rw [hc1, mul_one, mul_zero, add_zero]
  · intro hneg
    have hcneg : Real.cos (2 * Real.pi * s) < 0 := by
      by_contra hn
      exact absurd hneg (not_lt.2 (mul_nonneg hb.le (not_lt.1 hn)))
    have hc1 : Real.cos (2 * Real.pi * s) = -1 := by nlinarith
    rw [hc1, mul_zero, add_zero, mul_neg, mul_one, sub_eq_add_neg]

/-- The derivative of the framing with framing number `k` of the round circles, coordinate by
coordinate. -/
theorem hasDerivAt_roundFraming (k : ℤ) (s : ℝ) :
    HasDerivAt (roundFraming k)
      (-(2 * Real.pi * k * Real.sin (2 * Real.pi * k * s)),
        2 * Real.pi * k * Real.cos (2 * Real.pi * k * s) * Real.cos (2 * Real.pi * s) -
          2 * Real.pi * Real.sin (2 * Real.pi * k * s) * Real.sin (2 * Real.pi * s),
        2 * Real.pi * k * Real.cos (2 * Real.pi * k * s) * Real.sin (2 * Real.pi * s) +
          2 * Real.pi * Real.sin (2 * Real.pi * k * s) * Real.cos (2 * Real.pi * s)) s := by
  have hφ : HasDerivAt (fun s : ℝ => 2 * Real.pi * k * s) (2 * Real.pi * k) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi * k)
  have hθ : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have c1 := (Real.hasDerivAt_cos _).comp s hφ
  have s1 := (Real.hasDerivAt_sin _).comp s hφ
  have c2 := (Real.hasDerivAt_cos _).comp s hθ
  have s2 := (Real.hasDerivAt_sin _).comp s hθ
  exact (c1.congr_deriv (by ring)).prodMk
    (((s1.mul c2).congr_deriv (by simp only [Function.comp_apply]; ring)).prodMk
      ((s1.mul s2).congr_deriv (by simp only [Function.comp_apply]; ring)))

/-- The framing with framing number `k` turns about the tangent vector in the positive sense
for `k > 0` and in the negative sense for `k < 0`: the tangent vector, the framing vector and
its velocity have determinant `2πk`. -/
theorem det3_roundFraming (k : ℤ) (s : ℝ) :
    det3 (roundTangent s) (roundFraming k s) (deriv (roundFraming k) s) = 2 * Real.pi * k := by
  rw [(hasDerivAt_roundFraming k s).deriv]
  have e := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have e' := Real.sin_sq_add_cos_sq (2 * Real.pi * k * s)
  simp only [det3, roundTangent, roundFraming]
  linear_combination (2 * Real.pi * k) * (Real.sin (2 * Real.pi * k * s) ^ 2 +
    Real.cos (2 * Real.pi * k * s) ^ 2) * e + (2 * Real.pi * k) * e'

namespace Diagram

/-- The diagram of one annulus of colour `X` and direction `ε`, between two boundaries without
points: the circle of radius `ρ` around `q` in the plane of first coordinate `q.1`, with the
framing that turns `k` times about it. -/
def twistLoop {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) (q : ℝ × ℝ × ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hq : Metric.closedBall q ρ ⊆ openCube) (k : ℤ) (X : C) (ε : Bool) :
    Diagram A B where
  graph := loopGraph ε
  colouring := ⟨fun _ => X, fun c => c.elim0⟩
  strand := fun _ => roundCircle q ρ
  framing := fun _ => roundFraming k
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    cases top <;> simp [hA, hB] at ha
  plaque_upward := fun c => c.elim0
  strand_contDiff := fun _ => contDiff_roundCircle q ρ
  framing_contDiff := fun _ => contDiff_roundFraming k
  plaque_contDiff := fun c => c.elim0
  framing_independent := fun _ s _ => linearIndependent_twist q hρ.ne' k s
  plaque_immersion := fun c => c.elim0
  annular_periodic := fun _ _ => ⟨roundCircle_periodic q ρ, roundFraming_periodic k⟩
  strand_injective := by
    intro r r' s s' hs hs' h
    refine ⟨Subsingleton.elim (α := Fin 1) r r', ?_⟩
    rcases roundCircle_eq_iff q hρ.ne' hs hs' h with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, h1⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := fun _ s _ _ => hq (roundCircle_mem_closedBall q hρ.le s)
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    rintro b ⟨hb, -⟩
    exact absurd hb (by simp)

variable {A B : Boundary C}

/-- The points of the round annulus are points of the round circle. -/
theorem support_twistLoop_subset (hA : A.pts = ∅) (hB : B.pts = ∅) (q : ℝ × ℝ × ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hq : Metric.closedBall q ρ ⊆ openCube) (k : ℤ) (X : C) (ε : Bool) :
    (twistLoop hA hB q hρ hq k X ε : Diagram A B).support ⊆ range (roundCircle q ρ) := by
  rintro p (hp | hp)
  · obtain ⟨r, hp⟩ := mem_iUnion.1 hp
    obtain ⟨s, -, rfl⟩ := hp
    exact mem_range_self s
  · obtain ⟨c, -⟩ := mem_iUnion.1 hp
    exact c.elim0

/-- The stripped ribbon of the round annulus with the framing that turns `k` times: the points
of the circle, each with the non-zero multiples of the unit tangent vector and with the framing
vectors. It depends neither on the colour nor on the direction. -/
theorem bands_figure_twistLoop (hA : A.pts = ∅) (hB : B.pts = ∅) (q : ℝ × ℝ × ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hq : Metric.closedBall q ρ ⊆ openCube) (k : ℤ) (X : C) (ε : Bool) :
    (twistLoop hA hB q hρ hq k X ε : Diagram A B).figure.bands =
      roundBand q ρ k := by
  have ho : outward ε ≠ 0 := by cases ε <;> norm_num [outward]
  have ho' : outward ε * outward ε = 1 := by cases ε <;> norm_num [outward]
  have hπ : 2 * Real.pi * ρ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hρ.ne'
  ext z
  constructor
  · rintro ⟨w, ⟨r, s, hs, a', ha', b, hb, c, rfl⟩, a, ha, rfl⟩
    refine ⟨s, a * (a' * outward ε) * (2 * Real.pi * ρ), b, c * (2 * Real.pi * ρ),
      mul_ne_zero (mul_ne_zero ha (mul_ne_zero ha'.ne' ho)) hπ, hb, ?_⟩
    show (roundCircle q ρ s, a • (a' * outward ε) • deriv (roundCircle q ρ) s,
      b • roundFraming k s + c • deriv (roundCircle q ρ) s) = _
    rw [(hasDerivAt_roundCircle q ρ s).deriv, smul_smul, smul_smul, smul_smul]
  · rintro ⟨s, a, b, c, ha, hb, rfl⟩
    have hs₀ : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    refine ⟨(roundCircle q ρ (Int.fract s),
      (1 * outward ε) • deriv (roundCircle q ρ) (Int.fract s),
      b • roundFraming k (Int.fract s) +
        (c / (2 * Real.pi * ρ)) • deriv (roundCircle q ρ) (Int.fract s), X),
      ⟨(0 : Fin 1), Int.fract s, hs₀, 1, one_pos, b, hb, c / (2 * Real.pi * ρ), rfl⟩,
      a * outward ε / (2 * Real.pi * ρ), div_ne_zero (mul_ne_zero ha ho) hπ, ?_⟩
    have e1 : a * outward ε / (2 * Real.pi * ρ) * (1 * outward ε) * (2 * Real.pi * ρ) = a := by
      have e : a * outward ε / (2 * Real.pi * ρ) * (1 * outward ε) * (2 * Real.pi * ρ) =
          a * (outward ε * outward ε) := by field_simp
      rw [e, ho', mul_one]
    have e2 : c / (2 * Real.pi * ρ) * (2 * Real.pi * ρ) = c := by field_simp
    show (roundCircle q ρ s, a • roundTangent s, b • roundFraming k s + c • roundTangent s) =
      (roundCircle q ρ (Int.fract s), (a * outward ε / (2 * Real.pi * ρ)) •
        (1 * outward ε) • deriv (roundCircle q ρ) (Int.fract s),
        b • roundFraming k (Int.fract s) +
          (c / (2 * Real.pi * ρ)) • deriv (roundCircle q ρ) (Int.fract s))
    rw [(hasDerivAt_roundCircle q ρ (Int.fract s)).deriv, smul_smul, smul_smul, smul_smul,
      periodic_fract (roundCircle_periodic q ρ), periodic_fract roundTangent_periodic,
      periodic_fract (roundFraming_periodic k), e1, e2]

/-- The round ribbon with framing number `0` on the circle of radius `1 / 4` around the centre
of the cube is the stripped ribbon of the annulus framed towards the viewer. -/
theorem roundBand_zero_eq_loop (hA : A.pts = ∅) (hB : B.pts = ∅) (X : C) (ε : Bool) :
    roundBand ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) (1 / 4) 0 =
      (loop hA hB X ε : Diagram A B).figure.bands := by
  have hF : ∀ s, roundFraming 0 s = (1, 0, 0) := by
    intro s
    simp [roundFraming]
  have hD : ∀ s, deriv loopStrand s = (Real.pi / 2) • roundTangent s := by
    intro s
    rw [(hasDerivAt_loopStrand s).deriv]
    simp [roundTangent, Prod.smul_mk]
  have hS : ∀ s, roundCircle ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) (1 / 4) s = loopStrand s :=
    fun s => rfl
  have hπ : Real.pi / 2 ≠ 0 := by positivity
  ext z
  rw [mem_bands_figure_loop]
  constructor
  · rintro ⟨s, a, b, c, ha, hb, rfl⟩
    refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, a / (Real.pi / 2),
      div_ne_zero ha hπ, b, hb, c / (Real.pi / 2), ?_⟩
    rw [hD, smul_smul, smul_smul, div_mul_cancel₀ _ hπ, div_mul_cancel₀ _ hπ, ← hS,
      periodic_fract (roundCircle_periodic _ _), periodic_fract roundTangent_periodic, hF]
  · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨s, a * (Real.pi / 2), b, c * (Real.pi / 2), mul_ne_zero ha hπ, hb, ?_⟩
    rw [hD, smul_smul, smul_smul, hS, hF]

/-- A diagram whose figure has no square has no coupon. -/
theorem coupons_eq_zero_of_figure_snd (D : Diagram A B) (h : D.figure.2 = ∅) :
    D.graph.coupons = 0 := by
  have h' : range (fun c => (unitSquare.domRestrict (D.plaque c),
      Arrow.mk (D.colouring.coupon c))) = ∅ := h
  rw [range_eq_empty_iff] at h'
  by_contra hn
  exact h'.false ⟨0, Nat.pos_of_ne_zero hn⟩

/-- Closed ribbons beside a family of surgery ribbons: a diagram `G` without ends and without
coupons that meets neither the diagram `Γ` nor the closed ribbons `Λ` beside it forms with `Λ` a
family of closed ribbons beside `Γ`, whose stripped ribbons are those of `Λ` and of `G`. -/
theorem IsSurgeryLink.exists_union {Γ : Diagram A B}
    {S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} (h : Γ.IsSurgeryLink S Λ)
    (G : Diagram (Boundary.empty : Boundary C) Boundary.empty) (hG : G.graph.coupons = 0)
    (hΓ : Disjoint Γ.support G.support) (hΛ : Disjoint Λ.support G.support) :
    ∃ Λ' : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      Γ.IsSurgeryLink (S ∪ G.figure.bands) Λ' := by
  obtain ⟨E, hE⟩ := Λ.exists_figure_eq_sup G hΛ
  refine ⟨E, ?_, ?_, ?_⟩
  · refine E.coupons_eq_zero_of_figure_snd ?_
    rw [hE]
    show Λ.figure.2 ∪ G.figure.2 = ∅
    rw [figure_snd_eq_empty h.1, figure_snd_eq_empty hG, union_empty]
  · rw [support_eq_union_of_figure_eq_sup E Λ G hE]
    exact disjoint_union_right.2 ⟨h.2.1, hΓ⟩
  · rw [hE, Figure.bands_sup, h.2.2]

/-- The points of a family of closed ribbons beside a diagram are the points of its stripped
ribbons. -/
theorem IsSurgeryLink.support_eq {Γ : Diagram A B}
    {S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} (h : Γ.IsSurgeryLink S Λ) :
    Λ.support = (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' S := by
  rw [Λ.support_eq_image_figure, figure_snd_eq_empty h.1, ← h.2.2]
  simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty, union_empty]
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(w.1, (1 : ℝ) • w.2.1, w.2.2.1), ⟨w, hw, 1, one_ne_zero, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨w, hw, a, ha, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩

end Diagram

namespace ESRG.Rep

variable {A B : Boundary C} {P : Set C}

/-- A round ribbon adjoined to the surgery ribbons. If the round circle of centre `q` and
radius `ρ` lies in a closed cube inside the open cube and meets neither the graph nor the
surgery ribbons of `R`, then the graph of `R` with the surgery ribbons of `R` and the round
ribbon with framing number `k` is a ribbon diagram with surgery ribbons. -/
theorem exists_adjoin_round (R : ESRG.Rep P A B) (q : ℝ × ℝ × ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hq : Metric.closedBall q ρ ⊆ openCube)
    (h : ∀ s, roundCircle q ρ s ∉ R.graph.support ∪
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons) (k : ℤ) :
    ∃ R' : ESRG.Rep P A B, R'.graph = R.graph ∧
      R'.ribbons = R.ribbons ∪ roundBand q ρ k := by
  obtain ⟨Λ, hΛ⟩ := R.exists_link
  have hG := Diagram.support_twistLoop_subset (C := C) Boundary.empty_pts Boundary.empty_pts q hρ
    hq k (𝟙_ C) true
  obtain ⟨Λ₁, hΛ₁⟩ := hΛ.exists_union _ rfl
    (disjoint_left.2 fun p hp hpG => by
      obtain ⟨s, rfl⟩ := hG hpG
      exact h s (Or.inl hp))
    (disjoint_left.2 fun p hp hpG => by
      obtain ⟨s, rfl⟩ := hG hpG
      rw [hΛ.support_eq] at hp
      exact h s (Or.inr hp))
  rw [Diagram.bands_figure_twistLoop] at hΛ₁
  exact ⟨⟨(R.graph, R.ribbons ∪ roundBand q ρ k), R.colour_mem, Λ₁, hΛ₁⟩, rfl, rfl⟩

/-- Two round ribbons adjoined to the surgery ribbons. If the round circles of centres `q`, `q'`
and radii `ρ`, `ρ'` lie in closed cubes inside the open cube, have no point in common and meet
neither the graph nor the surgery ribbons of `R`, then the graph of `R` with the surgery ribbons
of `R` and the two round ribbons with framing numbers `k` and `k'` is a ribbon diagram with
surgery ribbons. -/
theorem exists_adjoin_round₂ (R : ESRG.Rep P A B) (q q' : ℝ × ℝ × ℝ) {ρ ρ' : ℝ}
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hq : Metric.closedBall q ρ ⊆ openCube)
    (hq' : Metric.closedBall q' ρ' ⊆ openCube)
    (h1 : ∀ s, roundCircle q ρ s ∉ R.graph.support ∪
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons)
    (h2 : ∀ s, roundCircle q' ρ' s ∉ R.graph.support ∪
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons)
    (h3 : ∀ s s', roundCircle q ρ s ≠ roundCircle q' ρ' s') (k k' : ℤ) :
    ∃ R' : ESRG.Rep P A B, R'.graph = R.graph ∧
      R'.ribbons = R.ribbons ∪ roundBand q ρ k ∪ roundBand q' ρ' k' := by
  obtain ⟨R₁, hg₁, hr₁⟩ := R.exists_adjoin_round q hρ hq h1 k
  obtain ⟨R₂, hg₂, hr₂⟩ := R₁.exists_adjoin_round q' hρ' hq' (by
    intro s' hs'
    rw [hg₁, hr₁, image_union, image_fst_roundBand] at hs'
    rcases hs' with hs' | hs' | ⟨s, hs⟩
    · exact h2 s' (Or.inl hs')
    · exact h2 s' (Or.inr hs')
    · exact h3 s s' hs) k'
  exact ⟨R₂, hg₂.trans hg₁, hr₂.trans (by rw [hr₁])⟩

/-- The closed cube of centre `(1 / 8, 1 / 2, 1 / 2)` and half side `1 / 16` lies in the open
cube. -/
theorem closedBall_left_subset :
    Metric.closedBall (((1 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) ⊆
      openCube := by
  intro p hp
  rw [mem_closedBall_space] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  rw [abs_le] at h1 h2 h3
  simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
  refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The closed cube of centre `(7 / 8, 1 / 2, 1 / 2)` and half side `1 / 16` lies in the open
cube. -/
theorem closedBall_right_subset :
    Metric.closedBall (((7 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) ⊆
      openCube := by
  intro p hp
  rw [mem_closedBall_space] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  rw [abs_le] at h1 h2 h3
  simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
  refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith⟩

/-- These two closed cubes have no point in common. -/
theorem disjoint_closedBall_left_right :
    Disjoint (Metric.closedBall (((1 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16))
      (Metric.closedBall (((7 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16)) := by
  refine disjoint_left.2 fun p hp hp' => ?_
  rw [mem_closedBall_space] at hp hp'
  have h1 := abs_le.1 hp.1
  have h2 := abs_le.1 hp'.1
  linarith [h1.2, h2.1]

/-- These two closed cubes contain no point of a set of the slab of the points whose first
coordinate lies strictly between `1 / 4` and `3 / 4`. -/
theorem disjoint_closedBall_of_slab {T : Set (ℝ × ℝ × ℝ)}
    (h : ∀ p ∈ T, 1 / 4 < p.1 ∧ p.1 < 3 / 4) :
    Disjoint
      (Metric.closedBall (((1 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) ∪
        Metric.closedBall (((7 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16)) T := by
  refine disjoint_left.2 fun p hp hpT => ?_
  have hs := h p hpT
  rcases hp with hp | hp
  · rw [mem_closedBall_space] at hp
    have h1 := abs_le.1 hp.1
    linarith [h1.2, hs.1]
  · rw [mem_closedBall_space] at hp
    have h1 := abs_le.1 hp.1
    linarith [h1.1, hs.2]

/-- Two round ribbons in standard position adjoined to the surgery ribbons. If the graph and the
surgery ribbons of `R` lie in the slab of the points whose first coordinate lies strictly
between `1 / 4` and `3 / 4`, the round ribbons of radius `1 / 16` around `(1 / 8, 1 / 2, 1 / 2)`
and around `(7 / 8, 1 / 2, 1 / 2)`, with framing numbers `k` and `k'`, can be adjoined to the
surgery ribbons of `R`. -/
theorem exists_adjoin_round_of_slab (R : ESRG.Rep P A B)
    (h : ∀ p ∈ R.graph.support ∪
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons,
      1 / 4 < p.1 ∧ p.1 < 3 / 4) (k k' : ℤ) :
    ∃ R' : ESRG.Rep P A B, R'.graph = R.graph ∧
      R'.ribbons = R.ribbons ∪
        roundBand (((1 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) k ∪
        roundBand (((7 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) k' := by
  have hR := disjoint_closedBall_of_slab h
  exact R.exists_adjoin_round₂ _ _ (by norm_num) (by norm_num) closedBall_left_subset
    closedBall_right_subset
    (fun s hs => disjoint_left.1 hR
      (Or.inl (roundCircle_mem_closedBall _ (by norm_num) s)) hs)
    (fun s hs => disjoint_left.1 hR
      (Or.inr (roundCircle_mem_closedBall _ (by norm_num) s)) hs)
    (fun s s' e => disjoint_left.1 disjoint_closedBall_left_right
      (roundCircle_mem_closedBall _ (by norm_num) s)
      (e ▸ roundCircle_mem_closedBall _ (by norm_num) s')) k k'

end ESRG.Rep

end RibbonGraphB
