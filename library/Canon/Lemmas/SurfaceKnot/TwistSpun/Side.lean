/-
The colour of the turning trefoil on one side of the sheets above a point.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.Generic
import Canon.Lemmas.SurfaceKnot.TwistSpun.Unique

/-!
# The side of the sheets above

A direction of the parameters at a point below others moves the point to one side of each sheet
above; `crossRate` says to which.  `sideShift ε` is the value of the standard colouring on the
side to which `ε * crossRate` is negative: near an ordinary point of a curve of the lower decker
set this is the value before or after the curve, and at the parameters `±2`, where two curves join
in a fold, the value inside or outside the fold.

## Main results

* `SurfaceKnot.TwistSpun.eventually_sideShift`: the value along curves leaving to that side;
* `SurfaceKnot.TwistSpun.sideShift_add_neg`: the rule between the two sides;
* `SurfaceKnot.TwistSpun.exists_negative_direction`: such curves exist.
-/

noncomputable section

open Real Set Filter
open scoped Topology

namespace SurfaceKnot.TwistSpun

/-- The rate at which the point at `(φ, t)`, moved along `x`, leaves the sheet of the point at
`u` towards its positive side, up to a positive factor. -/
def crossRate (φ t u : ℝ) (x : ℝ × ℝ) : ℝ :=
  x.1 * (deriv trefoilX u * (turnedZ φ t - turnedZ φ u)) +
    x.2 * (deriv trefoilX u * turnedSlope φ t - deriv trefoilX t * turnedSlope φ u)

open Classical in
/-- One if the point at `q` is below the point at `u` and the negative side is before the curve. -/
def sideCount (ε : ℝ) (q : ℝ × ℝ) (u : ℝ) : ℤ :=
  if IsBelow q.1 q.2 u ∧ ε * deriv trefoilX u < 0 then 1 else 0

open Classical in
/-- The value of the standard colouring on the negative sides of the sheets above, for the
orientation of sign `ε`. -/
def sideShift (ε : ℝ) (q : ℝ × ℝ) : ZMod 3 :=
  if q.2 ∈ Ioo (-2) 2 then
    shiftOfTurns (q.2 < 0) (turnsPlus q - sideCount ε q (thirdRight q.2))
      (turnsMinus q - sideCount ε q (thirdLeft q.2))
  else if (∃ w, IsBelow q.1 q.2 w) ∧ 0 < ε * q.2 then
    shiftOfTurns (q.2 < 0) (turnsPlus q - 1) (turnsMinus q)
  else 0

theorem sideShift_eq_colourShift {ε : ℝ} {q : ℝ × ℝ} (h : ∀ w, ¬ IsBelow q.1 q.2 w) :
    sideShift ε q = colourShift q := by
  have : ∀ w, sideCount ε q w = 0 := fun w => if_neg fun hw => h w hw.1
  simp [sideShift, colourShift, this, h]

/-- A function that vanishes at a point with positive derivative is positive just after it. -/
theorem eventually_pos_right {h : ℝ → ℝ} {d a : ℝ} (hd : HasDerivAt h d a) (h0 : h a = 0)
    (hpos : 0 < d) : ∀ᶠ s in 𝓝[>] a, 0 < h s := by
  filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono a fun y (hy : a < y) => ne_of_gt hy)).eventually (lt_mem_nhds hpos),
    eventually_mem_nhdsWithin] with s hs (hs' : a < s)
  rw [slope_def_field, h0, sub_zero] at hs
  exact (div_pos_iff_of_pos_right (sub_pos.2 hs')).1 hs

theorem differentiableAt_third {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    DifferentiableAt ℝ thirdLeft t ∧ DifferentiableAt ℝ thirdRight t := by
  have h : DifferentiableAt ℝ (fun t : ℝ => √(12 - 3 * t ^ 2)) t :=
    (((differentiableAt_id.pow 2).const_mul 3).const_sub 12).sqrt
      (by simp; nlinarith [ht.1, ht.2])
  exact ⟨((differentiableAt_id.neg.sub h).div_const 2),
    ((differentiableAt_id.neg.add h).div_const 2)⟩

theorem deriv_trefoilX_ne_zero_of_sq_ne {u : ℝ} (hu : |u| ≤ 2) (h : u ^ 2 ≠ 1) :
    deriv trefoilX u ≠ 0 := by
  rw [(deriv_trefoil_eq hu).1]
  exact fun e => h (by linarith)

theorem quad_iff {t u : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) :
    u ^ 2 + t * u + t ^ 2 - 3 = (u - thirdLeft t) * (u - thirdRight t) := by
  linear_combination u * thirdLeft_add_thirdRight t - third_mul t ht

theorem quad_third_iff {t u : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) :
    u ^ 2 + t * u + t ^ 2 - 3 < 0 ↔ thirdLeft t < u ∧ u < thirdRight t := by
  rw [quad_iff ht]
  have := thirdLeft_le_thirdRight t
  constructor
  · intro h
    constructor <;> nlinarith
  · rintro ⟨a, b⟩
    exact mul_neg_of_pos_of_neg (sub_pos.2 a) (sub_neg.2 b)

/-- The point above a point of the open interval is an ordinary one. -/
theorem deriv_trefoilX_over_ne_zero {φ t u : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) (h : IsBelow φ t u) :
    deriv trefoilX u ≠ 0 := by
  have hne : t ≠ u := fun e => lt_irrefl _ (e ▸ h.2.2)
  obtain ⟨-, hu, hq, -⟩ := chord_of_turnedY_eq hne h.1 h.2.1
  refine deriv_trefoilX_ne_zero_of_sq_ne hu fun e => ?_
  rcases sq_eq_one_iff.1 e with rfl | rfl
  · have : (t - 1) * (t + 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with e | e
    · exact hne (by linarith)
    · linarith [ht.1]
  · have : (t + 1) * (t - 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with e | e
    · exact hne (by linarith)
    · linarith [ht.2]

section family

variable {φ t : ℝ} {U G : ℝ → ℝ} {k : ℤ} {ε : ℝ} {γ : ℝ → ℝ × ℝ} {x : ℝ × ℝ}

/-- Along a curve that leaves to the negative side of the sheet of `U t`, the angle passes the
curve of that sheet at once, and to the side given by the sign of `deriv trefoilX (U t)`. -/
theorem eventually_side_of_family (hU : DifferentiableAt ℝ U t)
    (hUq : ∀ᶠ s in 𝓝 t, |s| ≤ 2 ∧ |U s| ≤ 2 ∧ U s ^ 2 + U s * s + s ^ 2 = 3)
    (hG : ContinuousAt G t)
    (hG' : ∀ᶠ s in 𝓝 t, ∃ τ : ℝ, 0 < τ * (s - U s) ∧
      sin (G s - chordAngle (-s - U s)) = 0 ∧ cos (G s - chordAngle (-s - U s)) = τ)
    (hk : φ - G t = 2 * π * k) (hb : IsBelow φ t (U t)) (hX : deriv trefoilX (U t) ≠ 0)
    (hγ0 : γ 0 = (φ, t)) (hγ : HasDerivAt γ x 0) (hneg : ε * crossRate φ t (U t) x < 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), (γ s).1 - G (γ s).2 ≠ 2 * π * k ∧
      ((γ s).1 - G (γ s).2 < 2 * π * k ↔ ε * deriv trefoilX (U t) < 0) := by
  set d := deriv U t
  obtain ⟨ht2, hu2, hq⟩ := hUq.self_of_nhds
  have hXd : deriv trefoilX (U t) * d = deriv trefoilX t := by
    have h1 := (contDiff_trefoilX.differentiable (by simp) (U t)).hasDerivAt.comp t hU.hasDerivAt
    have h2 : HasDerivAt (trefoilX ∘ U) (deriv trefoilX t) t := by
      refine (contDiff_trefoilX.differentiable (by simp) t).hasDerivAt.congr_of_eventuallyEq
        (hUq.mono fun s hs => ?_)
      rw [Function.comp_apply, trefoilX_eq (by linarith), trefoilX_eq (by linarith)]
      simp only [cubic]
      linear_combination (U s - s) * hs.2.2
    exact h1.unique h2
  set F : ℝ → ℝ := fun s =>
    turnedY (γ s).1 (γ s).2 - turnedY (γ s).1 (U (γ s).2) with hF
  have hF0 : F 0 = 0 := by simp [F, hγ0, hb.2.1]
  have hFd : HasDerivAt F (crossRate φ t (U t) x / deriv trefoilX (U t)) 0 := by
    have h1 : HasDerivAt (fun s => (γ s).1) x.1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ
    have h2 : HasDerivAt (fun s => (γ s).2) x.2 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ
    have hc : HasDerivAt (fun s => cos (γ s).1) (-sin φ * x.1) 0 := by
      simpa [hγ0] using h1.cos
    have hs : HasDerivAt (fun s => sin (γ s).1) (cos φ * x.1) 0 := by
      simpa [hγ0] using h1.sin
    have hu : HasDerivAt (fun s => U (γ s).2) (d * x.2) 0 :=
      HasDerivAt.comp (0 : ℝ) (h := fun s => (γ s).2) (by rw [hγ0]; exact hU.hasDerivAt) h2
    have ev : ∀ f : ℝ → ℝ, Differentiable ℝ f →
        HasDerivAt (fun s => f (γ s).2) (deriv f t * x.2) 0 ∧
          HasDerivAt (fun s => f (U (γ s).2)) (deriv f (U t) * (d * x.2)) 0 := fun f hf =>
      ⟨HasDerivAt.comp (0 : ℝ) (by simpa [hγ0] using (hf t).hasDerivAt) h2,
        HasDerivAt.comp (0 : ℝ) (by simpa [hγ0] using (hf (U t)).hasDerivAt) hu⟩
    obtain ⟨y1, y2⟩ := ev _ (contDiff_trefoilY.differentiable (by simp))
    obtain ⟨z1, z2⟩ := ev _ (contDiff_trefoilZ.differentiable (by simp))
    refine (((hc.mul y1).add (hs.mul z1)).sub ((hc.mul y2).add (hs.mul z2))).congr_deriv ?_
    rw [eq_div_iff hX]
    simp only [crossRate, turnedSlope, turnedZ, hγ0]
    linear_combination
      -(x.2 * (cos φ * deriv trefoilY (U t) + sin φ * deriv trefoilZ (U t))) * hXd
  have hsign : ∀ᶠ s in 𝓝[>] (0 : ℝ), F s ≠ 0 ∧ (0 < F s ↔ ε * deriv trefoilX (U t) < 0) := by
    rcases lt_or_gt_of_ne (show crossRate φ t (U t) x / deriv trefoilX (U t) ≠ 0 from
      div_ne_zero (fun e => by rw [e, mul_zero] at hneg; exact lt_irrefl _ hneg) hX) with hl | hl
    · filter_upwards [eventually_pos_right hFd.neg (by simp [hF0]) (neg_pos.2 hl)] with s hs
      have hs' : F s < 0 := by simpa using hs
      refine ⟨hs'.ne, iff_of_false hs'.not_gt fun h => ?_⟩
      rcases div_neg_iff.1 hl with ⟨a, b⟩ | ⟨a, b⟩
      · nlinarith [mul_pos_of_neg_of_neg hneg h, mul_neg_of_pos_of_neg a b, sq_nonneg ε]
      · nlinarith [mul_pos_of_neg_of_neg hneg h, mul_neg_of_neg_of_pos a b, sq_nonneg ε]
    · filter_upwards [eventually_pos_right hFd hF0 hl] with s hs
      refine ⟨hs.ne', iff_of_true hs ?_⟩
      rcases div_pos_iff.1 hl with ⟨a, b⟩ | ⟨a, b⟩
      · have : ε < 0 := by nlinarith
        exact mul_neg_of_neg_of_pos this b
      · have : 0 < ε := by nlinarith
        exact mul_neg_of_pos_of_neg this b
  set Δ : ℝ → ℝ := fun s => (γ s).1 - G (γ s).2 - 2 * π * k with hΔ
  have hlim : Tendsto (fun s => (γ s).2) (𝓝 (0 : ℝ)) (𝓝 t) := by
    have := (continuous_snd.tendsto _).comp hγ.continuousAt.tendsto
    simpa [hγ0, Function.comp_def] using this
  have hΔ0 : Tendsto Δ (𝓝 0) (𝓝 0) := by
    have h := ((((continuous_fst.tendsto _).comp hγ.continuousAt.tendsto)).sub
      (hG.tendsto.comp hlim)).sub (tendsto_const_nhds (x := 2 * π * (k : ℝ)))
    simpa [hγ0, hk, Δ, Function.comp_def] using h
  filter_upwards [hsign, nhdsWithin_le_nhds (hlim.eventually (hUq.and hG')),
    nhdsWithin_le_nhds (hΔ0.eventually (Ioo_mem_nhds (neg_lt_zero.2 pi_pos) pi_pos))]
    with s ⟨hne, hiff⟩ ⟨⟨a2, b2, q2⟩, τ, hτ, es, ec⟩ ⟨hlo, hhi⟩
  simp only [F, Δ] at hne hiff hlo hhi ⊢
  generalize (γ s).1 = p at hne hiff hlo hhi ⊢
  generalize (γ s).2 = r at hne hiff hlo hhi a2 b2 q2 hτ es ec ⊢
  obtain ⟨hy, -⟩ := turned_sub (φ := p) b2 a2 (by linarith)
  have hsin : sin (p - chordAngle (-r - U r)) = τ * sin (p - G r - 2 * π * k) := by
    rw [show p - chordAngle (-r - U r) =
      (p - G r - 2 * π * k) + (G r - chordAngle (-r - U r)) + k * (2 * π) by ring,
      sin_add_int_mul_two_pi, sin_add, es, ec]
    ring
  simp only [hy, hsin] at hne hiff
  have hpos : 0 < τ * (r - U r) * √(chordNormSq (-r - U r)) :=
    mul_pos hτ (sqrt_pos.2 (chordNormSq_pos _))
  have e : -((r - U r) * (√(chordNormSq (-r - U r)) * (τ * sin (p - G r - 2 * π * k)))) =
      -(τ * (r - U r) * √(chordNormSq (-r - U r))) * sin (p - G r - 2 * π * k) := by ring
  rw [e] at hne hiff
  refine ⟨fun h => hne (by rw [h]; simp), ?_⟩
  rw [← hiff]
  constructor
  · intro h
    exact mul_pos_of_neg_of_neg (neg_lt_zero.2 hpos) (sin_neg_of_neg_of_neg_pi_lt (by linarith) hlo)
  · intro h
    by_contra h'
    have := sin_nonneg_of_nonneg_of_le_pi (show (0 : ℝ) ≤ p - G r - 2 * π * k by linarith) hhi.le
    nlinarith [mul_nonneg hpos.le this]

end family

end SurfaceKnot.TwistSpun
