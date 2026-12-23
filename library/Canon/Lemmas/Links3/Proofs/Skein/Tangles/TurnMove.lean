import Canon.Lemmas.Links3.Proofs.Skein.Tangles.HalfBallMove
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# From a turnback to the standard cap

In a half-ball at the boundary, the flat ribbon over a curve which turns back along a circle is
isotopic to the standard cap.

## Main definitions and results

* `Published3.Links.Tangles.flatTurn`: the flat ribbon over the turnback.
* `Published3.Links.Tangles.exists_isotopicB_endCap`: the isotopy to the standard cap.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.Tangles

open Skein (planePoint slideRegion standardHalfBall capProfile capCoord)

/-- The flat ribbon of half width `1/4` over the curve `(4 - 2 cos θ, Q (sin θ))`, `Q` the profile
of the standard cap. -/
def flatTurn : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | (∃ θ : ℝ, p.1.1 0 = 4 - 2 * Real.cos θ ∧ p.1.1 1 = capProfile (Real.sin θ)) ∧ |p.2| ≤ 1 / 4}

/-! ### The parameter -/

/-- Twice the sine of half the angle with tangent `t`. -/
def halfChord (t : ℝ) : ℝ :=
  2 * Real.sin (Real.arctan t / 2)

theorem halfChord_sq (t : ℝ) : halfChord t ^ 2 = 2 - 2 * Real.cos (Real.arctan t) := by
  have h := Real.cos_two_mul' (Real.arctan t / 2)
  have h' := Real.sin_sq_add_cos_sq (Real.arctan t / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h
  rw [halfChord, h]
  linear_combination 2 * h'

theorem halfChord_neg (t : ℝ) : halfChord (-t) = -halfChord t := by
  simp [halfChord, Real.arctan_neg, neg_div, Real.sin_neg]

theorem contDiff_halfChord : ContDiff ℝ ∞ halfChord :=
  contDiff_const.mul (Real.contDiff_sin.comp (Real.contDiff_arctan.div_const 2))

theorem hasDerivAt_halfChord (t : ℝ) :
    HasDerivAt halfChord (2 * (Real.cos (Real.arctan t / 2) * (1 / (1 + t ^ 2) / 2))) t :=
  (((Real.hasDerivAt_arctan t).div_const 2).sin).const_mul 2

theorem cos_half_arctan_pos (t : ℝ) : 0 < Real.cos (Real.arctan t / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_pos],
    by linarith [Real.arctan_lt_pi_div_two t, Real.pi_pos]⟩

theorem strictMono_halfChord : StrictMono halfChord :=
  strictMono_of_deriv_pos fun t => by
    rw [(hasDerivAt_halfChord t).deriv]
    have := cos_half_arctan_pos t
    positivity

theorem halfChord_zero : halfChord 0 = 0 := by simp [halfChord]

/-- The parameter takes all values of absolute value at most one. -/
theorem exists_halfChord_eq {y : ℝ} (hy : y ^ 2 ≤ 1) : ∃ t, halfChord t = y := by
  have h1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith : y * y ≤ 1))
  have hc : ContinuousOn halfChord (Icc (-2) 2) := contDiff_halfChord.continuous.continuousOn
  have h2 : (1 : ℝ) ≤ halfChord 2 := by
    have h3 := halfChord_sq 2
    have h4 : 0 < halfChord 2 := halfChord_zero ▸ strictMono_halfChord two_pos
    rw [Real.cos_arctan] at h3
    have h5 : (2 : ℝ) ≤ √(1 + 2 ^ 2) := Real.le_sqrt_of_sq_le (by norm_num)
    have h6 : 1 / √(1 + 2 ^ 2) ≤ 1 / (2 : ℝ) := one_div_le_one_div_of_le two_pos h5
    nlinarith
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2) hc
    (show y ∈ Icc (halfChord (-2)) (halfChord 2) from
      ⟨by rw [halfChord_neg]; linarith [h1.1], by linarith [h1.2]⟩)
  exact ⟨t, ht⟩

/-- The parameters where nothing moves and those which lie outside the half-ball. -/
theorem le_halfChord_sq {t : ℝ} (ht : 25 / 16 ≤ t ^ 2) : 3 / 4 ≤ halfChord t ^ 2 := by
  rw [halfChord_sq, Real.cos_arctan]
  have h5 : (8 / 5 : ℝ) ≤ √(1 + t ^ 2) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have h6 : 1 / √(1 + t ^ 2) ≤ 1 / (8 / 5 : ℝ) := one_div_le_one_div_of_le (by norm_num) h5
  norm_num at h6 ⊢
  linarith

theorem sq_lt_of_halfChord_sq_lt {t : ℝ} (ht : halfChord t ^ 2 < 1) : t ^ 2 < 3 := by
  rw [halfChord_sq, Real.cos_arctan] at ht
  by_contra! h
  have h5 : (2 : ℝ) ≤ √(1 + t ^ 2) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have h6 : 1 / √(1 + t ^ 2) ≤ 1 / (2 : ℝ) := one_div_le_one_div_of_le two_pos h5
  linarith

theorem halfChord_sq_lt {t : ℝ} (ht : t ^ 2 < 3) : halfChord t ^ 2 < 1 := by
  rw [halfChord_sq, Real.cos_arctan]
  have h5 : √(1 + t ^ 2) < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num; linarith)
  have h6 : 1 / (2 : ℝ) < 1 / √(1 + t ^ 2) := one_div_lt_one_div_of_lt (by positivity) h5
  linarith

/-! ### The move -/

/-- The depth at the time `u` as a function of the square of the parameter. -/
def turnDepth (u x : ℝ) : ℝ :=
  2 + x - u / 2 * Real.smoothTransition (3 - 4 * x)

/-- The second coordinate at the time `u`. -/
def turnSide (u t : ℝ) : ℝ :=
  (1 - u) * capProfile (Real.sin (Real.arctan t)) + u * capCoord (halfChord t)

/-- The curves from the turnback to the cap. -/
def turnCurve (u t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[turnDepth u (halfChord t ^ 2), turnSide u t]

theorem turnDepth_lt {u x y : ℝ} (hu : 0 ≤ u) (h : x < y) : turnDepth u x < turnDepth u y := by
  have h1 : Real.smoothTransition (3 - 4 * y) ≤ Real.smoothTransition (3 - 4 * x) :=
    Real.smoothTransition.monotone (by linarith)
  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ u / 2 by linarith)
  rw [turnDepth, turnDepth]
  linarith

theorem turnDepth_of_ge (u : ℝ) {x : ℝ} (h : 3 / 4 ≤ x) : turnDepth u x = 2 + x := by
  rw [turnDepth, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero]

theorem turnDepth_of_le (u : ℝ) {x : ℝ} (h : x ≤ 1 / 2) : turnDepth u x = 2 + x - u / 2 := by
  rw [turnDepth, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem turnDepth_mem {u x : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x) :
    turnDepth u x ∈ Icc (3 / 2) (2 + x) := by
  have h0 := Real.smoothTransition.nonneg (3 - 4 * x)
  have h1 := Real.smoothTransition.le_one (3 - 4 * x)
  rw [turnDepth]
  constructor <;> nlinarith [hu.1, hu.2, mul_nonneg hu.1 h0]

theorem contDiff_turnDepth : ContDiff ℝ ∞ fun p : ℝ × ℝ => turnDepth p.1 p.2 :=
  (contDiff_const.add contDiff_snd).sub ((contDiff_fst.div_const 2).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_snd))))

/-- The signs of the parameter and of the second coordinate agree. -/
theorem turnSide_pos {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ht : 0 < t) : 0 < turnSide u t := by
  have h1 : 0 < capProfile (Real.sin (Real.arctan t)) :=
    Skein.capProfile_pos (Real.sin_pos_of_pos_of_lt_pi (Real.arctan_pos.2 ht)
      (by linarith [Real.arctan_lt_pi_div_two t, Real.pi_pos]))
  have h2 : 0 < capCoord (halfChord t) :=
    Skein.capCoord_pos (halfChord_zero ▸ strictMono_halfChord ht)
  rw [turnSide]
  rcases hu.1.eq_or_lt with rfl | h
  · simpa using h1
  · nlinarith [mul_pos h h2, mul_nonneg (sub_nonneg.2 hu.2) h1.le]

theorem capProfile_neg_arg (x : ℝ) : capProfile (-x) = -capProfile x := by
  by_cases h : |x| < 1 / 2
  · have e : ∀ a : ℝ, (Real.exp (-a) - 1) / (Real.exp (-a) + 1) =
        -((Real.exp a - 1) / (Real.exp a + 1)) := fun a => by
      rw [Real.exp_neg]
      have := Real.exp_pos a
      field_simp
      ring
    rw [Skein.capProfile_eq h, Skein.capProfile_eq (by rwa [abs_neg]), ← e]
    congr 3 <;> ring_nf
  · rcases le_abs.1 (not_lt.1 h) with h | h
    · rw [Skein.capProfile_of_le h, Skein.capProfile_of_le_neg (by linarith)]
    · rw [Skein.capProfile_of_le h, Skein.capProfile_of_le_neg (by linarith), neg_neg]

theorem turnSide_neg (u t : ℝ) : turnSide u (-t) = -turnSide u t := by
  rw [turnSide, turnSide, Real.arctan_neg, Real.sin_neg, capProfile_neg_arg, halfChord_neg,
    Skein.capCoord_neg]
  ring

theorem abs_turnSide_le {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : |turnSide u t| ≤ 1 := by
  have h1 := abs_le.1 (Skein.abs_capCoord_le_one (halfChord t))
  have h2 := Skein.capProfile_le_one (Real.sin (Real.arctan t))
  have h3 := Skein.neg_one_le_capProfile (Real.sin (Real.arctan t))
  rw [turnSide, abs_le]
  constructor <;> nlinarith [hu.1, hu.2]

theorem contDiff_turnSide : ContDiff ℝ ∞ fun p : ℝ × ℝ => turnSide p.1 p.2 :=
  ((contDiff_const.sub contDiff_fst).mul (Skein.contDiff_capProfile.comp
    (Real.contDiff_sin.comp (Real.contDiff_arctan.comp contDiff_snd)))).add
    (contDiff_fst.mul (Skein.contDiff_capCoord.comp (contDiff_halfChord.comp contDiff_snd)))

theorem contDiff_turnCurve : ContDiff ℝ ∞ fun p : ℝ × ℝ => turnCurve p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_turnDepth.comp
      (contDiff_fst.prodMk ((contDiff_halfChord.comp contDiff_snd).pow 2))
  · exact contDiff_turnSide

/-- The curves are injective. -/
theorem injective_turnCurve {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : Injective (turnCurve u) := by
  intro t t' h
  have h0 : turnDepth u (halfChord t ^ 2) = turnDepth u (halfChord t' ^ 2) :=
    congrFun (congrArg (⇑) h) 0
  have h1 : turnSide u t = turnSide u t' := congrFun (congrArg (⇑) h) 1
  have hsq : halfChord t ^ 2 = halfChord t' ^ 2 := by
    rcases lt_trichotomy (halfChord t ^ 2) (halfChord t' ^ 2) with hl | hl | hl
    · exact absurd h0 (turnDepth_lt hu.1 hl).ne
    · exact hl
    · exact absurd h0 (turnDepth_lt hu.1 hl).ne'
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h2 | h2
  · exact strictMono_halfChord.injective h2
  · rw [← halfChord_neg] at h2
    obtain rfl := strictMono_halfChord.injective h2
    rw [turnSide_neg] at h1
    rcases lt_trichotomy t' 0 with h3 | rfl | h3
    · have := turnSide_pos hu (neg_pos.2 h3)
      rw [turnSide_neg] at this
      linarith
    · exact neg_zero
    · linarith [turnSide_pos hu h3]

theorem hasDerivAt_capProfile_zero : HasDerivAt capProfile 4 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).mul
    ((Skein.contDiff_capSlope.differentiable (by simp) 0).hasDerivAt)
  have e : capProfile = id * Skein.capSlope := funext fun x => (Skein.mul_capSlope x).symm
  rw [e]
  refine h.congr_deriv ?_
  simp [Skein.capSlope]

/-- The curves are immersed. -/
theorem deriv_turnCurve_ne_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    deriv (turnCurve u) t ≠ 0 := by
  intro h0
  have hγ : DifferentiableAt ℝ (turnCurve u) t :=
    ((contDiff_turnCurve.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) t
  have hk : ∀ k, HasDerivAt (fun t => turnCurve u t k) 0 t := fun k => by
    have h := (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivAt t hγ.hasDerivAt
    rw [h0, map_zero] at h
    exact h
  by_cases ht : t = 0
  · subst ht
    have h1 : HasDerivAt (fun t => capProfile (Real.sin (Real.arctan t))) 4 0 := by
      have h2 : HasDerivAt (fun t => Real.sin (Real.arctan t)) 1 0 := by
        simpa using (Real.hasDerivAt_arctan 0).sin
      have h3 : HasDerivAt capProfile 4 (Real.sin (Real.arctan 0)) := by
        simpa using hasDerivAt_capProfile_zero
      have h4 := h3.comp (0 : ℝ) h2
      rwa [mul_one] at h4
    have h4 : HasDerivAt (fun t => capCoord (halfChord t)) 2 0 := by
      have h5 : HasDerivAt halfChord 1 0 := by simpa using hasDerivAt_halfChord 0
      have h6 : HasDerivAt capCoord 2 (halfChord 0) := by
        rw [halfChord_zero, ← Skein.deriv_capCoord_zero]
        exact (Skein.contDiff_capCoord.differentiable (by simp) 0).hasDerivAt
      have h7 := h6.comp (0 : ℝ) h5
      rwa [mul_one] at h7
    have h := (hk 1).unique ((h1.const_mul (1 - u)).add (h4.const_mul u))
    nlinarith [hu.1, hu.2]
  · have hd : HasDerivAt (turnDepth u)
        (1 - u / 2 * (deriv Real.smoothTransition (3 - 4 * halfChord t ^ 2) * -4))
        (halfChord t ^ 2) := by
      have hs : HasDerivAt Real.smoothTransition
          (deriv Real.smoothTransition (3 - 4 * halfChord t ^ 2)) (3 - 4 * halfChord t ^ 2) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      have hi : HasDerivAt (fun x : ℝ => 3 - 4 * x) (-4) (halfChord t ^ 2) := by
        simpa using ((hasDerivAt_id (halfChord t ^ 2)).const_mul 4).const_sub 3
      exact ((hasDerivAt_id _).const_add 2).sub
        ((hs.comp (halfChord t ^ 2) hi).const_mul (u / 2))
    have hc := (hasDerivAt_halfChord t).fun_pow 2
    have h := (hk 0).unique (HasDerivAt.comp (h₂ := turnDepth u) t hd hc)
    have h1 : 0 ≤ deriv Real.smoothTransition (3 - 4 * halfChord t ^ 2) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have h2 := cos_half_arctan_pos t
    have h3 : halfChord t ≠ 0 := fun e => ht (strictMono_halfChord.injective
      (e.trans halfChord_zero.symm))
    have h4 : (1 - u / 2 * (deriv Real.smoothTransition (3 - 4 * halfChord t ^ 2) * -4)) ≠ 0 := by
      have := mul_nonneg hu.1 h1
      nlinarith
    refine absurd h.symm (mul_ne_zero h4 ?_)
    have h5 : (2 * (Real.cos (Real.arctan t / 2) * (1 / (1 + t ^ 2) / 2))) ≠ 0 := by positivity
    simpa [h3] using h5

/-- Away from the turn nothing moves. -/
theorem turnCurve_eq_zero (u : ℝ) {t : ℝ} (ht : t ∉ Icc (-(5 / 4) : ℝ) (5 / 4)) :
    turnCurve u t = turnCurve 0 t := by
  have hsq : 25 / 16 ≤ t ^ 2 := by
    by_contra h
    exact ht ⟨by nlinarith, by nlinarith⟩
  have h1 := le_halfChord_sq hsq
  have key : ∀ t : ℝ, 0 < t → 25 / 16 ≤ t ^ 2 → ∀ u, turnSide u t = 1 := by
    intro t ht hsq u
    have h1 := le_halfChord_sq hsq
    have h2 : 0 < halfChord t := halfChord_zero ▸ strictMono_halfChord ht
    have h3 : 1 / 2 ≤ Real.sin (Real.arctan t) := by
      have h4 := halfChord_sq t
      have h5 := Real.sin_sq_add_cos_sq (Real.arctan t)
      have h6 : 0 < Real.sin (Real.arctan t) := Real.sin_pos_of_pos_of_lt_pi (Real.arctan_pos.2 ht)
        (by linarith [Real.arctan_lt_pi_div_two t, Real.pi_pos])
      have h7 := Real.cos_arctan_pos t
      nlinarith
    rw [turnSide, Skein.capProfile_of_le h3, Skein.capCoord_eq_one h2 (by linarith)]
    ring
  have h2 : turnSide u t = turnSide 0 t := by
    rcases lt_trichotomy t 0 with h | rfl | h
    · have e := fun u => key (-t) (neg_pos.2 h) (by rwa [neg_sq]) u
      simp only [turnSide_neg] at e
      linarith [e u, e 0]
    · norm_num at hsq
    · rw [key t h hsq, key t h hsq]
  rw [turnCurve, turnCurve, turnDepth_of_ge u h1, turnDepth_of_ge 0 h1, h2]

/-- The curves from the turnback to the cap give a ribbon move. -/
theorem isRibbonMove_turnCurve : Skein.IsRibbonMove slideRegion turnCurve (fun _ _ => 0) (-2)
    (-(5 / 4)) (5 / 4) 2 where
  isOpen := Skein.isRibbonMove_slide.isOpen
  contDiff_curve := contDiff_turnCurve
  contDiff_height := contDiff_const
  le := by norm_num
  eq_zero := fun u t ht => ⟨turnCurve_eq_zero u ht, rfl⟩
  deriv_ne_zero := fun u hu t _ => deriv_turnCurve_ne_zero hu t
  injOn := fun u hu => (injective_turnCurve hu).injOn
  mem := by
    intro u hu t ht σ hσ
    have h1 := turnDepth_mem hu (sq_nonneg (halfChord t))
    have h2 := halfChord_sq_lt (t := t) (by nlinarith [ht.1, ht.2])
    refine ⟨?_, ?_, (abs_turnSide_le hu).trans_lt (by norm_num), ?_⟩
    · show 0 < turnDepth u (halfChord t ^ 2)
      linarith [h1.1]
    · show turnDepth u (halfChord t ^ 2) < 3
      linarith [h1.2]
    · show |0 + σ / 4| < 3
      rw [abs_lt]
      constructor <;> linarith [hσ.1, hσ.2]
  param_mem := by
    rintro t σ - ⟨-, h, -, -⟩
    have h1 : turnDepth 0 (halfChord t ^ 2) < 3 := h
    rw [turnDepth, zero_div, zero_mul, sub_zero] at h1
    have h2 := sq_lt_of_halfChord_sq_lt (t := t) (by linarith)
    exact ⟨by nlinarith, by nlinarith⟩

/-! ### The pictures -/

theorem turnCurve_nonneg {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) : 0 ≤ turnCurve u t 0 :=
  le_trans (by norm_num) (turnDepth_mem hu (sq_nonneg (halfChord t))).1

/-- The points of the ribbons in the half-plane times the line. -/
theorem mem_image_ribbon_turnCurve {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {p : EuclideanHalfSpace 2 × ℝ} :
    p ∈ Prod.map planePoint id '' Skein.ribbon (turnCurve u) (fun _ => 0) ↔
      (∃ t, turnDepth u (halfChord t ^ 2) = p.1.1 0 ∧ turnSide u t = p.1.1 1) ∧ |p.2| ≤ 1 / 4 := by
  constructor
  · rintro ⟨⟨_, s⟩, ⟨t, rfl, hs⟩, rfl⟩
    exact ⟨⟨t, (Skein.planePoint_val_zero (turnCurve_nonneg hu t)).symm, rfl⟩, by simpa using hs⟩
  · rintro ⟨⟨t, e0, e1⟩, hs⟩
    exact ⟨(turnCurve u t, p.2), ⟨t, rfl, by simpa using hs⟩, Prod.ext (Skein.halfPlane_ext
      ((Skein.planePoint_val_zero (turnCurve_nonneg hu t)).trans e0) e1) rfl⟩

/-- The first ribbon is the turnback. -/
theorem image_ribbon_turnCurve_zero :
    Prod.map planePoint id '' Skein.ribbon (turnCurve 0) (fun _ => 0) ∩ standardHalfBall =
      flatTurn ∩ standardHalfBall := by
  have e0 : ∀ t, turnDepth 0 (halfChord t ^ 2) = 4 - 2 * Real.cos (Real.arctan t) := fun t => by
    rw [turnDepth, halfChord_sq]
    ring
  have e1 : ∀ t, turnSide 0 t = capProfile (Real.sin (Real.arctan t)) := fun t => by
    rw [turnSide]
    ring
  ext p
  rw [mem_inter_iff, mem_image_ribbon_turnCurve (left_mem_Icc.2 zero_le_one)]
  constructor
  · rintro ⟨⟨⟨t, h0, h1⟩, hs⟩, hp⟩
    exact ⟨⟨⟨Real.arctan t, (h0.symm.trans (e0 t)), h1.symm.trans (e1 t)⟩, hs⟩, hp⟩
  · rintro ⟨⟨⟨θ, h0, h1⟩, hs⟩, hp⟩
    have hθ : 0 < Real.cos θ := by
      have := (abs_le.1 (hp.1 0)).2
      linarith
    have hc : Real.cos (Real.arctan (Real.tan θ)) = Real.cos θ := by
      rw [Real.cos_arctan, one_div, Real.inv_sqrt_one_add_tan_sq hθ]
    have hsin : Real.sin (Real.arctan (Real.tan θ)) = Real.sin θ := by
      rw [← Real.tan_mul_cos (Real.cos_arctan_pos _).ne', Real.tan_arctan, hc,
        Real.tan_mul_cos hθ.ne']
    exact ⟨⟨⟨Real.tan θ, by rw [e0, hc, h0], by rw [e1, hsin, h1]⟩, hs⟩, hp⟩

/-- The last ribbon is the standard cap. -/
theorem image_ribbon_turnCurve_one :
    Prod.map planePoint id '' Skein.ribbon (turnCurve 1) (fun _ => 0) ∩ standardHalfBall =
      Skein.endCap ∩ standardHalfBall := by
  have e1 : ∀ t, turnSide 1 t = capCoord (halfChord t) := fun t => by
    rw [turnSide]
    ring
  have hd : ∀ x : ℝ, x ≤ 1 / 2 → turnDepth 1 x = 3 / 2 + x := fun x hx => by
    rw [turnDepth_of_le 1 hx]
    ring
  have hd2 : ∀ x : ℝ, 1 / 2 ≤ x → 2 ≤ turnDepth 1 x := fun x hx => by
    rcases hx.eq_or_lt with rfl | h
    · rw [hd _ le_rfl]
      norm_num
    · have := turnDepth_lt zero_le_one h
      rw [hd _ le_rfl] at this
      linarith
  ext p
  rw [mem_inter_iff, mem_image_ribbon_turnCurve (right_mem_Icc.2 zero_le_one)]
  refine and_congr_left fun hp => and_congr_left fun _ => ?_
  constructor
  · rintro ⟨t, h0, h1⟩
    rw [← h0, ← h1, e1]
    rcases le_total (halfChord t ^ 2) (1 / 2) with h | h
    · rw [hd _ h]
      exact Skein.capCoord_mul_self_add _
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith [hd2 _ h])]
      rcases Skein.sq_eq_one_of_half_le h with h | h <;> rw [h] <;> norm_num
  · intro h
    obtain ⟨τ, h0, h1⟩ := Skein.exists_depth_coord h
    rw [Skein.slideDepth] at h0
    rcases le_total (τ ^ 2) (1 / 2) with hτ | hτ
    · obtain ⟨t, rfl⟩ := exists_halfChord_eq (y := τ) (by linarith)
      exact ⟨t, by rw [hd _ hτ, h0], by rw [e1, h1]⟩
    · have hx := (abs_le.1 (hp.1 0)).2
      obtain ⟨y, hy, hyx⟩ := intermediate_value_Icc (show (1 / 2 : ℝ) ≤ 1 by norm_num)
        (contDiff_turnDepth.comp (contDiff_const.prodMk contDiff_id)).continuous.continuousOn
        (show p.1.1 0 ∈ Icc (turnDepth 1 (1 / 2)) (turnDepth 1 1) from
          ⟨by rw [hd _ le_rfl]; linarith, by rw [turnDepth_of_ge 1 (by norm_num)]; linarith⟩)
      have hsq : √y ^ 2 = y := Real.sq_sqrt (by linarith [hy.1])
      have hpos : 0 < √y := Real.sqrt_pos.2 (by linarith [hy.1])
      have hyx' : turnDepth 1 y = p.1.1 0 := hyx
      rw [← h1]
      rcases lt_trichotomy τ 0 with h2 | rfl | h2
      · obtain ⟨t, ht⟩ := exists_halfChord_eq (y := -√y) (by rw [neg_sq, hsq]; exact hy.2)
        refine ⟨t, by rw [ht, neg_sq, hsq, hyx'], ?_⟩
        rw [e1, ht, Skein.capCoord_eq_neg_one h2 hτ,
          Skein.capCoord_eq_neg_one (neg_lt_zero.2 hpos) (by rw [neg_sq, hsq]; exact hy.1)]
      · norm_num at hτ
      · obtain ⟨t, ht⟩ := exists_halfChord_eq (y := √y) (by rw [hsq]; exact hy.2)
        refine ⟨t, by rw [ht, hsq, hyx'], ?_⟩
        rw [e1, ht, Skein.capCoord_eq_one h2 hτ,
          Skein.capCoord_eq_one hpos (by rw [hsq]; exact hy.1)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {L : Type*}

/-- **From the turnback to the standard cap.** -/
theorem exists_isotopicB_endCap (hψ : Skein.IsOrientedHalfDisc o ψ) (hf : Skein.IsHeightChange f)
    {T : Skein.StatedTangle I (I.boundary S) L}
    (hT : T.1.1 ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (flatTurn ∩ standardHalfBall)) :
    ∃ T' : Skein.StatedTangle I (I.boundary S) L, T.IsotopicB T' ∧
      T'.1.1 = T.1.1 \ Prod.map ψ f '' standardHalfBall ∪
        Prod.map ψ f '' (Skein.endCap ∩ standardHalfBall) ∧ T'.1.2 = T.1.2 :=
  exists_isotopicB_halfBallMove hψ hf isRibbonMove_turnCurve
    (turnCurve_nonneg (left_mem_Icc.2 zero_le_one)) image_ribbon_turnCurve_zero
    image_ribbon_turnCurve_one hT

end Published3.Links.Tangles
