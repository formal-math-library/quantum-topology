import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The birth of two critical points

With signs `s` and `s'` and a cut-off `ρ` which is `1` on a large ball, the functions
`u ^ 3 / 3 + c u + s v ^ 2 + s' w ^ 2` with `c = (1 - 2 m) - 2 (1 - m) ρ`, `0 ≤ m ≤ 1`, increase
along one field off the two points `(±1, 0, 0)`, their only critical points. For `m = 0` they are
`u ^ 3 / 3 + u + s v ^ 2 + s' w ^ 2`, without critical points, changed on a compact set.

## Main definitions

* `BirthModel.height`, `BirthModel.flat`: the family, and the function without critical points;
* `BirthModel.field`: the field.

## Main results

* `BirthModel.fderiv_height_field_pos`: the field raises every member off the two points;
* `BirthModel.fderiv_height_point`: the two points are critical, with diagonal second derivative.
-/

noncomputable section

open Real
open scoped ContDiff Topology

namespace Canon.BirthModel

/-- The model space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The cut-off of the birth: `1` in the ball of radius `32`, `0` outside that of radius `46`. -/
def cutoff (p : Space) : ℝ := smoothTransition (2 - ‖p‖ ^ 2 / 1024)

/-- The linear coefficient of the member `m` of the family. -/
def coeff (m : ℝ) (p : Space) : ℝ := (1 - 2 * m) - 2 * (1 - m) * cutoff p

/-- The member `m` of the family with the signs `s`, `s'`. -/
def height (s s' m : ℝ) (p : Space) : ℝ :=
  p 0 ^ 3 / 3 + coeff m p * p 0 + (s * p 1 ^ 2 + s' * p 2 ^ 2)

/-- The function without critical points into which the birth is put. -/
def flat (s s' : ℝ) (p : Space) : ℝ := p 0 ^ 3 / 3 + p 0 + (s * p 1 ^ 2 + s' * p 2 ^ 2)

/-- The field along which the family increases. -/
def field (s s' : ℝ) (p : Space) : Space := !₂[p 0 ^ 2 - 1, s * p 1, s' * p 2]

/-- The points `(u, 0, 0)`. -/
def axisPoint (u : ℝ) : Space := !₂[u, 0, 0]

variable {s s' m : ℝ} {p : Space}

theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

theorem contDiff_height (s s' m : ℝ) : ContDiff ℝ ∞ (height s s' m) := by
  have := contDiff_cutoff
  unfold height coeff; fun_prop

theorem contDiff_flat (s s' : ℝ) : ContDiff ℝ ∞ (flat s s') := by
  unfold flat; fun_prop

theorem contDiff_field (s s' : ℝ) : ContDiff ℝ ∞ (field s s') := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [field] <;> fun_prop

theorem cutoff_mem_Icc (p : Space) : cutoff p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem cutoff_eq_one (hp : ‖p‖ ^ 2 ≤ 1024) : cutoff p = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem cutoff_eq_zero (hp : 2048 ≤ ‖p‖ ^ 2) : cutoff p = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- Outside the cut-off the first member is the function without critical points. -/
theorem height_zero_eq_flat (s s' : ℝ) (hp : 2048 ≤ ‖p‖ ^ 2) :
    height s s' 0 p = flat s s' p := by
  simp [height, flat, coeff, cutoff_eq_zero hp]

/-- The derivative of the cut-off along the field is bounded by the field's height gain. -/
theorem abs_fderiv_cutoff_field_le (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1) (p : Space) :
    |p 0 * fderiv ℝ cutoff p (field s s' p)| ≤
      (p 0 ^ 2 * |p 0 ^ 2 - 1| + |p 0| * (p 1 ^ 2 + p 2 ^ 2)) / 256 := by
  have hN : HasFDerivAt (fun q : Space => 2 - ‖q‖ ^ 2 / 1024)
      (-((2 : ℝ) / 1024) • innerSL ℝ p) p := by
    refine ((((hasStrictFDerivAt_norm_sq p).hasFDerivAt).mul_const
      (1024 : ℝ)⁻¹).const_sub 2).congr_fderiv ?_
    ext q; simp; ring
  have hd := ((smoothTransition.contDiffAt.differentiableAt (n := 1) (by simp)).hasDerivAt
    (x := 2 - ‖p‖ ^ 2 / 1024)).comp_hasFDerivAt p hN
  rw [show fderiv ℝ cutoff p = _ from hd.fderiv]
  set D := deriv smoothTransition (2 - ‖p‖ ^ 2 / 1024)
  have hD0 : 0 ≤ D := smoothTransition.monotone.deriv_nonneg
  have hD : |D| ≤ 2 := abs_le.2 ⟨by linarith, deriv_smoothTransition_le_two _⟩
  have e : inner ℝ p (field s s' p) =
      p 0 * (p 0 ^ 2 - 1) + (s * p 1 ^ 2 + s' * p 2 ^ 2) := by
    simp [field, PiLp.inner_apply, Fin.sum_univ_three]; ring
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, e]
  have hs1 : |s| = 1 := by rcases (sq_eq_one_iff.1 hs) with h | h <;> simp [h]
  have hs1' : |s'| = 1 := by rcases (sq_eq_one_iff.1 hs') with h | h <;> simp [h]
  have hq : |p 0 * (p 0 ^ 2 - 1) + (s * p 1 ^ 2 + s' * p 2 ^ 2)| ≤
      |p 0| * |p 0 ^ 2 - 1| + (p 1 ^ 2 + p 2 ^ 2) := by
    refine (abs_add_le _ _).trans (add_le_add (abs_mul _ _).le ((abs_add_le _ _).trans ?_))
    simp [abs_mul, hs1, hs1', abs_of_nonneg, sq_nonneg]
  rw [show p 0 * (D * (-(2 / 1024) * (p 0 * (p 0 ^ 2 - 1) + (s * p 1 ^ 2 + s' * p 2 ^ 2)))) =
    -(2 / 1024) * (D * (p 0 * (p 0 * (p 0 ^ 2 - 1) + (s * p 1 ^ 2 + s' * p 2 ^ 2)))) by ring,
    abs_mul, abs_mul, abs_mul, show |(-(2 / 1024) : ℝ)| = 2 / 1024 by norm_num]
  calc (2 / 1024 : ℝ) * (|D| * (|p 0| * |p 0 * (p 0 ^ 2 - 1) + (s * p 1 ^ 2 + s' * p 2 ^ 2)|))
      ≤ 2 / 1024 * (2 * (|p 0| * (|p 0| * |p 0 ^ 2 - 1| + (p 1 ^ 2 + p 2 ^ 2)))) := by gcongr
    _ = _ := by rw [mul_add, ← mul_assoc |p 0|, ← sq, sq_abs]; ring

/-- Where the cut-off is constant its derivative vanishes. -/
theorem fderiv_cutoff_eq_zero (hp : ‖p‖ ^ 2 < 1024 ∨ 2048 < ‖p‖ ^ 2) :
    fderiv ℝ cutoff p = 0 := by
  have hc : Continuous fun q : Space => ‖q‖ ^ 2 := (continuous_norm).pow 2
  obtain ⟨c, hev⟩ : ∃ c, cutoff =ᶠ[𝓝 p] fun _ => c := by
    rcases hp with hp | hp
    · exact ⟨1, (hc.continuousAt.eventually (eventually_lt_nhds hp)).mono fun q hq =>
        cutoff_eq_one hq.le⟩
    · exact ⟨0, (hc.continuousAt.eventually (eventually_gt_nhds hp)).mono fun q hq =>
        cutoff_eq_zero hq.le⟩
  simp [hev.fderiv_eq]

/-- The derivative of a member. -/
theorem hasFDerivAt_height (s s' m : ℝ) (p : Space) :
    HasFDerivAt (height s s' m)
      ((p 0 ^ 2 + coeff m p) • (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ) +
        (-2 * (1 - m) * p 0) • fderiv ℝ cutoff p +
        ((2 * s * p 1) • (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ) +
          (2 * s' * p 2) • (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ))) p := by
  have h := fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt (x := p)
  have hc := (contDiff_cutoff.differentiable (by simp) p).hasFDerivAt
  refine ((((h 0).pow 3).mul_const (3 : ℝ)⁻¹).add (((hc.const_mul (2 * (1 - m))).const_sub
    (1 - 2 * m)).mul (h 0)) |>.add ((((h 1).pow 2).const_mul s).add
      (((h 2).pow 2).const_mul s'))).congr_fderiv ?_ |>.congr_of_eventuallyEq ?_
  · ext q; simp [coeff]; ring
  · exact Filter.Eventually.of_forall fun q => by simp [height, coeff, div_eq_mul_inv]

/-- The field raises every member of the family off `(±1, 0, 0)`. -/
theorem fderiv_height_field_pos (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1) (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ≠ axisPoint 1) (hp' : p ≠ axisPoint (-1)) :
    0 < fderiv ℝ (height s s' m) p (field s s' p) := by
  obtain ⟨hm0, hm1⟩ := hm
  set a := p 0 ^ 2 - 1 with ha
  set Q := p 1 ^ 2 + p 2 ^ 2 with hQ
  have hN : ‖p‖ ^ 2 = p 0 ^ 2 + Q := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hQ]; ring
  have hρ := cutoff_mem_Icc p
  have hc : coeff m p ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> simp only [coeff] <;> nlinarith [hρ.1, hρ.2]
  have e : fderiv ℝ (height s s' m) p (field s s' p) = (a + 1 + coeff m p) * a + 2 * Q -
      2 * (1 - m) * (p 0 * fderiv ℝ cutoff p (field s s' p)) := by
    rw [(hasFDerivAt_height s s' m p).fderiv]
    simp [field, a, Q]
    linear_combination 2 * p 1 ^ 2 * hs + 2 * p 2 ^ 2 * hs'
  rw [e]
  have hQ0 : 0 ≤ Q := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmain : a ^ 2 ≤ (a + 1 + coeff m p) * a ∨ a < 0 ∧ 2 * a ≤ (a + 1 + coeff m p) * a := by
    rcases le_or_gt 0 a with h | h
    · left; nlinarith [hc.1]
    · right; refine ⟨h, ?_⟩; nlinarith [hc.2, sq_nonneg (p 0)]
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg (p 0)]
  by_cases hflat : ‖p‖ ^ 2 < 1024 ∨ 2048 < ‖p‖ ^ 2
  · simp only [fderiv_cutoff_eq_zero hflat, zero_apply, mul_zero, sub_zero]
    rcases hflat with h | h
    · have hc' : coeff m p = -1 := by rw [coeff, cutoff_eq_one h.le]; ring
      rw [hc', show (a + 1 + -1) * a = a * a by ring]
      by_contra! h0
      have haa := mul_self_nonneg a
      have ha0 : a = 0 := mul_self_eq_zero.1 (by linarith)
      have hQ' : Q = 0 := by linarith
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hQ'
      replace h1 := (pow_eq_zero_iff two_ne_zero).1 h1
      replace h2 := (pow_eq_zero_iff two_ne_zero).1 h2
      rcases sq_eq_one_iff.1 (show p 0 ^ 2 = 1 by linarith) with h' | h'
      · exact hp (by ext i; fin_cases i <;> simp [axisPoint, h', h1, h2])
      · exact hp' (by ext i; fin_cases i <;> simp [axisPoint, h', h1, h2])
    · rcases hmain with hm' | ⟨hm', hm''⟩
      · have hbig : 1 ≤ a ^ 2 + Q := by
          rcases le_or_gt 1 Q with hQ1 | hQ1
          · linarith [sq_nonneg a]
          · linarith [le_self_pow₀ (show (1 : ℝ) ≤ a by linarith) two_ne_zero]
        linarith [sq_nonneg a]
      · linarith
  · push Not at hflat
    have hu : |p 0| ≤ 46 := by
      refine abs_le_of_sq_le_sq ?_ (by norm_num)
      linarith
    set J := p 0 * fderiv ℝ cutoff p (field s s' p)
    have hb : |J| ≤ ((a + 1) * |a| + |p 0| * Q) / 256 := by
      rw [show a + 1 = p 0 ^ 2 by ring]; exact abs_fderiv_cutoff_field_le hs hs' p
    have hJ : (1 - m) * J ≤ |J| := by
      calc (1 - m) * J ≤ (1 - m) * |J| :=
            mul_le_mul_of_nonneg_left (le_abs_self J) (by linarith)
        _ ≤ |J| := mul_le_of_le_one_left (abs_nonneg J) (by linarith)
    have hJQ : |p 0| * Q ≤ 46 * Q := mul_le_mul_of_nonneg_right hu hQ0
    rcases hmain with hm' | ⟨hm', hm''⟩
    · have : (a + 1) * |a| ≤ 2 * a ^ 2 + 1 := by
        nlinarith [sq_abs a, le_abs_self a, abs_nonneg a, sq_nonneg (|a| - 1)]
      have hbig : 1 ≤ a ^ 2 + Q := by
        rcases le_or_gt 1 Q with hQ1 | hQ1
        · linarith [sq_nonneg a]
        · linarith [le_self_pow₀ (show (1 : ℝ) ≤ a by linarith) two_ne_zero]
      nlinarith [sq_nonneg a]
    · have : (a + 1) * |a| ≤ 1 := mul_le_one₀ (by linarith) (abs_nonneg a)
        (by rw [abs_of_neg hm']; linarith)
      linarith

/-- The two points are critical for every member. -/
theorem fderiv_height_point (s s' m : ℝ) {u : ℝ} (hu : u ^ 2 = 1) :
    fderiv ℝ (height s s' m) (axisPoint u) = 0 ∧
      ∀ a b : Space, fderiv ℝ (fderiv ℝ (height s s' m)) (axisPoint u) a b =
        2 * u * (a 0 * b 0) + (2 * s * (a 1 * b 1) + 2 * s' * (a 2 * b 2)) := by
  have hn : ‖axisPoint u‖ ^ 2 = 1 := by
    simp [axisPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hu]
  let P : Fin 3 → Space →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let D : Space → Space →L[ℝ] ℝ := fun q =>
    (q 0 ^ 2 - 1) • P 0 + ((2 * s * q 1) • P 1 + (2 * s' * q 2) • P 2)
  have hev : fderiv ℝ (height s s' m) =ᶠ[𝓝 (axisPoint u)] D := by
    filter_upwards [((continuous_norm.pow 2).tendsto (axisPoint u)).eventually
      (eventually_lt_nhds (show ‖axisPoint u‖ ^ 2 < 1024 by rw [hn]; norm_num))] with q hq
    rw [(hasFDerivAt_height s s' m q).fderiv, fderiv_cutoff_eq_zero (.inl hq), coeff,
      cutoff_eq_one hq.le]
    ext v; simp [D, P]; left; ring
  refine ⟨?_, fun a b => ?_⟩
  · rw [hev.self_of_nhds]
    ext v; simp [D, P, axisPoint, hu]
  · have h := fun i => (P i).hasFDerivAt (x := axisPoint u)
    have hD : HasFDerivAt D _ (axisPoint u) :=
      ((((h 0).pow 2).sub_const 1).smul_const (P 0)).add
        ((((h 1).const_mul (2 * s)).smul_const (P 1)).add
          (((h 2).const_mul (2 * s')).smul_const (P 2)))
    rw [hev.fderiv_eq, hD.fderiv]
    simp [P, axisPoint]
    ring

end Canon.BirthModel
