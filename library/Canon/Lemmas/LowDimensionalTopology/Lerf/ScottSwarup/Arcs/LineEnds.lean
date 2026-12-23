/-
The ends of a line near the orbit of a quasiconvex matrix group.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Arcs.Deep
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Arcs.Separation
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Core.Quasiconvex
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.CrossingInvariance
import Canon.Lemmas.Hyperbolic.Rigidity.LineLimit

/-!
# The ends of a line

A line of the hyperbolic plane is a moved imaginary axis `M • i eᵗ`, and its end at `+∞` is the
direction of `M (1, 0)`.  If the line is near the orbit only in bounded time, that direction is
deep.  If moreover an element brings it to a given depth, the line passes, after each time at which
it is near the orbit, near the orbit point of that element: in the coordinates in which the deep
direction is `∞`, all orbit points are in a bounded part of the plane.

## Main results

* `LowDimensionalTopology.Lerf.PlaneVec.exists_eq_smul_line`: the normal form of a line.
* `LowDimensionalTopology.Lerf.PlaneVec.crosses_of_separates`: separating ends give crossing lines.
* `LowDimensionalTopology.Lerf.PlaneVec.Lift.exists_isDeep_end`: the end of such a line is deep.
* `LowDimensionalTopology.Lerf.PlaneVec.Lift.exists_near_end`: the line passes near the orbit point.
-/

open Set Real
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace LowDimensionalTopology.Lerf.PlaneVec

variable {M : SL(2, ℝ)}

/-- The half turn about `i` reverses the imaginary axis and exchanges its ends. -/
theorem exists_flip : ∃ J : SL(2, ℝ),
    (∀ t, J • UpperHalfPlane.imAxis t = UpperHalfPlane.imAxis (-t)) ∧ act J (1, 0) = (0, 1) := by
  let J : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  refine ⟨J, fun t => UpperHalfPlane.ext ?_, by simp [J, act]⟩
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [J, UpperHalfPlane.coe_imAxis, Complex.ext_iff, Complex.div_re, Complex.div_im,
    Complex.normSq, Real.exp_neg]
  field_simp

/-- Every line is a moved imaginary axis. -/
theorem exists_eq_smul_line {γ : ℝ → ℍ} (hγ : ∀ s t, dist (γ s) (γ t) = |s - t|) :
    ∃ M : SL(2, ℝ), ∀ t, γ t = M • UpperHalfPlane.imAxis t := by
  obtain ⟨Q, τ, hτ, hQ⟩ := exists_eq_smul_imAxis hγ
  rcases sq_eq_one_iff.1 hτ with rfl | rfl
  · exact ⟨Q, fun t => by rw [hQ, one_mul]⟩
  · obtain ⟨J, hJ, -⟩ := exists_flip
    exact ⟨Q * J, fun t => by rw [hQ, mul_smul, hJ, neg_one_mul]⟩

/-- How deep a point is in the horocycle of a vector. -/
def depth (z : ℍ) (v : ℝ × ℝ) : ℝ := height z v / z.im

theorem depth_smul (A : SL(2, ℝ)) (z : ℍ) (v : ℝ × ℝ) :
    depth (A • z) (act A v) = depth z v := by
  obtain ⟨hd, hre, hN⟩ := parabolaPoint_smul A z
  have hdet := Teichmuller.sl2_det A
  set D := (A 1 0 * z.re + A 1 1) ^ 2 + (A 1 0 * z.im) ^ 2 with hD
  have him : (A • z).im * D = z.im := by
    have h1 : ((A • z).im * D) ^ 2 = z.im ^ 2 := by
      rw [hre, div_pow] at hN
      field_simp at hN
      linear_combination hN + z.im ^ 2 * (A 0 0 * A 1 1 - A 0 1 * A 1 0 + 1) * hdet
    nlinarith [mul_pos (A • z).im_pos hd, z.im_pos]
  have hh : height (A • z) (act A v) * D = height z v := by
    have h : height (A • z) (act A v) = (act A v).1 ^ 2 - 2 * (A • z).re * (act A v).1 * (act A v).2
        + ((A • z).re ^ 2 + (A • z).im ^ 2) * (act A v).2 ^ 2 := by unfold height; ring
    rw [h, hN, hre]
    simp only [act, height]
    field_simp
    rw [hD]
    linear_combination ((v.1 - z.re * v.2) ^ 2 + (z.im * v.2) ^ 2) *
      (A 0 0 * A 1 1 - A 0 1 * A 1 0 + 1) * hdet
  rw [depth, depth, ← him, ← hh, mul_div_mul_right _ _ hd.ne']

theorem depth_point (A : SL(2, ℝ)) (v : ℝ × ℝ) : depth (point A) v = sqNorm (act A v) := by
  rw [depth, height_point, mul_div_cancel_left₀ _ (point A).im_pos.ne']

theorem depth_fst (z : ℍ) (r : ℝ) : depth z (r, 0) = r ^ 2 / z.im := by simp [depth, height]

theorem point_neg (A : SL(2, ℝ)) : point (-A) = point A := by
  rw [point, point, show (-A)⁻¹ = (-1) * A⁻¹ by
    rw [inv_eq_iff_mul_eq_one]; simp, mul_smul, Teichmuller.neg_one_smul_eq]

/-- If the ends of a line separate those of its image, the line crosses its image. -/
theorem crosses_of_separates (A : SL(2, ℝ))
    (h : Separates (act M (1, 0)) (act M (0, 1)) (act A (act M (1, 0)))
      (act A (act M (0, 1)))) :
    Crosses (fun t => M • UpperHalfPlane.imAxis t)
      fun t => A • M • UpperHalfPlane.imAxis t := by
  set N := M⁻¹ * A * M with hN
  have hA : ∀ v, act A (act M v) = act M (act N v) := fun v => by
    rw [← act_mul, ← act_mul, hN, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  simp only [Separates, hA, det₂_act] at h
  have hprod : N 0 0 * N 1 0 * (N 0 1 * N 1 1) < 0 := by
    simp only [det₂, act] at h
    ring_nf at h ⊢
    linarith
  have h0 : N 0 0 * N 1 0 ≠ 0 := fun h0 => by simp [h0] at hprod
  have hpos : 0 < -(N 0 1 * N 1 1) / (N 0 0 * N 1 0) := by
    rcases mul_neg_iff.1 hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos (by linarith) h1
    · exact div_pos_of_neg_of_neg (by linarith) h1
  have hre : ∀ t, (N • UpperHalfPlane.imAxis t).re = 0 ↔
      exp t ^ 2 = -(N 0 1 * N 1 1) / (N 0 0 * N 1 0) := fun t => by
    obtain ⟨hd, hr, -⟩ := parabolaPoint_smul N (UpperHalfPlane.imAxis t)
    rw [hr, div_eq_zero_iff, or_iff_left hd.ne', eq_div_iff h0]
    simp only [UpperHalfPlane.re_imAxis, UpperHalfPlane.im_imAxis, mul_zero, zero_add]
    constructor <;> intro e <;> linarith
  have hline : ∀ t, A • M • UpperHalfPlane.imAxis t = M • N • UpperHalfPlane.imAxis t := fun t => by
    rw [← mul_smul, ← mul_smul, hN, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  set t₀ := log (-(N 0 1 * N 1 1) / (N 0 0 * N 1 0)) / 2 with ht₀
  have hexp : exp t₀ ^ 2 = -(N 0 1 * N 1 1) / (N 0 0 * N 1 0) := by
    rw [← exp_nat_mul, ht₀]; push_cast; rw [mul_div_cancel₀ _ two_ne_zero, exp_log hpos]
  refine ⟨fun he => ?_, ⟨A • M • UpperHalfPlane.imAxis t₀, ?_, ⟨t₀, rfl⟩⟩⟩
  · obtain ⟨s, hs⟩ := (he.symm.subset ⟨t₀ + 1, rfl⟩ :
      (fun t => A • M • UpperHalfPlane.imAxis t) (t₀ + 1) ∈
        range fun t => M • UpperHalfPlane.imAxis t)
    simp only [hline, smul_left_cancel_iff] at hs
    have := (hre (t₀ + 1)).1 (by rw [← hs]; simp)
    rw [← hexp, exp_add, mul_pow] at this
    have h1 : (1 : ℝ) < exp 1 := one_lt_exp_iff.2 one_pos
    exact absurd this (ne_of_gt (lt_mul_of_one_lt_right (pow_pos (exp_pos t₀) 2)
      (one_lt_pow₀ h1 two_ne_zero)))
  · exact ⟨_, show M • UpperHalfPlane.imAxis (log (N • UpperHalfPlane.imAxis t₀).im) = _ by
      rw [hline, ← UpperHalfPlane.eq_imAxis_of_re_eq_zero ((hre t₀).2 hexp)]⟩

namespace Lift

variable {G : Type*} [Group G] (L : Lift G)

/-- A matrix of the lift moves orbit points to orbit points. -/
theorem smul_point (g h : G) : L.mat g • point (L.mat h) = point (L.mat (h * g⁻¹)) := by
  have key : ∀ X : SL(2, ℝ), L.mat g • point (X * L.mat g) = point X := fun X => by
    rw [point, point, mul_inv_rev, ← mul_smul, ← mul_assoc, mul_inv_cancel, one_mul]
  rcases L.mat_mul (h * g⁻¹) g with e | e <;> rw [inv_mul_cancel_right] at e <;> rw [e]
  · exact key _
  · rw [point_neg]; exact key _

/-- **The end of a line that is near the orbit only in bounded time is deep.** -/
theorem exists_isDeep_end : ∃ R₀, ∀ R, R₀ ≤ R → ∀ (M : SL(2, ℝ)) (T : ℝ),
    (∀ t g, dist (M • UpperHalfPlane.imAxis t) (point (L.mat g)) ≤ R → t ≤ T) →
      L.IsDeep (act M (1, 0)) := by
  obtain ⟨Rn, hRn⟩ := L.near
  refine ⟨Rn + 3, fun R hR M T hT => ?_⟩
  set z₀ := M⁻¹ • UpperHalfPlane.I with hz₀
  set X := 15 * z₀.re ^ 2 + 20 * exp T ^ 2 with hX
  have hXpos : 0 < X := by positivity
  have hv : act M (1, 0) ≠ 0 := fun h => by
    have := det₂_act M (1, 0) (0, 1)
    rw [h] at this
    simp [det₂] at this
  have hσ : 0 < sqNorm (act M (1, 0)) :=
    (sqNorm_nonneg _).lt_of_ne fun h => hv (sqNorm_eq_zero.1 h.symm)
  refine ⟨1 / (√X * sqNorm (act M (1, 0))), by positivity, hv, fun g => ?_⟩
  rw [one_div, mul_inv, mul_assoc, inv_mul_cancel₀ hσ.ne', mul_one, ← depth_point]
  set z := M⁻¹ • point (L.mat g) with hz
  rw [show point (L.mat g) = M • z from (smul_inv_smul _ _).symm, depth_smul, depth_fst, one_pow,
    one_div]
  refine inv_anti₀ z.im_pos ?_
  by_contra hcon
  push Not at hcon
  have hbig : X < z.re ^ 2 + z.im ^ 2 := by
    nlinarith [sq_sqrt hXpos.le, sqrt_nonneg X, sq_nonneg z.re]
  -- the point a quarter of the way along the segment
  set P := (3 / 4 : ℝ) • parabolaPoint z₀ + (1 / 4 : ℝ) • parabolaPoint z with hP
  have hmem : P ∈ segment ℝ (parabolaPoint z₀) (parabolaPoint z) :=
    ⟨3 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, rfl⟩
  set u := ofParabolaPoint P
  have hu : parabolaPoint u = P := parabolaPoint_ofParabolaPoint
      (convex_parabolaRegion.segment_subset
    (parabolaPoint_mem _) (parabolaPoint_mem _) hmem)
  have hseg := smul_mem_segment M (hu.symm ▸ hmem :
    parabolaPoint u ∈ segment ℝ (parabolaPoint z₀) (parabolaPoint z))
  rw [hz₀, hz, smul_inv_smul, smul_inv_smul] at hseg
  obtain ⟨k, hk⟩ := hRn g _ hseg
  have h1 : u.re = 3 / 4 * z₀.re + 1 / 4 * z.re := by
    have := congrArg Prod.fst hu
    simpa [parabolaPoint, hP] using this
  have h2 : u.re ^ 2 + u.im ^ 2 =
      3 / 4 * (z₀.re ^ 2 + z₀.im ^ 2) + 1 / 4 * (z.re ^ 2 + z.im ^ 2) := by
    have := congrArg Prod.snd hu
    simpa [parabolaPoint, hP] using this
  have h3 : u.re ^ 2 ≤ 4 * u.im ^ 2 := by
    have q : 16 * u.re ^ 2 ≤ 18 * z₀.re ^ 2 + 2 * z.re ^ 2 := by
      rw [h1]; nlinarith [sq_nonneg (3 * z₀.re - z.re)]
    nlinarith [sq_nonneg z₀.im, sq_nonneg z.im, sq_nonneg (exp T), sq_nonneg z₀.re]
  have h4 : dist (UpperHalfPlane.imAxis (log u.im)) u ≤ 3 := by
    refine (Hyperbolic.HalfSpaceModel.le_cosh_self _).trans ?_
    rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.re_imAxis, UpperHalfPlane.im_imAxis,
      exp_log u.im_pos]
    have := u.im_pos
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h5 : dist (M • UpperHalfPlane.imAxis (log u.im)) (point (L.mat k)) ≤ R := by
    refine (dist_triangle _ (M • u) _).trans ?_
    rw [dist_smul]
    linarith
  have h6 := exp_le_exp.2 (hT _ _ h5)
  rw [exp_log u.im_pos] at h6
  nlinarith [mul_self_le_mul_self u.im_pos.le h6, sq_nonneg z₀.im, sq_nonneg z.re]

/-- **The line passes near the orbit point that shows the depth of its end.** -/
theorem exists_near_end {ε : ℝ} (hε : 0 < ε) (R : ℝ) : ∃ D, ∀ (M : SL(2, ℝ)) (g : G),
    L.Deep ε (act (L.mat g) (act M (1, 0))) → ∀ t₁ h,
      dist (M • UpperHalfPlane.imAxis t₁) (point (L.mat h)) ≤ R →
        ∃ τ, t₁ ≤ τ ∧ dist (M • UpperHalfPlane.imAxis τ) (point (L.mat g)) ≤ D := by
  obtain ⟨κ, hκ, hlong⟩ := L.exists_matNorm_le hε
  set C := cosh R with hC
  have hC1 : 1 ≤ C := one_le_cosh R
  refine ⟨((2 + 4 * C * (2 + 2 * C)) / κ) + ((2 + 2 * C) ^ 2 / κ + 1) + 1,
    fun M g hu t₁ h hnear => ?_⟩
  set u := act (L.mat g) (act M (1, 0)) with hudef
  set r := √(sqNorm u) with hr
  have hr2 : r ^ 2 = sqNorm u := sq_sqrt (sqNorm_nonneg u)
  have hr0 : 0 < r := sqrt_pos.2 hu.sqNorm_pos
  let Q : SL(2, ℝ) := ⟨!![u.1 / r, u.2 / r; -u.2 / r, u.1 / r], by
    rw [Matrix.det_fin_two]
    simp only [sqNorm] at hr2
    simp
    field_simp
    linarith⟩
  have hQu : act Q u = (r, 0) := by
    simp only [sqNorm] at hr2
    refine Prod.ext ?_ ?_ <;> simp [act, Q] <;> field_simp <;> linarith
  have hQI : Q • UpperHalfPlane.I = UpperHalfPlane.I := by
    refine UpperHalfPlane.ext ?_
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, div_eq_iff]
    · simp [Q, Complex.ext_iff]
      ring
    · intro e
      simp [Q, Complex.ext_iff, hr0.ne'] at e
      simp only [sqNorm, e.1, e.2] at hr2
      simp [hr0.ne'] at hr2
  set A := Q * L.mat g * M with hA
  have hAact : act A (1, 0) = (r, 0) := by rw [hA, act_mul, act_mul, ← hudef, hQu]
  have hline : ∀ t, (A • UpperHalfPlane.imAxis t).im = r ^ 2 * exp t := fun t => by
    have := depth_smul A (UpperHalfPlane.imAxis t) (1, 0)
    rw [hAact, depth_fst, depth_fst, UpperHalfPlane.im_imAxis] at this
    have hp := (A • UpperHalfPlane.imAxis t).im_pos
    rw [div_eq_div_iff hp.ne' (exp_pos t).ne'] at this
    linarith
  have hA10 : A 1 0 = 0 := by simpa [act] using congrArg Prod.snd hAact
  have hconst : ∀ t, (A • UpperHalfPlane.imAxis t).re = A 0 1 * A 1 1 / A 1 1 ^ 2 := fun t => by
    rw [(parabolaPoint_smul A (UpperHalfPlane.imAxis t)).2.1]
    simp [hA10]
  set x₀ := A 0 1 * A 1 1 / A 1 1 ^ 2
  have hmove : ∀ t k, dist (M • UpperHalfPlane.imAxis t) (point (L.mat k)) =
      dist (A • UpperHalfPlane.imAxis t) (Q • point (L.mat (k * g⁻¹))) := fun t k => by
    rw [← smul_point, hA, mul_smul, mul_smul, dist_smul, dist_smul]
  -- orbit points are bounded in these coordinates
  set k := h * g⁻¹
  set w := Q • point (L.mat k) with hw
  have hwb : κ * (1 + w.re ^ 2 + w.im ^ 2) ≤ 1 := by
    have h1 := hlong u hu k
    rw [← depth_point (L.mat k) u, ← depth_smul Q (point (L.mat k)) u, ← hw, hQu, depth_fst] at h1
    have h2 : matNorm (L.mat k) = (1 + w.re ^ 2 + w.im ^ 2) / w.im := by
      rw [← cosh_dist_point_one, ← dist_smul Q, hQI, ← hw, UpperHalfPlane.cosh_dist',
        UpperHalfPlane.I_re, UpperHalfPlane.I_im]
      have := w.im_pos
      field_simp
      ring
    rw [h2, ← hr2, mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff_of_pos_right w.im_pos] at h1
    exact le_of_mul_le_mul_right (by linarith) (pow_pos hr0 2)
  -- the near time bounds the abscissa and the height
  rw [hmove, ← hw] at hnear
  set y := r ^ 2 * exp t₁ with hy
  have hy0 : 0 < y := by positivity
  have hwi := w.im_pos
  have hc : (x₀ - w.re) ^ 2 + y ^ 2 + w.im ^ 2 ≤ 2 * C * (y * w.im) := by
    have h1 : cosh (dist (A • UpperHalfPlane.imAxis t₁) w) ≤ C := by
      rw [hC, cosh_le_cosh, abs_of_nonneg dist_nonneg]
      exact hnear.trans (le_abs_self R)
    rw [UpperHalfPlane.cosh_dist', hconst, hline, ← hy, div_le_iff₀ (by positivity)] at h1
    linarith
  have hyle : y ≤ 2 * C * w.im := by
    refine le_of_mul_le_mul_left ?_ hy0
    nlinarith [sq_nonneg (x₀ - w.re), sq_nonneg w.im]
  have hx0 : x₀ ^ 2 ≤ 2 * w.re ^ 2 + 2 * (2 * C * (2 * C)) * w.im ^ 2 := by
    nlinarith [sq_nonneg (x₀ - 2 * w.re), mul_le_mul_of_nonneg_left hyle
      (by positivity : 0 ≤ 4 * C * w.im)]
  -- the later of the near time and the time of height one
  set τ := max t₁ (-log (r ^ 2)) with hτ
  refine ⟨τ, le_max_left _ _, ?_⟩
  rw [hmove, mul_inv_cancel]
  have hone : Q • point (L.mat 1) = UpperHalfPlane.I := by
    rcases L.mat_one with e | e <;> rw [e] <;>
      simp [point, hQI, Teichmuller.neg_one_smul_eq]
  rw [hone]
  refine (Hyperbolic.HalfSpaceModel.le_cosh_self _).trans ?_
  set η := (A • UpperHalfPlane.imAxis τ).im with hη
  have hη1 : 1 ≤ η := by
    rw [hη, hline]
    calc (1 : ℝ) = r ^ 2 * exp (-log (r ^ 2)) := by
          rw [exp_neg, exp_log (by positivity), mul_inv_cancel₀ (by positivity)]
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have hη2 : η ^ 2 ≤ (2 + 2 * C) ^ 2 / κ + 1 := by
    rcases max_choice t₁ (-log (r ^ 2)) with e | e
    · rw [hη, hline, hτ, e, ← hy]
      refine le_add_of_le_of_nonneg ((le_div_iff₀ hκ).2 ?_) zero_le_one
      nlinarith [mul_self_le_mul_self hy0.le hyle]
    · rw [hη, hline, hτ, e, exp_neg, exp_log (by positivity), mul_inv_cancel₀ (by positivity)]
      simp only [one_pow, le_add_iff_nonneg_left]
      positivity
  have hx : x₀ ^ 2 ≤ (2 + 4 * C * (2 + 2 * C)) / κ := by
    rw [le_div_iff₀ hκ]
    nlinarith [mul_le_mul_of_nonneg_left hx0 hκ.le, sq_nonneg w.re, sq_nonneg w.im]
  rw [UpperHalfPlane.cosh_dist', hconst, UpperHalfPlane.I_re, UpperHalfPlane.I_im, ← hη,
    div_le_iff₀ (by positivity)]
  nlinarith

end Lift

end LowDimensionalTopology.Lerf.PlaneVec
