import Canon.Lemmas.Topology.TorusChain.PieceCover
import Canon.Lemmas.Manifold.Orientation.AnnulusMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Round annuli about the gluing points of a chain of tori

For a sign `s` the map `(x, t) ↦ c + ρ • (x₀, s x₁)`, with `ρ = 1/2 + s · arctan t / 16`, takes
`S¹ × ℝ` into the annulus `2/5 < ρ < 3/5` about the angles `(c, 0)` and reverses orientation.
-/

open Set Real Topology Filter Manifold StandardSurface
open StandardSurface.TorusChain.Smooth StandardSurface.TorusChain.Atlas
open scoped Manifold ContDiff

noncomputable section

namespace StandardSurface.TorusChain.NeckCircle

attribute [local instance] LagrangianTorusModel.fact_period_pos
  LagrangianTorusModel.translationCharts LagrangianTorusModel.isManifold_translationCharts

/-- The radius of the annulus at height `t`. -/
def radius (s t : ℝ) : ℝ := 1 / 2 + s * arctan t / 16

/-- The annulus map in angles. -/
def tube (c s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ × ℝ :=
  (c + radius s t * x 0, s * (radius s t * x 1))

/-- The radius lies between `2/5` and `3/5`. -/
theorem radius_mem {s : ℝ} (hs : s ^ 2 = 1) (t : ℝ) : radius s t ∈ Ioo (2 / 5 : ℝ) (3 / 5) := by
  have h1 := arctan_lt_pi_div_two t
  have h2 := neg_pi_div_two_lt_arctan t
  have h3 := pi_lt_d2
  rcases sq_eq_one_iff.1 hs with rfl | rfl <;>
    refine ⟨?_, ?_⟩ <;> simp only [radius] <;> linarith

/-- The squared distance of a tube point to its centre is the squared radius. -/
theorem sq_add_sq_tube {s : ℝ} (hs : s ^ 2 = 1) {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1)
    (t : ℝ) : (radius s t * x 0) ^ 2 + (s * (radius s t * x 1)) ^ 2 = radius s t ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at hx
  simp only [Real.norm_eq_abs, sq_abs] at hx
  linear_combination (radius s t ^ 2) * hx + (radius s t * x 1) ^ 2 * hs

/-- A point of angles at distance below `1` from `(0, 0)`: its squared distances to the two
gluing points. -/
theorem dist_near_one {a b : ℝ} (h : a ^ 2 + b ^ 2 < 1) :
    distSqOne (Circle.exp a, Circle.exp b) = a ^ 2 + b ^ 2 ∧
      1 ≤ distSqNegOne (Circle.exp a, Circle.exp b) := by
  have ha : |a| < 1 := by nlinarith [sq_nonneg b, sq_abs a, abs_nonneg a]
  have hb : |b| < 1 := by nlinarith [sq_nonneg a, sq_abs b, abs_nonneg b]
  obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
  obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
  have e1 : Complex.arg (Circle.exp a : ℂ) = a :=
    Circle.arg_exp (by linarith [pi_gt_three]) (by linarith [pi_gt_three])
  have e2 : Complex.arg (Circle.exp b : ℂ) = b :=
    Circle.arg_exp (by linarith [pi_gt_three]) (by linarith [pi_gt_three])
  refine ⟨by simp only [distSqOne, e1, e2], ?_⟩
  have h1 : 1 ≤ Complex.arg (-(Circle.exp a : ℂ)) ^ 2 := by
    rw [neg_exp]
    rcases le_or_gt a 0 with h0 | h0
    · rw [show Circle.exp (a - π) = Circle.exp (a + π) from
        Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩,
        Circle.arg_exp (by linarith [pi_gt_three]) (by linarith)]
      nlinarith [pi_gt_three]
    · rw [Circle.arg_exp (by linarith) (by linarith [pi_gt_three])]
      nlinarith [pi_gt_three]
  simp only [distSqNegOne]
  nlinarith [sq_nonneg (Complex.arg (Circle.exp b : ℂ))]

/-- A point of angles at distance below `1` from `(π, 0)`: its squared distances to the two
gluing points. -/
theorem dist_near_negOne {a b : ℝ} (h : a ^ 2 + b ^ 2 < 1) :
    distSqNegOne (Circle.exp (π + a), Circle.exp b) = a ^ 2 + b ^ 2 ∧
      1 ≤ distSqOne (Circle.exp (π + a), Circle.exp b) := by
  obtain ⟨h1, h2⟩ := dist_near_one h
  have hn : ((Circle.exp (π + a) : Circle) : ℂ) = -(Circle.exp a : ℂ) := by
    rw [neg_exp]
    exact congrArg _ (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩)
  simp only [distSqOne, distSqNegOne, hn, neg_neg] at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-- The tube determines the point and the height. -/
theorem tube_injective {c s : ℝ} (hs : s ^ 2 = 1) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {t u : ℝ} (h : tube c s x t = tube c s y u) :
    x = y ∧ t = u := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  simp only [tube, Prod.mk.injEq, add_right_inj] at h
  obtain ⟨h1, h2⟩ := h
  have e : radius s t ^ 2 = radius s u ^ 2 := by
    rw [← sq_add_sq_tube hs hx, ← sq_add_sq_tube hs hy, h1, h2]
  have e' : radius s t = radius s u := by
    have := (radius_mem hs t).1
    have := (radius_mem hs u).1
    nlinarith
  have hr : radius s u ≠ 0 := (lt_trans (by norm_num) (radius_mem hs u).1).ne'
  rw [e'] at h1 h2
  refine ⟨PiLp.ext fun i => ?_, arctan_injective ?_⟩
  · fin_cases i
    · exact mul_left_cancel₀ hr h1
    · exact mul_left_cancel₀ hr (mul_left_cancel₀ hs0 h2)
  · simp only [radius, add_right_inj] at e'
    exact mul_left_cancel₀ hs0 (by linarith)

/-- The tube in turns, as a map of `S¹ × ℝ`. -/
def turnTube (c s : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 2) :=
  fun p => turn (tube c s p.1 (p.2 0))

/-- The tube is smooth. -/
theorem contMDiff_turnTube (c s : ℝ) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ (turnTube c s) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 2)
  have hH : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) =>
      turn (tube c s q.1 (q.2 0)) := by
    refine contDiff_turn.comp ?_
    have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) => q.2 0 :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp contDiff_snd
    have hr : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) =>
        radius s (q.2 0) :=
      contDiff_const.add ((contDiff_const.mul h0.arctan).div_const 16)
    have hi : ∀ i : Fin 2, ContDiff ℝ ∞
        fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) => q.1 i := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp contDiff_fst
    exact (contDiff_const.add (hr.mul (hi 0))).prodMk (contDiff_const.mul (hr.mul (hi 1)))
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → _) :=
    contMDiff_coe_sphere
  have hp : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      ∞ (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 1) =>
        ((p.1 : EuclideanSpace ℝ (Fin 2)), p.2)) :=
    (hc.comp contMDiff_fst).prodMk_space contMDiff_snd
  have h := ContMDiff.comp hH.contMDiff hp
  unfold turnTube
  exact h

/-- The tube reverses orientation. -/
theorem preservesAt_neg_turnTube {c s : ℝ} (hs : s ^ 2 = 1)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 1)) :
    ((sphereOrientation 1).prod (Manifold.Orientation.euclidean 1)).PreservesAt
      (-Manifold.Orientation.euclidean 2) (turnTube c s) p := by
  obtain ⟨x, t⟩ := p
  obtain ⟨v, rfl⟩ := exists_anglePoint_eq x
  set π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1) with hπ₀
  set r := radius s (t 0) with hr
  set r' := s * (1 / (1 + t 0 ^ 2)) / 16 with hr'
  have h1 : HasDerivAt (fun a : ℝ => turn (c + r * cos a, s * (r * sin a)))
      (turn (r * -sin (v 0), s * (r * cos (v 0)))) (v 0) := by
    have := (((hasDerivAt_cos (v 0)).const_mul r).const_add c).prodMk
      (((hasDerivAt_sin (v 0)).const_mul r).const_mul s)
    have h := (NeckPlane.toPlane.symm.hasFDerivAt (x := (c + r * cos (v 0),
      s * (r * sin (v 0))))).comp_hasDerivAt (v 0) this
    have h' := h.const_smul (2 * π)⁻¹
    simp only [Orient.turn_eq]
    exact h'
  have hd : HasDerivAt (radius s) r' (t 0) :=
    (((hasDerivAt_arctan (t 0)).const_mul s).div_const 16).const_add (1 / 2)
  have h2 : HasDerivAt (fun b : ℝ => turn (c + radius s b * cos (v 0),
      s * (radius s b * sin (v 0))))
      (turn (r' * cos (v 0), s * (r' * sin (v 0)))) (t 0) := by
    have := ((hd.mul_const (cos (v 0))).const_add c).prodMk
      ((hd.mul_const (sin (v 0))).const_mul s)
    have h := (NeckPlane.toPlane.symm.hasFDerivAt (x := (c + r * cos (v 0),
      s * (r * sin (v 0))))).comp_hasDerivAt (t 0) this
    have h' := h.const_smul (2 * π)⁻¹
    simp only [Orient.turn_eq]
    exact h'
  refine Manifold.Orientation.preservesAt_neg_of_angle_det_neg
    ((contMDiff_turnTube c s _).mdifferentiableAt (by simp))
    (h1.hasFDerivAt.comp v π₀.hasFDerivAt :) (h2.hasFDerivAt.comp t π₀.hasFDerivAt :) ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    PiLp.smul_apply, smul_eq_mul, turn, LagrangianTorusModel.pt_zero, LagrangianTorusModel.pt_one,
    hπ₀, PiLp.proj_apply, PiLp.single_apply, if_true, one_mul]
  have hrpos : 0 < r := lt_trans (by norm_num) (radius_mem hs (t 0)).1
  have hpos : 0 < r * (1 / (1 + t 0 ^ 2)) / (16 * (2 * π) ^ 2) := by positivity
  have : r * -sin (v 0) / (2 * π) * (s * (r' * sin (v 0)) / (2 * π)) -
      s * (r * cos (v 0)) / (2 * π) * (r' * cos (v 0) / (2 * π)) =
        -(r * (1 / (1 + t 0 ^ 2)) / (16 * (2 * π) ^ 2)) := by
    rw [hr']
    field_simp
    linear_combination (-(sin (v 0) ^ 2) - cos (v 0) ^ 2) * hs - sin_sq_add_cos_sq (v 0)
  linarith

end StandardSurface.TorusChain.NeckCircle
