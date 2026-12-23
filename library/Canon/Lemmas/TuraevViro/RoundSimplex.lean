/-
The simplex rounded to the unit ball.
-/
import Canon.Lemmas.Analysis.NormalInterpolation
import Canon.Lemmas.Manifold.SphereTriangulation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The simplex rounded to the unit ball

Let `m = n + 2`.  The simplex of `ℝⁿ⁺¹` with the vertices `-(e₀ + ⋯ + eₙ), e₀, …, eₙ` is carried
onto the closed unit ball by `x ↦ x / (‖x‖ ^ (2 m) + q ^ 2) ^ (1 / (2 m))`, where `q` is the product
of the barycentric coordinates of `x`.  The map moves points along the rays from the origin.  On the
boundary of the simplex, where `q = 0`, it is the radial projection to the sphere; inside it is
smooth, and its derivative has positive determinant.

## Main definitions

* `Manifold.RoundSimplex.coord`: the barycentric coordinates.
* `Manifold.RoundSimplex.round`: the map.

## Main results

* `Manifold.RoundSimplex.eq_of_round_eq`, `exists_round_eq`: it is a bijection of the simplex with
  the ball.
* `Manifold.RoundSimplex.round_of_coord_eq_zero`: on the boundary it is the radial projection.
* `Manifold.RoundSimplex.det_fderiv_round_pos`: inside the determinant is positive.
-/

open Set Module
open scoped ContDiff

noncomputable section

namespace Manifold.RoundSimplex

variable {n : ℕ}

/-- The barycentric coordinates of a point with respect to the vertices `simplexVertex n`. -/
def coord (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 2)) : ℝ :=
  (Fin.cons 0 x.ofLp : Fin (n + 2) → ℝ) i + (1 - ∑ k, x k) / (n + 2)

theorem sum_coord (x : EuclideanSpace ℝ (Fin (n + 1))) : ∑ i, coord x i = 1 := by
  have h : (n : ℝ) + 2 ≠ 0 := by positivity
  simp only [coord, Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  push_cast
  ring

/-- A point is the combination of the vertices with its coordinates. -/
theorem sum_coord_smul (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ i, coord x i • simplexVertex n i = x := by
  ext k
  rw [sum_smul_simplexVertex_apply]
  simp [coord]

/-- The coordinates of a combination of the vertices. -/
theorem coord_sum {y : Fin (n + 2) → ℝ} (hy : ∑ i, y i = 1) :
    coord (∑ i, y i • simplexVertex n i) = y := by
  have h : (n : ℝ) + 2 ≠ 0 := by positivity
  have h0 : (1 - ∑ k, (∑ i, y i • simplexVertex n i) k) / (n + 2) = y 0 := by
    simp only [sum_smul_simplexVertex_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Fin.sum_univ_succ] at hy
    rw [div_eq_iff h]
    push_cast
    linarith
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [coord, h0, Fin.cons_zero, zero_add]
  · rw [coord, h0, Fin.cons_succ, sum_smul_simplexVertex_apply, sub_add_cancel]

/-- The coordinates along a ray from the origin. -/
theorem coord_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 2)) :
    coord (c • x) i = c * coord x i + (1 - c) / (n + 2) := by
  have h : (Fin.cons 0 (c • x).ofLp : Fin (n + 2) → ℝ) i =
      c * (Fin.cons 0 x.ofLp : Fin (n + 2) → ℝ) i := by
    refine Fin.cases ?_ (fun k => ?_) i <;> simp
  rw [coord, coord, h]
  simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- The exponent of the norm. -/
abbrev exponent (n : ℕ) : ℕ :=
  2 * (n + 2)

/-- The power of the norm of a point and of the factor by which it is divided. -/
def weight (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ‖x‖ ^ exponent n + (∏ i, coord x i) ^ 2

theorem weight_pos (x : EuclideanSpace ℝ (Fin (n + 1))) : 0 < weight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h : ∀ i : Fin (n + 2), 0 < coord (0 : EuclideanSpace ℝ (Fin (n + 1))) i := fun i => by
      have := coord_smul 0 (0 : EuclideanSpace ℝ (Fin (n + 1))) i
      rw [zero_smul, zero_mul, zero_add, sub_zero] at this
      rw [this]
      positivity
    have := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => h i
    unfold weight
    positivity
  · have := norm_pos_iff.2 hx
    unfold weight
    positivity

/-- The factor by which a point is divided. -/
def root (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  weight x ^ (exponent n : ℝ)⁻¹

theorem root_pos (x : EuclideanSpace ℝ (Fin (n + 1))) : 0 < root x :=
  Real.rpow_pos_of_pos (weight_pos x) _

theorem root_pow (x : EuclideanSpace ℝ (Fin (n + 1))) : root x ^ exponent n = weight x :=
  Real.rpow_inv_natCast_pow (weight_pos x).le (by simp)

/-- The map that rounds the simplex to the unit ball along the rays from the origin. -/
def round (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (root x)⁻¹ • x

/-- The image is in the unit ball. -/
theorem norm_round_le (x : EuclideanSpace ℝ (Fin (n + 1))) : ‖round x‖ ≤ 1 := by
  rw [round, norm_smul, norm_inv, Real.norm_of_nonneg (root_pos x).le, inv_mul_le_one₀ (root_pos x)]
  refine le_of_pow_le_pow_left₀ (n := exponent n) (by simp) (root_pos x).le ?_
  rw [root_pow, weight]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- On the boundary of the simplex the map is the radial projection. -/
theorem round_of_coord_eq_zero {x : EuclideanSpace ℝ (Fin (n + 1))} {i : Fin (n + 2)}
    (h : coord x i = 0) : round x = ‖x‖⁻¹ • x := by
  have hw : weight x = ‖x‖ ^ exponent n := by
    rw [weight, Finset.prod_eq_zero (Finset.mem_univ i) h, zero_pow two_ne_zero, add_zero]
  rw [round, root, hw, Real.pow_rpow_inv_natCast (norm_nonneg x) (by simp)]

/-- Towards the origin the product of the coordinates grows. -/
theorem pow_mul_prod_lt {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, 0 ≤ coord x i) {c : ℝ}
    (h0 : 0 < c) (h1 : c < 1) : c ^ (n + 2) * ∏ i, coord x i < ∏ i, coord (c • x) i := by
  have hlt : ∀ i, c * coord x i < coord (c • x) i := fun i => by
    rw [coord_smul]
    exact lt_add_of_pos_right _ (div_pos (sub_pos.2 h1) (by positivity))
  have hnn : ∀ i, 0 ≤ c * coord x i := fun i => mul_nonneg h0.le (hx i)
  have he : c ^ (n + 2) * ∏ i, coord x i = ∏ i, c * coord x i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [he]
  by_cases h : ∃ i, c * coord x i = 0
  · obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
    exact Finset.prod_pos fun i _ => (hnn i).trans_lt (hlt i)
  · push Not at h
    exact Finset.prod_lt_prod_of_nonempty (fun i _ => lt_of_le_of_ne (hnn i) (h i).symm)
      (fun i _ => hlt i) Finset.univ_nonempty

/-- The map is injective on the simplex. -/
theorem eq_of_round_eq {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, 0 ≤ coord x i)
    (hy : ∀ i, 0 ≤ coord y i) (h : round x = round y) : x = y := by
  have key : ∀ {x y : EuclideanSpace ℝ (Fin (n + 1))}, (∀ i, 0 ≤ coord x i) →
      round x = round y → root y < root x → False := by
    intro x y hx h hlt
    set c := root y / root x
    have hc0 : 0 < c := div_pos (root_pos y) (root_pos x)
    have hc1 : c < 1 := (div_lt_one (root_pos x)).2 hlt
    have hp : y = c • x := by
      have e := congrArg (fun z => root y • z) h
      simp only [round, smul_smul, mul_inv_cancel₀ (root_pos y).ne', one_smul] at e
      exact e.symm
    have hw : weight y = c ^ exponent n * weight x := by
      rw [← root_pow, ← root_pow, ← mul_pow, div_mul_cancel₀ _ (root_pos x).ne']
    have hlt' := pow_mul_prod_lt hx hc0 hc1
    have hnn : 0 ≤ c ^ (n + 2) * ∏ i, coord x i :=
      mul_nonneg (pow_nonneg hc0.le _) (Finset.prod_nonneg fun i _ => hx i)
    rw [weight, weight, hp, norm_smul, Real.norm_of_nonneg hc0.le, mul_pow, mul_add] at hw
    have hsq := pow_lt_pow_left₀ hlt' hnn two_ne_zero
    rw [mul_pow, ← pow_mul, mul_comm (n + 2) 2] at hsq
    exact hsq.ne (add_left_cancel hw).symm
  rcases lt_trichotomy (root x) (root y) with hlt | he | hlt
  · exact (key hy h.symm hlt).elim
  · rw [round, round, he] at h
    exact smul_right_injective _ (inv_ne_zero (root_pos y).ne') h
  · exact (key hx h hlt).elim

/-- The weight is smooth. -/
theorem contDiff_weight : ContDiff ℝ ∞ (weight (n := n)) := by
  have h : weight (n := n) = fun x => (‖x‖ ^ 2) ^ (n + 2) + (∏ i, coord x i) ^ 2 :=
    funext fun x => by rw [weight, exponent, pow_mul]
  have hc : ∀ i, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin (n + 1)) => coord x i := fun i => by
    have hk : ∀ k, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin (n + 1)) => x k := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
    refine ContDiff.add ?_ ((contDiff_const.sub (ContDiff.sum fun k _ => hk k)).div_const _)
    refine Fin.cases ?_ (fun k => ?_) i
    · exact contDiff_const
    · exact hk k
  rw [h]
  exact ((contDiff_norm_sq ℝ).pow _).add ((contDiff_prod fun i _ => hc i).pow 2)

/-- The map is smooth. -/
theorem contDiff_round : ContDiff ℝ ∞ (round (n := n)) :=
  ((contDiff_weight.rpow_const_of_ne fun x => (weight_pos x).ne').inv fun x =>
    (root_pos x).ne').smul contDiff_id

/-- Every point of the unit ball is the image of a point of the simplex. -/
theorem exists_round_eq {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : ‖z‖ ≤ 1) :
    ∃ x, (∀ i, 0 ≤ coord x i) ∧ round x = z := by
  let b : ℝ := (n + 2 : ℝ)⁻¹
  have hb : 0 < b := by positivity
  have hcoord : ∀ t i, coord (t • z) i = b + t * (coord z i - b) := fun t i => by
    rw [coord_smul, div_eq_mul_inv]
    ring
  have hd : ∑ i, (coord z i - b) = 0 := by
    have h : (n : ℝ) + 2 ≠ 0 := by positivity
    rw [Finset.sum_sub_distrib, sum_coord]
    simp [b, h]
  obtain ⟨t₁, h₁, hmem, hle⟩ : ∃ t₁ : ℝ, 0 ≤ t₁ ∧ (∀ i, 0 ≤ coord (t₁ • z) i) ∧
      weight (t₁ • z) ≤ t₁ ^ exponent n := by
    obtain ⟨i, hi⟩ := Finite.exists_min fun i => coord z i - b
    rcases lt_or_ge (coord z i - b) 0 with hneg | hge
    · have ht : 0 < -b / (coord z i - b) := div_pos_of_neg_of_neg (neg_lt_zero.2 hb) hneg
      refine ⟨_, ht.le, fun j => ?_, ?_⟩
      · have h := mul_le_mul_of_nonneg_left (hi j) ht.le
        rw [div_mul_cancel₀ _ hneg.ne] at h
        rw [hcoord]
        linarith
      · have h0 : coord ((-b / (coord z i - b)) • z) i = 0 := by
          rw [hcoord, div_mul_cancel₀ _ hneg.ne, add_neg_cancel]
        rw [weight, Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_pow two_ne_zero, add_zero,
          norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
        exact mul_le_of_le_one_right (pow_nonneg ht.le _) (pow_le_one₀ (norm_nonneg _) hz)
    · have hall : ∀ j, coord z j = b := fun j => sub_eq_zero.1 <|
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hge.trans (hi j)).1 hd j (Finset.mem_univ j)
      have h0 : z = 0 := by
        rw [← sum_coord_smul z]
        ext k
        rw [sum_smul_simplexVertex_apply, hall, hall, sub_self]
        rfl
      refine ⟨1, zero_le_one, fun j => ?_, ?_⟩
      · rw [one_smul, hall]
        exact hb.le
      · have hb1 : b ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
        rw [one_smul, weight, Finset.prod_congr rfl fun i _ => hall i, h0, norm_zero,
          zero_pow (by simp), zero_add, one_pow]
        exact pow_le_one₀ (Finset.prod_nonneg fun _ _ => hb.le)
          (Finset.prod_le_one (fun _ _ => hb.le) fun _ _ => hb1)
  have hc : Continuous fun t : ℝ => t ^ exponent n - weight (t • z) :=
    (continuous_pow _).sub (contDiff_weight.continuous.comp (continuous_id.smul continuous_const))
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := intermediate_value_Icc h₁ hc.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using (weight_pos _).le, sub_nonneg.2 hle⟩)
  refine ⟨t • z, fun i => ?_, ?_⟩
  · rw [hcoord]
    rcases le_or_gt 0 (coord z i - b) with h | h
    · exact add_nonneg hb.le (mul_nonneg ht0 h)
    · have h1 := mul_le_mul_of_nonpos_right ht1 h.le
      have h2 := hmem i
      rw [hcoord] at h2
      linarith
  · have hw : weight (t • z) = t ^ exponent n := (sub_eq_zero.1 ht).symm
    have ht' : t ≠ 0 := fun h => by
      have := weight_pos (t • z)
      rw [hw, h, zero_pow (by simp)] at this
      exact this.false
    rw [round, root, hw, Real.pow_rpow_inv_natCast ht0 (by simp), smul_smul, inv_mul_cancel₀ ht',
      one_smul]

/-- The radial derivative of the weight. -/
theorem fderiv_weight_self (x : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ weight x x = exponent n * weight x -
      2 / (n + 2) * (∏ i, coord x i) * ∑ i, ∏ j ∈ Finset.univ.erase i, coord x j := by
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => weight (t • x))
      (fderiv ℝ weight ((1 : ℝ) • x) ((1 : ℝ) • x)) 1 := by
    have h := ((contDiff_weight (n := n)).differentiable (by simp) ((1 : ℝ) • x)).hasFDerivAt
    exact h.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const x)
  have h2 : HasDerivAt (fun t : ℝ => weight (t • x)) (exponent n * weight x -
      2 / (n + 2) * (∏ i, coord x i) * ∑ i, ∏ j ∈ Finset.univ.erase i, coord x j) 1 := by
    have he : (fun t : ℝ => weight (t • x)) = fun t => t ^ exponent n * ‖x‖ ^ exponent n +
        (∏ i, (t * coord x i + (1 - t) / (n + 2))) ^ 2 := funext fun t => by
      rw [weight, norm_smul, mul_pow, Real.norm_eq_abs, (even_two_mul (n + 2)).pow_abs,
        Finset.prod_congr rfl fun i _ => coord_smul t x i]
    have hi : ∀ i ∈ Finset.univ, HasDerivAt (fun t : ℝ => t * coord x i + (1 - t) / (n + 2))
        (coord x i - (n + 2 : ℝ)⁻¹) 1 := fun i _ => by
      have := ((hasDerivAt_id (1 : ℝ)).mul_const (coord x i)).add
        (((hasDerivAt_id (1 : ℝ)).const_sub 1).div_const (n + 2 : ℝ))
      refine this.congr_deriv ?_
      ring
    have hq : ∑ i, (∏ j ∈ Finset.univ.erase i, coord x j) • (coord x i - (n + 2 : ℝ)⁻¹) =
        (n + 2) * ∏ i, coord x i -
          (n + 2 : ℝ)⁻¹ * ∑ i, ∏ j ∈ Finset.univ.erase i, coord x j := by
      simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Finset.prod_erase_mul _ _ (Finset.mem_univ _), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [he]
    refine (((hasDerivAt_pow (exponent n) (1 : ℝ)).mul_const _).add
      ((HasDerivAt.fun_finsetProd hi).pow 2)).congr_deriv ?_
    simp only [one_mul, sub_self, zero_div, add_zero, one_pow, mul_one, hq]
    rw [weight, exponent]
    push_cast
    field_simp
    ring
  simpa using h1.unique h2

/-- Inside the simplex the derivative of the map has positive determinant. -/
theorem det_fderiv_round_pos {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, 0 < coord x i) :
    0 < LinearMap.det (fderiv ℝ round x :
      EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) := by
  have hw := weight_pos x
  have hr := root_pos x
  have hm : (0 : ℝ) < exponent n := by simp; positivity
  have hd := ((contDiff_weight (n := n)).differentiable (by simp) x).hasFDerivAt
  have hroot : HasFDerivAt root (((exponent n : ℝ)⁻¹ * (root x / weight x)) • fderiv ℝ weight x)
      x := by
    refine (hd.rpow_const (p := (exponent n : ℝ)⁻¹) (Or.inl hw.ne')).congr_fderiv ?_
    rw [Real.rpow_sub_one hw.ne', root]
  have hg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 1)) => (root x)⁻¹) _ x :=
    (hasDerivAt_inv hr.ne').comp_hasFDerivAt x hroot
  have hf : fderiv ℝ round x = (root x)⁻¹ • (ContinuousLinearMap.id ℝ _ +
      (-((exponent n : ℝ)⁻¹ * (weight x)⁻¹) • fderiv ℝ weight x).smulRight x) := by
    refine (hg.fun_smul (hasFDerivAt_id x)).fderiv.trans (ContinuousLinearMap.ext fun v => ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_add, smul_smul, id_eq, smul_eq_mul]
    congr 2
    field_simp
  have hdet : LinearMap.det (fderiv ℝ round x :
      EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =
        (root x)⁻¹ ^ (n + 1) * (1 - ((exponent n : ℝ)⁻¹ * (weight x)⁻¹) * fderiv ℝ weight x x) := by
    rw [hf]
    refine (LinearMap.det_smul _ _).trans ?_
    rw [finrank_euclideanSpace_fin]
    congr 1
    refine (LinearMap.det_id_add_smulRight _ x).trans ?_
    simp [sub_eq_add_neg]
  have hprod : 0 < ∏ i, coord x i := Finset.prod_pos fun i _ => hx i
  have hsum : 0 < ∑ i, ∏ j ∈ Finset.univ.erase i, coord x j :=
    Finset.sum_pos (fun i _ => Finset.prod_pos fun j _ => hx j) Finset.univ_nonempty
  rw [hdet, fderiv_weight_self]
  refine mul_pos (pow_pos (inv_pos.2 hr) _) ?_
  have e : 1 - ((exponent n : ℝ)⁻¹ * (weight x)⁻¹) * (exponent n * weight x -
      2 / (n + 2) * (∏ i, coord x i) * ∑ i, ∏ j ∈ Finset.univ.erase i, coord x j) =
      ((exponent n : ℝ)⁻¹ * (weight x)⁻¹) *
        (2 / (n + 2) * (∏ i, coord x i) * ∑ i, ∏ j ∈ Finset.univ.erase i, coord x j) := by
    field_simp
    ring
  rw [e]
  positivity

end Manifold.RoundSimplex

end
