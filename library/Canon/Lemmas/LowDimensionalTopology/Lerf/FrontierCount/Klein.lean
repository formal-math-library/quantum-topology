/-
Klein coordinates on the upper half-space.
-/
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.BallGeometry
import Canon.Lemmas.Hyperbolic.IsometryExtension
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Klein coordinates

The point `(X₁, X₂, X₃) / X₀` of the open unit ball of Euclidean 3-space, for the point `X` of
the hyperboloid model, is the Klein coordinate of a point of the upper half-space. It increases
distances at most twofold, and a point lies between two others exactly when its coordinate lies
on their segment.

## Main results

* `LowDimensionalTopology.lipschitzWith_klein`
* `LowDimensionalTopology.klein_mem_segment_of_between`, `LowDimensionalTopology.exists_between_of_mem_segment`
* `LowDimensionalTopology.exists_frontier_klein_mem_segment`: a segment that leaves a set crosses the
  coordinate image of its frontier.
* `LowDimensionalTopology.exists_isometryEquiv_basePoint`
-/

open Real Set Hyperbolic Hyperbolic.UpperHalfSpace
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology

/-- The Klein coordinate of a point of the upper half-space. -/
def klein (p : UpperHalfSpace) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![toHyperboloid p 1 / toHyperboloid p 0, toHyperboloid p 2 / toHyperboloid p 0,
    toHyperboloid p 3 / toHyperboloid p 0]

/-- The inner product of two Klein coordinates. -/
theorem inner_klein (a b : UpperHalfSpace) :
    ⟪klein a, klein b⟫ = 1 - cosh (dist a b) / (toHyperboloid a 0 * toHyperboloid b 0) := by
  have ha := toHyperboloid_zero_pos a
  have hb := toHyperboloid_zero_pos b
  have h := lorentz_toHyperboloid a b
  rw [lorentz_apply] at h
  have hc : cosh (dist a b) = toHyperboloid a 0 * toHyperboloid b 0 -
      toHyperboloid a 1 * toHyperboloid b 1 - toHyperboloid a 2 * toHyperboloid b 2 -
      toHyperboloid a 3 * toHyperboloid b 3 := by linarith
  rw [hc, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [klein, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial]
  field_simp
  ring

/-- The squared norm of a Klein coordinate. -/
theorem norm_klein_sq (a : UpperHalfSpace) : ‖klein a‖ ^ 2 = 1 - 1 / toHyperboloid a 0 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_klein, dist_self, cosh_zero, pow_two]

/-- The first coordinate of a point of the hyperboloid model is at least one. -/
theorem one_le_toHyperboloid_zero (a : UpperHalfSpace) : 1 ≤ toHyperboloid a 0 := by
  have h := lorentz_toHyperboloid_self a
  rw [lorentz_apply] at h
  nlinarith [toHyperboloid_zero_pos a, mul_self_nonneg (toHyperboloid a 1),
    mul_self_nonneg (toHyperboloid a 2), mul_self_nonneg (toHyperboloid a 3)]

/-- Klein coordinates lie in the open unit ball. -/
theorem norm_klein_lt_one (a : UpperHalfSpace) : ‖klein a‖ < 1 := by
  have h := norm_klein_sq a
  have ha := toHyperboloid_zero_pos a
  have : 0 < 1 / toHyperboloid a 0 ^ 2 := by positivity
  nlinarith [norm_nonneg (klein a)]

/-- The distance of two Klein coordinates is at most the hyperbolic sine of the distance. -/
theorem norm_klein_sub_le_sinh (a b : UpperHalfSpace) : ‖klein a - klein b‖ ≤ sinh (dist a b) := by
  have ha := one_le_toHyperboloid_zero a
  have hb := one_le_toHyperboloid_zero b
  have hC := one_le_cosh (dist a b)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (sinh_nonneg_iff.2 dist_nonneg) two_ne_zero).1 ?_
  rw [norm_sub_sq_real, inner_klein, norm_klein_sq, norm_klein_sq, sinh_sq]
  set A := toHyperboloid a 0
  set B := toHyperboloid b 0
  set C := cosh (dist a b)
  have hAB : 1 ≤ A * B := one_le_mul_of_one_le_of_one_le ha hb
  have h1 : A * B - 1 ≤ C * (A * B) - 1 := by nlinarith
  have h2 : (A ^ 2 - 1) * (B ^ 2 - 1) ≤ (C * (A * B) - 1) ^ 2 := by
    nlinarith [sq_nonneg (A - B), mul_le_mul h1 h1 (by linarith) (by linarith)]
  have key : 2 * C * (A * B) - A ^ 2 - B ^ 2 ≤ (C ^ 2 - 1) * (A ^ 2 * B ^ 2) := by nlinarith
  calc 1 - 1 / A ^ 2 - 2 * (1 - C / (A * B)) + (1 - 1 / B ^ 2)
      = (2 * C * (A * B) - A ^ 2 - B ^ 2) / (A ^ 2 * B ^ 2) := by field_simp; ring
    _ ≤ C ^ 2 - 1 := by rwa [div_le_iff₀ (by positivity)]

/-- Klein coordinates increase distances at most twofold. -/
theorem lipschitzWith_klein : LipschitzWith 2 klein := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [dist_eq_norm]
  rcases le_total (dist a b) 1 with h | h
  · refine (norm_klein_sub_le_sinh a b).trans ?_
    have hd := dist_nonneg (x := a) (y := b)
    have h2 := Real.abs_exp_sub_one_le (x := dist a b) (by rwa [abs_of_nonneg hd])
    rw [abs_of_nonneg hd] at h2
    have h2' := (abs_le.1 h2).2
    have h3 := Real.add_one_le_exp (-dist a b)
    rw [sinh_eq, NNReal.coe_ofNat]
    linarith
  · have := norm_sub_le (klein a) (klein b)
    have := norm_klein_lt_one a
    have := norm_klein_lt_one b
    rw [NNReal.coe_ofNat]
    linarith

/-- Klein coordinates determine the point. -/
theorem klein_injective : Function.Injective klein := by
  intro a b h
  have hn := congrArg (fun v => ‖v‖ ^ 2) h
  simp only [norm_klein_sq] at hn
  have hA := toHyperboloid_zero_pos a
  have hB := toHyperboloid_zero_pos b
  have h0 : toHyperboloid a 0 = toHyperboloid b 0 := by
    have e : toHyperboloid a 0 ^ 2 = toHyperboloid b 0 ^ 2 := by
      field_simp at hn
      linarith
    exact (pow_left_inj₀ hA.le hB.le two_ne_zero).1 e
  have key : ∀ i : Fin 3, (klein a) i = (klein b) i := fun i => by rw [h]
  refine toHyperboloid_injective (funext fun i => ?_)
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  simp only [klein, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0] at k0 k1 k2
  fin_cases i
  · exact h0
  · exact (div_left_inj' hB.ne').1 k0
  · exact (div_left_inj' hB.ne').1 k1
  · exact (div_left_inj' hB.ne').1 k2

/-- Every point of the open unit ball is a Klein coordinate. -/
theorem exists_klein_eq {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ < 1) :
    ∃ p : UpperHalfSpace, klein p = v := by
  have hsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [sq_abs]
  have hpos : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  set l := 1 / Real.sqrt (1 - ‖v‖ ^ 2) with hl
  have hl0 : 0 < l := by positivity
  have hl2 : l ^ 2 * (1 - ‖v‖ ^ 2) = 1 := by
    rw [hl, div_pow, one_pow, Real.sq_sqrt hpos.le, one_div, inv_mul_cancel₀ hpos.ne']
  obtain ⟨p, hp⟩ := exists_toHyperboloid_eq (X := ![l, l * v 0, l * v 1, l * v 2])
    (by
      rw [lorentz_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hsq] at hl2
      linarith)
    (by simpa using hl0)
  refine ⟨p, PiLp.ext fun i => ?_⟩
  fin_cases i <;> simp [klein, hp, hl0.ne']

/-- The Klein coordinate of the base point is the centre. -/
theorem klein_basePoint : klein basePoint = 0 := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [klein, toHyperboloid, basePoint_z, basePoint_t]

/-- The first coordinate of a point of the hyperboloid model is the hyperbolic cosine of its
distance from the base point. -/
theorem toHyperboloid_zero_eq (a : UpperHalfSpace) :
    toHyperboloid a 0 = cosh (dist basePoint a) := by
  have h := lorentz_toHyperboloid basePoint a
  rw [lorentz_apply] at h
  simp [toHyperboloid, basePoint_z, basePoint_t] at h
  simp [toHyperboloid]
  linarith

/-- The norm of the Klein coordinate is the hyperbolic tangent of the distance from the base
point. -/
theorem norm_klein_eq_tanh (a : UpperHalfSpace) : ‖klein a‖ = tanh (dist basePoint a) := by
  have hs : 0 ≤ sinh (dist basePoint a) := sinh_nonneg_iff.2 dist_nonneg
  have hc : 0 < cosh (dist basePoint a) := cosh_pos _
  rw [tanh_eq_sinh_div_cosh]
  refine (pow_left_inj₀ (norm_nonneg _) (div_nonneg hs hc.le) two_ne_zero).1 ?_
  rw [norm_klein_sq, toHyperboloid_zero_eq, div_pow, sinh_sq]
  field_simp

/-- A vector orthogonal to itself and to a timelike vector for the Lorentz product is zero. -/
theorem eq_zero_of_lorentz_timelike {w U : Fin 4 → ℝ} (hU : lorentz U U = -1)
    (hwU : lorentz w U = 0) (hw : lorentz w w = 0) : w = 0 := by
  rw [lorentz_apply] at hU hwU hw
  have hcs : (w 1 * U 1 + w 2 * U 2 + w 3 * U 3) ^ 2 ≤
      (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) * (U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2) := by
    nlinarith [sq_nonneg (w 1 * U 2 - w 2 * U 1), sq_nonneg (w 1 * U 3 - w 3 * U 1),
      sq_nonneg (w 2 * U 3 - w 3 * U 2)]
  have e : w 1 * U 1 + w 2 * U 2 + w 3 * U 3 = w 0 * U 0 := by linarith
  have e2 : w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = w 0 ^ 2 := by linarith
  have e3 : U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2 = U 0 ^ 2 - 1 := by linarith
  rw [e, e2, e3] at hcs
  have hw0 : w 0 = 0 := by nlinarith
  rw [hw0] at e2
  funext i
  fin_cases i
  · exact hw0
  · show w 1 = 0
    nlinarith
  · show w 2 = 0
    nlinarith
  · show w 3 = 0
    nlinarith

/-- A point of the hyperboloid whose distances to two others add up to theirs is a positive
combination of them. -/
theorem eq_smul_add_smul_of_lorentz {A B U : Fin 4 → ℝ} {d1 d2 : ℝ} (hd : 0 < d1 + d2)
    (eAA : lorentz A A = -1) (eBB : lorentz B B = -1) (eUU : lorentz U U = -1)
    (eAB : lorentz A B = -cosh (d1 + d2)) (eBA : lorentz B A = -cosh (d1 + d2))
    (eUA : lorentz U A = -cosh d1) (eAU : lorentz A U = -cosh d1)
    (eUB : lorentz U B = -cosh d2) (eBU : lorentz B U = -cosh d2) :
    U = (sinh d2 / sinh (d1 + d2)) • A + (sinh d1 / sinh (d1 + d2)) • B := by
  have hS0 : 0 < sinh (d1 + d2) := sinh_pos_iff.2 hd
  set α := sinh d2 / sinh (d1 + d2) with hα
  set β := sinh d1 / sinh (d1 + d2) with hβ
  have g1 : α + β * cosh (d1 + d2) = cosh d1 := by
    rw [hα, hβ, div_mul_eq_mul_div, ← add_div, div_eq_iff hS0.ne', sinh_add, cosh_add]
    linear_combination (-sinh d2) * cosh_sq_sub_sinh_sq d1
  have g2 : α * cosh (d1 + d2) + β = cosh d2 := by
    rw [hα, hβ, div_mul_eq_mul_div, ← add_div, div_eq_iff hS0.ne', sinh_add, cosh_add]
    linear_combination (-sinh d1) * cosh_sq_sub_sinh_sq d2
  have g3 : α * cosh d1 + β * cosh d2 = 1 := by
    rw [hα, hβ, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hS0.ne', sinh_add]
    ring
  clear_value α β
  set w := U - α • A - β • B with hw
  have wA : lorentz w A = 0 := by
    rw [hw]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      eUA, eAA, eBA]
    linarith
  have wB : lorentz w B = 0 := by
    rw [hw]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      eUB, eBB, eAB]
    linarith
  have wU : lorentz w U = 0 := by
    rw [hw]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      eUU, eAU, eBU]
    linarith
  have ww : lorentz w w = 0 := by
    conv_lhs => arg 2; rw [hw]
    simp only [map_sub, map_smul, smul_eq_mul, wA, wB, wU]
    ring
  have w0 := eq_zero_of_lorentz_timelike eUU wU ww
  rw [hw, sub_sub, sub_eq_zero] at w0
  exact w0

/-- The Klein coordinate of a point between two points lies on their segment. -/
theorem klein_mem_segment_of_between {a b u : UpperHalfSpace} (h : dist a u + dist u b = dist a b) :
    klein u ∈ segment ℝ (klein a) (klein b) := by
  rcases eq_or_ne a b with rfl | hab
  · rw [dist_self] at h
    have : dist a u = 0 := by
      linarith [dist_nonneg (x := a) (y := u), dist_nonneg (x := u) (y := a)]
    rw [← dist_eq_zero.1 this]
    exact left_mem_segment ℝ _ _
  have hd : 0 < dist a u + dist u b := h ▸ dist_pos.2 hab
  have key := eq_smul_add_smul_of_lorentz hd (lorentz_toHyperboloid_self a)
    (lorentz_toHyperboloid_self b) (lorentz_toHyperboloid_self u)
    (by rw [lorentz_toHyperboloid, h])
    (by rw [lorentz_toHyperboloid, h, dist_comm b a])
    (by rw [lorentz_toHyperboloid, dist_comm u a])
    (lorentz_toHyperboloid a u) (lorentz_toHyperboloid u b)
    (by rw [lorentz_toHyperboloid, dist_comm b u])
  have hα : 0 ≤ sinh (dist u b) / sinh (dist a u + dist u b) :=
    div_nonneg (sinh_nonneg_iff.2 dist_nonneg) (sinh_nonneg_iff.2 hd.le)
  have hβ : 0 ≤ sinh (dist a u) / sinh (dist a u + dist u b) :=
    div_nonneg (sinh_nonneg_iff.2 dist_nonneg) (sinh_nonneg_iff.2 hd.le)
  generalize sinh (dist u b) / sinh (dist a u + dist u b) = α at key hα
  generalize sinh (dist a u) / sinh (dist a u + dist u b) = β at key hβ
  unfold klein
  have hA0 := toHyperboloid_zero_pos a
  have hB0 := toHyperboloid_zero_pos b
  have hU0 := toHyperboloid_zero_pos u
  generalize toHyperboloid a = A at *
  generalize toHyperboloid b = B at *
  generalize toHyperboloid u = U at *
  have hUc : ∀ i, U i = α * A i + β * B i := fun i => by
    rw [key]; simp
  refine ⟨α * A 0 / U 0, β * B 0 / U 0, by positivity, by positivity, ?_, PiLp.ext fun i => ?_⟩
  · rw [← add_div, ← hUc 0, div_self hU0.ne']
  · fin_cases i <;>
      (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
       first | rw [hUc 1] | rw [hUc 2] | rw [hUc 3]
       field_simp)

/-- A point on the segment of two Klein coordinates is the coordinate of a point between. -/
theorem exists_between_of_mem_segment {a b : UpperHalfSpace} {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ segment ℝ (klein a) (klein b)) :
    ∃ u, klein u = v ∧ dist a u + dist u b = dist a b := by
  obtain ⟨γ, hγ, h0, h1⟩ := exists_isometry_geodesic a b
  have hd := dist_nonneg (x := a) (y := b)
  have hbet : ∀ t ∈ Icc (0 : ℝ) (dist a b), dist a (γ t) + dist (γ t) b = dist a b := by
    intro t ht
    have e1 : dist a (γ t) = t := by
      conv_lhs => rw [← h0, hγ.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht.1]
    have e2 : dist (γ t) b = dist a b - t := by
      conv_lhs => rw [← h1, hγ.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
      ring
    linarith
  have himg : IsPreconnected (klein '' (γ '' Icc 0 (dist a b))) :=
    ((isPreconnected_Icc.image γ hγ.continuous.continuousOn).image klein
      lipschitzWith_klein.continuous.continuousOn)
  rcases eq_or_ne (klein a) (klein b) with hab | hab
  · rw [← hab, segment_same, mem_singleton_iff] at hv
    exact ⟨a, hv.symm, by rw [dist_self, zero_add]⟩
  -- project on the line through the two coordinates
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hv
  set e := klein b - klein a with he
  have hsub := himg.image (fun x => ⟪e, x⟫) (continuous_const.inner continuous_id).continuousOn
  have hIcc := hsub.Icc_subset
    (mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ (left_mem_Icc.2 hd))))
    (mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ (right_mem_Icc.2 hd))))
  have hee : 0 < ⟪e, e⟫ := by
    rw [real_inner_self_eq_norm_sq, he]
    have : klein b - klein a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    positivity
  have hval : ∀ {p q : ℝ}, p + q = 1 →
      ⟪e, p • klein a + q • klein b⟫ = ⟪e, klein a⟫ + q * ⟪e, e⟫ := by
    intro p q hpq
    have : p • klein a + q • klein b = klein a + q • e := by
      rw [he, smul_sub, show p = 1 - q by linarith, sub_smul, one_smul]
      abel
    rw [this, inner_add_right, real_inner_smul_right]
  obtain ⟨x, ⟨y, ⟨t, ht, rfl⟩, rfl⟩, hx⟩ := @hIcc ⟪e, p • klein a + q • klein b⟫ (by
    rw [hval hpq, h0, h1]
    have h1' := hval (p := 0) (q := 1) (by norm_num)
    rw [zero_smul, zero_add, one_smul, one_mul] at h1'
    constructor <;> nlinarith)
  refine ⟨γ t, ?_, hbet t ht⟩
  obtain ⟨p', q', -, -, hpq', he'⟩ := klein_mem_segment_of_between (hbet t ht)
  simp only at hx
  rw [← he', hval hpq', hval hpq, add_right_inj] at hx
  have hqq : q' = q := mul_right_cancel₀ hee.ne' hx
  rw [← he', hqq, show p' = p by linarith]

/-- A segment of Klein coordinates from a set to its complement crosses the coordinate image of
its frontier. -/
theorem exists_frontier_klein_mem_segment {P : Set UpperHalfSpace} {a b : UpperHalfSpace}
    (ha : a ∈ P) (hb : b ∉ P) :
    ∃ f ∈ frontier P, klein f ∈ segment ℝ (klein a) (klein b) := by
  obtain ⟨γ, hγ, h0, h1⟩ := exists_isometry_geodesic a b
  have hd := dist_nonneg (x := a) (y := b)
  have hpre : IsPreconnected (γ '' Icc 0 (dist a b)) :=
    isPreconnected_Icc.image γ hγ.continuous.continuousOn
  obtain ⟨f, ⟨t, ht, rfl⟩, hf⟩ : ∃ f ∈ γ '' Icc 0 (dist a b), f ∈ frontier P := by
    by_contra hcon
    push Not at hcon
    have hcover : γ '' Icc 0 (dist a b) ⊆ interior P ∪ (closure P)ᶜ := fun x hx => by
      by_contra hxn
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hxn
      exact hcon x hx ⟨hxn.2, hxn.1⟩
    have hdisj : Disjoint (interior P) (closure P)ᶜ :=
      disjoint_compl_right.mono_left (interior_subset.trans subset_closure)
    rcases hpre.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl hdisj hcover
      with h | h
    · exact hb (interior_subset (h ⟨_, right_mem_Icc.2 hd, h1⟩))
    · exact h ⟨_, left_mem_Icc.2 hd, h0⟩ (subset_closure ha)
  refine ⟨γ t, hf, klein_mem_segment_of_between ?_⟩
  conv_lhs => rw [← h0, ← h1]
  rw [hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [ht.1]),
    abs_of_nonpos (by linarith [ht.2])]
  ring

/-- An isometry carries a given point to the base point. -/
theorem exists_isometryEquiv_basePoint (x : UpperHalfSpace) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, g x = basePoint := by
  refine ⟨moebius (affineMatrix ((-Real.log x.t : ℝ) : ℂ)
    (-(Complex.exp ((-Real.log x.t : ℝ) : ℂ) * x.z))), ?_⟩
  rw [moebius_apply]
  refine UpperHalfSpace.ext ?_ ?_
  · rw [affineMatrix_smul_z, basePoint_z, add_neg_cancel]
  · rw [affineMatrix_smul_t, basePoint_t, Complex.ofReal_re, Real.exp_neg,
      Real.exp_log x.t_pos, inv_mul_cancel₀ x.t_pos.ne']

end LowDimensionalTopology
