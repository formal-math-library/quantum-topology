/-
The weight of the adapt step of a tube along a band.
-/
import Canon.Lemmas.Skein.CoreTube

/-!
# The weight of the adapt step

A tube along the core of a band is adapted to a coordinate ball by changing it over a window of
the axis.  The change is cut off by the weight `Skein.KCF.tubeWeight ρ`: a function of period
the first basis vector, equal to `1` over the window `cos (2π (x - 1/2)) ≥ -2/5` near the axis
and to `0` where `cos (2π (x - 1/2)) ≤ -1/2` or away from the axis.

## Main definitions and statements

* `Skein.KCF.windowWeight`, `Skein.KCF.tubeWeight`: the weights.
* `Skein.KCF.contDiff_tubeWeight`, `Skein.KCF.tubeWeight_add_single`,
  `Skein.KCF.tubeWeight_mem_Icc`, `Skein.KCF.tubeWeight_eq_one`,
  `Skein.KCF.tsupport_tubeWeight_subset`, `Skein.KCF.neg_half_lt_cos_of_tubeWeight_ne_zero`:
  the weight is smooth, periodic, with values in `[0, 1]`, equal to `1` over the window near the
  axis, and its support lies over the larger window near the axis.
* `Skein.KCF.neg_two_fifths_lt_cos`, `Skein.KCF.exists_int_abs_le_of_neg_half_le_cos`,
  `Skein.KCF.exists_int_abs_lt_of_neg_half_lt_cos`, `Skein.KCF.abs_lt_of_neg_half_lt_cos`: the
  two windows of the cosine, `|x - 1/2| ≤ 5/16` inside the first and the second inside
  `|x - 1/2 - k| ≤ 1/3`.
* `Skein.KCF.inner_cross_fderiv_frame`: the frame of the strip
  `(x, u) ↦ (8 (x - a), 8 u, h (8 (x - a)))` with the third basis vector is positively oriented.
-/

open scoped ContDiff InnerProductSpace

noncomputable section

namespace Skein.KCF

open Skein.CoreTube

/-- A smooth function of period `1` with values in `[0, 1]`, equal to `1` where
`cos (2π (x - 1/2)) ≥ -2/5` and to `0` where `cos (2π (x - 1/2)) ≤ -1/2`. -/
def windowWeight (x : ℝ) : ℝ :=
  Real.smoothTransition (10 * Real.cos (2 * Real.pi * (x - 1 / 2)) + 5)

/-- The weight of the adapt step: the window weight of the first coordinate times cutoffs of the
two others, equal to `1` for absolute value at most `ρ` and to `0` from `2 ρ` on. -/
def tubeWeight (ρ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  windowWeight (q 0) * cutoff (2 * ρ) (q 1) * cutoff (2 * ρ) (q 2)

/-- The weight of the adapt step is smooth. -/
theorem contDiff_tubeWeight (ρ : ℝ) : ContDiff ℝ ∞ (tubeWeight ρ) := by
  have h : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hw : ContDiff ℝ ∞ windowWeight := by
    unfold windowWeight
    exact Real.smoothTransition.contDiff.comp (by fun_prop)
  unfold tubeWeight
  exact ((hw.comp (h 0)).mul ((contDiff_cutoff (2 * ρ)).comp (h 1))).mul
    ((contDiff_cutoff (2 * ρ)).comp (h 2))

/-- The weight of the adapt step has the first basis vector as a period. -/
theorem tubeWeight_add_single (ρ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    tubeWeight ρ (q + EuclideanSpace.single 0 1) = tubeWeight ρ q := by
  have h0 : (q + EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = q 0 + 1 := by simp
  have h1 : (q + EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = q 1 := by simp
  have h2 : (q + EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = q 2 := by simp
  unfold tubeWeight windowWeight
  rw [h0, h1, h2, show 2 * Real.pi * (q 0 + 1 - 1 / 2) = 2 * Real.pi * (q 0 - 1 / 2) + 2 * Real.pi
    by ring, Real.cos_add_two_pi]

/-- The weight of the adapt step has values in `[0, 1]`. -/
theorem tubeWeight_mem_Icc (ρ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ tubeWeight ρ q ∧ tubeWeight ρ q ≤ 1 := by
  unfold tubeWeight windowWeight cutoff
  have a0 := Real.smoothTransition.nonneg (10 * Real.cos (2 * Real.pi * (q 0 - 1 / 2)) + 5)
  have a1 := Real.smoothTransition.le_one (10 * Real.cos (2 * Real.pi * (q 0 - 1 / 2)) + 5)
  have b0 := Real.smoothTransition.nonneg (2 - 4 * (q 1 / (2 * ρ)) ^ 2)
  have b1 := Real.smoothTransition.le_one (2 - 4 * (q 1 / (2 * ρ)) ^ 2)
  have c0 := Real.smoothTransition.nonneg (2 - 4 * (q 2 / (2 * ρ)) ^ 2)
  have c1 := Real.smoothTransition.le_one (2 - 4 * (q 2 / (2 * ρ)) ^ 2)
  refine ⟨mul_nonneg (mul_nonneg a0 b0) c0, ?_⟩
  calc _ ≤ (1 : ℝ) * 1 * 1 :=
        mul_le_mul (mul_le_mul a1 b1 b0 zero_le_one) c1 c0 (by norm_num)
    _ = 1 := by norm_num

/-- The cutoff at `2 ρ` is `1` up to `ρ`. -/
theorem cutoff_two_mul_eq_one {ρ t : ℝ} (hρ : 0 < ρ) (ht : |t| ≤ ρ) : cutoff (2 * ρ) t = 1 := by
  unfold cutoff
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : (t / (2 * ρ)) ^ 2 ≤ 1 / 4 := by
    rw [div_pow, div_le_iff₀ (by positivity), ← sq_abs t]
    nlinarith [abs_nonneg t]
  linarith

/-- The weight of the adapt step is `1` over the window `cos (2π (x - 1/2)) ≥ -2/5`, at the
points whose two other coordinates are at most `ρ` in absolute value. -/
theorem tubeWeight_eq_one {ρ : ℝ} (hρ : 0 < ρ) {q : EuclideanSpace ℝ (Fin 3)}
    (h0 : -(2 / 5) ≤ Real.cos (2 * Real.pi * (q 0 - 1 / 2))) (h1 : |q 1| ≤ ρ) (h2 : |q 2| ≤ ρ) :
    tubeWeight ρ q = 1 := by
  unfold tubeWeight windowWeight
  rw [Real.smoothTransition.one_of_one_le (by linarith), cutoff_two_mul_eq_one hρ h1,
    cutoff_two_mul_eq_one hρ h2]
  norm_num

/-- Where the weight of the adapt step does not vanish, the cosine of the first coordinate is
above `-1/2`. -/
theorem neg_half_lt_cos_of_tubeWeight_ne_zero {ρ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (h : tubeWeight ρ q ≠ 0) : -(1 / 2) < Real.cos (2 * Real.pi * (q 0 - 1 / 2)) := by
  by_contra hcon
  refine h ?_
  unfold tubeWeight windowWeight
  rw [Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.1 hcon]), zero_mul, zero_mul]

/-- The closure of the support of the weight of the adapt step lies over the window
`cos (2π (x - 1/2)) ≥ -1/2`, in the box where the two other coordinates are at most `2 ρ` in
absolute value. -/
theorem tsupport_tubeWeight_subset {ρ : ℝ} (hρ : 0 < ρ) :
    tsupport (tubeWeight ρ) ⊆ {q : EuclideanSpace ℝ (Fin 3) |
      -(1 / 2) ≤ Real.cos (2 * Real.pi * (q 0 - 1 / 2)) ∧ |q 1| ≤ 2 * ρ ∧ |q 2| ≤ 2 * ρ} := by
  have h : ∀ j : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  have hclosed : IsClosed {q : EuclideanSpace ℝ (Fin 3) |
      -(1 / 2) ≤ Real.cos (2 * Real.pi * (q 0 - 1 / 2)) ∧ |q 1| ≤ 2 * ρ ∧ |q 2| ≤ 2 * ρ} := by
    have hcos : Continuous fun q : EuclideanSpace ℝ (Fin 3) =>
        Real.cos (2 * Real.pi * (q 0 - 1 / 2)) :=
      Real.continuous_cos.comp (continuous_const.mul ((h 0).sub continuous_const))
    exact (isClosed_le continuous_const hcos).inter
      ((isClosed_le (h 1).abs continuous_const).inter (isClosed_le (h 2).abs continuous_const))
  refine closure_minimal (fun q hq => ?_) hclosed
  have hq' : tubeWeight ρ q ≠ 0 := hq
  refine ⟨(neg_half_lt_cos_of_tubeWeight_ne_zero hq').le, ?_, ?_⟩
  · by_contra hcon
    refine hq' ?_
    unfold tubeWeight
    rw [cutoff_eq_zero (by positivity) (not_le.1 hcon).le, mul_zero, zero_mul]
  · by_contra hcon
    refine hq' ?_
    unfold tubeWeight
    rw [cutoff_eq_zero (by positivity) (not_le.1 hcon).le, mul_zero]

/-- On the window `|x - 1/2| ≤ 5/16` the cosine is above `-2/5` (`sin (π / 8) < 2/5`). -/
theorem neg_two_fifths_lt_cos {x : ℝ} (hx : |x - 1 / 2| ≤ 5 / 16) :
    -(2 / 5) < Real.cos (2 * Real.pi * (x - 1 / 2)) := by
  have hpi := Real.pi_pos
  have hpi' := Real.pi_lt_d2
  have h1 : Real.cos (2 * Real.pi * (x - 1 / 2)) = Real.cos (2 * Real.pi * |x - 1 / 2|) := by
    rw [← Real.cos_abs (2 * Real.pi * (x - 1 / 2)), abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have h2 : Real.cos (Real.pi / 8 + Real.pi / 2) ≤ Real.cos (2 * Real.pi * |x - 1 / 2|) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by nlinarith)
  have h3 : Real.sin (Real.pi / 8) < Real.pi / 8 := Real.sin_lt (by positivity)
  rw [Real.cos_add_pi_div_two] at h2
  rw [h1]
  linarith

/-- The cosine of `2π y` is the cosine of `2π` times the distance of `y` to the nearest
integer. -/
theorem cos_two_pi_mul_eq_cos_abs_sub_round (y : ℝ) :
    Real.cos (2 * Real.pi * y) = Real.cos (2 * Real.pi * |y - round y|) := by
  have h1 : Real.cos (2 * Real.pi * |y - round y|) = Real.cos (2 * Real.pi * (y - round y)) := by
    rw [← Real.cos_abs (2 * Real.pi * (y - round y)), abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [h1, show 2 * Real.pi * (y - round y) = 2 * Real.pi * y - round y * (2 * Real.pi) by ring,
    Real.cos_sub_int_mul_two_pi]

/-- The cosine of `2π d` is at most `-1/2` for `1/3 ≤ d ≤ 1/2`. -/
theorem cos_two_pi_mul_le_neg_half {d : ℝ} (h1 : 1 / 3 ≤ d) (h2 : d ≤ 1 / 2) :
    Real.cos (2 * Real.pi * d) ≤ -(1 / 2) := by
  have hpi := Real.pi_pos
  have h3 : Real.cos (2 * Real.pi * d) ≤ Real.cos (Real.pi - Real.pi / 3) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by nlinarith) (by nlinarith)
  rw [Real.cos_pi_sub, Real.cos_pi_div_three] at h3
  linarith

/-- The cosine of `2π d` is below `-1/2` for `1/3 < d ≤ 1/2`. -/
theorem cos_two_pi_mul_lt_neg_half {d : ℝ} (h1 : 1 / 3 < d) (h2 : d ≤ 1 / 2) :
    Real.cos (2 * Real.pi * d) < -(1 / 2) := by
  have hpi := Real.pi_pos
  have h3 : Real.cos (2 * Real.pi * d) < Real.cos (Real.pi - Real.pi / 3) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by nlinarith) (by nlinarith)
  rw [Real.cos_pi_sub, Real.cos_pi_div_three] at h3
  linarith

/-- A point of the window `cos (2π (x - 1/2)) ≥ -1/2` lies within `1/3` of a point of
`1/2 + ℤ`. -/
theorem exists_int_abs_le_of_neg_half_le_cos {x : ℝ}
    (h : -(1 / 2) ≤ Real.cos (2 * Real.pi * (x - 1 / 2))) : ∃ k : ℤ, |x - 1 / 2 - k| ≤ 1 / 3 := by
  refine ⟨round (x - 1 / 2), ?_⟩
  by_contra hcon
  rw [cos_two_pi_mul_eq_cos_abs_sub_round] at h
  exact absurd h (not_le.2 (cos_two_pi_mul_lt_neg_half (not_le.1 hcon) (abs_sub_round _)))

/-- A point where `cos (2π (x - 1/2)) > -1/2` lies at distance less than `1/3` from a point of
`1/2 + ℤ`. -/
theorem exists_int_abs_lt_of_neg_half_lt_cos {x : ℝ}
    (h : -(1 / 2) < Real.cos (2 * Real.pi * (x - 1 / 2))) : ∃ k : ℤ, |x - 1 / 2 - k| < 1 / 3 := by
  refine ⟨round (x - 1 / 2), ?_⟩
  by_contra hcon
  rw [cos_two_pi_mul_eq_cos_abs_sub_round] at h
  exact absurd h (not_lt.2 (cos_two_pi_mul_le_neg_half (not_lt.1 hcon) (abs_sub_round _)))

/-- A point of the unit interval where `cos (2π (x - 1/2)) > -1/2` lies at distance less than
`1/3` from `1/2`. -/
theorem abs_lt_of_neg_half_lt_cos {x : ℝ} (hx : |x - 1 / 2| ≤ 1 / 2)
    (h : -(1 / 2) < Real.cos (2 * Real.pi * (x - 1 / 2))) : |x - 1 / 2| < 1 / 3 := by
  by_contra hcon
  have h1 : Real.cos (2 * Real.pi * (x - 1 / 2)) = Real.cos (2 * Real.pi * |x - 1 / 2|) := by
    rw [← Real.cos_abs (2 * Real.pi * (x - 1 / 2)), abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [h1] at h
  exact absurd h (not_lt.2 (cos_two_pi_mul_le_neg_half (not_lt.1 hcon) hx))

/-- The frame of the strip `(x, u) ↦ (8 (x - a), 8 u, h (8 (x - a)))` and the third basis vector
are positively oriented: the triple product is `64`. -/
theorem inner_cross_fderiv_frame {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (a s : ℝ) :
    ⟪Knot.cross
      (fderiv ℝ (fun p : ℝ × ℝ =>
        (!₂[8 * (p.1 - a), 8 * p.2, h (8 * (p.1 - a))] : EuclideanSpace ℝ (Fin 3))) (s, 0) (1, 0))
      (fderiv ℝ (fun p : ℝ × ℝ =>
        (!₂[8 * (p.1 - a), 8 * p.2, h (8 * (p.1 - a))] : EuclideanSpace ℝ (Fin 3))) (s, 0) (0, 1)),
      (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 64 := by
  set F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    !₂[8 * (p.1 - a), 8 * p.2, h (8 * (p.1 - a))] with hF
  have hFd : DifferentiableAt ℝ F (s, 0) := by
    have hc : ContDiff ℝ ∞ F := by
      rw [contDiff_euclidean]
      intro i
      have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ => 8 * (p.1 - a) := by fun_prop
      fin_cases i
      · exact hx
      · exact (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => 8 * p.2)
      · exact hh.comp hx
    exact hc.differentiable (by simp) _
  have hcoord : ∀ (v : ℝ × ℝ) (k : Fin 3),
      fderiv ℝ F (s, 0) v k = fderiv ℝ (fun q => F q k) (s, 0) v := by
    intro v k
    have h1 := ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp (s, 0)
      hFd.hasFDerivAt).fderiv
    have e : (fun q => F q k) = (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∘ F :=
      rfl
    rw [e, h1]
    rfl
  have h0 : HasFDerivAt (fun q : ℝ × ℝ => F q 0)
      ((8 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, 0) := by
    have : HasFDerivAt (fun q : ℝ × ℝ => 8 * (q.1 - a))
        ((8 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, 0) :=
      (hasFDerivAt_fst.sub_const a).const_mul 8
    simpa [hF] using this
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => F q 1)
      ((8 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, 0) := by
    have : HasFDerivAt (fun q : ℝ × ℝ => 8 * q.2)
        ((8 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, 0) :=
      hasFDerivAt_snd.const_mul 8
    simpa [hF] using this
  have e10 : fderiv ℝ F (s, 0) (1, 0) 0 = 8 := by
    rw [hcoord, h0.fderiv]
    simp
  have e11 : fderiv ℝ F (s, 0) (1, 0) 1 = 0 := by
    rw [hcoord, h1.fderiv]
    simp
  have e20 : fderiv ℝ F (s, 0) (0, 1) 0 = 0 := by
    rw [hcoord, h0.fderiv]
    simp
  have e21 : fderiv ℝ F (s, 0) (0, 1) 1 = 8 := by
    rw [hcoord, h1.fderiv]
    simp
  rw [Knot.inner_eq_three]
  simp only [Knot.cross, PiLp.single_apply, e10, e11, e20, e21]
  simp
  norm_num
