/-
The disk mapped onto the disk with a slit.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Bigon
import Canon.Lemmas.Published5.SectorPolygons

/-!
# The disk with a slit

With the coordinate `E` of the strip that is `0` at the upper end and infinite at the lower one, the
map `(a + b E ^ 2 - E) / (a + b E ^ 2 + E)` sends the strip to the unit disk without a segment of
the real line that ends at `1`.  The right edge runs forth and back on the segment and the left edge
once around the circle.

## Main definitions

* `Published5.SlitDisk.slitMap α β`: this map of the disk for `a = e ^ α` and `b = e ^ β`.
* `Published5.SlitDisk.circlePoint y`: the values on the left edge.
-/

open Complex Metric Set Filter
open HeegaardFloer hiding stripPoint
open FloerAnalysis FloerAnalysis.StripPath
open scoped Topology ComplexConjugate Real

noncomputable section

namespace Published5

namespace SlitDisk

variable {a b : ℝ}

/-- The map of the half disk onto the disk with a slit. -/
def slitFun (a b : ℝ) (w : ℂ) : ℂ :=
  (a * (1 + w) ^ 2 + b * (1 - w) ^ 2 - (1 + w) * (1 - w)) /
    (a * (1 + w) ^ 2 + b * (1 - w) ^ 2 + (1 + w) * (1 - w))

/-- The real part that decides about the modulus. -/
theorem re_mul_conj (a b : ℝ) (w : ℂ) :
    ((a * (1 + w) ^ 2 + b * (1 - w) ^ 2) * conj ((1 + w) * (1 - w))).re =
      (a * normSq (1 + w) + b * normSq (1 - w)) * (1 - normSq w) := by
  simp only [normSq_apply, sq, map_mul, map_add, map_sub, map_one, mul_re, mul_im, add_re, add_im,
    sub_re, sub_im, ofReal_re, ofReal_im, conj_re, conj_im, one_re, one_im]
  ring

/-- On the closed disk the denominator has no zero. -/
theorem slitFun_denom_ne_zero (ha : 0 < a) (hb : 0 < b) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (a * (1 + w) ^ 2 + b * (1 - w) ^ 2 + (1 + w) * (1 - w) : ℂ) ≠ 0 := by
  intro h
  have h0 : (1 + w) * (1 - w) ≠ 0 := by
    intro h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · have : 1 - w = 2 := by linear_combination -h2
      rw [h2, this] at h
      have : (b : ℂ) = 0 := by linear_combination h / 4
      exact hb.ne' (by exact_mod_cast this)
    · have : 1 + w = 2 := by linear_combination -h2
      rw [h2, this] at h
      have : (a : ℂ) = 0 := by linear_combination h / 4
      exact ha.ne' (by exact_mod_cast this)
  have h1 := re_mul_conj a b w
  have h2 : (a * (1 + w) ^ 2 + b * (1 - w) ^ 2 : ℂ) = -((1 + w) * (1 - w)) := by
    linear_combination h
  rw [h2, neg_mul, mul_conj, neg_re, ofReal_re] at h1
  have h3 := normSq_pos.2 h0
  have h4 : normSq w ≤ 1 := by
    rw [normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hw
  have h5 : 0 ≤ (a * normSq (1 + w) + b * normSq (1 - w)) * (1 - normSq w) :=
    mul_nonneg (add_nonneg (mul_nonneg ha.le (normSq_nonneg _))
      (mul_nonneg hb.le (normSq_nonneg _))) (by linarith)
  linarith

/-- The holomorphic map of the disk onto the disk with a slit. -/
theorem diffContOnCl_slitFun (ha : 0 < a) (hb : 0 < b) :
    DiffContOnCl ℂ (fun z => slitFun a b (bigonMap z)) (ball 0 1) := by
  have h0 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖bigonMap z‖ ≤ 1 := fun z hz =>
    (Orientation.bigonMap_mem_upperHalfDisc (mem_closedBall_zero_iff.1 hz)).1
  unfold slitFun
  refine ⟨?_, ?_⟩
  · have h1 := differentiableOn_bigonMap
    exact DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz =>
      slitFun_denom_ne_zero ha hb (h0 z (ball_subset_closedBall hz))
  · rw [closure_ball _ one_ne_zero]
    have h1 := continuousOn_bigonMap
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz =>
      slitFun_denom_ne_zero ha hb (h0 z hz)

/-- The disk with a slit as a map of the closed disk. -/
def slitMap (α β : ℝ) : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => slitFun (Real.exp α) (Real.exp β) (bigonMap z),
    continuousOn_iff_continuous_domRestrict.1
      (diffContOnCl_slitFun (Real.exp_pos α) (Real.exp_pos β)).continuousOn_ball⟩

/-- The coordinate `e^(-π (t + i (1 - s)) / 2)` of the strip. -/
def stripExp (t : ℝ) (s : unitInterval) : ℂ :=
  Complex.exp (-(π / 2) * (t + I * (1 - (s : ℝ))))

/-- The half disk on the strip. -/
theorem stripArc_bigonDisk (t : ℝ) (s : unitInterval) :
    stripArc bigonDisk t s = (1 - stripExp t s) / (1 + stripExp t s) ∧ 1 + stripExp t s ≠ 0 := by
  have hp : (((s : ℝ), t) : ℝ × ℝ) ∈ HeegaardFloer.strip := ⟨s.2, mem_univ _⟩
  refine ⟨?_, Orientation.one_add_halfExp_ne_zero hp⟩
  have h1 := congrFun (Orientation.bigonMap_stripPoint hp) 0
  rw [diskExtension_stripPoint_eq] at h1
  exact h1

/-- The values on the strip. -/
theorem stripArc_slitMap (α β t : ℝ) (s : unitInterval) : stripArc (slitMap α β) t s =
    (Real.exp α + Real.exp β * stripExp t s ^ 2 - stripExp t s) /
      (Real.exp α + Real.exp β * stripExp t s ^ 2 + stripExp t s) := by
  obtain ⟨h1, h2⟩ := stripArc_bigonDisk t s
  have h3 : stripArc (slitMap α β) t s =
      slitFun (Real.exp α) (Real.exp β) (stripArc bigonDisk t s) := rfl
  rw [h3, h1, slitFun]
  set E := stripExp t s
  have e1 : 1 + (1 - E) / (1 + E) = 2 / (1 + E) := by field_simp; ring
  have e2 : 1 - (1 - E) / (1 + E) = 2 * E / (1 + E) := by field_simp; ring
  rw [e1, e2]
  have e3 : ∀ σ : ℂ, Real.exp α * (2 / (1 + E)) ^ 2 + Real.exp β * (2 * E / (1 + E)) ^ 2 +
      σ * (2 / (1 + E) * (2 * E / (1 + E))) =
        (4 / (1 + E) ^ 2) * (Real.exp α + Real.exp β * E ^ 2 + σ * E) := fun σ => by
    field_simp
    ring
  have e4 := e3 1
  have e5 := e3 (-1)
  rw [one_mul, one_mul] at e4
  rw [neg_one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at e5
  rw [e4, e5, mul_div_mul_left]
  exact div_ne_zero (by norm_num) (pow_ne_zero 2 h2)

/-- The ends of the strip are sent to `1`. -/
theorem slitMap_ends (α β : ℝ) : slitMap α β bottomPoint = 1 ∧ slitMap α β topPoint = 1 := by
  have ha : (Real.exp α : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos α).ne'
  have hb : (Real.exp β : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos β).ne'
  constructor
  · change slitFun _ _ (bigonMap (-I)) = 1
    rw [bigonMap_neg_I, slitFun]
    field_simp
    norm_num
  · change slitFun _ _ (bigonMap I) = 1
    rw [bigonMap_I, slitFun]
    field_simp
    norm_num

/-- Translations of the strip move the slit and change its length. -/
theorem translate_slitMap (τ α β : ℝ) :
    translate τ (slitMap α β) = slitMap (α + π * τ / 2) (β - π * τ / 2) := by
  refine ContinuousMap.ext fun z => ?_
  rcases eq_or_mem_range z with rfl | rfl | ⟨⟨t, s⟩, rfl⟩
  · rw [(translate_bottom_top τ _).1, (slitMap_ends _ _).1, (slitMap_ends _ _).1]
  · rw [(translate_bottom_top τ _).2, (slitMap_ends _ _).2, (slitMap_ends _ _).2]
  · have h1 := DFunLike.congr_fun (stripArc_translate τ t (slitMap α β)) s
    have h2 : stripExp (t + τ) s * Real.exp (π * τ / 2) = stripExp t s := by
      rw [stripExp, stripExp, ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h3 : (Real.exp (π * τ / 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    refine h1.trans ((stripArc_slitMap α β (t + τ) s).trans ?_)
    refine Eq.trans ?_ (stripArc_slitMap (α + π * τ / 2) (β - π * τ / 2) t s).symm
    rw [← h2, Real.exp_add, Real.exp_sub]
    generalize stripExp (t + τ) s = E
    push_cast at h3 ⊢
    generalize Complex.exp (π * τ / 2) = l at h3 ⊢
    have e : ∀ σ : ℂ, Complex.exp α * l + Complex.exp β / l * (E * l) ^ 2 + σ * (E * l) =
        l * (Complex.exp α + Complex.exp β * E ^ 2 + σ * E) := fun σ => by
      field_simp
    have e1 := e 1
    have e2 := e (-1)
    rw [one_mul, one_mul] at e1
    rw [neg_one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at e2
    rw [e1, e2, mul_div_mul_left _ _ h3]

/-- The point of the unit circle on the line through `1` of the slope `-y`. -/
def circlePoint (y : ℝ) : ℂ :=
  (y + I) / (y - I)

/-- The left edge runs once around the circle. -/
theorem stripArc_slitMap_zero (α β t : ℝ) : stripArc (slitMap α β) t 0 =
    circlePoint (Real.exp (α + π * t / 2) - Real.exp (β - π * t / 2)) := by
  have h := DFunLike.congr_fun (stripArc_translate t 0 (slitMap α β)) 0
  rw [zero_add, translate_slitMap] at h
  rw [← h, stripArc_slitMap]
  have h1 : stripExp 0 0 = -I := by
    rw [stripExp, show -(π / 2 : ℂ) * ((0 : ℝ) + I * (1 - ((0 : unitInterval) : ℝ))) =
      -(π / 2 * I) by simp, Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]
  rw [h1, circlePoint]
  push_cast
  congr 1 <;> ring_nf <;> simp <;> ring

/-- The right edge runs forth and back on the slit. -/
theorem stripArc_slitMap_one (α β t : ℝ) : stripArc (slitMap α β) t 1 =
    ((Real.exp (α + π * t / 2) + Real.exp (β - π * t / 2) - 1) /
      (Real.exp (α + π * t / 2) + Real.exp (β - π * t / 2) + 1) : ℝ) := by
  have h := DFunLike.congr_fun (stripArc_translate t 0 (slitMap α β)) 1
  rw [zero_add, translate_slitMap] at h
  rw [← h, stripArc_slitMap]
  have h1 : stripExp 0 1 = 1 := by simp [stripExp]
  rw [h1]
  push_cast
  ring

end SlitDisk

end Published5
