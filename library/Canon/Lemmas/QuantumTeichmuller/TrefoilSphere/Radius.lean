/-
The radial coordinate of the folded prism and the ellipses of the map to the sphere.
-/
import Canon.Lemmas.QuantumTeichmuller.TrefoilSphere.FoldMap
import Mathlib.Topology.Order.IntermediateValue

/-!
# The radial coordinate

Along a ray from the centre of the triangle the radial coordinate increases, and for each radius
the values of the second coordinate lie on an ellipse; the ellipses are disjoint and, with the
segment at radius one, fill the disc.
-/

noncomputable section

namespace QuantumTeichmuller.TrefoilSphere

/-- The radial coordinate increases along rays from the centre. -/
theorem rad_std_lt {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : rad (std a t) < rad (std b t) := by
  have hT : 0 ≤ t * (1 - t) ∧ t * (1 - t) ≤ 1 / 4 :=
    ⟨mul_nonneg ht0 (by linarith), by nlinarith [sq_nonneg (t - 1 / 2)]⟩
  set S := a ^ 2 + a * b + b ^ 2 with hS
  have hS1 : S ≤ (3 / 2) * (a + b) := by nlinarith [mul_nonneg ha (ha.trans hab.le)]
  have hS2 : S < (3 / 2) * (a + b) := by
    rw [hS]; nlinarith [mul_nonneg ha (sub_nonneg.2 hb)]
  have hpos : 0 < 3 * (a + b) - 2 * S - 9 * (t * (1 - t)) * (a + b - S) := by
    have : 0 ≤ S := by rw [hS]; nlinarith [mul_nonneg ha (ha.trans hab.le)]
    have : 0 < a + b := by linarith
    nlinarith [mul_nonneg hT.1 (sub_nonneg.2 hT.2)]
  have e : rad (std b t) - rad (std a t) =
      (b - a) * (3 * (a + b) - 2 * S - 9 * (t * (1 - t)) * (a + b - S)) := by
    simp only [rad, std, Matrix.cons_val, hS]; ring
  nlinarith [mul_pos (sub_pos.2 hab) hpos]

theorem rad_std_inj {a b t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h : rad (std a t) = rad (std b t)) : a = b := by
  rcases lt_trichotomy a b with hl | hl | hl
  · exact absurd h (rad_std_lt ha hl hb' ht0 ht1).ne
  · exact hl
  · exact absurd h (rad_std_lt hb hl ha' ht0 ht1).ne'

theorem rad_std_zero (t : ℝ) : rad (std 0 t) = 0 := by simp [rad, std]; norm_num

theorem rad_std_one (t : ℝ) : rad (std 1 t) = 1 := by simp [rad, std]

/-- Every radial coordinate occurs on every ray. -/
theorem exists_rad_std_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (t : ℝ) :
    ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ rad (std a t) = r := by
  have hc : Continuous fun a => rad (std a t) := by simp only [rad, std, Matrix.cons_val]; fun_prop
  obtain ⟨a, ha, h⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show r ∈ Set.Icc (rad (std 0 t)) (rad (std 1 t))
        by rw [rad_std_zero, rad_std_one]; exact ⟨hr0, hr1⟩)
  exact ⟨a, ha.1, ha.2, h⟩

theorem std_mem {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    std a t ∈ stdSimplex ℝ (Fin 3) := by
  refine ⟨fun i => ?_, by simp [Fin.sum_univ_three, std]; ring⟩
  have := mul_nonneg ha ht0
  have := mul_nonneg ha (sub_nonneg.2 ht1)
  fin_cases i <;> simp [std] <;> linarith

/-- The point of the ellipse of radial coordinate `r` at a unit `u`, with product `P`. -/
def ellipse (r : ℝ) (P u : ℂ) : ℂ :=
  (1 - 3 / 4 * r : ℝ) * u + (r / 4 : ℝ) * (P * (starRingEnd ℂ) u)

theorem conj_turn (t : ℝ) : (starRingEnd ℂ) (turn t) = turn (-t) := by
  rw [turn, turn, ← Complex.exp_conj]
  simp [map_ofNat]

theorem ellipse_turn (r θ a : ℝ) :
    ellipse r (turn θ) (turn a) = turn (θ / 2) *
      ((1 - r / 2 : ℝ) * (Real.cos (2 * Real.pi * (a - θ / 2)) : ℝ) +
        (1 - r : ℝ) * (Real.sin (2 * Real.pi * (a - θ / 2)) : ℝ) * Complex.I) := by
  have e1 : turn a = turn (θ / 2) * turn (a - θ / 2) := by rw [← turn_add]; ring_nf
  have e2 : turn θ * turn (-a) = turn (θ / 2) * turn (-(a - θ / 2)) := by
    rw [← turn_add, ← turn_add]; ring_nf
  rw [ellipse, conj_turn, e2, e1, ← conj_turn]
  have hd : turn (a - θ / 2) = (Real.cos (2 * Real.pi * (a - θ / 2)) : ℂ) +
      (Real.sin (2 * Real.pi * (a - θ / 2)) : ℂ) * Complex.I :=
    Complex.ext (by simp [turn_re, -Complex.ofReal_cos, -Complex.ofReal_sin])
      (by simp [turn_im, -Complex.ofReal_cos, -Complex.ofReal_sin])
  rw [hd]
  simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- The ellipses of two radii do not meet, and each is traversed once below radius one. -/
theorem ellipse_inj {r r' θ a a' : ℝ} (hr1 : r ≤ 1) (hr1' : r' ≤ 1)
    (h : ellipse r (turn θ) (turn a) = ellipse r' (turn θ) (turn a')) :
    r = r' ∧ (r < 1 → turn a = turn a') ∧ (r = 1 → turn a' = turn a ∨ turn a' = turn (θ - a)) := by
  rw [ellipse_turn, ellipse_turn, mul_right_inj' (turn_ne_zero _)] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
  simp only [zero_mul, mul_zero, mul_one, sub_zero, zero_add, add_zero] at hre him
  set c := Real.cos (2 * Real.pi * (a - θ / 2))
  set s := Real.sin (2 * Real.pi * (a - θ / 2))
  set c' := Real.cos (2 * Real.pi * (a' - θ / 2))
  set s' := Real.sin (2 * Real.pi * (a' - θ / 2))
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hcs' : c' ^ 2 + s' ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have key : ∀ (A B A' B' c s c' s' : ℝ), c ^ 2 + s ^ 2 = 1 → c' ^ 2 + s' ^ 2 = 1 →
      A * c = A' * c' → B * s = B' * s' → 0 ≤ A' → A' < A → 0 ≤ B' → B' < B → False := by
    intro A B A' B' c s c' s' h1 h2 hA hB a0 aa b0 bb
    have e1 : A ^ 2 * c ^ 2 = A' ^ 2 * c' ^ 2 := by rw [← mul_pow, ← mul_pow, hA]
    have e2 : B ^ 2 * s ^ 2 = B' ^ 2 * s' ^ 2 := by rw [← mul_pow, ← mul_pow, hB]
    have hA2 : A' ^ 2 < A ^ 2 := pow_lt_pow_left₀ aa a0 two_ne_zero
    have hB2 : B' ^ 2 < B ^ 2 := pow_lt_pow_left₀ bb b0 two_ne_zero
    rcases (sq_nonneg c).eq_or_lt with hc | hc
    · have hs : s ^ 2 = 1 := by linarith
      have : s' ^ 2 ≤ 1 := by nlinarith [sq_nonneg c']
      nlinarith
    · have f1 : c ^ 2 < c' ^ 2 := by
        by_contra hn
        nlinarith [mul_pos (sub_pos.2 hA2) hc, sq_nonneg A']
      have : s ^ 2 ≤ s' ^ 2 := by
        by_contra hn
        nlinarith [mul_le_mul_of_nonneg_left (not_le.1 hn).le (sq_nonneg B'),
          mul_pos (sub_pos.2 hB2) (lt_of_le_of_lt (sq_nonneg s') (not_le.1 hn))]
      linarith
  have hrr : r = r' := by
    rcases lt_trichotomy r r' with hl | hl | hl
    · exact (key _ _ _ _ c s c' s' hcs hcs' hre him (by linarith) (by linarith) (by linarith)
        (by linarith)).elim
    · exact hl
    · exact (key _ _ _ _ c' s' c s hcs' hcs hre.symm him.symm (by linarith) (by linarith)
        (by linarith) (by linarith)).elim
  subst hrr
  have hc : c = c' := mul_left_cancel₀ (by linarith : (1 - r / 2 : ℝ) ≠ 0) hre
  have main : s' = s → turn a' = turn a := by
    intro hs
    have e : turn (a' - θ / 2) = turn (a - θ / 2) :=
      Complex.ext (by rw [turn_re, turn_re]; exact hc.symm) (by rw [turn_im, turn_im]; exact hs)
    obtain ⟨n, hn⟩ := turn_eq_iff.1 e
    exact turn_eq_iff.2 ⟨n, by linarith⟩
  refine ⟨rfl, fun h1 => ?_, fun _ => ?_⟩
  · exact (main (mul_left_cancel₀ (by linarith : (1 - r : ℝ) ≠ 0) him).symm).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show s' ^ 2 = s ^ 2 by rw [← hc] at hcs'; linarith) with
    hs | hs
  · exact Or.inl (main hs)
  · right
    have e : turn (a' - θ / 2) = turn (-(a - θ / 2)) :=
      Complex.ext (by rw [turn_re, turn_re, mul_neg, Real.cos_neg]; exact hc.symm)
        (by rw [turn_im, turn_im, mul_neg, Real.sin_neg]; exact hs)
    obtain ⟨n, hn⟩ := turn_eq_iff.1 e
    exact turn_eq_iff.2 ⟨n, by linarith⟩

/-- The ellipses fill the disc. -/
theorem exists_ellipse_eq {w : ℂ} (hw : ‖w‖ < 1) (θ : ℝ) :
    ∃ r a, 0 < r ∧ r ≤ 1 ∧ ellipse r (turn θ) (turn a) = w := by
  set v := turn (-(θ / 2)) * w with hv
  have hvn : ‖v‖ = ‖w‖ := by rw [hv, norm_mul, norm_turn, one_mul]
  have hX : v.re ^ 2 + v.im ^ 2 < 1 := by
    have := Complex.sq_norm v
    rw [Complex.normSq_apply, hvn] at this
    have h2 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    nlinarith
  suffices ∃ r c s, 0 < r ∧ r ≤ 1 ∧ c ^ 2 + s ^ 2 = 1 ∧ (1 - r / 2) * c = v.re ∧
      (1 - r) * s = v.im by
    obtain ⟨r, c, s, h0, h1, hcs, hc, hs⟩ := this
    obtain ⟨b, hb⟩ := exists_turn_eq (z := ⟨c, s⟩) (by
      have : ‖(⟨c, s⟩ : ℂ)‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
      simpa [pow_eq_one_iff_of_nonneg] using this)
    refine ⟨r, b + θ / 2, h0, h1, ?_⟩
    rw [ellipse_turn, show b + θ / 2 - θ / 2 = b by ring, ← turn_re, ← turn_im, hb]
    have e : turn (θ / 2) * v = w := by rw [hv, ← mul_assoc, ← turn_add]; simp [turn]
    conv_rhs => rw [← e]
    congr 1
    exact Complex.ext (by simp [← hc]) (by simp [← hs])
  let g : ℝ → ℝ := fun r => v.re ^ 2 * (1 - r) ^ 2 + v.im ^ 2 * (1 - r / 2) ^ 2 -
    (1 - r / 2) ^ 2 * (1 - r) ^ 2
  by_cases hsmall : v.im = 0 ∧ |v.re| ≤ 1 / 2
  · refine ⟨1, 2 * v.re, Real.sqrt (1 - (2 * v.re) ^ 2), one_pos, le_rfl, ?_, by ring,
      by simp [hsmall.1]⟩
    rw [Real.sq_sqrt (by nlinarith [sq_abs v.re, abs_nonneg v.re, hsmall.2])]
    ring
  have g0 : g 0 < 0 := by simp only [g]; nlinarith
  by_cases him : v.im = 0
  · have hlt : 1 / 2 < |v.re| := not_le.1 fun h => hsmall ⟨him, h⟩
    have hlt1 : |v.re| < 1 := by nlinarith [sq_abs v.re, him]
    refine ⟨2 * (1 - |v.re|), v.re / |v.re|, 0, by linarith, by linarith, ?_, ?_, by simp [him]⟩
    · rw [div_pow, sq_abs, div_self (by nlinarith [sq_abs v.re])]; ring
    · rw [show 1 - 2 * (1 - |v.re|) / 2 = |v.re| by ring, mul_div_cancel₀ _ (by linarith)]
  have g1 : 0 < g 1 := by
    simp only [g]; norm_num; positivity
  obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc zero_le_one
    (show ContinuousOn g (Set.Icc 0 1) by fun_prop) (show (0 : ℝ) ∈ Set.Icc (g 0) (g 1) from
      ⟨g0.le, g1.le⟩)
  have hr1 : r < 1 := lt_of_le_of_ne hr.2 fun e => by rw [e] at hgr; linarith
  have hr0 : 0 < r := lt_of_le_of_ne hr.1 fun e => by rw [← e] at hgr; linarith
  have hA : (1 - r / 2) ≠ 0 := by linarith
  have hB : (1 - r) ≠ 0 := by linarith
  refine ⟨r, v.re / (1 - r / 2), v.im / (1 - r), hr0, hr1.le, ?_, mul_div_cancel₀ _ hA,
    mul_div_cancel₀ _ hB⟩
  simp only [g] at hgr
  rw [div_pow, div_pow, div_add_div _ _ (pow_ne_zero 2 hA) (pow_ne_zero 2 hB),
    div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 2 hB))]
  linarith

end QuantumTeichmuller.TrefoilSphere

end
