import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.SaddlePlane

/-!
# The saddle dominates

The saddle value of the potential of `6₁` exceeds `0.5015`; on the plane through the saddle the
real part stays below it by a multiple of the squared distance; and on the edges of the
parallelogram the straight homotopy from real points to that plane stays strictly below it.

## Main results

* `Canon.SixOne.le_re_potential_saddle`
* `Canon.SixOne.re_potential_plane_le`
* `Canon.SixOne.re_potential_diag_le`
-/

noncomputable section

open Complex Set

namespace Canon.SixOne

open FiveTwo (curvature le_add_of_deriv2_le)

variable {x y : ℝ} {x₀ y₀ : ℂ}

/-- The real part of the potential on the plane through the saddle. -/
def planeValue (x₀ y₀ : ℂ) (x y : ℝ) : ℝ := (potential (x + x₀.im * I) (y + y₀.im * I)).re

/-- The derivative of the plane value in `x`. -/
theorem hasDerivAt_planeValue_fst (hy : 0 < y) (hyx : y < x) (hx : x < 1) :
    HasDerivAt (fun t => planeValue x₀ y₀ t y)
      (potentialFst (x + x₀.im * I) (y + y₀.im * I)).re x := by
  have h := hasDerivAt_re_potential (p := (x₀.im : ℂ) * I) (h := 1) (q := (y : ℂ) + y₀.im * I)
    (k := 0) (s := x) (by simpa [domain] using ⟨hy, hyx, hx⟩)
  simp only [mul_one, mul_zero, add_zero] at h
  simpa only [planeValue, add_comm ((x₀.im : ℂ) * I)] using h

/-- The derivative of the plane value in `y`. -/
theorem hasDerivAt_planeValue_snd (hy : 0 < y) (hyx : y < x) (hx : x < 1) :
    HasDerivAt (fun t => planeValue x₀ y₀ x t)
      (potentialSnd (x + x₀.im * I) (y + y₀.im * I)).re y := by
  have h := hasDerivAt_re_potential (p := (x : ℂ) + x₀.im * I) (h := 0) (q := (y₀.im : ℂ) * I)
    (k := 1) (s := y) (by simpa [domain] using ⟨hy, hyx, hx⟩)
  simp only [mul_one, mul_zero, add_zero, zero_add] at h
  simpa only [planeValue, add_comm ((y₀.im : ℂ) * I)] using h

variable (hs : IsSaddle x₀ y₀)
include hs

/-- A real saddle point lies well inside the middle band. -/
theorem IsSaddle.mem_band :
    x₀.re ∈ Icc (832 / 1000 : ℝ) (834 / 1000) ∧
      y₀.re - x₀.re / 2 ∈ Icc (83 / 1000 : ℝ) (1213 / 10000) := by
  obtain ⟨a, b⟩ := hs.re_fst
  obtain ⟨c, d⟩ := hs.re_snd
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- In the band the plane value lies below the saddle value by a quadratic. -/
theorem planeValue_band_le (hx : x ∈ Icc (39 / 50 : ℝ) (22 / 25))
    (hw : y - x / 2 ∈ Icc (3 / 50 : ℝ) (19 / 100)) :
    planeValue x₀ y₀ x y ≤
      (potential x₀ y₀).re - 1 / 40 * ((x - x₀.re) ^ 2 + (y - y₀.re) ^ 2) := by
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hs.mem_band
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hw1, hw2⟩ := hw
  set a := x - x₀.re with ha
  set b := y - y₀.re with hb
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, x₀.re + s * a ∈ Icc (39 / 50 : ℝ) (22 / 25) ∧
      (y₀.re + s * b) - (x₀.re + s * a) / 2 ∈ Icc (3 / 50 : ℝ) (19 / 100) := by
    intro s hs'
    obtain ⟨s0, s1⟩ := hs'
    rw [ha, hb]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      linarith [mul_nonneg s0 (sub_nonneg.2 hx1), mul_nonneg s0 (sub_nonneg.2 hx2),
        mul_nonneg s0 (sub_nonneg.2 hw1), mul_nonneg s0 (sub_nonneg.2 hw2),
        mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 (a1.trans' (show (39 / 50 : ℝ) ≤ _ by
            norm_num))),
        mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 (a2.trans (show _ ≤ (22 / 25 : ℝ) by norm_num))),
        mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 (b1.trans' (show (3 / 50 : ℝ) ≤ _ by norm_num))),
        mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 (b2.trans (show _ ≤ (19 / 100 : ℝ) by
            norm_num)))]
  have hdom : ∀ s ∈ Icc (0 : ℝ) 1, 0 < y₀.re + s * b ∧ y₀.re + s * b < x₀.re + s * a ∧
      x₀.re + s * a < 1 := fun s hs' => by
    obtain ⟨⟨c1, c2⟩, d1, d2⟩ := hmem s hs'
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have e : ∀ (s r : ℝ) (z : ℂ), z + (s : ℂ) * (r : ℂ) = ((z.re + s * r : ℝ) : ℂ) + z.im * I := by
    intro s r z
    apply Complex.ext <;> simp
  have h := le_add_of_deriv2_le
    (f := fun s : ℝ => (potential (x₀ + s * a) (y₀ + s * b)).re)
    (K := -(1 / 20 * (a ^ 2 + b ^ 2)))
    (fun s hs' => hasDerivAt_re_potential (by simpa [domain] using hdom s hs'))
    (fun s hs' => hasDerivAt_re_potential_deriv (by simpa [domain] using hdom s hs'))
    fun s hs' => ?_
  · simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero, hs.fst, hs.snd, zero_re] at h
    rw [show x₀ + (a : ℂ) = (x : ℂ) + x₀.im * I by
        conv_lhs => rw [← re_add_im x₀]
        rw [ha]; push_cast; ring,
      show y₀ + (b : ℂ) = (y : ℂ) + y₀.im * I by
        conv_lhs => rw [← re_add_im y₀]
        rw [hb]; push_cast; ring] at h
    rw [planeValue]
    linarith
  obtain ⟨p1, p2, p3⟩ := hdom s hs'
  rw [e s a x₀, e s b y₀, re_deriv2_real p1 p2 p3, neg_le_neg_iff]
  exact le_formQ_band (hmem s hs').1 hs.im_fst hs.im_snd (hmem s hs').2 a b

/-- The middle columns of the plane. -/
theorem planeValue_middle_le (hx : x ∈ Icc (39 / 50 : ℝ) (22 / 25))
    (hw : y - x / 2 ∈ Icc (-387 / 1000 : ℝ) (328 / 1000)) :
    (y - x / 2 ∈ Icc (3 / 50 : ℝ) (19 / 100) ∨
      planeValue x₀ y₀ x y ≤ (potential x₀ y₀).re - 1 / 100000) ∧
    planeValue x₀ y₀ x y ≤ (potential x₀ y₀).re ∧
    (x = 39 / 50 ∨ x = 22 / 25 →
      planeValue x₀ y₀ x y ≤ (potential x₀ y₀).re - 1 / 100000) ∧
    (y - x / 2 ≤ -(295 / 1000) → planeValue x₀ y₀ x y ≤ (potential x₀ y₀).re - 339 / 10000) := by
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hs.mem_band
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hw1, hw2⟩ := hw
  set P := fun w => planeValue x₀ y₀ x (x / 2 + w) with hP
  have hP' : planeValue x₀ y₀ x y = P (y - x / 2) := by simp [P]
  have hd : ∀ w, -387 / 1000 ≤ w → w ≤ 328 / 1000 → HasDerivAt P
      (potentialSnd (x + x₀.im * I) ((x / 2 + w : ℝ) + y₀.im * I)).re w := fun w h1 h2 =>
    HasDerivAt.comp_const_add (x / 2) w
      (hasDerivAt_planeValue_snd (by linarith) (by linarith) (by linarith))
  have hband : ∀ w ∈ Icc (3 / 50 : ℝ) (19 / 100), P w ≤
      (potential x₀ y₀).re - 1 / 40 * ((x - x₀.re) ^ 2 + (x / 2 + w - y₀.re) ^ 2) := fun w hw =>
    planeValue_band_le hs ⟨hx1, hx2⟩ (by simpa using hw)
  have hdown : ∀ w, -387 / 1000 ≤ w → w ≤ 3 / 50 → P w ≤ P (3 / 50) ∧
      (w ≤ -(295 / 1000) → P w ≤ P (3 / 50) - 339 / 10000) := by
    intro w h1 h2
    have hm : MonotoneOn P (Icc (-387 / 1000) (3 / 50)) := monotoneOn_of_hasDerivWithinAt_nonneg
      (convex_Icc _ _) (fun t ht => (hd t ht.1 (ht.2.trans (by
          norm_num))).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht).1
        ((interior_subset ht).2.trans (by norm_num))).hasDerivWithinAt)
      fun t ht => ((re_potentialSnd_pos hs.im_fst hs.im_snd ⟨hx1, hx2⟩
        (by linarith [(interior_subset ht).1]) (by linarith [(interior_subset ht).1])
        (interior_subset ht).2).1).le
    refine ⟨hm ⟨h1, h2⟩ (right_mem_Icc.2 (by norm_num)) h2, fun h3 => ?_⟩
    have hm' : MonotoneOn (fun t => P t - 115 / 1000 * t) (Icc (-387 / 1000) 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun t ht => ((hd t ht.1 (ht.2.trans (by norm_num))).continuousAt.sub
          (by fun_prop)).continuousWithinAt)
        (fun t ht => ((hd t (interior_subset ht).1 ((interior_subset ht).2.trans (by norm_num))).sub
          ((hasDerivAt_id t).const_mul (115 / 1000))).hasDerivWithinAt) fun t ht => ?_
      have := (re_potentialSnd_pos hs.im_fst hs.im_snd ⟨hx1, hx2⟩
        (by linarith [(interior_subset ht).1]) (by linarith [(interior_subset ht).1])
        (by linarith [(interior_subset ht).2])).2 (interior_subset ht).2
      linarith
    have e1 := hm' ⟨h1, by linarith⟩ (right_mem_Icc.2 (by norm_num)) (by linarith : w ≤ 0)
    have e2 := hm (show (0 : ℝ) ∈ Icc (-387 / 1000) (3 / 50) by norm_num)
      (right_mem_Icc.2 (by norm_num)) (by norm_num : (0 : ℝ) ≤ 3 / 50)
    simp only [mul_zero, sub_zero] at e1
    linarith
  have hup : ∀ w, 19 / 100 ≤ w → w ≤ 328 / 1000 → P w ≤ P (19 / 100) := fun w h1 h2 =>
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (19 / 100) (328 / 1000))
      (fun t ht => (hd t (by linarith [ht.1]) ht.2).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (by linarith [(interior_subset ht).1])
        (interior_subset ht).2).hasDerivWithinAt)
      (fun t ht => (re_potentialSnd_neg hs.im_fst hs.im_snd ⟨hx1, hx2⟩ (interior_subset ht).1
        (by linarith [(interior_subset ht).2])).le)
      (left_mem_Icc.2 (by norm_num)) ⟨h1, h2⟩ h1
  have hq : ∀ w v : ℝ, w - (y₀.re - x₀.re / 2) = v →
      v ^ 2 ≤ 5 / 4 * ((x - x₀.re) ^ 2 + (x / 2 + w - y₀.re) ^ 2) := fun w v hv => by
    rw [← hv]
    linarith [sq_nonneg ((x - x₀.re) + 1 / 2 * (x / 2 + w - y₀.re))]
  have e1 := hband (3 / 50) (by norm_num)
  have e2 := hband (19 / 100) (by norm_num)
  have d1 : (23 / 1000 : ℝ) ^ 2 ≤ (3 / 50 - (y₀.re - x₀.re / 2)) ^ 2 := by
    rw [← neg_sq (3 / 50 - (y₀.re - x₀.re / 2))]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have d2 : (6 / 100 : ℝ) ^ 2 ≤ (19 / 100 - (y₀.re - x₀.re / 2)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have f1 := hq (3 / 50) _ rfl
  have f2 := hq (19 / 100) _ rfl
  rw [hP']
  set w := y - x / 2 with hw'
  have main : w ∈ Icc (3 / 50 : ℝ) (19 / 100) ∨ P w ≤ (potential x₀ y₀).re - 1 / 100000 := by
    rcases le_total w (3 / 50) with h | h
    · right; linarith [(hdown w hw1 h).1]
    rcases le_total w (19 / 100) with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · right; linarith [hup w h' hw2]
  refine ⟨main, ?_, fun hx0 => ?_, fun h => ?_⟩
  · rcases main with h | h
    · linarith [hband w h, sq_nonneg (x - x₀.re), sq_nonneg (x / 2 + w - y₀.re)]
    · linarith
  · rcases main with h | h
    · have : (4 / 100 : ℝ) ^ 2 ≤ (x - x₀.re) ^ 2 := by
        rcases hx0 with e | e
        · rw [← neg_sq (x - x₀.re)]
          exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
        · exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
      linarith [hband w h, sq_nonneg (x / 2 + w - y₀.re)]
    · exact h
  · linarith [(hdown w hw1 (by linarith)).2 h, sq_nonneg (x - x₀.re),
      sq_nonneg (x / 2 + 3 / 50 - y₀.re)]

/-- Over the parallelogram the plane value lies below the saddle value by a multiple of the
squared distance, and by much on the lower edge. -/
theorem re_potential_plane_le (hb : InBox x y) :
    planeValue x₀ y₀ x y ≤
      (potential x₀ y₀).re - 1 / 100000 * ((x - x₀.re) ^ 2 + (y - y₀.re) ^ 2) ∧
    (y - x / 2 ≤ -(31 / 100) → planeValue x₀ y₀ x y ≤ (potential x₀ y₀).re - 339 / 10000) := by
  obtain ⟨hy, hz, hy', hz'⟩ := hb.bounds
  obtain ⟨hx1, hx2⟩ := hb.1
  obtain ⟨hw1, hw2⟩ := abs_le.1 hb.2
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hs.mem_band
  have hdist : (x - x₀.re) ^ 2 + (y - y₀.re) ^ 2 ≤ 1 := by
    have : (x - x₀.re) ^ 2 ≤ (21 / 100) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have : (y - y₀.re) ^ 2 ≤ (6 / 10) ^ 2 := sq_le_sq' (by linarith [hs.re_snd.2])
      (by linarith [hs.re_snd.1])
    linarith
  rcases le_total x (39 / 50) with h | h
  · have hm : planeValue x₀ y₀ x y ≤ planeValue x₀ y₀ (39 / 50) y :=
      monotoneOn_of_hasDerivWithinAt_nonneg (f := fun t => planeValue x₀ y₀ t y)
        (convex_Icc x (39 / 50))
        (fun t ht => (hasDerivAt_planeValue_fst (by linarith) (by linarith [ht.1])
          (by linarith [ht.2])).continuousAt.continuousWithinAt)
        (fun t ht => (hasDerivAt_planeValue_fst (by linarith) (by linarith [(interior_subset ht).1])
          (by linarith [(interior_subset ht).2])).hasDerivWithinAt)
        (fun t ht => (re_potentialFst_pos hs.im_fst hs.im_snd (by linarith)
          (by linarith [(interior_subset ht).1]) (by linarith [(interior_subset ht).1])
          (interior_subset ht).2).le)
        (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
    obtain ⟨-, -, h1, h2⟩ := planeValue_middle_le hs (x := 39 / 50) (y := y) (by norm_num)
      ⟨by linarith, by linarith⟩
    exact ⟨by linarith [h1 (Or.inl rfl)], fun e => by linarith [h2 (by linarith)]⟩
  rcases le_total (22 / 25) x with h' | h'
  · have hm : planeValue x₀ y₀ x y ≤ planeValue x₀ y₀ (22 / 25) y :=
      antitoneOn_of_hasDerivWithinAt_nonpos (f := fun t => planeValue x₀ y₀ t y)
        (convex_Icc (22 / 25) x)
        (fun t ht => (hasDerivAt_planeValue_fst (by linarith) (by linarith [ht.1])
          (by linarith [ht.2])).continuousAt.continuousWithinAt)
        (fun t ht => (hasDerivAt_planeValue_fst (by linarith) (by linarith [(interior_subset ht).1])
          (by linarith [(interior_subset ht).2])).hasDerivWithinAt)
        (fun t ht => (re_potentialFst_neg hs.im_fst hs.im_snd (by linarith)
          (by linarith [(interior_subset ht).1]) (by linarith [(interior_subset ht).2])
          (interior_subset ht).1 (by linarith [(interior_subset ht).2])).le)
        (left_mem_Icc.2 h') (right_mem_Icc.2 h') h'
    obtain ⟨-, -, h1, h2⟩ := planeValue_middle_le hs (x := 22 / 25) (y := y) (by norm_num)
      ⟨by linarith, by linarith⟩
    exact ⟨by linarith [h1 (Or.inr rfl)], fun e => by linarith [h2 (by linarith)]⟩
  obtain ⟨h1, -, -, h2⟩ := planeValue_middle_le hs (x := x) (y := y) ⟨h, h'⟩
    ⟨by linarith, by linarith⟩
  refine ⟨?_, fun e => h2 (by linarith)⟩
  rcases h1 with h1 | h1
  · linarith [planeValue_band_le hs ⟨h, h'⟩ h1, sq_nonneg (x - x₀.re), sq_nonneg (y - y₀.re)]
  · linarith

omit hs

/-- The second derivative along the homotopy is bounded below by `-61/1000`, and is non-negative
on the two side edges and on the upper edge. -/
theorem formQ_diag {η ζ : ℝ} (hη : η ∈ Icc (-929 / 10000 : ℝ) (-928 / 10000))
    (hζ : ζ ∈ Icc (576 / 10000 : ℝ) (577 / 10000)) (hb : InBox x y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
        :
    -(61 / 1000) ≤ formQ x y (s * η) (s * ζ) η ζ ∧
      (x ≤ 79 / 125 ∨ 907 / 1000 ≤ x ∨ 31 / 100 ≤ y - x / 2 →
        0 ≤ formQ x y (s * η) (s * ζ) η ζ) := by
  obtain ⟨hy, hz, hy', hz'⟩ := hb.bounds
  obtain ⟨hx1, hx2⟩ := hb.1
  obtain ⟨hw1, hw2⟩ := abs_le.1 hb.2
  obtain ⟨⟨-, hC1⟩, -, -, -, -⟩ := heights_values hη hζ
  obtain ⟨-, -, -, -, -, -, -, ⟨s5365, -, -, c5365⟩, -, s45, c465, c1335, ⟨s128, c128⟩, -, -, -, -,
    -, -⟩ := trig_values
  have hp := Real.pi_pos
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs1 : Real.cosh (2 * Real.pi * (s * η)) ≤ 11756 / 10000 := by
    refine le_trans (Real.cosh_le_cosh.2 ?_) hC1
    rw [abs_mul (2 * Real.pi), abs_mul (2 * Real.pi) η, abs_mul s η, abs_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hs.2) (abs_nonneg _)
  have q1 : (928 / 10000 : ℝ) ^ 2 ≤ η ^ 2 := by
    rw [← neg_sq η]; exact pow_le_pow_left₀ (by norm_num) (by linarith [hη.2]) 2
  have q2 : ζ ^ 2 ≤ (577 / 10000) ^ 2 := pow_le_pow_left₀ (by linarith [hζ.1]) hζ.2 2
  have q3 : (η - ζ) ^ 2 ≤ (1506 / 10000) ^ 2 := by
    rw [← neg_sq (η - ζ)]
    exact pow_le_pow_left₀ (by linarith [hη.2, hζ.1]) (by linarith [hη.1, hζ.2]) 2
  -- the coefficient of the first variable
  have hc26 : Real.cos (Real.pi * (13 / 50)) ≤ 686 / 1000 := c5365.trans (by norm_num)
  have hA0 : (231 / 100 : ℝ) ≤ -3 * curvature x (s * η) := by
    have hsin := le_sin_pi_mul (t := 2 * x - 1) (a := 13 / 50) (b := 41 / 50) (s := 535 / 1000)
      (by norm_num) (by linarith) (by linarith) (by norm_num) (by linarith)
      (by rw [← Real.sin_pi_sub, show Real.pi - Real.pi * (41 / 50) = Real.pi * (9 / 50) by ring]
          exact s45)
    have h := le_neg_curvature (t₁ := 13 / 50) (by norm_num) (by linarith) (by linarith)
      (by norm_num) hsin hc26 hs1
    rw [div_le_iff₀ (by norm_num)] at h
    linarith
  have hA1 : x ≤ 79 / 125 → (367 / 100 : ℝ) ≤ -3 * curvature x (s * η) := fun e => by
    have hsin := le_sin_pi_mul (t := 2 * x - 1) (a := 13 / 50) (b := 1 / 2) (s := 728 / 1000)
      (by norm_num) (by linarith) (by linarith) (by norm_num) s5365
      (by rw [mul_one_div, Real.sin_pi_div_two]; norm_num)
    have h := le_neg_curvature (t₁ := 13 / 50) (by norm_num) (by linarith) (by linarith)
      (by norm_num) hsin hc26 hs1
    rw [div_le_iff₀ (by norm_num)] at h
    linarith
  have hA2 : 907 / 1000 ≤ x → (14 : ℝ) ≤ -3 * curvature x (s * η) := fun e => by
    have hsin := le_sin_pi_mul (t := 2 * x - 1) (a := 407 / 500) (b := 41 / 50) (s := 535 / 1000)
      (by norm_num) (by linarith) (by linarith) (by norm_num)
      (by rw [← Real.sin_pi_sub, show Real.pi - Real.pi * (407 / 500) = Real.pi * (93 / 500) by
          ring]
          exact s45.trans (sin_pi_mul_le (by norm_num) (by norm_num) (by norm_num)))
      (by rw [← Real.sin_pi_sub, show Real.pi - Real.pi * (41 / 50) = Real.pi * (9 / 50) by ring]
          exact s45)
    have hc : Real.cos (Real.pi * (407 / 500)) ≤ -833 / 1000 := by
      rw [show Real.pi * (407 / 500) = Real.pi - Real.pi * (93 / 500) by ring, Real.cos_pi_sub]
      linarith
    have h := le_neg_curvature (t₁ := 407 / 500) (by norm_num) (by linarith) (by linarith)
      (by norm_num) hsin hc hs1
    rw [div_le_iff₀ (by norm_num)] at h
    linarith
  have hneg : ∀ {u b : ℝ}, 1 / 2 ≤ u → u ≤ 767 / 1000 → -(352 / 100) ≤ curvature u b := by
    intro u b h1 h2
    have h := neg_curvature_le (b := b) h1 (T := 267 / 500) (by linarith) (by norm_num)
      (Real.sin_le_one _) c1335 (Real.one_le_cosh _) (by norm_num)
    have : Real.pi * 1 / (1 + -107 / 1000) ≤ 352 / 100 := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  have hpos : ∀ {u b : ℝ}, 0 < u → u ≤ 1 / 2 → 0 ≤ curvature u b := fun h1 h2 => by
    rcases h2.eq_or_lt with e | e
    · simp [curvature, e, show 2 * Real.pi * (2 : ℝ)⁻¹ = Real.pi by ring]
    · exact FiveTwo.curvature_nonneg h1 e _
  have hA := mul_le_mul_of_nonneg_right hA0 (sq_nonneg η)
  simp only [formQ]
  rcases le_total (x - y) (1 / 2) with hC | hC
  · have hCp := mul_nonneg (hpos (b := s * η - s * ζ) (by linarith) hC) (sq_nonneg (η - ζ))
    rcases le_total y (1 / 2) with hB | hB
    · have hBp := mul_nonneg (hpos (b := s * ζ) (by linarith) hB) (sq_nonneg ζ)
      exact ⟨by linarith, fun _ => by linarith⟩
    · have hBn := mul_le_mul_of_nonneg_right (hneg (b := s * ζ) hB hy') (sq_nonneg ζ)
      exact ⟨by linarith, fun _ => by linarith⟩
  · have hBp := mul_nonneg (hpos (b := s * ζ) (show 0 < y by linarith) (by linarith)) (sq_nonneg ζ)
    have hCn := mul_le_mul_of_nonneg_right (hneg (b := s * η - s * ζ) hC hz') (sq_nonneg (η - ζ))
    refine ⟨by linarith, fun h => ?_⟩
    rcases h with h | h | h
    · have hCn' : -(1341 / 1000) ≤ curvature (x - y) (s * η - s * ζ) := by
        have h' := neg_curvature_le (b := s * η - s * ζ) hC (T := 32 / 125) (by linarith)
          (by norm_num) ((sin_pi_mul_le (t := 32 / 125) (by linarith) (by linarith)
            (by norm_num)).trans s128) c128 (Real.one_le_cosh _) (by norm_num)
        have : Real.pi * (722 / 1000) / (1 + 692 / 1000) ≤ 1341 / 1000 := by
          rw [div_le_iff₀ (by norm_num)]; linarith
        linarith
      linarith [mul_le_mul_of_nonneg_right (hA1 h) (sq_nonneg η),
        mul_le_mul_of_nonneg_right hCn' (sq_nonneg (η - ζ))]
    · linarith [mul_le_mul_of_nonneg_right (hA2 h) (sq_nonneg η)]
    · linarith

/-- The second derivative from the real point `(5/6, 1/2)` towards the plane. -/
theorem le_formQ_point {η ζ : ℝ} (hη : η ∈ Icc (-929 / 10000 : ℝ) (-928 / 10000))
    (hζ : ζ ∈ Icc (576 / 10000 : ℝ) (577 / 10000)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    18157 / 100000 - 626 / 10000 * s ^ 2 ≤ formQ (5 / 6) (1 / 2) (s * η) (s * ζ) η ζ := by
  obtain ⟨a1, a2⟩ := hη
  obtain ⟨b1, b2⟩ := hζ
  have hp := Real.pi_pos
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hq3 : 8660 / 10000 ≤ √3 / 2 := by
    have : (17320 / 10000 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have u1 : |2 * Real.pi * (s * η)| ≤ 58372 / 100000 ∧
      |2 * Real.pi * (s * (η - ζ))| ≤ 94626 / 100000 := by
    constructor <;>
    · rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_mul, abs_of_nonneg hs.1,
        abs_of_nonpos (by linarith)]
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by linarith) hs.2)
        (by positivity)) ?_
      nlinarith
  have c1 := cosh_sub_one_le u1.1 (by norm_num)
  have c2 := cosh_sub_one_le u1.2 (by norm_num)
  have e1 : (2 * Real.pi * (s * η)) ^ 2 ≤ s ^ 2 * (58372 / 100000) ^ 2 := by
    rw [show 2 * Real.pi * (s * η) = s * (2 * Real.pi * η) by ring, mul_pow s]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
    rw [← neg_sq (2 * Real.pi * η)]
    exact pow_le_pow_left₀ (by nlinarith) (by nlinarith) 2
  have e2 : (2 * Real.pi * (s * (η - ζ))) ^ 2 ≤ s ^ 2 * (94626 / 100000) ^ 2 := by
    rw [show 2 * Real.pi * (s * (η - ζ)) = s * (2 * Real.pi * (η - ζ)) by ring, mul_pow s]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
    rw [← neg_sq (2 * Real.pi * (η - ζ))]
    exact pow_le_pow_left₀ (by nlinarith) (by nlinarith) 2
  set C₁ := Real.cosh (2 * Real.pi * (s * η)) with hC₁
  set C₂ := Real.cosh (2 * Real.pi * (s * (η - ζ))) with hC₂
  have g1 : C₁ - 1 ≤ 1753 / 10000 * s ^ 2 := by
    refine c1.trans ((mul_le_mul_of_nonneg_right e1 (by norm_num)).trans ?_)
    linarith [sq_nonneg s]
  have g2 : C₂ - 1 ≤ 4823 / 10000 * s ^ 2 := by
    refine c2.trans ((mul_le_mul_of_nonneg_right e2 (by norm_num)).trans ?_)
    linarith [sq_nonneg s]
  have d1 : 0 < C₁ - 1 / 2 := by linarith [Real.one_le_cosh (2 * Real.pi * (s * η))]
  have d2 : 0 < C₂ + 1 / 2 := by linarith [Real.one_le_cosh (2 * Real.pi * (s * (η - ζ)))]
  have v1 : curvature (5 / 6) (s * η) = -(Real.pi * (√3 / 2) / (C₁ - 1 / 2)) := by
    rw [curvature, show 2 * Real.pi * (5 / 6) = 2 * Real.pi - Real.pi / 3 by ring,
      Real.sin_two_pi_sub, Real.cos_two_pi_sub, Real.sin_pi_div_three, Real.cos_pi_div_three,
      mul_neg, neg_div]
  have v2 : curvature (5 / 6 - 1 / 2) (s * η - s * ζ) = Real.pi * (√3 / 2) / (C₂ + 1 / 2) := by
    rw [curvature, show 2 * Real.pi * (5 / 6 - 1 / 2) = Real.pi - Real.pi / 3 by ring,
      show s * η - s * ζ = s * (η - ζ) by ring, Real.sin_pi_sub, Real.cos_pi_sub,
      Real.sin_pi_div_three, Real.cos_pi_div_three, sub_neg_eq_add]
  have v3 : curvature (1 / 2) (s * ζ) = 0 := by
    simp [curvature, show 2 * Real.pi * (2 : ℝ)⁻¹ = Real.pi by ring]
  have hpr : 3141592 / 1000000 * (8660 / 10000) ≤ Real.pi * (√3 / 2) :=
    mul_le_mul (by linarith) hq3 (by norm_num) hp.le
  have k1 : 16323 / 1000 * (1 - 3506 / 10000 * s ^ 2) ≤ 3 * (Real.pi * (√3 / 2) / (C₁ - 1 / 2)) :=
      by
    rw [← mul_div_assoc, le_div_iff₀ d1]
    have := mul_le_mul_of_nonneg_left (show C₁ - 1 / 2 ≤ 1 / 2 + 1753 / 10000 * s ^ 2 by linarith)
      (show (0 : ℝ) ≤ 16323 / 1000 * (1 - 3506 / 10000 * s ^ 2) by linarith)
    nlinarith [sq_nonneg (s ^ 2)]
  have k2 : 18135 / 10000 * (1 - 3216 / 10000 * s ^ 2) ≤ Real.pi * (√3 / 2) / (C₂ + 1 / 2) := by
    rw [le_div_iff₀ d2]
    have := mul_le_mul_of_nonneg_left (show C₂ + 1 / 2 ≤ 3 / 2 + 4823 / 10000 * s ^ 2 by linarith)
      (show (0 : ℝ) ≤ 18135 / 10000 * (1 - 3216 / 10000 * s ^ 2) by linarith)
    nlinarith [sq_nonneg (s ^ 2)]
  have w1 : (928 / 10000 : ℝ) ^ 2 ≤ η ^ 2 := by
    rw [← neg_sq η]; exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have w2 : (1504 / 10000 : ℝ) ^ 2 ≤ (η - ζ) ^ 2 := by
    rw [← neg_sq (η - ζ)]; exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have t1 := mul_le_mul k1 w1 (by norm_num) ((mul_nonneg (by norm_num) (div_nonneg
    (mul_nonneg hp.le (by linarith)) d1.le)))
  have t2 := mul_le_mul k2 w2 (by norm_num) (div_nonneg (mul_nonneg hp.le (by linarith)) d2.le)
  rw [formQ, v1, v2, v3]
  norm_num at t1 t2 ⊢
  linarith [sq_nonneg s]

/-- An edge point is away from the saddle. -/
theorem sq_dist_edge {a b : ℝ}
    (hab : a ∈ Icc (832 / 1000 : ℝ) (834 / 1000) ∧ b - a / 2 ∈ Icc (83 / 1000 : ℝ) (1213 / 10000))
    (he : x ≤ 79 / 125 ∨ 907 / 1000 ≤ x ∨ 31 / 100 ≤ |y - x / 2|) :
    (7 / 100) ^ 2 ≤ (x - a) ^ 2 + (y - b) ^ 2 := by
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hab
  rcases he with h | h | h
  · linarith [pow_le_pow_left₀ (by norm_num) (show (7 / 100 : ℝ) ≤ a - x by linarith) 2,
      sq_nonneg (y - b), show (a - x) ^ 2 = (x - a) ^ 2 by ring]
  · linarith [pow_le_pow_left₀ (by norm_num) (show (7 / 100 : ℝ) ≤ x - a by linarith) 2,
      sq_nonneg (y - b)]
  · have hq : ((y - b) - (x - a) / 2) ^ 2 ≤ 5 / 4 * ((x - a) ^ 2 + (y - b) ^ 2) := by
      linarith [sq_nonneg ((x - a) + 1 / 2 * (y - b))]
    rcases le_abs.1 h with h | h
    · linarith [pow_le_pow_left₀ (by norm_num)
        (show (18 / 100 : ℝ) ≤ (y - b) - (x - a) / 2 by linarith) 2]
    · linarith [pow_le_pow_left₀ (by norm_num)
        (show (18 / 100 : ℝ) ≤ -((y - b) - (x - a) / 2) by linarith) 2,
        neg_sq ((y - b) - (x - a) / 2)]

include hs

/-- The saddle value exceeds `0.5015`. -/
theorem le_re_potential_saddle : 5015 / 10000 ≤ (potential x₀ y₀).re := by
  obtain ⟨a1, a2⟩ := hs.im_fst
  obtain ⟨b1, b2⟩ := hs.im_snd
  set η := x₀.im with hη
  set ζ := y₀.im with hζ
  have hp := Real.pi_pos
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hbox : InBox (5 / 6) (1 / 2) := ⟨by norm_num, by norm_num [abs_le]⟩
  have hP := (re_potential_plane_le hs hbox).1
  set K : ℝ := 18157 / 100000 with hK
  set L : ℝ := 626 / 10000 with hL
  have hquad : ∀ s ∈ Icc (0 : ℝ) 1, K - L * s ^ 2 ≤
      formQ (5 / 6) (1 / 2) (s * η) (s * ζ) η ζ := fun s hs' =>
    le_formQ_point hs.im_fst hs.im_snd hs'
  have hdom : ∀ s : ℝ, ((5 / 6 : ℝ) + (s : ℂ) * (η * I),
      ((1 / 2 : ℝ) : ℂ) + s * (ζ * I)) ∈ domain :=
    fun s => by simp [domain]; norm_num
  have e : ∀ (r u : ℝ) (z : ℂ), z + (r : ℂ) * (u * I) = z + ((r * u : ℝ) : ℂ) * I := fun r u z => by
    push_cast; ring
  have h := le_add_of_deriv2_le
    (f := fun s : ℝ => -(potential ((5 / 6 : ℝ) + (s : ℂ) * (η * I))
      (((1 / 2 : ℝ) : ℂ) + s * (ζ * I))).re + (K * s ^ 2 / 2 - L * s ^ 4 / 12))
    (f'' := fun s : ℝ => -((2 * FiveTwo.logTermDeriv ((5 / 6 : ℝ) + (s : ℂ) * (η * I)) -
        FiveTwo.logTermDeriv (1 - ((5 / 6 : ℝ) + (s : ℂ) * (η * I)))) * (η * I) ^ 2 -
        FiveTwo.logTermDeriv (((1 / 2 : ℝ) : ℂ) + s * (ζ * I)) * (ζ * I) ^ 2 -
        FiveTwo.logTermDeriv (((5 / 6 : ℝ) + (s : ℂ) * (η * I)) -
          (((1 / 2 : ℝ) : ℂ) + s * (ζ * I))) * (η * I - ζ * I) ^ 2 -
        4 * Real.pi * I * ((η * I) * (ζ * I))).re + (K - L * s ^ 2))
    (K := 0)
    (fun s _ => (hasDerivAt_re_potential (hdom s)).neg.add
      ((((hasDerivAt_pow 2 s).const_mul K).div_const 2).sub
        (((hasDerivAt_pow 4 s).const_mul L).div_const 12)))
    (fun s _ => by
      refine ((hasDerivAt_re_potential_deriv (hdom s)).neg.add
        ((((hasDerivAt_pow 1 s).const_mul _).const_mul K).div_const 2 |>.sub
          ((((hasDerivAt_pow 3 s).const_mul _).const_mul L).div_const 12))).congr_deriv ?_
      simp
      ring)
    fun s hs' => ?_
  · simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero] at h
    have h0 := re_deriv_imag (x := 5 / 6) (y := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      0 0 η ζ
    simp only [ofReal_zero, zero_mul, add_zero, sub_self] at h0
    rw [h0, argTerm_zero (by norm_num) (by norm_num), argTerm_zero (by norm_num) (by norm_num),
      argTerm_zero (by norm_num) (by norm_num), re_potential_real (by norm_num) (by norm_num)
        (by norm_num)] at h
    obtain ⟨l, -⟩ := lobachevsky_lower_values
    have f56 := lobachevsky_pi_mul_one_sub (5 / 6)
    have f3 : 3 * lobachevsky (Real.pi * (1 / 3)) = 2 * lobachevsky (Real.pi * (1 / 6)) := by
      have := regularIdealTetrahedronVolume_eq
      rw [regularIdealTetrahedronVolume, show Real.pi / 3 = Real.pi * (1 / 3) by ring,
        show Real.pi / 6 = Real.pi * (1 / 6) by ring] at this
      exact this
    have f2 : lobachevsky (Real.pi * (1 / 2)) = 0 := by
      rw [mul_one_div, lobachevsky, integral_log_abs_two_mul_sin_pi_div_two, neg_zero]
    have hv : (5922 / 10000 : ℝ) ≤ (-3 * lobachevsky (Real.pi * (5 / 6)) +
        lobachevsky (Real.pi * (1 / 2)) + lobachevsky (Real.pi * (5 / 6 - 1 / 2))) / Real.pi := by
      rw [le_div_iff₀ hp, show (5 : ℝ) / 6 - 1 / 2 = 1 / 3 by norm_num, f56, f2,
        show (1 : ℝ) - 5 / 6 = 1 / 6 by norm_num]
      linarith
    have a3 := mul_le_mul_of_nonneg_left a1 hp.le
    have a4 := mul_le_mul_of_nonneg_left b2 hp.le
    rw [planeValue] at hP
    norm_num [K, L] at h
    norm_num at hv hP
    linarith [sq_nonneg ((5 / 6 : ℝ) - x₀.re), sq_nonneg ((1 / 2 : ℝ) - y₀.re)]
  rw [e s η, e s ζ, re_deriv2_imag (by norm_num) (by norm_num) (by norm_num)]
  linarith [hquad s hs']

/-- On the edges of the parallelogram the homotopy to the plane stays below the saddle value. -/
theorem re_potential_diag_le (hb : InBox x y)
    (he : x ≤ 79 / 125 ∨ 907 / 1000 ≤ x ∨ 31 / 100 ≤ |y - x / 2|) {s : ℝ} (hs' : s ∈ Icc (0 : ℝ) 1)
        :
    (potential (x + (s * x₀.im : ℝ) * I) (y + (s * y₀.im : ℝ) * I)).re ≤
      (potential x₀ y₀).re - 1 / 100000000 := by
  obtain ⟨hy, hz, hy', hz'⟩ := hb.bounds
  obtain ⟨hx1, hx2⟩ := hb.1
  obtain ⟨hw1, hw2⟩ := abs_le.1 hb.2
  obtain ⟨h1, h1'⟩ := re_potential_plane_le hs hb
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hs.mem_band
  have hv := le_re_potential_saddle hs
  have hw : |y - x / 2| ≤ x / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h0 : (potential x y).re ≤ 4991 / 10000 := by
    rw [re_potential_box hb]
    rcases he with h | h | h
    · linarith [realValue_left_le (w := y - x / 2) (by linarith) h hw]
    · linarith [realValue_right_le (w := y - x / 2) h (by linarith) hw]
    · exact realValue_edge_le (by linarith) (by linarith) h hw
  have hd : ∀ t : ℝ, ((x : ℂ) + t * (x₀.im * I), (y : ℂ) + t * (y₀.im * I)) ∈ domain := fun t => by
    simp [domain]; constructor <;> [linarith; constructor <;> linarith]
  have e : ∀ (r u : ℝ) (z : ℂ), z + (r : ℂ) * (u * I) = z + ((r * u : ℝ) : ℂ) * I := fun r u z => by
    push_cast; ring
  set f := fun t : ℝ => (potential (x + t * (x₀.im * I)) (y + t * (y₀.im * I))).re with hf
  obtain ⟨m, hm0, hm, hm'⟩ : ∃ m : ℝ, 0 ≤ m ∧
      (∀ t ∈ Icc (0 : ℝ) 1, -m ≤ formQ x y (t * x₀.im) (t * y₀.im) x₀.im y₀.im) ∧
      (m = 0 ∨ planeValue x₀ y₀ x y ≤ (potential x₀ y₀).re - 1 / 100000000 - m / 2) := by
    by_cases h : x ≤ 79 / 125 ∨ 907 / 1000 ≤ x ∨ 31 / 100 ≤ y - x / 2
    · exact ⟨0, le_rfl, fun t ht => by
        simpa using (formQ_diag hs.im_fst hs.im_snd hb ht).2 h, Or.inl rfl⟩
    · refine ⟨61 / 1000, by norm_num, fun t ht => (formQ_diag hs.im_fst hs.im_snd hb ht).1,
        Or.inr ?_⟩
      simp only [not_or, not_le] at h
      have : y - x / 2 ≤ -(31 / 100) := by
        rcases he with h' | h' | h'
        · linarith
        · linarith
        · rcases le_abs.1 h' with h' | h' <;> linarith
      linarith [h1' this]
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) fun t => f t + m / 2 * t ^ 2 := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (fun t _ =>
      ((hasDerivAt_re_potential (hd t)).add ((hasDerivAt_pow 2 t).const_mul
          _)).continuousAt.continuousWithinAt)
      (fun t _ => ((hasDerivAt_re_potential (hd t)).add
        ((hasDerivAt_pow 2 t).const_mul _)).hasDerivWithinAt)
      (fun t _ => ((hasDerivAt_re_potential_deriv (hd t)).add
        (((hasDerivAt_pow 1 t).const_mul _).const_mul _)).hasDerivWithinAt) fun t ht => ?_
    rw [e t x₀.im, e t y₀.im, re_deriv2_imag (by linarith) (by linarith) (by linarith)]
    have := hm t (interior_subset ht)
    simp
    linarith
  have h := hconv.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (sub_nonneg.2 hs'.2) hs'.1 (sub_add_cancel 1 s)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hf, e, one_mul, ofReal_zero, zero_mul,
    add_zero] at h
  rw [planeValue] at h1 hm'
  obtain ⟨s0, s1⟩ := hs'
  have key : (potential (x + x₀.im * I) (y + y₀.im * I)).re + m / 2 * (1 - s) ≤
      (potential x₀ y₀).re - 1 / 100000000 := by
    rcases hm' with rfl | hm'
    · have := sq_dist_edge hs.mem_band he
      linarith
    · linarith [mul_le_mul_of_nonneg_left (show 1 - s ≤ 1 by linarith) (show 0 ≤ m / 2 by linarith)]
  linarith [mul_le_mul_of_nonneg_left key s0,
    mul_le_mul_of_nonneg_left (h0.trans (show _ ≤ (potential x₀ y₀).re - 1 / 100000000 by linarith))
      (sub_nonneg.2 s1)]

end Canon.SixOne

end
