import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Acute

/-!
# The volume of an ideal tetrahedron with an obtuse angle

If the triangle inscribed in the unit circle has an obtuse angle, the origin lies beyond the
opposite side. The cell and the part over the triangle of the origin and that side make up the two
parts over the other sides, so the measure of the cell is again the sum of the Lobachevsky
functions of the angles, one of which is negative.

## Main results

* `Canon.IdealTetrahedron.hyperbolicMeasure_cell_of_crossRatio_of_obtuse`
-/

noncomputable section

open MeasureTheory Set Real Matrix Canon.UpperHalfSpace3
open scoped ENNReal MatrixGroups ComplexConjugate

namespace Canon.IdealTetrahedron

variable {θ : Fin 3 → ℝ}

/-- The region above the unit sphere over the points whose barycentric weights in the inscribed
triangle satisfy a condition. -/
def weightRegion (θ : Fin 3 → ℝ) (C : ℝ → ℝ → ℝ → Prop) : Set UpperHalfSpace3 :=
  {P | ∃ s t r : ℝ, s + t + r = 1 ∧ C s t r ∧
    (s : ℂ) * circleTriangle θ 0 + t * circleTriangle θ 1 + r * circleTriangle θ 2 = P.base ∧
      1 < Complex.normSq P.base + P.height ^ 2}

theorem cell_circleTriangle_eq_weightRegion (θ : Fin 3 → ℝ) :
    cell (finiteVertices (circleTriangle θ)) =
      weightRegion θ fun s t r => 0 < s ∧ 0 < t ∧ 0 < r := by
  ext P
  rw [mem_cell_circleTriangle_iff]
  constructor
  · rintro ⟨s, hs, hs1, hsb, hP⟩
    simp [bary, Fin.sum_univ_three] at hs1 hsb
    exact ⟨s 0, s 1, s 2, hs1, ⟨hs 0, hs 1, hs 2⟩, hsb, hP⟩
  · rintro ⟨s, t, r, e, ⟨hs, ht, hr⟩, hsb, hP⟩
    exact ⟨![s, t, r], fun k => by fin_cases k <;> simp [hs, ht, hr],
      by simp [Fin.sum_univ_three, e], by simpa [bary, Fin.sum_univ_three] using hsb, hP⟩

/-- Disjoint conditions give disjoint regions. -/
theorem disjoint_weightRegion (hA : twiceArea θ ≠ 0) {C D : ℝ → ℝ → ℝ → Prop}
    (h : ∀ s t r, C s t r → D s t r → False) :
    Disjoint (weightRegion θ C) (weightRegion θ D) := by
  rw [Set.disjoint_left]
  rintro P ⟨s, t, r, e, hC, hsb, -⟩ ⟨s', t', r', e', hD, hsb', -⟩
  have hh := weights_eq_of_bary hA (s := ![s, t, r]) (s' := ![s', t', r'])
    (by simp [Fin.sum_univ_three]; linarith)
    (by simp [bary, Fin.sum_univ_three]; exact hsb.trans hsb'.symm)
  obtain rfl : s = s' := congrFun hh 0
  obtain rfl : t = t' := congrFun hh 1
  obtain rfl : r = r' := congrFun hh 2
  exact h s t r hC hD

variable {a b c : ℝ}

/-- The part beyond the long side by barycentric weights, given those of the centre. -/
theorem rotatedSector_eq_weightRegion (h0 : θ 0 ∈ Ioo (π / 2) π) (ha : 0 < a) (hb : 0 < b)
    (hc : c < 0) (hβ : a + b + c = 1) (e0 : (a : ℂ) * circleTriangle θ 0 +
      b * circleTriangle θ 1 + c * circleTriangle θ 2 = 0) :
    rotatedSector (θ 0 + π) (π - θ 0) =
      weightRegion θ fun s t r => r < 0 ∧ s * c < r * a ∧ t * c < r * b := by
  set u := circleTriangle θ 0
  set v := circleTriangle θ 1
  have hu : Complex.exp (((θ 0 + π : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((π - θ 0 : ℝ) : ℂ) * Complex.I) = u := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    simp [u, circleTriangle, show θ 0 + π + (π - θ 0) = 2 * π by ring]
  have hv : Complex.exp (((θ 0 + π : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-(((π - θ 0 : ℝ) : ℂ) * Complex.I)) = v := by
    rw [← Complex.exp_add, ← sub_eq_add_neg, ← sub_mul, ← Complex.ofReal_sub]
    simp [v, circleTriangle, show θ 0 + π - (π - θ 0) = 2 * θ 0 by ring]
  ext P
  rw [mem_rotatedSector_iff ⟨by linarith [h0.2], by linarith [h0.1]⟩, hu, hv]
  constructor
  · rintro ⟨y, x, hy, hx, hxy, e, hP⟩
    set k := 1 - x - y with hk
    have hk0 : 0 < k := by linarith
    refine ⟨k * a + x, k * b + y, k * c, by linear_combination k * hβ + hk,
      ⟨mul_neg_of_pos_of_neg hk0 hc, by nlinarith, by nlinarith⟩, ?_, hP⟩
    push_cast
    linear_combination (k : ℂ) * e0 - e
  · rintro ⟨s, t, r, e, ⟨hr, hs, ht⟩, hsb, hP⟩
    obtain ⟨k, rfl⟩ : ∃ k, r = k * c := ⟨r / c, (div_mul_cancel₀ r hc.ne).symm⟩
    have hk : 0 < k := by nlinarith
    refine ⟨t - k * b, s - k * a, by nlinarith, by nlinarith, by nlinarith, ?_, hP⟩
    push_cast at hsb ⊢
    linear_combination -hsb + (k : ℂ) * e0

/-- The piece over the second side by barycentric weights. -/
theorem piece_one_eq_weightRegion (t1 : θ 1 ∈ Ioo 0 (π / 2)) (hsum : θ 0 + θ 1 + θ 2 = π)
    (ha : 0 < a) (hβ : a + b + c = 1) (e0 : (a : ℂ) * circleTriangle θ 0 +
      b * circleTriangle θ 1 + c * circleTriangle θ 2 = 0) :
    piece θ 1 = weightRegion θ fun s t r => 0 < s ∧ s * b < t * a ∧ s * c < r * a := by
  set v := circleTriangle θ 1
  set w := circleTriangle θ 2
  ext P
  rw [mem_piece_iff t1 hsum]
  constructor
  · rintro ⟨x, y, hx, hy, hxy, e, hP⟩
    set k := 1 - x - y with hk
    have hk0 : 0 < k := by linarith
    replace e : P.base = x * v + y * w := e
    refine ⟨k * a, k * b + x, k * c + y, by linear_combination k * hβ + hk,
      ⟨mul_pos hk0 ha, by nlinarith, by nlinarith⟩, ?_, hP⟩
    push_cast
    linear_combination (k : ℂ) * e0 - e
  · rintro ⟨s, t, r, e, ⟨hs, ht, hr⟩, hsb, hP⟩
    obtain ⟨k, rfl⟩ : ∃ k, s = k * a := ⟨s / a, (div_mul_cancel₀ s ha.ne').symm⟩
    have hk : 0 < k := by nlinarith
    refine ⟨t - k * b, r - k * c, by nlinarith, by nlinarith, by nlinarith, ?_, hP⟩
    show P.base = _ * v + _ * w
    push_cast at hsb ⊢
    linear_combination -hsb + (k : ℂ) * e0

/-- The piece over the third side by barycentric weights. -/
theorem piece_two_eq_weightRegion (t2 : θ 2 ∈ Ioo 0 (π / 2)) (hsum : θ 0 + θ 1 + θ 2 = π)
    (hb : 0 < b) (hβ : a + b + c = 1) (e0 : (a : ℂ) * circleTriangle θ 0 +
      b * circleTriangle θ 1 + c * circleTriangle θ 2 = 0) :
    piece θ 2 = weightRegion θ fun s t r => 0 < t ∧ t * a < s * b ∧ t * c < r * b := by
  set u := circleTriangle θ 0
  set w := circleTriangle θ 2
  ext P
  rw [mem_piece_iff t2 hsum]
  constructor
  · rintro ⟨x, y, hx, hy, hxy, e, hP⟩
    set k := 1 - x - y with hk
    have hk0 : 0 < k := by linarith
    replace e : P.base = x * w + y * u := e
    refine ⟨k * a + y, k * b, k * c + x, by linear_combination k * hβ + hk,
      ⟨mul_pos hk0 hb, by nlinarith, by nlinarith⟩, ?_, hP⟩
    push_cast
    linear_combination (k : ℂ) * e0 - e
  · rintro ⟨s, t, r, e, ⟨ht, hs, hr⟩, hsb, hP⟩
    obtain ⟨k, rfl⟩ : ∃ k, t = k * b := ⟨t / b, (div_mul_cancel₀ t hb.ne').symm⟩
    have hk : 0 < k := by nlinarith
    refine ⟨r - k * c, s - k * a, by nlinarith, by nlinarith, by nlinarith, ?_, hP⟩
    show P.base = _ * w + _ * u
    push_cast at hsb ⊢
    linear_combination -hsb + (k : ℂ) * e0

/-- The measure of the cell over an inscribed triangle with an obtuse angle. -/
theorem hyperbolicMeasure_cell_circleTriangle_of_obtuse (h0 : θ 0 ∈ Ioo (π / 2) π)
    (h1 : 0 < θ 1) (h2 : 0 < θ 2) (hsum : θ 0 + θ 1 + θ 2 = π) :
    0 ≤ lobachevsky (θ 0) + lobachevsky (θ 1) + lobachevsky (θ 2) ∧
      hyperbolicMeasure (cell (finiteVertices (circleTriangle θ))) =
        ENNReal.ofReal (lobachevsky (θ 0) + lobachevsky (θ 1) + lobachevsky (θ 2)) := by
  have hπ := pi_pos
  have t0 : π - θ 0 ∈ Ioo 0 (π / 2) := ⟨by linarith [h0.2], by linarith [h0.1]⟩
  have t1 : θ 1 ∈ Ioo 0 (π / 2) := ⟨h1, by linarith [h0.1]⟩
  have t2 : θ 2 ∈ Ioo 0 (π / 2) := ⟨h2, by linarith [h0.1]⟩
  have hA : 0 < twiceArea θ := twiceArea_pos (fun j => by
    fin_cases j
    · exact ⟨show 0 < θ 0 by linarith [h0.1], h0.2⟩
    · exact ⟨h1, show θ 1 < π by linarith [t1.2]⟩
    · exact ⟨h2, show θ 2 < π by linarith [t2.2]⟩) hsum
  obtain ⟨hβ, hβ0⟩ := sum_centre hsum hA.ne'
  set a := centre θ 0 with ha'
  set b := centre θ 1 with hb'
  set c := centre θ 2 with hc'
  have ha : 0 < a := div_pos (sin_pos_of_pos_of_lt_pi (x := 2 * θ 1) (by linarith)
    (by linarith [t1.2])) hA
  have hb : 0 < b := div_pos (sin_pos_of_pos_of_lt_pi (x := 2 * θ 2) (by linarith)
    (by linarith [t2.2])) hA
  have hc : c < 0 := by
    refine div_neg_of_neg_of_pos ?_ hA
    show sin (2 * θ 0) < 0
    rw [show 2 * θ 0 = (2 * θ 0 - π) + π by ring, sin_add_pi, neg_lt_zero]
    exact sin_pos_of_pos_of_lt_pi (by linarith [h0.1]) (by linarith [h0.2])
  simp only [bary, Fin.sum_univ_three, ← ha', ← hb', ← hc'] at hβ hβ0
  set u := circleTriangle θ 0 with hu
  set v := circleTriangle θ 1 with hv
  set w := circleTriangle θ 2 with hw
  have e0 : (a : ℂ) * u + b * v + c * w = 0 := hβ0
  have hT := cell_circleTriangle_eq_weightRegion θ
  have hXR := rotatedSector_eq_weightRegion h0 ha hb hc hβ e0
  have h1R := piece_one_eq_weightRegion t1 hsum ha hβ e0
  have h2R := piece_two_eq_weightRegion t2 hsum hb hβ e0
  set T := cell (finiteVertices (circleTriangle θ))
  set X := rotatedSector (θ 0 + π) (π - θ 0) with hX
  have dTX : Disjoint T X := by
    rw [hT, hXR]
    exact disjoint_weightRegion hA.ne' fun s t r h h' => by linarith [h.2.2, h'.1]
  have d12 : Disjoint (piece θ 1) (piece θ 2) := by
    rw [h1R, h2R]
    exact disjoint_weightRegion hA.ne' fun s t r h h' => by linarith [h.2.1, h'.2.1]
  -- up to two vertical planes the unions agree
  have hw0 : w ≠ 0 := fun h => by simpa [h, w] using normSq_circleTriangle θ 2
  have huv : v - u ≠ 0 := fun h => by
    have := hA.ne'
    simp only [twiceArea] at this
    rw [show circleTriangle θ 1 - circleTriangle θ 0 = 0 from h] at this
    simp at this
  have hsub₁ : T ∪ X ⊆ (piece θ 1 ∪ piece θ 2) ∪ {P | (P.base * conj w).im = 0} := by
    rw [hT, hXR, h1R, h2R]
    rintro P (⟨s, t, r, e, h, hsb, hP⟩ | ⟨s, t, r, e, h, hsb, hP⟩)
    all_goals
      have hs : 0 < s := by nlinarith [h.1, h.2.1]
      have ht : 0 < t := by nlinarith [h.1, h.2.1, h.2.2]
      have hr : s * c < r * a ∧ t * c < r * b :=
        ⟨by nlinarith [h.1, h.2.1, h.2.2], by nlinarith [h.1, h.2.1, h.2.2]⟩
      rcases lt_trichotomy (s * b) (t * a) with h' | h' | h'
      · exact .inl (.inl ⟨s, t, r, e, ⟨hs, h', hr.1⟩, hsb, hP⟩)
      · obtain ⟨k, rfl⟩ : ∃ k, s = k * a := ⟨s / a, (div_mul_cancel₀ s ha.ne').symm⟩
        have : t = k * b := mul_right_cancel₀ ha.ne' (by linarith)
        subst this
        have hbase : P.base = ((r - k * c : ℝ) : ℂ) * w := by
          push_cast at hsb ⊢
          linear_combination -hsb + (k : ℂ) * e0
        refine .inr ?_
        simp only [mem_ofPred_eq, hbase, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul,
          Complex.ofReal_im]
      · exact .inl (.inr ⟨s, t, r, e, ⟨ht, h', hr.2⟩, hsb, hP⟩)
  have hsub₂ : piece θ 1 ∪ piece θ 2 ⊆
      (T ∪ X) ∪ {P | (P.base * conj (v - u)).im = (u * conj (v - u)).im} := by
    rw [hT, hXR, h1R, h2R]
    rintro P (⟨s, t, r, e, ⟨hs, h, h'⟩, hsb, hP⟩ | ⟨s, t, r, e, ⟨ht, h, h'⟩, hsb, hP⟩)
    all_goals
      rcases lt_trichotomy r 0 with hr | rfl | hr
      · exact .inl (.inr ⟨s, t, r, e, ⟨hr, by nlinarith, by nlinarith⟩, hsb, hP⟩)
      · refine .inr ?_
        have hbase : P.base = u + (t : ℂ) * (v - u) := by
          rw [← hsb, show s = 1 - t by linarith]
          push_cast
          ring
        simp only [mem_ofPred_eq, hbase, add_mul, mul_assoc, Complex.mul_conj, Complex.add_im,
          ← Complex.ofReal_mul, Complex.ofReal_im, add_zero]
      · exact .inl (.inl ⟨s, t, r, e, ⟨by nlinarith, by nlinarith, hr⟩, hsb, hP⟩)
  have heq : hyperbolicMeasure (T ∪ X) = hyperbolicMeasure (piece θ 1 ∪ piece θ 2) :=
    le_antisymm
      (((measure_mono hsub₁).trans (measure_union_le _ _)).trans_eq
        (by rw [hyperbolicMeasure_verticalPlane hw0, add_zero]))
      (((measure_mono hsub₂).trans (measure_union_le _ _)).trans_eq
        (by rw [hyperbolicMeasure_verticalPlane huv, add_zero]))
  have m1 : hyperbolicMeasure (piece θ 1) = ENNReal.ofReal (lobachevsky (θ 1)) :=
    hyperbolicMeasure_rotatedSector _ t1
  have m2 : hyperbolicMeasure (piece θ 2) = ENNReal.ofReal (lobachevsky (θ 2)) :=
    hyperbolicMeasure_rotatedSector _ t2
  rw [measure_union dTX (measurableSet_rotatedSector _ _),
    measure_union d12 (show MeasurableSet (piece θ 2) from measurableSet_rotatedSector _ _), m1, m2,
    hX, hyperbolicMeasure_rotatedSector _ t0, lobachevsky_pi_sub,
    ← ENNReal.ofReal_add (lobachevsky_pos t1.1 t1.2).le (lobachevsky_pos t2.1 t2.2).le] at heq
  have h0' : 0 ≤ -lobachevsky (θ 0) := by
    rw [← lobachevsky_pi_sub]
    exact (lobachevsky_pos t0.1 t0.2).le
  refine ⟨?_, ?_⟩
  · have hle := (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (lobachevsky_pos t1.1 t1.2).le (lobachevsky_pos t2.1 t2.2).le)).1
      (le_add_self.trans_eq heq)
    linarith
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top heq, ← ENNReal.ofReal_sub _ h0']
  congr 1
  ring

/-- An ideal tetrahedron whose cross ratio `z` is the apex of a triangle on `0` and `1` in the upper
half-plane with an obtuse angle at the apex has as measure the sum of the Lobachevsky functions of
the angles. -/
theorem hyperbolicMeasure_cell_of_crossRatio_of_obtuse {v : Fin 4 → Fin 2 → ℂ}
    (hv : IsIndependent v) {z : ℂ} (hz : crossRatio (v 0) (v 1) (v 2) (v 3) = z) (him : 0 < z.im)
    (hobtuse : Complex.normSq z < z.re) :
    0 ≤ lobachevsky z.arg + lobachevsky (1 / (1 - z)).arg + lobachevsky (1 - 1 / z).arg ∧
      hyperbolicMeasure (cell v) = ENNReal.ofReal (lobachevsky z.arg +
        lobachevsky (1 / (1 - z)).arg + lobachevsky (1 - 1 / z).arg) := by
  obtain ⟨hA, hB, hC, -, hsum⟩ := arg_triangle him
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 fun h => by simp [h] at him
  have rC : (1 - 1 / z).re < 0 := by
    simp [Complex.inv_re, one_lt_div hn, hobtuse]
  have hC2 : π / 2 < (1 - 1 / z).arg := by
    by_contra h
    push Not at h
    have := cos_nonneg_of_mem_Icc (x := (1 - 1 / z).arg) ⟨by linarith [pi_pos], h⟩
    have e := Complex.norm_mul_cos_arg (1 - 1 / z)
    nlinarith [norm_nonneg (1 - 1 / z)]
  obtain ⟨hpos, hμ⟩ := hyperbolicMeasure_cell_circleTriangle_of_obtuse
    (θ := ![(1 - 1 / z).arg, z.arg, (1 / (1 - z)).arg])
    ⟨hC2, show (1 - 1 / z).arg < π by linarith⟩ hA hB (by simp at hsum ⊢; linarith)
  rw [hyperbolicMeasure_cell_eq_circleTriangle hv hz him, hμ]
  simp at hpos ⊢
  exact ⟨by linarith, by congr 1; ring⟩

end Canon.IdealTetrahedron

end
