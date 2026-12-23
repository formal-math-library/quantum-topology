/-
Crossing paths of a triangle.
-/
import Canon.Lemmas.Skein.Punctured.Planar
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Crossing paths of a triangle

Two paths of a triangle whose end points lie on the boundary of the triangle meet as soon as the
end points of the second path lie strictly on different sides of the line through the end points
of the first one.

## Main results

* `Skein.Punctured.exists_eq_of_crossing_of_rays`: in the plane, a path `p` whose end points lie
  on a horizontal line and a path `q` from below that line to above it meet, if `q` meets the line
  only between the end points of `p` and if `p` misses a ray going down from the first point of
  `q` and a ray going up from its last point.
* `stdSimplex.exists_eq_of_interlaced`: the statement for the triangle, in barycentric
  coordinates.
-/

open Set

namespace Skein.Punctured

/-- The clamp of a real number to the unit interval. -/
private def clamp (x : ℝ) : ℝ := max 0 (min x 1)

private theorem clamp_mem (x : ℝ) : clamp x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private theorem continuous_clamp : Continuous clamp := by
  unfold clamp
  fun_prop

/-- The three pieces of a path prolonged at both ends. -/
private theorem clamp_cases (x : ℝ) :
    (x < 0 ∧ clamp x = 0 ∧ min x 0 = x ∧ max (x - 1) 0 = 0 ∧ max (-x) 0 = -x) ∨
      (x ∈ Icc (0 : ℝ) 1 ∧ clamp x = x ∧ min x 0 = 0 ∧ max (x - 1) 0 = 0 ∧ max (-x) 0 = 0) ∨
      (1 < x ∧ clamp x = 1 ∧ min x 0 = 0 ∧ max (x - 1) 0 = x - 1 ∧ max (-x) 0 = 0) := by
  rcases lt_or_ge x 0 with h | h
  · refine Or.inl ⟨h, ?_, min_eq_left h.le, max_eq_right (by linarith),
      max_eq_left (by linarith)⟩
    rw [clamp, min_eq_left (by linarith), max_eq_left h.le]
  · rcases le_or_gt x 1 with h' | h'
    · refine Or.inr (Or.inl ⟨⟨h, h'⟩, ?_, min_eq_right h, max_eq_right (by linarith),
        max_eq_right (by linarith)⟩)
      rw [clamp, min_eq_left h', max_eq_right h]
    · refine Or.inr (Or.inr ⟨h', ?_, min_eq_right h, max_eq_left (by linarith),
        max_eq_right (by linarith)⟩)
      rw [clamp, min_eq_right h'.le, max_eq_right zero_le_one]

/-- The crossing lemma for a path `p` prolonged by horizontal rays of length `L` and a path `q`
prolonged by rays of directions `w` and `w'`, once the prolonged paths are long enough. -/
private theorem exists_eq_of_crossing_of_rays_aux {p q : ℝ → ℝ × ℝ}
    (hp : ContinuousOn p (Icc 0 1)) (hq : ContinuousOn q (Icc 0 1)) (h1 : (p 0).2 = (p 1).2)
    (h2 : (q 0).2 < (p 0).2) (h3 : (p 0).2 < (q 1).2)
    (h4 : ∀ t ∈ Icc (0 : ℝ) 1, (q t).2 = (p 0).2 → (p 0).1 ≤ (q t).1 ∧ (q t).1 ≤ (p 1).1)
    {w w' : ℝ × ℝ} (hw : w.2 < 0) (hw' : 0 < w'.2)
    (h5 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r → p s ≠ q 0 + r • w)
    (h6 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r → p s ≠ q 1 + r • w') {S L : ℝ} (hS : 0 < S)
    (hL : 0 < L)
    (hS' : ∀ σ : ℝ, (q 0).2 + S * w.2 ≤ (p (clamp σ)).2 ∧ (p (clamp σ)).2 ≤ (q 1).2 + S * w'.2)
    (hL' : ∀ τ ∈ Icc (-1 : ℝ) 2,
      (p 0).1 - L ≤ (q (clamp τ)).1 + max (-τ) 0 * S * w.1 + max (τ - 1) 0 * S * w'.1 ∧
        (q (clamp τ)).1 + max (-τ) 0 * S * w.1 + max (τ - 1) 0 * S * w'.1 ≤ (p 1).1 + L) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, p s = q t := by
  -- the prolonged paths, on the interval `[-1, 2]`
  let P : ℝ → ℝ × ℝ := fun σ => p (clamp σ) + ((min σ 0 + max (σ - 1) 0) * L, 0)
  let Q : ℝ → ℝ × ℝ := fun τ =>
    q (clamp τ) + (max (-τ) 0 * S) • w + (max (τ - 1) 0 * S) • w'
  have hPc : Continuous fun s : ℝ => P (3 * s - 1) := by
    have h : Continuous fun s : ℝ => p (clamp (3 * s - 1)) :=
      hp.comp_continuous (continuous_clamp.comp (by fun_prop)) fun s => clamp_mem _
    exact h.add (by fun_prop)
  have hQc : Continuous fun t : ℝ => Q (3 * t - 1) := by
    have h : Continuous fun t : ℝ => q (clamp (3 * t - 1)) :=
      hq.comp_continuous (continuous_clamp.comp (by fun_prop)) fun t => clamp_mem _
    exact (h.add (by fun_prop)).add (by fun_prop)
  have c0 : clamp (3 * 0 - 1) = 0 := by norm_num [clamp]
  have c1 : clamp (3 * 1 - 1) = 1 := by norm_num [clamp]
  obtain ⟨s, hs, t, ht, hst⟩ := exists_eq_of_crossing (p := fun s => P (3 * s - 1))
    (q := fun t => Q (3 * t - 1)) hPc.continuousOn hQc.continuousOn
    (fun t ht => by
      have e0 : (P (3 * 0 - 1)).1 = (p 0).1 - L := by
        simp only [P, c0]
        norm_num
        ring
      have e1 : (P (3 * 1 - 1)).1 = (p 1).1 + L := by
        simp only [P, c1]
        norm_num
      have e2 : (Q (3 * t - 1)).1 = (q (clamp (3 * t - 1))).1 +
          max (-(3 * t - 1)) 0 * S * w.1 + max (3 * t - 1 - 1) 0 * S * w'.1 := by
        simp [Q]
      rw [e0, e1, e2]
      exact hL' _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun s hs => by
      have e0 : (Q (3 * 0 - 1)).2 = (q 0).2 + S * w.2 := by
        simp only [Q, c0]
        norm_num
      have e1 : (Q (3 * 1 - 1)).2 = (q 1).2 + S * w'.2 := by
        simp only [Q, c1]
        norm_num
      have e2 : (P (3 * s - 1)).2 = (p (clamp (3 * s - 1))).2 := by simp [P]
      rw [e0, e1, e2]
      exact hS' _)
  have e1 : (p (clamp (3 * s - 1))).1 + (min (3 * s - 1) 0 + max (3 * s - 1 - 1) 0) * L =
      (q (clamp (3 * t - 1))).1 + max (-(3 * t - 1)) 0 * S * w.1 +
        max (3 * t - 1 - 1) 0 * S * w'.1 := by
    simpa [P, Q] using congrArg Prod.fst hst
  have e2 : (p (clamp (3 * s - 1))).2 = (q (clamp (3 * t - 1))).2 +
      max (-(3 * t - 1)) 0 * S * w.2 + max (3 * t - 1 - 1) 0 * S * w'.2 := by
    simpa [P, Q] using congrArg Prod.snd hst
  clear_value P Q
  clear hst hPc hQc P Q
  generalize 3 * s - 1 = σ at e1 e2
  generalize 3 * t - 1 = τ at e1 e2
  rcases clamp_cases σ with ⟨hσ0, a1, a2, a3, -⟩ | ⟨hσm, a1, a2, a3, -⟩ | ⟨hσ1, a1, a2, a3, -⟩ <;>
    rcases clamp_cases τ with ⟨hτ0, b1, -, b3, b4⟩ | ⟨hτm, b1, -, b3, b4⟩ |
      ⟨hτ1, b1, -, b3, b4⟩ <;>
    rw [a1, a2, a3, b1, b3, b4] at e1 <;> rw [a1, b1, b3, b4] at e2
  · nlinarith [mul_pos (mul_pos (neg_pos.mpr hτ0) hS) (neg_pos.mpr hw)]
  · have h := (h4 τ hτm (by linarith)).1
    nlinarith [mul_pos (neg_pos.mpr hσ0) hL]
  · nlinarith [mul_pos (mul_pos (sub_pos.mpr hτ1) hS) hw']
  · refine absurd (Prod.ext ?_ ?_) (h5 σ hσm (-τ * S) (mul_pos (neg_pos.mpr hτ0) hS))
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linarith
  · exact ⟨σ, hσm, τ, hτm, Prod.ext (by linarith) (by linarith)⟩
  · refine absurd (Prod.ext ?_ ?_) (h6 σ hσm ((τ - 1) * S) (mul_pos (sub_pos.mpr hτ1) hS))
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linarith
  · nlinarith [mul_pos (mul_pos (neg_pos.mpr hτ0) hS) (neg_pos.mpr hw)]
  · have h := (h4 τ hτm (by linarith)).2
    nlinarith [mul_pos (sub_pos.mpr hσ1) hL]
  · nlinarith [mul_pos (mul_pos (sub_pos.mpr hτ1) hS) hw']

/-- **Crossing a chord.**  Let `p` be a path of the plane whose end points lie on a horizontal
line, and `q` a path from a point below that line to a point above it, which meets the line only
between the end points of `p`.  If `p` misses the open ray from the first point of `q` in a
direction `w` pointing downwards, and the open ray from the last point of `q` in a direction `w'`
pointing upwards, then `p` and `q` have a common point. -/
theorem exists_eq_of_crossing_of_rays {p q : ℝ → ℝ × ℝ} (hp : ContinuousOn p (Icc 0 1))
    (hq : ContinuousOn q (Icc 0 1)) (h1 : (p 0).2 = (p 1).2) (h2 : (q 0).2 < (p 0).2)
    (h3 : (p 0).2 < (q 1).2)
    (h4 : ∀ t ∈ Icc (0 : ℝ) 1, (q t).2 = (p 0).2 → (p 0).1 ≤ (q t).1 ∧ (q t).1 ≤ (p 1).1)
    {w w' : ℝ × ℝ} (hw : w.2 < 0) (hw' : 0 < w'.2)
    (h5 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r → p s ≠ q 0 + r • w)
    (h6 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r → p s ≠ q 1 + r • w') :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, p s = q t := by
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  have hp2 : ∀ σ, -C₁ ≤ (p (clamp σ)).2 ∧ (p (clamp σ)).2 ≤ C₁ := fun σ =>
    abs_le.mp ((norm_snd_le (p (clamp σ))).trans (hC₁ _ (clamp_mem σ)))
  have hq1 : ∀ τ, -C₂ ≤ (q (clamp τ)).1 ∧ (q (clamp τ)).1 ≤ C₂ := fun τ =>
    abs_le.mp ((norm_fst_le (q (clamp τ))).trans (hC₂ _ (clamp_mem τ)))
  -- the length of the rays added to `q`
  obtain ⟨S, hS0, hSA, hSB⟩ : ∃ S : ℝ, 0 < S ∧ (q 0).2 + S * w.2 ≤ -C₁ ∧
      C₁ ≤ (q 1).2 + S * w'.2 := by
    refine ⟨|((q 0).2 + C₁) / (-w.2)| + |(C₁ - (q 1).2) / w'.2| + 1, by positivity, ?_, ?_⟩
    · have h' : ((q 0).2 + C₁) / (-w.2) ≤
          |((q 0).2 + C₁) / (-w.2)| + |(C₁ - (q 1).2) / w'.2| + 1 := by
        have := le_abs_self (((q 0).2 + C₁) / (-w.2))
        have := abs_nonneg ((C₁ - (q 1).2) / w'.2)
        linarith
      have := (div_le_iff₀ (by linarith)).mp h'
      linarith
    · have h' : (C₁ - (q 1).2) / w'.2 ≤
          |((q 0).2 + C₁) / (-w.2)| + |(C₁ - (q 1).2) / w'.2| + 1 := by
        have := le_abs_self ((C₁ - (q 1).2) / w'.2)
        have := abs_nonneg (((q 0).2 + C₁) / (-w.2))
        linarith
      have := (div_le_iff₀ hw').mp h'
      linarith
  have hC₂0 : 0 ≤ C₂ := by linarith [(hq1 0).1, (hq1 0).2]
  have hw1 : 0 ≤ S * |w.1| := by positivity
  have hw1' : 0 ≤ S * |w'.1| := by positivity
  refine exists_eq_of_crossing_of_rays_aux hp hq h1 h2 h3 h4 hw hw' h5 h6 hS0
    (L := C₂ + S * |w.1| + S * |w'.1| + |(p 0).1| + |(p 1).1| + 1)
    (by linarith [abs_nonneg (p 0).1, abs_nonneg (p 1).1])
    (fun σ => ⟨hSA.trans (hp2 σ).1, (hp2 σ).2.trans hSB⟩) fun τ hτ => ?_
  have m1 : 0 ≤ max (-τ) 0 := le_max_right _ _
  have m2 : max (-τ) 0 ≤ 1 := max_le (by linarith [hτ.1]) zero_le_one
  have m3 : 0 ≤ max (τ - 1) 0 := le_max_right _ _
  have m4 : max (τ - 1) 0 ≤ 1 := max_le (by linarith [hτ.2]) zero_le_one
  have b1 : |max (-τ) 0 * S * w.1| ≤ S * |w.1| := by
    rw [abs_mul, abs_mul, abs_of_nonneg m1, abs_of_pos hS0]
    nlinarith [abs_nonneg w.1]
  have b2 : |max (τ - 1) 0 * S * w'.1| ≤ S * |w'.1| := by
    rw [abs_mul, abs_mul, abs_of_nonneg m3, abs_of_pos hS0]
    nlinarith [abs_nonneg w'.1]
  have := abs_le.mp b1
  have := abs_le.mp b2
  have := hq1 τ
  have := abs_le.mp (le_refl |(p 0).1|)
  have := abs_le.mp (le_refl |(p 1).1|)
  constructor <;> linarith

end Skein.Punctured

namespace stdSimplex

/-- The determinant of three vectors of the space, written out. -/
private def det₃ (a b c : Fin 3 → ℝ) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

private theorem det_of (a b c : Fin 3 → ℝ) : (Matrix.of ![a, b, c]).det = det₃ a b c := by
  simp only [Matrix.det_fin_three, det₃, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Cramer's rule. -/
private theorem apply_mul_det₃ (a b c x : Fin 3 → ℝ) (i : Fin 3) :
    x i * det₃ a b c = det₃ x b c * a i + det₃ a x c * b i + det₃ a b x * c i := by
  fin_cases i <;> simp only [det₃, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

private theorem det₃_add_det₃_add_det₃ {a b c x : Fin 3 → ℝ} (ha : a 0 + a 1 + a 2 = 1)
    (hb : b 0 + b 1 + b 2 = 1) (hc : c 0 + c 1 + c 2 = 1) (hx : x 0 + x 1 + x 2 = 1) :
    det₃ x b c + det₃ a x c + det₃ a b x = det₃ a b c := by
  have ha' : a 0 = 1 - a 1 - a 2 := by linarith
  have hb' : b 0 = 1 - b 1 - b 2 := by linarith
  have hc' : c 0 = 1 - c 1 - c 2 := by linarith
  have hx' : x 0 = 1 - x 1 - x 2 := by linarith
  simp only [det₃, ha', hb', hc', hx']
  ring

private theorem det₃_eq_zero {a b c : Fin 3 → ℝ} {i : Fin 3} (ha : a i = 0) (hb : b i = 0)
    (hc : c i = 0) : det₃ a b c = 0 := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at ha hb hc <;>
    simp only [det₃, ha, hb, hc] <;> ring

/-- Two points of one side of the triangle have all points of the triangle on one side of their
line. -/
private theorem not_det₃_neg_of_det₃_pos {a b c d : Fin 3 → ℝ} {i : Fin 3} (ha : a i = 0)
    (hb : b i = 0) (hc : 0 ≤ c i) (hd : 0 ≤ d i) (hneg : det₃ a b c < 0)
    (hpos : 0 < det₃ a b d) : False := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, ∀ y : Fin 3 → ℝ, det₃ a b y = κ * y i := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at ha hb ⊢
    · exact ⟨a 1 * b 2 - a 2 * b 1, fun y => by simp only [det₃, ha, hb]; ring⟩
    · exact ⟨a 2 * b 0 - a 0 * b 2, fun y => by simp only [det₃, ha, hb]; ring⟩
    · exact ⟨a 0 * b 1 - a 1 * b 0, fun y => by simp only [det₃, ha, hb]; ring⟩
  rw [hκ] at hneg hpos
  rcases le_or_gt 0 κ with h | h
  · nlinarith [mul_nonneg h hc]
  · nlinarith [mul_nonneg (neg_nonneg.mpr h.le) hd]

/-- The two coordinates `det₃ a c` and `det₃ a b` separate the points of the plane of the
triangle. -/
private theorem eq_of_det₃_eq {a b c x y : Fin 3 → ℝ} (ha : a 0 + a 1 + a 2 = 1)
    (hb : b 0 + b 1 + b 2 = 1) (hc : c 0 + c 1 + c 2 = 1) (hx : x 0 + x 1 + x 2 = 1)
    (hy : y 0 + y 1 + y 2 = 1) (hD : det₃ a b c ≠ 0) (h1 : det₃ a c x = det₃ a c y)
    (h2 : det₃ a b x = det₃ a b y) : x = y := by
  have e1 : det₃ a x c = det₃ a y c := by
    have e : ∀ z : Fin 3 → ℝ, det₃ a z c = -det₃ a c z := fun z => by simp only [det₃]; ring
    rw [e, e, h1]
  have e2 : det₃ x b c = det₃ y b c := by
    have := det₃_add_det₃_add_det₃ ha hb hc hx
    have := det₃_add_det₃_add_det₃ ha hb hc hy
    linarith
  funext i
  have := apply_mul_det₃ a b c x i
  have := apply_mul_det₃ a b c y i
  exact mul_right_cancel₀ hD (by rw [‹x i * _ = _›, ‹y i * _ = _›, e1, e2, h2])

/-- **Crossing paths of a triangle.**  Let `γ` and `δ` be two paths of the triangle, in
barycentric coordinates, whose end points lie on the boundary of the triangle.  If the end points
of `δ` lie strictly on different sides of the line through the end points of `γ` (the two
determinants have different signs), then `γ` and `δ` have a common point. -/
theorem exists_eq_of_interlaced {γ δ : ℝ → Fin 3 → ℝ} (hγ : ContinuousOn γ (Icc 0 1))
    (hδ : ContinuousOn δ (Icc 0 1)) (hγm : MapsTo γ (Icc 0 1) (stdSimplex ℝ (Fin 3)))
    (hδm : MapsTo δ (Icc 0 1) (stdSimplex ℝ (Fin 3))) (ha : ∃ i, γ 0 i = 0)
    (hb : ∃ i, γ 1 i = 0) (hc : ∃ i, δ 0 i = 0) (hd : ∃ i, δ 1 i = 0)
    (hneg : (Matrix.of ![γ 0, γ 1, δ 0]).det < 0)
    (hpos : 0 < (Matrix.of ![γ 0, γ 1, δ 1]).det) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ s = δ t := by
  rw [det_of] at hneg hpos
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsum : ∀ {x : Fin 3 → ℝ}, x ∈ stdSimplex ℝ (Fin 3) → x 0 + x 1 + x 2 = 1 := fun hx => by
    simpa [Fin.sum_univ_three] using hx.2
  generalize hA : γ 0 = a at *
  generalize hB : γ 1 = b at *
  generalize hC : δ 0 = c at *
  generalize hD : δ 1 = d at *
  have haΔ : a ∈ stdSimplex ℝ (Fin 3) := hA ▸ hγm h0
  have hbΔ : b ∈ stdSimplex ℝ (Fin 3) := hB ▸ hγm h1
  have hcΔ : c ∈ stdSimplex ℝ (Fin 3) := hC ▸ hδm h0
  have hdΔ : d ∈ stdSimplex ℝ (Fin 3) := hD ▸ hδm h1
  -- the coordinates `det₃ a c` and `det₃ a b` of the plane of the triangle
  have ua : det₃ a c a = 0 := by simp only [det₃]; ring
  have ub : det₃ a c b = -det₃ a b c := by simp only [det₃]; ring
  have uc : det₃ a c c = 0 := by simp only [det₃]; ring
  have va : det₃ a b a = 0 := by simp only [det₃]; ring
  have vb : det₃ a b b = 0 := by simp only [det₃]; ring
  have hcont : ∀ {η : ℝ → Fin 3 → ℝ} (e f : Fin 3 → ℝ), ContinuousOn η (Icc 0 1) →
      ContinuousOn (fun s => ((det₃ e f (η s), det₃ a b (η s)) : ℝ × ℝ)) (Icc 0 1) := by
    intro η e f hη
    have k : ∀ i : Fin 3, ContinuousOn (fun s => η s i) (Icc 0 1) := fun i =>
      (continuous_apply i).comp_continuousOn hη
    simp only [det₃]
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    fun_prop
  -- a point of the plane on the ray from `e` away from `a` and `b`
  have hray : ∀ {e y : Fin 3 → ℝ} {r : ℝ}, e ∈ stdSimplex ℝ (Fin 3) →
      y ∈ stdSimplex ℝ (Fin 3) → 0 < r →
      det₃ a c y = det₃ a c e + r * (2 * det₃ a c e + det₃ a b c) →
      det₃ a b y = det₃ a b e + r * (2 * det₃ a b e) → ∀ m, e m = 0 → det₃ a b e = 0 := by
    intro e y r he hy hr hu hv m hm
    have hz : y = fun i => e i + r * (2 * e i - a i - b i) := by
      refine eq_of_det₃_eq (hsum haΔ) (hsum hbΔ) (hsum hcΔ) (hsum hy) ?_ hneg.ne ?_ ?_
      · linear_combination (1 + 2 * r) * hsum he - r * hsum haΔ - r * hsum hbΔ
      · rw [hu]
        simp only [det₃]
        ring
      · rw [hv]
        simp only [det₃]
        ring
    have hym : y m = -r * (a m + b m) := by
      have h := congrFun hz m
      simp only [hm] at h
      rw [h]
      ring
    have h1 := hy.1 m
    have h2 := haΔ.1 m
    have h3 := hbΔ.1 m
    have ham : a m = 0 := by nlinarith
    have hbm : b m = 0 := by nlinarith
    exact det₃_eq_zero ham hbm hm
  obtain ⟨s, hs, t, ht, hst⟩ := Skein.Punctured.exists_eq_of_crossing_of_rays
    (p := fun s => (det₃ a c (γ s), det₃ a b (γ s)))
    (q := fun t => (det₃ a c (δ t), det₃ a b (δ t)))
    (w := (2 * det₃ a c c + det₃ a b c, 2 * det₃ a b c))
    (w' := (2 * det₃ a c d + det₃ a b c, 2 * det₃ a b d))
    (hcont a c hγ) (hcont a c hδ) (by simp only [hA, hB, va, vb])
    (by simp only [hA, hC, va]; exact hneg) (by simp only [hA, hD, va]; exact hpos)
    (fun t ht hx0 => by
      simp only [hA, hB, va, ua, ub] at hx0 ⊢
      have hx := hδm ht
      constructor
      · obtain ⟨i, hai⟩ := ha
        have e := apply_mul_det₃ a b c (δ t) i
        have e' : det₃ a (δ t) c = -det₃ a c (δ t) := by simp only [det₃]; ring
        rw [hai, hx0, e'] at e
        rcases (hbΔ.1 i).eq_or_lt with hbi | hbi
        · exact (not_det₃_neg_of_det₃_pos hai hbi.symm (hcΔ.1 i) (hdΔ.1 i) hneg hpos).elim
        · have := hx.1 i
          by_contra hlt
          push Not at hlt
          nlinarith [mul_pos_of_neg_of_neg hlt (neg_neg_of_pos hbi)]
      · obtain ⟨j, hbj⟩ := hb
        have e := apply_mul_det₃ a b c (δ t) j
        have e' : det₃ a (δ t) c = -det₃ a c (δ t) := by simp only [det₃]; ring
        have e'' := det₃_add_det₃_add_det₃ (hsum haΔ) (hsum hbΔ) (hsum hcΔ) (hsum hx)
        rw [hbj, hx0] at e
        rcases (haΔ.1 j).eq_or_lt with haj | haj
        · exact (not_det₃_neg_of_det₃_pos haj.symm hbj (hcΔ.1 j) (hdΔ.1 j) hneg hpos).elim
        · have := hx.1 j
          by_contra hlt
          push Not at hlt
          nlinarith [mul_pos (by linarith : 0 < det₃ a c (δ t) + det₃ a b c) haj])
    (by simp only; linarith) (by simp only; linarith)
    (fun s hs r hr h => by
      obtain ⟨m, hm⟩ := hc
      have h' := Prod.ext_iff.mp h
      simp only [hC, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        at h'
      exact hneg.ne (hray hcΔ (hγm hs) hr h'.1 h'.2 m hm))
    (fun s hs r hr h => by
      obtain ⟨m, hm⟩ := hd
      have h' := Prod.ext_iff.mp h
      simp only [hD, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        at h'
      exact hpos.ne' (hray hdΔ (hγm hs) hr h'.1 h'.2 m hm))
  have hst' := Prod.ext_iff.mp hst
  exact ⟨s, hs, t, ht, eq_of_det₃_eq (hsum haΔ) (hsum hbΔ) (hsum hcΔ) (hsum (hγm hs))
    (hsum (hδm ht)) hneg.ne hst'.1 hst'.2⟩

end stdSimplex
