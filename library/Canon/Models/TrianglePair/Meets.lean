import Canon.Models.TrianglePair.Zones

open Real

namespace TrianglePair

/-- A continuous function with values of opposite signs at `lo ≤ hi` has a zero between. -/
lemma exists_zero_of_sign {g : ℝ → ℝ} (hg : Continuous g) {lo hi : ℝ} (hlh : lo ≤ hi)
    (h : (g lo < 0 ∧ 0 < g hi) ∨ (0 < g lo ∧ g hi < 0)) : ∃ x ∈ Set.Ioo lo hi, g x = 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact intermediate_value_Ioo hlh hg.continuousOn ⟨h1, h2⟩
  · exact intermediate_value_Ioo' hlh hg.continuousOn ⟨h2, h1⟩

/-- A point of the closed unit disc has both coordinates in `[-1, 1]`. -/
lemma coords_of_disc {p : ℝ × ℝ} (h : p.1 ^ 2 + p.2 ^ 2 ≤ 1) :
    -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-- The circles about `C₀` and `C₁` meet in the unit disc only at `(1/2, 1/10)`. -/
lemma eq_meet01 {p : ℝ × ℝ} (h0 : OnCirc (-43 / 10, -13 / 10) p) (h1 : OnCirc (53 / 10, -13 / 10) p)
    (hK : p.1 ^ 2 + p.2 ^ 2 ≤ 1) : p = (1 / 2, 1 / 10) := by
  unfold OnCirc at h0 h1
  have hx : p.1 = 1 / 2 := by linear_combination (5 / 96) * (h0 - h1)
  have hy : (p.2 - 1 / 10) * (p.2 + 27 / 10) = 0 := by rw [hx] at h0; linear_combination h0
  obtain ⟨-, -, hy0, -⟩ := coords_of_disc hK
  rcases mul_eq_zero.1 hy with h | h
  · exact Prod.ext hx (by linarith)
  · exact absurd h (by linarith)

/-- The circles about `C₀` and `C₂` meet near `(0.5357, -0.0288)`. -/
lemma exists_meet02 : ∃ p : ℝ × ℝ, OnCirc (-43 / 10, -13 / 10) p ∧ OnCirc (0, -5) p ∧
    535 / 1000 < p.1 ∧ p.1 < 536 / 1000 ∧ -3 / 100 < p.2 ∧ p.2 < 0 := by
  obtain ⟨x, hx, h⟩ := exists_zero_of_sign
    (g := fun x => x ^ 2 + ((43 * x - 241 / 10) / 37 + 5) ^ 2 - 25) (by fun_prop)
    (by norm_num : (535 / 1000 : ℝ) ≤ 536 / 1000) (Or.inl ⟨by norm_num, by norm_num⟩)
  refine ⟨(x, (43 * x - 241 / 10) / 37), ?_, ?_, hx.1, hx.2, ?_, ?_⟩
  · unfold OnCirc; linear_combination h
  · unfold OnCirc; linear_combination h
  · show -3 / 100 < (43 * x - 241 / 10) / 37; linarith [hx.1]
  · show (43 * x - 241 / 10) / 37 < 0; linarith [hx.2]

/-- The circles about `C₀` and `C₂` meet in the unit disc in at most one point. -/
lemma eq_of_meet02 {p q : ℝ × ℝ} (hp0 : OnCirc (-43 / 10, -13 / 10) p) (hp2 : OnCirc (0, -5) p)
    (hq0 : OnCirc (-43 / 10, -13 / 10) q) (hq2 : OnCirc (0, -5) q) (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 1)
    (hq : q.1 ^ 2 + q.2 ^ 2 ≤ 1) : p = q := by
  unfold OnCirc at hp0 hp2 hq0 hq2
  have hyp : p.2 = (43 * p.1 - 241 / 10) / 37 := by linear_combination (-5 / 37) * (hp0 - hp2)
  have hyq : q.2 = (43 * q.1 - 241 / 10) / 37 := by linear_combination (-5 / 37) * (hq0 - hq2)
  have e : (p.1 - q.1) * (3218 / 1369 * (p.1 + q.1) + 69187 / 6845) = 0 := by
    linear_combination hp2 - (p.2 + (43 * p.1 - 241 / 10) / 37 + 10) * hyp - hq2 +
      (q.2 + (43 * q.1 - 241 / 10) / 37 + 10) * hyq
  obtain ⟨hp1, -, -, -⟩ := coords_of_disc hp
  obtain ⟨hq1, -, -, -⟩ := coords_of_disc hq
  rcases mul_eq_zero.1 e with h | h
  · have hx : p.1 = q.1 := by linarith
    exact Prod.ext hx (by rw [hyp, hyq, hx])
  · exact absurd h (by linarith)

/-- The circles about `C₁` and `C₂` meet near `(0.4661, -0.0218)`. -/
lemma exists_meet12 : ∃ p : ℝ × ℝ, OnCirc (53 / 10, -13 / 10) p ∧ OnCirc (0, -5) p ∧
    466 / 1000 < p.1 ∧ p.1 < 467 / 1000 ∧ -3 / 100 < p.2 ∧ p.2 < 0 := by
  obtain ⟨x, hx, h⟩ := exists_zero_of_sign
    (g := fun x => x ^ 2 + ((239 / 10 - 53 * x) / 37 + 5) ^ 2 - 25) (by fun_prop)
    (by norm_num : (466 / 1000 : ℝ) ≤ 467 / 1000) (Or.inr ⟨by norm_num, by norm_num⟩)
  refine ⟨(x, (239 / 10 - 53 * x) / 37), ?_, ?_, hx.1, hx.2, ?_, ?_⟩
  · unfold OnCirc; linear_combination h
  · unfold OnCirc; linear_combination h
  · show -3 / 100 < (239 / 10 - 53 * x) / 37; linarith [hx.2]
  · show (239 / 10 - 53 * x) / 37 < 0; linarith [hx.1]

/-- The circles about `C₁` and `C₂` meet in the unit disc in at most one point. -/
lemma eq_of_meet12 {p q : ℝ × ℝ} (hp0 : OnCirc (53 / 10, -13 / 10) p) (hp2 : OnCirc (0, -5) p)
    (hq0 : OnCirc (53 / 10, -13 / 10) q) (hq2 : OnCirc (0, -5) q) (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 1)
    (hq : q.1 ^ 2 + q.2 ^ 2 ≤ 1) : p = q := by
  unfold OnCirc at hp0 hp2 hq0 hq2
  have hyp : p.2 = (239 / 10 - 53 * p.1) / 37 := by linear_combination (-5 / 37) * (hp0 - hp2)
  have hyq : q.2 = (239 / 10 - 53 * q.1) / 37 := by linear_combination (-5 / 37) * (hq0 - hq2)
  have e : (p.1 - q.1) * (4178 / 1369 * (p.1 + q.1) - 110717 / 6845) = 0 := by
    linear_combination hp2 - (p.2 + (239 / 10 - 53 * p.1) / 37 + 10) * hyp - hq2 +
      (q.2 + (239 / 10 - 53 * q.1) / 37 + 10) * hyq
  obtain ⟨-, hp1, -, -⟩ := coords_of_disc hp
  obtain ⟨-, hq1, -, -⟩ := coords_of_disc hq
  rcases mul_eq_zero.1 e with h | h
  · have hx : p.1 = q.1 := by linarith
    exact Prod.ext hx (by rw [hyp, hyq, hx])
  · exact absurd h (by linarith)

/-- The circles about `C₀` and `E` meet near `(0.4949, 0.1174)`. -/
lemma exists_turn02 : ∃ p : ℝ × ℝ, OnCirc (-43 / 10, -13 / 10) p ∧ OnCirc (7 / 5, -24 / 5) p ∧
    494 / 1000 < p.1 ∧ p.1 < 495 / 1000 ∧ 115 / 1000 < p.2 ∧ p.2 < 118 / 1000 := by
  obtain ⟨x, hx, h⟩ := exists_zero_of_sign
    (g := fun x => (x - 7 / 5) ^ 2 + ((57 / 5 * x - 241 / 50) / 7 + 24 / 5) ^ 2 - 25)
    (by fun_prop) (by norm_num : (494 / 1000 : ℝ) ≤ 495 / 1000)
    (Or.inl ⟨by norm_num, by norm_num⟩)
  refine ⟨(x, (57 / 5 * x - 241 / 50) / 7), ?_, ?_, hx.1, hx.2, ?_, ?_⟩
  · unfold OnCirc; linear_combination h
  · unfold OnCirc; linear_combination h
  · show 115 / 1000 < (57 / 5 * x - 241 / 50) / 7; linarith [hx.1]
  · show (57 / 5 * x - 241 / 50) / 7 < 118 / 1000; linarith [hx.2]

/-- The circles about `C₀` and `E` meet in the unit disc in at most one point. -/
lemma eq_of_turn02 {p q : ℝ × ℝ} (hp0 : OnCirc (-43 / 10, -13 / 10) p)
    (hp2 : OnCirc (7 / 5, -24 / 5) p) (hq0 : OnCirc (-43 / 10, -13 / 10) q)
    (hq2 : OnCirc (7 / 5, -24 / 5) q) (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 1)
    (hq : q.1 ^ 2 + q.2 ^ 2 ≤ 1) : p = q := by
  unfold OnCirc at hp0 hp2 hq0 hq2
  have hyp : p.2 = (57 / 5 * p.1 - 241 / 50) / 7 := by linear_combination (-1 / 7) * (hp0 - hp2)
  have hyq : q.2 = (57 / 5 * q.1 - 241 / 50) / 7 := by linear_combination (-1 / 7) * (hq0 - hq2)
  have e : (p.1 - q.1) * (4474 / 1225 * (p.1 + q.1) + 64873 / 6125) = 0 := by
    linear_combination hp2 - (p.2 + (57 / 5 * p.1 - 241 / 50) / 7 + 48 / 5) * hyp - hq2 +
      (q.2 + (57 / 5 * q.1 - 241 / 50) / 7 + 48 / 5) * hyq
  obtain ⟨hp1, -, -, -⟩ := coords_of_disc hp
  obtain ⟨hq1, -, -, -⟩ := coords_of_disc hq
  rcases mul_eq_zero.1 e with h | h
  · have hx : p.1 = q.1 := by linarith
    exact Prod.ext hx (by rw [hyp, hyq, hx])
  · exact absurd h (by linarith)

/-- The circles about `C₁` and `E` meet near `(0.5057, 0.1194)`. -/
lemma exists_turn12 : ∃ p : ℝ × ℝ, OnCirc (53 / 10, -13 / 10) p ∧ OnCirc (7 / 5, -24 / 5) p ∧
    505 / 1000 < p.1 ∧ p.1 < 506 / 1000 ∧ 119 / 1000 < p.2 ∧ p.2 < 121 / 1000 := by
  obtain ⟨x, hx, h⟩ := exists_zero_of_sign
    (g := fun x => (x - 7 / 5) ^ 2 + ((239 / 50 - 39 / 5 * x) / 7 + 24 / 5) ^ 2 - 25)
    (by fun_prop) (by norm_num : (505 / 1000 : ℝ) ≤ 506 / 1000)
    (Or.inr ⟨by norm_num, by norm_num⟩)
  refine ⟨(x, (239 / 50 - 39 / 5 * x) / 7), ?_, ?_, hx.1, hx.2, ?_, ?_⟩
  · unfold OnCirc; linear_combination h
  · unfold OnCirc; linear_combination h
  · show 119 / 1000 < (239 / 50 - 39 / 5 * x) / 7; linarith [hx.2]
  · show (239 / 50 - 39 / 5 * x) / 7 < 121 / 1000; linarith [hx.1]

/-- The circles about `C₁` and `E` meet in the unit disc in at most one point. -/
lemma eq_of_turn12 {p q : ℝ × ℝ} (hp0 : OnCirc (53 / 10, -13 / 10) p)
    (hp2 : OnCirc (7 / 5, -24 / 5) p) (hq0 : OnCirc (53 / 10, -13 / 10) q)
    (hq2 : OnCirc (7 / 5, -24 / 5) q) (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 1)
    (hq : q.1 ^ 2 + q.2 ^ 2 ≤ 1) : p = q := by
  unfold OnCirc at hp0 hp2 hq0 hq2
  have hyp : p.2 = (239 / 50 - 39 / 5 * p.1) / 7 := by linear_combination (-1 / 7) * (hp0 - hp2)
  have hyq : q.2 = (239 / 50 - 39 / 5 * q.1) / 7 := by linear_combination (-1 / 7) * (hq0 - hq2)
  have e : (p.1 - q.1) * (2746 / 1225 * (p.1 + q.1) - 91991 / 6125) = 0 := by
    linear_combination hp2 - (p.2 + (239 / 50 - 39 / 5 * p.1) / 7 + 48 / 5) * hyp - hq2 +
      (q.2 + (239 / 50 - 39 / 5 * q.1) / 7 + 48 / 5) * hyq
  obtain ⟨-, hp1, -, -⟩ := coords_of_disc hp
  obtain ⟨-, hq1, -, -⟩ := coords_of_disc hq
  rcases mul_eq_zero.1 e with h | h
  · have hx : p.1 = q.1 := by linarith
    exact Prod.ext hx (by rw [hyp, hyq, hx])
  · exact absurd h (by linarith)

/-- The meeting point of the circles about `C₀` and `C₂` in the unit disc. -/
noncomputable def meet02 : ℝ × ℝ := Classical.choose exists_meet02

/-- The meeting point of the circles about `C₁` and `C₂` in the unit disc. -/
noncomputable def meet12 : ℝ × ℝ := Classical.choose exists_meet12

/-- The meeting point of the circles about `C₀` and `E` in the unit disc. -/
noncomputable def turn02 : ℝ × ℝ := Classical.choose exists_turn02

/-- The meeting point of the circles about `C₁` and `E` in the unit disc. -/
noncomputable def turn12 : ℝ × ℝ := Classical.choose exists_turn12

/-- The properties of `meet02`. -/
lemma meet02_spec : OnCirc (-43 / 10, -13 / 10) meet02 ∧ OnCirc (0, -5) meet02 ∧
    535 / 1000 < meet02.1 ∧ meet02.1 < 536 / 1000 ∧ -3 / 100 < meet02.2 ∧ meet02.2 < 0 :=
  Classical.choose_spec exists_meet02

/-- The properties of `meet12`. -/
lemma meet12_spec : OnCirc (53 / 10, -13 / 10) meet12 ∧ OnCirc (0, -5) meet12 ∧
    466 / 1000 < meet12.1 ∧ meet12.1 < 467 / 1000 ∧ -3 / 100 < meet12.2 ∧ meet12.2 < 0 :=
  Classical.choose_spec exists_meet12

/-- The properties of `turn02`. -/
lemma turn02_spec : OnCirc (-43 / 10, -13 / 10) turn02 ∧ OnCirc (7 / 5, -24 / 5) turn02 ∧
    494 / 1000 < turn02.1 ∧ turn02.1 < 495 / 1000 ∧ 115 / 1000 < turn02.2 ∧
      turn02.2 < 118 / 1000 :=
  Classical.choose_spec exists_turn02

/-- The properties of `turn12`. -/
lemma turn12_spec : OnCirc (53 / 10, -13 / 10) turn12 ∧ OnCirc (7 / 5, -24 / 5) turn12 ∧
    505 / 1000 < turn12.1 ∧ turn12.1 < 506 / 1000 ∧ 119 / 1000 < turn12.2 ∧
      turn12.2 < 121 / 1000 :=
  Classical.choose_spec exists_turn12

/-- A point with `|x| < a`, `|y| < b` and `a² + b² ≤ 49/100` lies in `x² + y² < 49/100`. -/
lemma sq_lt_of_bounds {p : ℝ × ℝ} {a b : ℝ} (h1 : |p.1| < a) (h2 : |p.2| < b)
    (h : a ^ 2 + b ^ 2 ≤ 49 / 100) : p.1 ^ 2 + p.2 ^ 2 < 49 / 100 := by
  have e1 := sq_lt_sq' (abs_lt.1 h1).1 (abs_lt.1 h1).2
  have e2 := sq_lt_sq' (abs_lt.1 h2).1 (abs_lt.1 h2).2
  linarith

/-- The four meeting points lie in `x² + y² < 49/100`. -/
lemma meets_sq_lt : meet02.1 ^ 2 + meet02.2 ^ 2 < 49 / 100 ∧
    meet12.1 ^ 2 + meet12.2 ^ 2 < 49 / 100 ∧ turn02.1 ^ 2 + turn02.2 ^ 2 < 49 / 100 ∧
    turn12.1 ^ 2 + turn12.2 ^ 2 < 49 / 100 := by
  obtain ⟨-, -, a1, a2, a3, a4⟩ := meet02_spec
  obtain ⟨-, -, b1, b2, b3, b4⟩ := meet12_spec
  obtain ⟨-, -, c1, c2, c3, c4⟩ := turn02_spec
  obtain ⟨-, -, d1, d2, d3, d4⟩ := turn12_spec
  refine ⟨sq_lt_of_bounds (a := 3 / 5) (b := 1 / 5) ?_ ?_ (by norm_num),
    sq_lt_of_bounds (a := 3 / 5) (b := 1 / 5) ?_ ?_ (by norm_num),
    sq_lt_of_bounds (a := 3 / 5) (b := 1 / 5) ?_ ?_ (by norm_num),
    sq_lt_of_bounds (a := 3 / 5) (b := 1 / 5) ?_ ?_ (by norm_num)⟩ <;>
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The turn back by `θ₀` (`cos θ₀ = 24/25`, `sin θ₀ = 7/25`). -/
noncomputable def unturn (p : ℝ × ℝ) : ℝ × ℝ :=
  (24 / 25 * p.1 + 7 / 25 * p.2, -7 / 25 * p.1 + 24 / 25 * p.2)

/-- Turning back and then by `θ₀` is the identity. -/
lemma rot2_unturn (p : ℝ × ℝ) : rot2 turnAngle (unturn p) = p := by
  simp only [rot2, unturn, cos_turnAngle, sin_turnAngle]
  ext <;> ring

/-- Turning by `θ₀` and then back is the identity. -/
lemma unturn_rot2 (p : ℝ × ℝ) : unturn (rot2 turnAngle p) = p := by
  simp only [rot2, unturn, cos_turnAngle, sin_turnAngle]
  ext <;> ring

/-- The turn back keeps `x² + y²`. -/
lemma unturn_sq (p : ℝ × ℝ) : (unturn p).1 ^ 2 + (unturn p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  simp only [unturn]; ring

/-- The turn back carries the circle about `E` to the circle about `C₂`. -/
lemma onCirc_unturn {p : ℝ × ℝ} (h : OnCirc (7 / 5, -24 / 5) p) : OnCirc (0, -5) (unturn p) := by
  unfold OnCirc at *
  simp only [unturn]
  linear_combination h

end TrianglePair
