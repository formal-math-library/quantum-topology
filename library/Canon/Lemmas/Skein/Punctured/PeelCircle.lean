/-
Curves with four wall points round a lattice point.
-/
import Canon.Lemmas.Skein.Punctured.ArcSigns
import Canon.Lemmas.Skein.Punctured.Cell
import Canon.Lemmas.Skein.Punctured.Central
import Canon.Lemmas.Skein.Punctured.Line
import Canon.Lemmas.Skein.Punctured.Product
import Canon.Lemmas.Skein.Punctured.WallMove

/-!
# Curves with four wall points round a lattice point

A lifted simple closed curve in normal position whose four wall points lie on the four wall
edges at a lattice point `O`, one on each, runs round `O` through the four unit squares at `O`.
The straight-line homotopy to the round circle of radius `1 / (2π)` about `O`, run through at
constant speed from its point to the right of `O`, keeps every wall point on its wall edge and
every other point in its open unit square, so it is a straight move; the circle is a translate of
the lift of the loop round the puncture.

## Main results

* `Skein.Punctured.isPLoop_roundLoop`, `Skein.Punctured.pClass_roundLoop`: the round circle
  about a lattice point is the lift of a simple closed curve, with the class of the loop round
  the puncture.
* `Skein.Punctured.IsNormal.pClass_of_round`: the class of a curve in normal position with its
  four wall points on the four wall edges at a lattice point is a multiple of the class of the
  loop round the puncture.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Set

/-! ### The round circle about a lattice point -/

/-- The circle of radius `1 / (2π)` about the point `O` of the plane, run through once in a
period, counterclockwise for `σ = 1` and clockwise for `σ = -1`, from its point to the right of
`O` at the parameter `s₀`. -/
def roundLoop (O : ℝ × ℝ) (σ s₀ s : ℝ) : ℝ × ℝ :=
  O + punctureCircle (1 / (2 * Real.pi)) (σ * (2 * Real.pi * (s - s₀)))

/-- The radius `1 / (2π)` is positive and less than `1 / 2`. -/
theorem one_div_two_pi_mem_Ioo : 1 / (2 * Real.pi) ∈ Ioo (0 : ℝ) (1 / 2) := by
  have hpi := Real.pi_gt_three
  refine ⟨by positivity, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The first coordinate of a point of the round circle. -/
theorem roundLoop_fst {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (O : ℝ × ℝ) (s₀ s : ℝ) :
    (roundLoop O σ s₀ s).1 = O.1 + 1 / (2 * Real.pi) * Real.cos (2 * Real.pi * (s - s₀)) := by
  rcases hσ with rfl | rfl <;> simp [roundLoop, punctureCircle]

/-- The second coordinate of a point of the round circle. -/
theorem roundLoop_snd {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (O : ℝ × ℝ) (s₀ s : ℝ) :
    (roundLoop O σ s₀ s).2 =
      O.2 + σ * (1 / (2 * Real.pi) * Real.sin (2 * Real.pi * (s - s₀))) := by
  rcases hσ with rfl | rfl <;> simp [roundLoop, punctureCircle]

/-- The round circle has period `1`. -/
theorem roundLoop_add_one {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (O : ℝ × ℝ) (s₀ s : ℝ) :
    roundLoop O σ s₀ (s + 1) = roundLoop O σ s₀ s := by
  refine Prod.ext ?_ ?_
  · rw [roundLoop_fst hσ, roundLoop_fst hσ,
      show 2 * Real.pi * (s + 1 - s₀) = 2 * Real.pi * (s - s₀) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  · rw [roundLoop_snd hσ, roundLoop_snd hσ,
      show 2 * Real.pi * (s + 1 - s₀) = 2 * Real.pi * (s - s₀) + 2 * Real.pi by ring,
      Real.sin_add_two_pi]

/-- The velocity of the round circle. -/
theorem hasDerivAt_roundLoop (O : ℝ × ℝ) (σ s₀ s : ℝ) :
    HasDerivAt (roundLoop O σ s₀)
      ((σ * (2 * Real.pi)) •
        deriv (punctureCircle (1 / (2 * Real.pi))) (σ * (2 * Real.pi * (s - s₀)))) s := by
  have h1 : HasDerivAt (fun s : ℝ => σ * (2 * Real.pi * (s - s₀))) (σ * (2 * Real.pi)) s := by
    simpa using (((hasDerivAt_id s).sub_const s₀).const_mul (2 * Real.pi)).const_mul σ
  have h2 := ((contDiff_punctureCircle_right (1 / (2 * Real.pi))).differentiable (by simp)
    (σ * (2 * Real.pi * (s - s₀)))).hasDerivAt
  exact (h2.scomp s h1).const_add O

/-- The round circle about a lattice point is the lift of a simple closed curve. -/
theorem isPLoop_roundLoop {O : ℝ × ℝ} (hO : O ∈ lattice) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (s₀ : ℝ) : IsPLoop (roundLoop O σ s₀) 0 := by
  obtain ⟨hρ0, hρ1⟩ := one_div_two_pi_mem_Ioo
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨?_, fun s => ?_, fun s => ?_, fun s hs => ?_, fun s s' h => ?_⟩
  · exact contDiff_const.add ((contDiff_punctureCircle_right _).comp
      (contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  · rw [roundLoop_add_one hσ]
    simp
  · rw [(hasDerivAt_roundLoop O σ s₀ s).deriv]
    exact smul_ne_zero (mul_ne_zero hσ0 hpi.ne') (deriv_punctureCircle_ne_zero hρ0 _)
  · refine punctureCircle_notMem_lattice hρ0 (by linarith) (σ * (2 * Real.pi * (s - s₀))) ?_
    have := lattice.sub_mem hs hO
    rwa [roundLoop, add_sub_cancel_left] at this
  · rw [roundLoop, roundLoop, add_sub_add_left_eq_sub] at h
    obtain ⟨k, hk⟩ := exists_sub_eq_of_punctureCircle_sub_mem hρ0 hρ1 h
    have hk' : σ * (s - s') = k := by
      apply mul_right_cancel₀ hpi.ne'
      rw [← hk]
      ring
    rcases hσ with rfl | rfl
    · exact ⟨-k, by push_cast; linarith⟩
    · exact ⟨k, by linarith⟩

/-! ### Sides of an integer -/

/-- A real at distance less than `1` from an integer `m`, on the side given by the sign `ε`, is
not an integer, and its integer part is `m` or `m - 1`. -/
theorem floor_add_of_side {m : ℤ} {ε x : ℝ} (hε : ε = 1 ∨ ε = -1) (h0 : 0 < ε * x)
    (h1 : ε * x < 1) :
    (¬ ∃ n : ℤ, (m : ℝ) + x = n) ∧ ((⌊(m : ℝ) + x⌋ : ℤ) : ℝ) = m + (ε - 1) / 2 := by
  rcases hε with rfl | rfl
  · have hfl : ⌊(m : ℝ) + x⌋ = m := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    refine ⟨?_, by rw [hfl]; ring⟩
    rintro ⟨n, hn⟩
    rw [hn, Int.floor_intCast] at hfl
    rw [hfl] at hn
    linarith
  · have hfl : ⌊(m : ℝ) + x⌋ = m - 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    refine ⟨?_, by rw [hfl]; push_cast; ring⟩
    rintro ⟨n, hn⟩
    rw [hn, Int.floor_intCast] at hfl
    rw [hfl] at hn
    push_cast at hn
    linarith

/-- Two reals which both equal an integer `m`, or lie on the same side of `m` at distance less
than `1`, are integers together and have the same integer part. -/
theorem exists_int_iff_and_floor_eq_of_side {m : ℤ} {x x' : ℝ}
    (h : (x = 0 ∧ x' = 0) ∨ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (0 < ε * x ∧ ε * x < 1) ∧
      0 < ε * x' ∧ ε * x' < 1) :
    ((∃ n : ℤ, (m : ℝ) + x' = n) ↔ ∃ n : ℤ, (m : ℝ) + x = n) ∧
      ⌊(m : ℝ) + x'⌋ = ⌊(m : ℝ) + x⌋ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨ε, hε, ⟨h0, h1⟩, h0', h1'⟩
  · exact ⟨Iff.rfl, rfl⟩
  · obtain ⟨hx, hfl⟩ := floor_add_of_side (m := m) hε h0 h1
    obtain ⟨hx', hfl'⟩ := floor_add_of_side (m := m) hε h0' h1'
    exact ⟨⟨fun h => absurd h hx', fun h => absurd h hx⟩, by exact_mod_cast hfl'.trans hfl.symm⟩

/-- Let `x` and `m + e`, with `m` an integer and `e` strictly between `0` and the sign `ε`, lie
in the same closed unit interval `[a, a + 1]` with an integer `a`.  If `x` is not an integer,
then `x` lies strictly between `m` and `m + ε`. -/
theorem side_of_mem_Icc {a m : ℤ} {ε e x : ℝ} (hε : ε = 1 ∨ ε = -1) (he0 : 0 < ε * e)
    (he1 : ε * e < 1) (hend : (m : ℝ) + e - a ∈ Icc (0 : ℝ) 1) (hx : x - a ∈ Icc (0 : ℝ) 1)
    (hne : ¬ ∃ n : ℤ, x = n) : 0 < ε * (x - m) ∧ ε * (x - m) < 1 := by
  have hxa : x ≠ a := fun e => hne ⟨a, e⟩
  have hxa1 : x ≠ a + 1 := fun e => hne ⟨a + 1, by push_cast; exact e⟩
  have hlt0 : 0 < x - a := lt_of_le_of_ne hx.1 fun e => hxa (by linarith)
  have hlt1 : x - a < 1 := lt_of_le_of_ne hx.2 fun e => hxa1 (by linarith)
  rcases hε with rfl | rfl
  · have h1 : ((m - a : ℤ) : ℝ) < 1 := by push_cast; linarith [hend.2]
    have h2 : (-1 : ℝ) < ((m - a : ℤ) : ℝ) := by push_cast; linarith [hend.1]
    have h3 : m - a < 1 := by exact_mod_cast h1
    have h4 : -1 < m - a := by exact_mod_cast h2
    have h5 : m = a := by omega
    subst h5
    exact ⟨by linarith, by linarith⟩
  · have h1 : ((m - a : ℤ) : ℝ) < 2 := by push_cast; linarith [hend.2]
    have h2 : (0 : ℝ) < ((m - a : ℤ) : ℝ) := by push_cast; linarith [hend.1]
    have h3 : m - a < 2 := by exact_mod_cast h1
    have h4 : 0 < m - a := by exact_mod_cast h2
    have h5 : m = a + 1 := by omega
    subst h5
    push_cast
    exact ⟨by linarith, by linarith⟩

/-! ### The sides of the arcs of a curve in normal position -/

section Arcs

variable {N : ℕ} {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}

/-- If an end point of an arc of a curve in normal position has its first coordinate strictly
between the integers `m` and `m + ε`, for a sign `ε`, then so has every point of the arc between
its end points. -/
theorem IsNormal.fst_side (h : IsNormal N c w) (j : ℤ) {m : ℤ} {ε e : ℝ} (hε : ε = 1 ∨ ε = -1)
    (he0 : 0 < ε * e) (he1 : ε * e < 1)
    (hend : (c ((j : ℝ) / N)).1 = m + e ∨ (c (((j : ℝ) + 1) / N)).1 = m + e) {s : ℝ}
    (hs : s ∈ Ioo ((j : ℝ) / N) (((j : ℝ) + 1) / N)) :
    0 < ε * ((c s).1 - m) ∧ ε * ((c s).1 - m) < 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast h.1
  have hle : (j : ℝ) / N ≤ ((j : ℝ) + 1) / N := by
    rw [div_le_div_iff_of_pos_right hN]
    linarith
  have hmem := h.sub_cellOf_mem_Icc j (Ioo_subset_Icc_self hs)
  refine side_of_mem_Icc (a := ⌊(c (((j : ℝ) + 1 / 2) / N)).1⌋) hε he0 he1 ?_
    ⟨hmem.1.1, hmem.2.1⟩ fun hx => h.not_isWall j hs (Or.inl hx)
  rcases hend with hend | hend
  · have := h.sub_cellOf_mem_Icc j (left_mem_Icc.2 hle)
    rw [← hend]
    exact ⟨this.1.1, this.2.1⟩
  · have := h.sub_cellOf_mem_Icc j (right_mem_Icc.2 hle)
    rw [← hend]
    exact ⟨this.1.1, this.2.1⟩

/-- If an end point of an arc of a curve in normal position has its second coordinate strictly
between the integers `m` and `m + ε`, for a sign `ε`, then so has every point of the arc between
its end points. -/
theorem IsNormal.snd_side (h : IsNormal N c w) (j : ℤ) {m : ℤ} {ε e : ℝ} (hε : ε = 1 ∨ ε = -1)
    (he0 : 0 < ε * e) (he1 : ε * e < 1)
    (hend : (c ((j : ℝ) / N)).2 = m + e ∨ (c (((j : ℝ) + 1) / N)).2 = m + e) {s : ℝ}
    (hs : s ∈ Ioo ((j : ℝ) / N) (((j : ℝ) + 1) / N)) :
    0 < ε * ((c s).2 - m) ∧ ε * ((c s).2 - m) < 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast h.1
  have hle : (j : ℝ) / N ≤ ((j : ℝ) + 1) / N := by
    rw [div_le_div_iff_of_pos_right hN]
    linarith
  have hmem := h.sub_cellOf_mem_Icc j (Ioo_subset_Icc_self hs)
  refine side_of_mem_Icc (a := ⌊(c (((j : ℝ) + 1 / 2) / N)).2⌋) hε he0 he1 ?_
    ⟨hmem.1.2, hmem.2.2⟩ fun hx => h.not_isWall j hs (Or.inr hx)
  rcases hend with hend | hend
  · have := h.sub_cellOf_mem_Icc j (left_mem_Icc.2 hle)
    rw [← hend]
    exact ⟨this.1.2, this.2.2⟩
  · have := h.sub_cellOf_mem_Icc j (right_mem_Icc.2 hle)
    rw [← hend]
    exact ⟨this.1.2, this.2.2⟩

end Arcs

/-! ### Signs of the cosine and of the sine in one turn -/

/-- The cosine is positive in the first quarter of a turn. -/
theorem cos_two_pi_mul_pos_of_lt {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1 / 4) :
    0 < Real.cos (2 * Real.pi * u) := by
  have hpi := Real.pi_pos
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩

/-- The cosine is positive in the last quarter of a turn. -/
theorem cos_two_pi_mul_pos_of_gt {u : ℝ} (h0 : 3 / 4 < u) (h1 : u < 1) :
    0 < Real.cos (2 * Real.pi * u) := by
  have hpi := Real.pi_pos
  rw [← Real.cos_sub_two_pi]
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩

/-- The cosine is negative in the second and in the third quarter of a turn. -/
theorem cos_two_pi_mul_neg {u : ℝ} (h0 : 1 / 4 < u) (h1 : u < 3 / 4) :
    Real.cos (2 * Real.pi * u) < 0 := by
  have hpi := Real.pi_pos
  exact Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)

/-- The sine is positive in the first half of a turn. -/
theorem sin_two_pi_mul_pos {u : ℝ} (h0 : 0 < u) (h1 : u < 1 / 2) :
    0 < Real.sin (2 * Real.pi * u) := by
  have hpi := Real.pi_pos
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)

/-- The sine is negative in the second half of a turn. -/
theorem sin_two_pi_mul_neg {u : ℝ} (h0 : 1 / 2 < u) (h1 : u < 1) :
    Real.sin (2 * Real.pi * u) < 0 := by
  have hpi := Real.pi_pos
  rw [← Real.sin_sub_two_pi]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)

/-! ### Curves with their wall points on the wall edges at a lattice point -/

/-- **The quadrants of a curve round a lattice point.**  Let a curve in normal position have its
four wall points, at the parameters `k / 4`, `(k + 1) / 4`, `(k + 2) / 4`, `(k + 3) / 4`, on the
wall edges to the right of, above (for `σ = 1`; below for `σ = -1`), to the left of and below
(above) the lattice point `(m₁, m₂)`.  Then at the parameter `k / 4 + u` the coordinates of the
curve relative to the lattice point are less than `1` in absolute value and have the signs of
`cos (2πu)` and of `σ sin (2πu)`. -/
theorem IsNormal.round_side {c : ℝ → ℝ × ℝ} (h : IsNormal 4 c 0) {m₁ m₂ k : ℤ}
    {σ r₀ r₁ r₂ r₃ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h₀ : 0 < r₀) (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (h₃ : 0 < r₃) (h₁' : r₁ < 1) (h₃' : r₃ < 1) (h₀₂ : r₀ + r₂ < 1)
    (e₀ : c ((k : ℝ) / 4) = ((m₁ : ℝ) + r₀, (m₂ : ℝ)))
    (e₁ : c (((k : ℝ) + 1) / 4) = ((m₁ : ℝ), (m₂ : ℝ) + σ * r₁))
    (e₂ : c (((k : ℝ) + 2) / 4) = ((m₁ : ℝ) + -r₂, (m₂ : ℝ)))
    (e₃ : c (((k : ℝ) + 3) / 4) = ((m₁ : ℝ), (m₂ : ℝ) + -(σ * r₃))) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) :
    (((c ((k : ℝ) / 4 + u)).1 - m₁ = 0 ∧ Real.cos (2 * Real.pi * u) = 0) ∨
        ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
          (0 < ε * ((c ((k : ℝ) / 4 + u)).1 - m₁) ∧ ε * ((c ((k : ℝ) / 4 + u)).1 - m₁) < 1) ∧
          0 < ε * Real.cos (2 * Real.pi * u)) ∧
      (((c ((k : ℝ) / 4 + u)).2 - m₂ = 0 ∧ Real.sin (2 * Real.pi * u) = 0) ∨
        ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
          (0 < ε * ((c ((k : ℝ) / 4 + u)).2 - m₂) ∧ ε * ((c ((k : ℝ) / 4 + u)).2 - m₂) < 1) ∧
          0 < ε * (σ * Real.sin (2 * Real.pi * u))) := by
  have hσσ : ∀ x : ℝ, σ * (σ * x) = x := fun x => by
    rcases hσ with rfl | rfl <;> simp
  have hσσ' : ∀ x : ℝ, -σ * -(σ * x) = x := fun x => by rw [neg_mul_neg, hσσ]
  have hσσ'' : ∀ x : ℝ, -σ * (σ * x) = -x := fun x => by rw [neg_mul, hσσ]
  have hnσ : -σ = 1 ∨ -σ = -1 := by
    rcases hσ with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg 1)
  have hr₀ : r₀ < 1 := by linarith
  have hr₂ : r₂ < 1 := by linarith
  have e₄ : c (((k : ℝ) + 3 + 1) / 4) = ((m₁ : ℝ) + r₀, (m₂ : ℝ)) := by
    have := h.2.1.2.1 ((k : ℝ) / 4)
    rw [show ((k : ℝ) + 3 + 1) / 4 = (k : ℝ) / 4 + 1 by ring, this, e₀]
    simp
  have hF : ∀ (a : ℤ) {x y : ℝ}, x = ((k + a : ℤ) : ℝ) / ((4 : ℕ) : ℝ) →
      y = (((k + a : ℤ) : ℝ) + 1) / ((4 : ℕ) : ℝ) → ∀ {m : ℤ} {ε e : ℝ}, (ε = 1 ∨ ε = -1) →
      0 < ε * e → ε * e < 1 → ((c x).1 = m + e ∨ (c y).1 = m + e) → ∀ {s : ℝ}, s ∈ Ioo x y →
      0 < ε * ((c s).1 - m) ∧ ε * ((c s).1 - m) < 1 := by
    rintro a x y rfl rfl m ε e hε he0 he1 hend s hs
    exact h.fst_side (k + a) hε he0 he1 hend hs
  have hS : ∀ (a : ℤ) {x y : ℝ}, x = ((k + a : ℤ) : ℝ) / ((4 : ℕ) : ℝ) →
      y = (((k + a : ℤ) : ℝ) + 1) / ((4 : ℕ) : ℝ) → ∀ {m : ℤ} {ε e : ℝ}, (ε = 1 ∨ ε = -1) →
      0 < ε * e → ε * e < 1 → ((c x).2 = m + e ∨ (c y).2 = m + e) → ∀ {s : ℝ}, s ∈ Ioo x y →
      0 < ε * ((c s).2 - m) ∧ ε * ((c s).2 - m) < 1 := by
    rintro a x y rfl rfl m ε e hε he0 he1 hend s hs
    exact h.snd_side (k + a) hε he0 he1 hend hs
  rcases lt_trichotomy u (1 / 4) with hu1 | rfl | hu1
  · rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · -- the wall point to the right
      rw [add_zero, e₀, mul_zero, Real.cos_zero, Real.sin_zero]
      refine ⟨Or.inr ⟨1, Or.inl rfl, ⟨?_, ?_⟩, by norm_num⟩, Or.inl ⟨by simp, rfl⟩⟩
      · simpa using h₀
      · simpa using hr₀
    · -- the first arc
      have hs : (k : ℝ) / 4 + u ∈ Ioo ((k : ℝ) / 4) (((k : ℝ) + 1) / 4) :=
        ⟨by linarith, by linarith⟩
      refine ⟨Or.inr ⟨1, Or.inl rfl, ?_, ?_⟩, Or.inr ⟨σ, hσ, ?_, ?_⟩⟩
      · exact hF 0 (by push_cast; ring) (by push_cast; ring) (m := m₁) (ε := 1) (e := r₀)
          (Or.inl rfl) (by simpa using h₀) (by simpa using hr₀) (Or.inl (by rw [e₀])) hs
      · simpa using cos_two_pi_mul_pos_of_lt hu0.le hu1
      · exact hS 0 (by push_cast; ring) (by push_cast; ring) (m := m₂) (ε := σ) (e := σ * r₁)
          hσ (by rw [hσσ]; exact h₁) (by rw [hσσ]; exact h₁') (Or.inr (by rw [e₁])) hs
      · rw [hσσ]
        exact sin_two_pi_mul_pos hu0 (by linarith)
  · -- the second wall point
    rw [show (k : ℝ) / 4 + 1 / 4 = ((k : ℝ) + 1) / 4 by ring, e₁,
      show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    refine ⟨Or.inl ⟨by simp, rfl⟩, Or.inr ⟨σ, hσ, ⟨?_, ?_⟩, ?_⟩⟩
    · simp only [add_sub_cancel_left, hσσ]
      exact h₁
    · simp only [add_sub_cancel_left, hσσ]
      exact h₁'
    · rw [hσσ]
      exact one_pos
  · rcases lt_trichotomy u (1 / 2) with hu2 | rfl | hu2
    · -- the second arc
      have hs : (k : ℝ) / 4 + u ∈ Ioo (((k : ℝ) + 1) / 4) (((k : ℝ) + 2) / 4) :=
        ⟨by linarith, by linarith⟩
      refine ⟨Or.inr ⟨-1, Or.inr rfl, ?_, ?_⟩, Or.inr ⟨σ, hσ, ?_, ?_⟩⟩
      · exact hF 1 (by push_cast; ring) (by push_cast; ring) (m := m₁) (ε := -1) (e := -r₂)
          (Or.inr rfl) (by simpa using h₂) (by simpa using hr₂) (Or.inr (by rw [e₂])) hs
      · have := cos_two_pi_mul_neg hu1 (by linarith : u < 3 / 4)
        linarith
      · exact hS 1 (by push_cast; ring) (by push_cast; ring) (m := m₂) (ε := σ) (e := σ * r₁)
          hσ (by rw [hσσ]; exact h₁) (by rw [hσσ]; exact h₁') (Or.inl (by rw [e₁])) hs
      · rw [hσσ]
        exact sin_two_pi_mul_pos (by linarith) hu2
    · -- the wall point to the left
      rw [show (k : ℝ) / 4 + 1 / 2 = ((k : ℝ) + 2) / 4 by ring, e₂,
        show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]
      refine ⟨Or.inr ⟨-1, Or.inr rfl, ⟨?_, ?_⟩, by norm_num⟩, Or.inl ⟨by simp, rfl⟩⟩
      · simpa using h₂
      · simpa using hr₂
    · rcases lt_trichotomy u (3 / 4) with hu3 | rfl | hu3
      · -- the third arc
        have hs : (k : ℝ) / 4 + u ∈ Ioo (((k : ℝ) + 2) / 4) (((k : ℝ) + 3) / 4) :=
          ⟨by linarith, by linarith⟩
        refine ⟨Or.inr ⟨-1, Or.inr rfl, ?_, ?_⟩, Or.inr ⟨-σ, hnσ, ?_, ?_⟩⟩
        · exact hF 2 (by push_cast; ring) (by push_cast; ring) (m := m₁) (ε := -1) (e := -r₂)
            (Or.inr rfl) (by simpa using h₂) (by simpa using hr₂) (Or.inl (by rw [e₂])) hs
        · have := cos_two_pi_mul_neg (by linarith : 1 / 4 < u) hu3
          linarith
        · exact hS 2 (by push_cast; ring) (by push_cast; ring) (m := m₂) (ε := -σ)
            (e := -(σ * r₃)) hnσ (by rw [hσσ']; exact h₃) (by rw [hσσ']; exact h₃')
            (Or.inr (by rw [e₃])) hs
        · rw [hσσ'']
          have := sin_two_pi_mul_neg hu2 (by linarith : u < 1)
          linarith
      · -- the fourth wall point
        rw [show (k : ℝ) / 4 + 3 / 4 = ((k : ℝ) + 3) / 4 by ring, e₃,
          show 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
          Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
        refine ⟨Or.inl ⟨by simp, neg_zero⟩, Or.inr ⟨-σ, hnσ, ⟨?_, ?_⟩, ?_⟩⟩
        · simp only [add_sub_cancel_left, hσσ']
          exact h₃
        · simp only [add_sub_cancel_left, hσσ']
          exact h₃'
        · rw [hσσ'']
          norm_num
      · -- the fourth arc
        have hs : (k : ℝ) / 4 + u ∈ Ioo (((k : ℝ) + 3) / 4) (((k : ℝ) + 3 + 1) / 4) :=
          ⟨by linarith, by linarith [hu.2]⟩
        refine ⟨Or.inr ⟨1, Or.inl rfl, ?_, ?_⟩, Or.inr ⟨-σ, hnσ, ?_, ?_⟩⟩
        · exact hF 3 (by push_cast; ring) (by push_cast; ring) (m := m₁) (ε := 1) (e := r₀)
            (Or.inl rfl) (by simpa using h₀) (by simpa using hr₀) (Or.inr (by rw [e₄])) hs
        · simpa using cos_two_pi_mul_pos_of_gt hu3 hu.2
        · exact hS 3 (by push_cast; ring) (by push_cast; ring) (m := m₂) (ε := -σ)
            (e := -(σ * r₃)) hnσ (by rw [hσσ']; exact h₃) (by rw [hσσ']; exact h₃')
            (Or.inl (by rw [e₃])) hs
        · rw [hσσ'']
          have := sin_two_pi_mul_neg (by linarith : 1 / 2 < u) hu.2
          linarith

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The round circle about a lattice point has the class of the loop round the puncture. -/
theorem pClass_roundLoop {O : ℝ × ℝ} (hO : O ∈ lattice) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (s₀ : ℝ) : pClass o' R A ![roundLoop O σ s₀] = punctureClass o' R A := by
  obtain ⟨hρ0, hρ1⟩ := one_div_two_pi_mem_Ioo
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hproj : ∀ s, proj (roundLoop O σ s₀ s) =
      proj (punctureCircle (1 / (2 * Real.pi)) (σ * (2 * Real.pi * (s - s₀)))) := fun s => by
    rw [proj_eq_proj_iff ((isPLoop_roundLoop hO hσ s₀).2.2.2.1 s)
      (punctureCircle_notMem_lattice hρ0 (by linarith) _), roundLoop, add_sub_cancel_right]
    exact hO
  have hsurj : Function.Surjective fun s : ℝ => σ * (2 * Real.pi * (s - s₀)) := fun t =>
    ⟨s₀ + t / (σ * (2 * Real.pi)), by field_simp; ring⟩
  have hset : pSet ![roundLoop O σ s₀] = pSet ![punctureLoop] := by
    rw [pSet_punctureLoop]
    simp only [pSet, Matrix.cons_val_fin_one]
    rw [iUnion_const]
    have h : (fun s => proj (roundLoop O σ s₀ s)) =
        (fun t => proj (punctureCircle (1 / (2 * Real.pi)) t)) ∘
          fun s => σ * (2 * Real.pi * (s - s₀)) := funext hproj
    rw [h, hsurj.range_comp]
  rw [punctureClass, pClass, pClass, hset]

/-- **The loop round a lattice point.**  A curve in normal position whose four wall points, at
the parameters `k / 4`, `(k + 1) / 4`, `(k + 2) / 4`, `(k + 3) / 4`, lie on the wall edges to the
right of, above (for `σ = 1`; below for `σ = -1`), to the left of and below (above) a lattice
point `O`, the two points on the horizontal edges being nearer to each other than `1`, is moved
to the round circle about `O` by a straight move: its class is a multiple of the class of the
loop round the puncture. -/
theorem IsNormal.pClass_of_round {c : ℝ → ℝ × ℝ} (h : IsNormal 4 c 0) {O : ℝ × ℝ}
    (hO : O ∈ lattice) {k : ℤ} {σ r₀ r₁ r₂ r₃ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h₀ : 0 < r₀)
    (h₁ : 0 < r₁) (h₂ : 0 < r₂) (h₃ : 0 < r₃) (h₁' : r₁ < 1) (h₃' : r₃ < 1)
    (h₀₂ : r₀ + r₂ < 1) (e₀ : c ((k : ℝ) / 4) = O + (r₀, 0))
    (e₁ : c (((k : ℝ) + 1) / 4) = O + (0, σ * r₁)) (e₂ : c (((k : ℝ) + 2) / 4) = O + (-r₂, 0))
    (e₃ : c (((k : ℝ) + 3) / 4) = O + (0, -(σ * r₃))) :
    ∃ r : R, pClass o' R A ![c] = r • punctureClass o' R A := by
  have hc : IsPLoop c 0 := h.2.1
  have hc' := isPLoop_roundLoop hO hσ ((k : ℝ) / 4)
  have hcl := pClass_roundLoop o' R A hO hσ ((k : ℝ) / 4)
  obtain ⟨m₁, m₂, rfl⟩ := mem_lattice_iff_exists_eq_mk.1 hO
  obtain ⟨hρ0, hρ1⟩ := one_div_two_pi_mem_Ioo
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσσ : ∀ x : ℝ, σ * (σ * x) = x := fun x => by
    rcases hσ with rfl | rfl <;> simp
  have hr₀ : r₀ < 1 := by linarith
  set ρ : ℝ := 1 / (2 * Real.pi) with hρ
  set c' : ℝ → ℝ × ℝ := roundLoop ((m₁ : ℝ), (m₂ : ℝ)) σ ((k : ℝ) / 4) with hc'def
  have e₀' : c ((k : ℝ) / 4) = ((m₁ : ℝ) + r₀, (m₂ : ℝ)) := by rw [e₀]; simp
  have e₁' : c (((k : ℝ) + 1) / 4) = ((m₁ : ℝ), (m₂ : ℝ) + σ * r₁) := by rw [e₁]; simp
  have e₂' : c (((k : ℝ) + 2) / 4) = ((m₁ : ℝ) + -r₂, (m₂ : ℝ)) := by rw [e₂]; simp
  have e₃' : c (((k : ℝ) + 3) / 4) = ((m₁ : ℝ), (m₂ : ℝ) + -(σ * r₃)) := by rw [e₃]; simp
  -- both curves have period `1`
  have hper : ∀ (s : ℝ) (n : ℤ), c (s + n) = c s := fun s n => by
    rw [StraightMove.apply_add_intCast_of_advance hc.2.1 s n]
    simp
  have hper' : ∀ (s : ℝ) (n : ℤ), c' (s + n) = c' s := fun s n => by
    rw [StraightMove.apply_add_intCast_of_advance hc'.2.1 s n]
    simp
  -- the coordinates of the circle
  have hc1 : ∀ u : ℝ, (c' ((k : ℝ) / 4 + u)).1 = m₁ + ρ * Real.cos (2 * Real.pi * u) :=
    fun u => by rw [hc'def, roundLoop_fst hσ, add_sub_cancel_left]
  have hc2 : ∀ u : ℝ,
      (c' ((k : ℝ) / 4 + u)).2 = m₂ + σ * (ρ * Real.sin (2 * Real.pi * u)) :=
    fun u => by rw [hc'def, roundLoop_snd hσ, add_sub_cancel_left]
  -- at every parameter the two curves lie on the same wall edge or in the same open square
  have hside : ∀ u ∈ Ico (0 : ℝ) 1,
      (((∃ n : ℤ, (c' ((k : ℝ) / 4 + u)).1 = n) ↔ ∃ n : ℤ, (c ((k : ℝ) / 4 + u)).1 = n) ∧
          ⌊(c' ((k : ℝ) / 4 + u)).1⌋ = ⌊(c ((k : ℝ) / 4 + u)).1⌋) ∧
        (((∃ n : ℤ, (c' ((k : ℝ) / 4 + u)).2 = n) ↔ ∃ n : ℤ, (c ((k : ℝ) / 4 + u)).2 = n) ∧
          ⌊(c' ((k : ℝ) / 4 + u)).2⌋ = ⌊(c ((k : ℝ) / 4 + u)).2⌋) := by
    intro u hu
    obtain ⟨hx, hy⟩ := h.round_side hσ h₀ h₁ h₂ h₃ h₁' h₃' h₀₂ e₀' e₁' e₂' e₃' hu
    constructor
    · have := exists_int_iff_and_floor_eq_of_side (m := m₁)
        (x := (c ((k : ℝ) / 4 + u)).1 - m₁) (x' := ρ * Real.cos (2 * Real.pi * u)) ?_
      · rwa [add_sub_cancel, ← hc1] at this
      · rcases hx with ⟨hx0, hcos⟩ | ⟨ε, hε, hx1, hcos⟩
        · exact Or.inl ⟨hx0, by rw [hcos, mul_zero]⟩
        · have hle : ε * Real.cos (2 * Real.pi * u) ≤ 1 := by
            rcases hε with rfl | rfl
            · simpa using Real.cos_le_one _
            · have := Real.neg_one_le_cos (2 * Real.pi * u)
              linarith
          refine Or.inr ⟨ε, hε, hx1, ?_, ?_⟩
          · rw [mul_left_comm]
            exact mul_pos hρ0 hcos
          · rw [mul_left_comm]
            nlinarith
    · have := exists_int_iff_and_floor_eq_of_side (m := m₂)
        (x := (c ((k : ℝ) / 4 + u)).2 - m₂) (x' := σ * (ρ * Real.sin (2 * Real.pi * u))) ?_
      · rwa [add_sub_cancel, ← hc2] at this
      · rcases hy with ⟨hy0, hsin⟩ | ⟨ε, hε, hy1, hsin⟩
        · exact Or.inl ⟨hy0, by rw [hsin, mul_zero, mul_zero]⟩
        · have hle : ε * (σ * Real.sin (2 * Real.pi * u)) ≤ 1 := by
            have h1 := Real.neg_one_le_sin (2 * Real.pi * u)
            have h2 := Real.sin_le_one (2 * Real.pi * u)
            rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> linarith
          have heq : ε * (σ * (ρ * Real.sin (2 * Real.pi * u))) =
              ρ * (ε * (σ * Real.sin (2 * Real.pi * u))) := by ring
          refine Or.inr ⟨ε, hε, hy1, ?_, ?_⟩
          · rw [heq]
            exact mul_pos hρ0 hsin
          · rw [heq]
            nlinarith
  have hall : ∀ s : ℝ,
      (((∃ n : ℤ, (c' s).1 = n) ↔ ∃ n : ℤ, (c s).1 = n) ∧ ⌊(c' s).1⌋ = ⌊(c s).1⌋) ∧
        (((∃ n : ℤ, (c' s).2 = n) ↔ ∃ n : ℤ, (c s).2 = n) ∧ ⌊(c' s).2⌋ = ⌊(c s).2⌋) := by
    intro s
    have hs : (k : ℝ) / 4 + Int.fract (s - (k : ℝ) / 4) + ⌊s - (k : ℝ) / 4⌋ = s := by
      have := Int.fract_add_floor (s - (k : ℝ) / 4)
      linarith
    rw [← hs, hper, hper']
    exact hside _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  -- the anchor: the wall point to the right of the lattice point
  have hs₀ : IsWall c ((k : ℝ) / 4) := Or.inr ⟨m₂, by rw [e₀']⟩
  have hd0 : deriv (punctureCircle ρ) 0 = ρ • (-Real.sin 0, Real.cos 0) :=
    (HasDerivAt.const_smul ρ
      (HasDerivAt.prodMk (Real.hasDerivAt_cos 0) (Real.hasDerivAt_sin 0))).deriv
  have hν' : 0 < (σ • ContinuousLinearMap.snd ℝ ℝ ℝ) (deriv c' ((k : ℝ) / 4)) := by
    rw [hc'def, (hasDerivAt_roundLoop _ σ _ _).deriv, sub_self, mul_zero, mul_zero, ← hρ, hd0]
    have : σ * (σ * (2 * Real.pi) * ρ) = 1 := by
      rw [hρ, mul_assoc, hσσ]
      field_simp
    simp only [smul_apply, ContinuousLinearMap.coe_snd', Prod.smul_snd, smul_eq_mul,
      Real.cos_zero, mul_one]
    rw [this]
    exact one_pos
  have hν : 0 < (σ • ContinuousLinearMap.snd ℝ ℝ ℝ) (deriv c ((k : ℝ) / 4)) := by
    have hne : (deriv c ((k : ℝ) / 4)).2 ≠ 0 := (h.2.2.1 ((k : ℝ) / 4)).2 ⟨m₂, by rw [e₀']⟩
    have hpos : 0 < σ * (deriv c ((k : ℝ) / 4)).2 := by
      by_contra hle
      have hlt : 0 < -(σ * (deriv c ((k : ℝ) / 4)).2) :=
        neg_pos.2 (lt_of_le_of_ne (not_lt.1 hle) (mul_ne_zero hσ0 hne))
      have hd : HasDerivAt (fun s => -(σ * ((c s).2 - m₂)))
          (-(σ * (deriv c ((k : ℝ) / 4)).2)) ((k : ℝ) / 4) :=
        (((hc.hasDerivAt_snd _).sub_const _).const_mul σ).neg
      obtain ⟨s, hs, hlt'⟩ := exists_lt_of_hasDerivAt_pos_right hd hlt
        (b := ((k : ℝ) + 1) / 4) (by linarith)
      have hside := h.snd_side k hσ (m := m₂) (e := σ * r₁) (by rw [hσσ]; exact h₁)
        (by rw [hσσ]; exact h₁') (s := s)
      simp only [Nat.cast_ofNat] at hside
      have h1 := (hside (Or.inr (by rw [e₁'])) hs).1
      simp only [e₀', sub_self, mul_zero, neg_zero] at hlt'
      linarith
    simpa using hpos
  -- during the move no other wall point meets a translate of the anchor
  have hanch : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, IsWall c s →
      AffineMap.lineMap (k := ℝ) (c s) (c' s) t -
        AffineMap.lineMap (k := ℝ) (c ((k : ℝ) / 4)) (c' ((k : ℝ) / 4)) t ∈ lattice →
      ∃ n : ℤ, s = (k : ℝ) / 4 + n := by
    intro t ht s hs hmem
    obtain ⟨j, hj⟩ := (h.2.2.2.1 s).1 hs
    obtain ⟨q, a, ha, hja⟩ : ∃ q a : ℤ, (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) ∧
        j = k + a + 4 * q := by
      refine ⟨(j - k) / 4, (j - k) % 4, ?_, ?_⟩
      · have h1 := Int.emod_nonneg (j - k) (by norm_num : (4 : ℤ) ≠ 0)
        have h2 := Int.emod_lt_of_pos (j - k) (by norm_num : (0 : ℤ) < 4)
        omega
      · have h1 := Int.emod_add_mul_ediv (j - k) 4
        omega
    have hsq : s = (k : ℝ) / 4 + a / 4 + q := by
      rw [hj, hja]
      push_cast
      ring
    obtain ⟨m, n, hmn⟩ := mem_lattice_iff_exists_eq_mk.1 hmem
    have hc10 := hc1 0
    rw [add_zero, mul_zero, Real.cos_zero, mul_one] at hc10
    have x₀ : (c ((k : ℝ) / 4)).1 = m₁ + r₀ := by rw [e₀']
    have x₁ : (c (((k : ℝ) + 1) / 4)).1 = m₁ := by rw [e₁']
    have x₂ : (c (((k : ℝ) + 2) / 4)).1 = m₁ + -r₂ := by rw [e₂']
    have x₃ : (c (((k : ℝ) + 3) / 4)).1 = m₁ := by rw [e₃']
    have hfst : (AffineMap.lineMap (k := ℝ) (c s) (c' s) t -
        AffineMap.lineMap (k := ℝ) (c ((k : ℝ) / 4)) (c' ((k : ℝ) / 4)) t).1 = (m : ℝ) :=
      congrArg Prod.fst hmn
    rw [Prod.fst_sub, AffineMap.fst_lineMap, AffineMap.fst_lineMap,
      AffineMap.lineMap_apply_ring, AffineMap.lineMap_apply_ring, hsq, hper, hper', hc1,
      x₀, hc10] at hfst
    have hb0 := Cell.lt_convexCombination h₀ hρ0 ht.1 ht.2
    have hb1 := Cell.convexCombination_lt hr₀ (by linarith : ρ < 1) ht.1 ht.2
    have hno : ∀ x : ℝ, -1 < x → x < 0 → x = (m : ℝ) → False := fun x hx0 hx1 hxm => by
      rw [hxm] at hx0 hx1
      have h1 : -1 < m := by exact_mod_cast hx0
      have h2 : m < 0 := by exact_mod_cast hx1
      omega
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨q, by rw [hsq]; simp⟩
    · exfalso
      rw [show (k : ℝ) / 4 + ((1 : ℤ) : ℝ) / 4 = ((k : ℝ) + 1) / 4 by push_cast; ring, x₁,
        show 2 * Real.pi * (((1 : ℤ) : ℝ) / 4) = Real.pi / 2 by push_cast; ring,
        Real.cos_pi_div_two] at hfst
      refine hno (-((1 - t) * r₀ + t * ρ)) (by linarith) (by linarith) ?_
      rw [← hfst]
      ring
    · exfalso
      rw [show (k : ℝ) / 4 + ((2 : ℤ) : ℝ) / 4 = ((k : ℝ) + 2) / 4 by push_cast; ring, x₂,
        show 2 * Real.pi * (((2 : ℤ) : ℝ) / 4) = Real.pi by push_cast; ring,
        Real.cos_pi] at hfst
      have hb2 := Cell.lt_convexCombination h₂ hρ0 ht.1 ht.2
      have hb3 : (1 - t) * (r₀ + r₂) + t * (2 * ρ) < 1 :=
        Cell.convexCombination_lt h₀₂ (by linarith : 2 * ρ < 1) ht.1 ht.2
      refine hno (-((1 - t) * (r₀ + r₂) + t * (2 * ρ))) (by linarith) (by linarith) ?_
      rw [← hfst]
      ring
    · exfalso
      rw [show (k : ℝ) / 4 + ((3 : ℤ) : ℝ) / 4 = ((k : ℝ) + 3) / 4 by push_cast; ring, x₃,
        show 2 * Real.pi * (((3 : ℤ) : ℝ) / 4) = Real.pi / 2 + Real.pi by push_cast; ring,
        Real.cos_add_pi, Real.cos_pi_div_two] at hfst
      refine hno (-((1 - t) * r₀ + t * ρ)) (by linarith) (by linarith) ?_
      rw [← hfst]
      ring
  have hmove : LMove c c' :=
    lMove_of_walls hc hc' (fun s => (hall s).1.1) (fun s => (hall s).2.1)
      (fun s => ⟨(hall s).1.2, (hall s).2.2⟩) hs₀ hν hν' hanch
  obtain ⟨r, hr⟩ := exists_smul_pClass_of_lMove o' R A (isPMulti_single hc)
      (isPMulti_single hc') fun i => by
    rw [Matrix.cons_val_fin_one, Matrix.cons_val_fin_one]
    exact hmove
  exact ⟨r, by rw [hr, hcl]⟩


end Skein.Punctured
