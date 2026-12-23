/-
Corner data in which one vertical part passes another one, and their double points.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Basic

/-!
# One vertical part passing another

In corner data `a`, `b` two vertical parts `q₀` and `q₁`, with their ends in four different rows,
stand at the same place.  Displacing `q₀` by `d ∈ [-2, 2]` gives a pair of rounded staircases
whose double points are crossings of segments and meetings of a point of one of the two parts,
far from the ends of that part, with a point of the other part or of the two parts next to it.

* `LowDimensionalTopology.GridPicture.pass`: the displaced sequence.
* `LowDimensionalTopology.GridPicture.IsPassing`: the hypotheses.
* `LowDimensionalTopology.GridPicture.IsPassing.meet_cases`: the double points.
-/

open Real Set Grid.RoundStair

open scoped Real

noncomputable section

namespace LowDimensionalTopology.GridPicture

/-- The indicator of the class of `q₀` modulo `n`. -/
def classBump (n : ℕ) (q₀ q : ℤ) : ℝ :=
  if (n : ℤ) ∣ q - q₀ then 1 else 0

/-- The sequence `a`, displaced by `d` at the class of `q₀`. -/
def pass (n : ℕ) (a : ℤ → ℝ) (q₀ : ℤ) (d : ℝ) (q : ℤ) : ℝ :=
  a q + d * classBump n q₀ q

/-- The vertical parts `q₀` and `q₁` of the corner data stand at one place, their ends lie in four
different rows, all rows differ by at least two, the other vertical parts are at least three away
from one another unless their intervals are apart, and horizontal steps are at least six long. -/
structure IsPassing (n : ℕ) (K : ℝ) (a b : ℤ → ℝ) (q₀ q₁ : ℤ) : Prop where
  periodic_fst : ∀ q, a (q + n) = a q
  periodic_snd : ∀ q, b (q + n) = b q
  eq_fst : a q₁ = a q₀
  not_dvd : ¬ (n : ℤ) ∣ q₁ - q₀
  step_fst : ∀ q, 6 ≤ |a (q + 1) - a q| ∧ |a (q + 1) - a q| + 2 ≤ K
  step_snd : ∀ q, 2 ≤ |b (q + 1) - b q| ∧ |b (q + 1) - b q| ≤ K
  sep_fst : ∀ q q', |a q - a q'| < 3 →
    (n : ℤ) ∣ q - q' ∨ Apart (b q) (b (q + 1)) (b q') (b (q' + 1)) ∨
      ((n : ℤ) ∣ q - q₀ ∧ (n : ℤ) ∣ q' - q₁ ∨ (n : ℤ) ∣ q - q₁ ∧ (n : ℤ) ∣ q' - q₀)
  sep_snd : ∀ q q', |b q - b q'| < 2 → (n : ℤ) ∣ q - q'

variable {n : ℕ} {K c d τ σ : ℝ} {a b : ℤ → ℝ} {q₀ q₁ q p i j : ℤ}

/-- The indicator of a class is periodic. -/
theorem classBump_add (n : ℕ) (q₀ q : ℤ) : classBump n q₀ (q + n) = classBump n q₀ q := by
  have e : q + (n : ℤ) - q₀ = q - q₀ + n := by ring
  simp only [classBump, e, dvd_add_self_right]

/-- The indicator takes values between `0` and `1`. -/
theorem classBump_mem (n : ℕ) (q₀ q : ℤ) : classBump n q₀ q ∈ Icc (0 : ℝ) 1 := by
  rw [classBump]
  split <;> norm_num

/-- The indicator of a class is `1` on it. -/
theorem classBump_of_dvd (h : (n : ℤ) ∣ q - q₀) : classBump n q₀ q = 1 := if_pos h

/-- The indicator of a class is `0` off it. -/
theorem classBump_of_not_dvd (h : ¬ (n : ℤ) ∣ q - q₀) : classBump n q₀ q = 0 := if_neg h

/-- The staircase of the displaced sequence. -/
theorem stair_pass (n : ℕ) (a : ℤ → ℝ) (q₀ : ℤ) (d τ : ℝ) :
    stair (pass n a q₀ d) τ = stair a τ + d * stair (classBump n q₀) τ := by
  simp only [stair, pass]
  ring

/-- A displacement moves the difference of two places by at most the displacement. -/
theorem abs_pass_sub_le (n : ℕ) (a : ℤ → ℝ) (q₀ : ℤ) (d : ℝ) (u v : ℤ) :
    |(pass n a q₀ d u - pass n a q₀ d v) - (a u - a v)| ≤ |d| := by
  rw [show (pass n a q₀ d u - pass n a q₀ d v) - (a u - a v) =
    d * (classBump n q₀ u - classBump n q₀ v) by simp only [pass]; ring, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg d) (abs_le.2 ⟨?_, ?_⟩) <;>
    linarith [(classBump_mem n q₀ u).1, (classBump_mem n q₀ u).2, (classBump_mem n q₀ v).1,
      (classBump_mem n q₀ v).2]

namespace IsPassing

/-- Sequences of period `n` agree on a class. -/
theorem congr_of_dvd {f : ℤ → ℝ} (hf : ∀ q, f (q + n) = f q) {u v : ℤ} (h : (n : ℤ) ∣ u - v) :
    f u = f v := by
  obtain ⟨k, hk⟩ := h
  rw [show u = v + n * k by omega, add_mul_eq hf]

/-- The roles of the two parts can be exchanged. -/
theorem swap (h : IsPassing n K a b q₀ q₁) : IsPassing n K a b q₁ q₀ :=
  ⟨h.periodic_fst, h.periodic_snd, h.eq_fst.symm, fun e => h.not_dvd (dvd_sub_comm.1 e),
    h.step_fst, h.step_snd, fun q q' hq => (h.sep_fst q q' hq).imp id fun e => e.imp id Or.symm,
    h.sep_snd⟩

/-- The two parts have no common neighbour. -/
theorem not_dvd_succ (h : IsPassing n K a b q₀ q₁) : ¬ (n : ℤ) ∣ q₁ - (q₀ + 1) := by
  intro e
  have := congr_of_dvd h.periodic_fst e
  have h6 := (h.step_fst q₀).1
  rw [← this, h.eq_fst, sub_self, abs_zero] at h6
  linarith

/-- The four ends lie in different rows, two apart. -/
theorem two_le_ends (h : IsPassing n K a b q₀ q₁) {u v : ℤ} (hu : u = q₀ ∨ u = q₀ + 1)
    (hv : v = q₁ ∨ v = q₁ + 1) : 2 ≤ |b u - b v| := by
  by_contra hlt
  have e := h.sep_snd u v (not_le.1 hlt)
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact h.not_dvd (dvd_sub_comm.1 e)
  · refine h.swap.not_dvd_succ ?_
    exact e
  · exact h.not_dvd_succ (dvd_sub_comm.1 e)
  · exact h.not_dvd (dvd_sub_comm.1 (by simpa using e))

/-- The four ends lie in different rows, also for other representatives of the two classes. -/
theorem two_le_ends' (h : IsPassing n K a b q₀ q₁) (hi : (n : ℤ) ∣ i - q₀) (hj : (n : ℤ) ∣ j - q₁)
    {u v : ℤ} (hu : u = i ∨ u = i + 1) (hv : v = j ∨ v = j + 1) : 2 ≤ |b u - b v| := by
  obtain ⟨k, hk⟩ := hi
  obtain ⟨l, hl⟩ := hj
  rw [congr_of_dvd h.periodic_snd (show (n : ℤ) ∣ u - (u - n * k) from ⟨k, by ring⟩),
    congr_of_dvd h.periodic_snd (show (n : ℤ) ∣ v - (v - n * l) from ⟨l, by ring⟩)]
  exact h.two_le_ends (by omega) (by omega)

/-- The steps of the displaced sequence. -/
theorem step_pass (h : IsPassing n K a b q₀ q₁) (hd : |d| ≤ 2) (q : ℤ) :
    4 ≤ |pass n a q₀ d (q + 1) - pass n a q₀ d q| ∧
      |pass n a q₀ d (q + 1) - pass n a q₀ d q| ≤ K := by
  have e := (abs_pass_sub_le n a q₀ d (q + 1) q).trans hd
  have := abs_sub_abs_le_abs_sub (pass n a q₀ d (q + 1) - pass n a q₀ d q) (a (q + 1) - a q)
  have := abs_sub_abs_le_abs_sub (a (q + 1) - a q) (pass n a q₀ d (q + 1) - pass n a q₀ d q)
  rw [abs_sub_comm (a (q + 1) - a q)] at this
  constructor <;> linarith [(h.step_fst q).1, (h.step_fst q).2]

/-- Two displaced vertical parts at nearly one place. -/
theorem sep_pass (h : IsPassing n K a b q₀ q₁) (hd : |d| ≤ 2) {u v : ℤ}
    (hlt : |pass n a q₀ d u - pass n a q₀ d v| < 1) :
    (n : ℤ) ∣ u - v ∨ Apart (b u) (b (u + 1)) (b v) (b (v + 1)) ∨
      ((n : ℤ) ∣ u - q₀ ∧ (n : ℤ) ∣ v - q₁ ∨ (n : ℤ) ∣ u - q₁ ∧ (n : ℤ) ∣ v - q₀) := by
  refine h.sep_fst u v ?_
  have e := (abs_pass_sub_le n a q₀ d u v).trans hd
  have := abs_sub_abs_le_abs_sub (a u - a v) (pass n a q₀ d u - pass n a q₀ d v)
  rw [abs_sub_comm (a u - a v)] at this
  linarith

/-- The pair of staircases has period `2n`. -/
theorem stair_shift_eq (h : IsPassing n K a b q₀ q₁) (d c τ : ℝ) (k : ℤ) :
    stair (pass n a q₀ d) (shift c (τ + 2 * ((n * k : ℤ) : ℝ))) =
        stair (pass n a q₀ d) (shift c τ) ∧
      stair b (shift c (τ + 2 * ((n * k : ℤ) : ℝ) + 1)) = stair b (shift c (τ + 1)) := by
  constructor
  · rw [shift_add_two_mul, stair_add _ fun q => add_mul_eq (fun q => by
      simp only [pass, h.periodic_fst, classBump_add]) q k]
  · rw [add_right_comm, shift_add_two_mul, stair_add b fun q => add_mul_eq h.periodic_snd q k]

end IsPassing

/-- A crossing of a vertical and a horizontal segment of the pair of staircases, each passed far
from its ends. -/
def IsPlainMeet (c : ℝ) (a b : ℤ → ℝ) (τ σ : ℝ) : Prop :=
  ∃ q p, Crosses a b q p ∧ τ ∈ Ioo (2 * (q : ℝ)) (2 * q + 1) ∧
    σ ∈ Ioo (2 * (p : ℝ) + 1) (2 * p + 2) ∧ stair a (shift c τ) = a q ∧
    stair b (shift c (τ + 1)) = b (p + 1) ∧ HasDerivAt (fun t => stair a (shift c t)) 0 τ ∧
    HasDerivAt (fun t => stair b (shift c (t + 1))) 0 σ ∧
    τ ∈ Icc (2 * (q : ℝ) + c) (2 * q + 1 - c) ∧ σ ∈ Icc (2 * (p : ℝ) + 1 + c) (2 * p + 2 - c)

/-- A meeting of a point of the vertical part of the class of `i`, far from its ends, with a point
of the vertical part of the class of `j` or of one of the horizontal parts next to it. -/
def IsPairMeet (n : ℕ) (c : ℝ) (b : ℤ → ℝ) (i j : ℤ) (τ σ : ℝ) : Prop :=
  ∃ q p, (n : ℤ) ∣ q - i ∧ (n : ℤ) ∣ p - j ∧ τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1) ∧
    σ ∈ Icc (2 * (p : ℝ) - 1) (2 * p + 2) ∧ 3 / 4 ≤ |stair b (shift c (τ + 1)) - b q| ∧
    3 / 4 ≤ |stair b (shift c (τ + 1)) - b (q + 1)| ∧
    (σ ∈ Icc (2 * (p : ℝ)) (2 * p + 1) ∨
      |stair b (shift c (τ + 1)) - b p| ≤ 1 / 4 ∨ |stair b (shift c (τ + 1)) - b (p + 1)| ≤ 1 / 4)

/-- A vertical part and a horizontal part of the displaced data. -/
theorem IsPassing.vertical_horizontal (h : IsPassing n K a b q₀ q₁) (hd : |d| ≤ 2)
    (hc : IsSmall K c) (hc' : 0 < c) (hτ : τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1))
    (hσ : σ ∈ Icc (2 * (p : ℝ) + 1) (2 * p + 2))
    (hx : stair (pass n a q₀ d) (shift c τ) = stair (pass n a q₀ d) (shift c σ))
    (hy : stair b (shift c (τ + 1)) = stair b (shift c (σ + 1))) :
    (∃ k : ℤ, τ - σ = 2 * ((n * k : ℤ) : ℝ)) ∨ IsPlainMeet c (pass n a q₀ d) b τ σ ∨
      IsPairMeet n c b q₀ q₁ τ σ ∨ IsPairMeet n c b q₁ q₀ τ σ := by
  set A := pass n a q₀ d with hA₀
  have ha := fun q => (h.step_pass hd q).2
  have ha1 : ∀ q, 1 ≤ |A (q + 1) - A q| := fun q => by linarith [(h.step_pass hd q).1]
  have hb := fun q => (h.step_snd q).2
  have hb1 : ∀ q, 1 ≤ |b (q + 1) - b q| := fun q => by linarith [(h.step_snd q).1]
  have hstep : ∀ q, |A (q - 1 + 1) - A (q - 1)| ≤ K := fun q => ha _
  -- the two ways of meeting at a corner
  have corner₁ : (n : ℤ) ∣ q - p → ∃ k : ℤ, τ - σ = 2 * ((n * k : ℤ) : ℝ) := by
    rintro ⟨k, hk⟩
    obtain ⟨e1, e2⟩ := h.stair_shift_eq d c σ k
    have hq : (q : ℝ) = p + (n * k : ℤ) := by exact_mod_cast (by omega : q = p + n * k)
    refine ⟨k, ?_⟩
    have := eq_of_corner ha hb (ha1 q) (hb1 q) hc (σ := σ + 2 * ((n * k : ℤ) : ℝ)) (Or.inl hc') hτ
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ (e1.symm ▸ hx) (e2.symm ▸ hy)
    linarith
  have corner₂ : (n : ℤ) ∣ q - (p + 1) → ∃ k : ℤ, τ - σ = 2 * ((n * k : ℤ) : ℝ) := by
    rintro ⟨k, hk⟩
    obtain ⟨e1, e2⟩ := h.stair_shift_eq d c σ k
    have hq : (q : ℝ) = p + 1 + (n * k : ℤ) := by exact_mod_cast (by omega : q = p + 1 + n * k)
    refine ⟨k, ?_⟩
    have := eq_of_corner (a := b) (b := fun q => A (q - 1)) hb
      (fun q => by simpa [sub_add_eq_add_sub] using hstep q) (hb1 q)
      (by simpa [sub_add_eq_add_sub] using ha1 (q - 1)) hc
      (τ := σ + 2 * ((n * k : ℤ) : ℝ) + 1) (σ := τ + 1) (Or.inl hc')
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      (e2.trans hy.symm) ?_
    · linarith
    · rw [add_assoc, add_assoc τ, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred,
        stair_shift_pred, e1, hx]
  obtain ⟨eσ, -, -⟩ := eq_moving (a := A) hc hσ
  obtain ⟨eτ, -, -⟩ := eq_moving (a := b) (q := q) hc
    (⟨by linarith [hτ.1], by linarith [hτ.2]⟩ : τ + 1 ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2))
  have hσ' : σ + 1 ∈ Icc (2 * ((p + 1 : ℤ) : ℝ)) (2 * ((p + 1 : ℤ) : ℝ) + 1) :=
    ⟨by push_cast; linarith [hσ.1], by push_cast; linarith [hσ.2]⟩
  have hA : |stair A (shift c σ) - A q| ≤ 1 / 4 := hx ▸ abs_sub_le ha hc hτ
  have hB : |stair b (shift c (τ + 1)) - b (p + 1)| ≤ 1 / 4 := hy ▸ abs_sub_le hb hc hσ'
  have S0 := smoothTransition.nonneg
  have S1 := smoothTransition.le_one
  -- the meetings of the pair
  have far : ∀ {e : ℤ}, 2 ≤ |b e - b (p + 1)| → 3 / 4 ≤ |stair b (shift c (τ + 1)) - b e| := by
    intro e he
    have := abs_sub_le (b e) (stair b (shift c (τ + 1))) (b (p + 1))
    rw [abs_sub_comm (b e) (stair b (shift c (τ + 1)))] at this
    linarith
  have pair : ∀ v, v = p ∨ v = p + 1 →
      ((n : ℤ) ∣ q - q₀ ∧ (n : ℤ) ∣ v - q₁ ∨ (n : ℤ) ∣ q - q₁ ∧ (n : ℤ) ∣ v - q₀) →
      IsPairMeet n c b q₀ q₁ τ σ ∨ IsPairMeet n c b q₁ q₀ τ σ := by
    intro v hv hpair
    have hwin : σ ∈ Icc (2 * (v : ℝ) - 1) (2 * v + 2) := by
      rcases hv with rfl | rfl <;> constructor <;> push_cast <;> linarith [hσ.1, hσ.2]
    have hnear : σ ∈ Icc (2 * (v : ℝ)) (2 * v + 1) ∨ |stair b (shift c (τ + 1)) - b v| ≤ 1 / 4 ∨
        |stair b (shift c (τ + 1)) - b (v + 1)| ≤ 1 / 4 := by
      rcases hv with rfl | rfl
      · exact Or.inr (Or.inr hB)
      · exact Or.inr (Or.inl hB)
    have hv' : p + 1 = v ∨ p + 1 = v + 1 := by omega
    rcases hpair with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨q, v, h₁, h₂, hτ, hwin, far (h.two_le_ends' h₁ h₂ (Or.inl rfl) hv'),
        far (h.two_le_ends' h₁ h₂ (Or.inr rfl) hv'), hnear⟩
    · exact Or.inr ⟨q, v, h₁, h₂, hτ, hwin, far (h.swap.two_le_ends' h₁ h₂ (Or.inl rfl) hv'),
        far (h.swap.two_le_ends' h₁ h₂ (Or.inr rfl) hv'), hnear⟩
  by_cases d1 : |A q - A p| < 1
  · rcases h.sep_pass hd d1 with e | e | e
    · exact Or.inl (corner₁ e)
    · exact absurd rfl (e.ne_of_near eτ (S0 _) (S1 _) (Or.inr rfl) hB)
    · exact Or.inr (Or.inr (pair p (Or.inl rfl) e))
  by_cases d2 : |A q - A (p + 1)| < 1
  · rcases h.sep_pass hd d2 with e | e | e
    · exact Or.inl (corner₂ e)
    · exact absurd rfl (e.ne_of_near eτ (S0 _) (S1 _) (Or.inl rfl) hB)
    · exact Or.inr (Or.inr (pair (p + 1) (Or.inr rfl) e))
  by_cases d3 : |b (p + 1) - b q| < 1
  · exact Or.inl (corner₂ (dvd_sub_comm.1 (h.sep_snd _ _ (by linarith))))
  by_cases d4 : |b (p + 1) - b (q + 1)| < 1
  · refine Or.inl (corner₁ (dvd_sub_comm.1 ?_))
    simpa using h.sep_snd _ _ (d4.trans one_lt_two)
  obtain ⟨cA, A1, A2⟩ := strictly_of_near eσ (S0 _) (S1 _) hA (not_lt.1 d1) (not_lt.1 d2)
  obtain ⟨cB, B1, B2⟩ := strictly_of_near eτ (S0 _) (S1 _) hB (not_lt.1 d3) (not_lt.1 d4)
  obtain ⟨rτ, dτ, iτ⟩ := eq_of_moving_near (a := A) hb hc hτ B1 B2
  obtain ⟨rσ, dσ, iσ⟩ := eq_of_moving_near (a := b) (b := fun q => A (q - 1)) (τ := σ + 1)
    (q := p + 1) (fun q => by simpa [sub_add_eq_add_sub] using hstep q) hc hσ'
    (by rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred]; simpa using A1)
    (by rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred]; simpa using A2)
  refine Or.inr (Or.inl ⟨q, p, ⟨cA, cB⟩, iτ, ?_, rτ, hy.trans rσ, dτ, dσ.comp_add_const σ 1,
    mem_of_moving_far hb hc hτ B1 B2, ?_⟩)
  · obtain ⟨i1, i2⟩ := iσ
    push_cast at i1 i2
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨i1, i2⟩ := mem_of_moving_far (b := fun q => A (q - 1)) (q := p + 1) (τ := σ + 1)
      (fun q => by simpa [sub_add_eq_add_sub] using hstep q) hc hσ'
      (by rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred]; simpa using A1)
      (by rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred]; simpa using A2)
    push_cast at i1 i2
    exact ⟨by linarith, by linarith⟩

/-- **The double points of the displaced data.**  Two points with the same image are one point of
the circle, a crossing of segments, or a meeting of the two parts that stand at one place. -/
theorem IsPassing.meet_cases (h : IsPassing n K a b q₀ q₁) (hd : |d| ≤ 2) (hc : IsSmall K c)
    (hc' : 0 < c) {s t : ℝ}
    (hx : stair (pass n a q₀ d) (shift c s) = stair (pass n a q₀ d) (shift c t))
    (hy : stair b (shift c (s + 1)) = stair b (shift c (t + 1))) :
    (∃ k : ℤ, s - t = 2 * ((n * k : ℤ) : ℝ)) ∨ ∃ τ σ : ℝ, (s = τ ∧ t = σ ∨ t = τ ∧ s = σ) ∧
      (IsPlainMeet c (pass n a q₀ d) b τ σ ∨ IsPairMeet n c b q₀ q₁ τ σ ∨
        IsPairMeet n c b q₁ q₀ τ σ) := by
  have ha := fun q => (h.step_pass hd q).2
  have hb := fun q => (h.step_snd q).2
  obtain ⟨q, hq | hq⟩ := exists_part s <;> obtain ⟨p, hp | hp⟩ := exists_part t
  · have hlt : |pass n a q₀ d q - pass n a q₀ d p| < 1 := by
      have e1 := abs_le.1 (Grid.RoundStair.abs_sub_le ha hc hq)
      have e2 := abs_le.1 (Grid.RoundStair.abs_sub_le ha hc hp)
      rw [hx] at e1
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    obtain ⟨eq', -, -⟩ := eq_moving (a := b) (q := q) hc (τ := s + 1)
      ⟨by linarith [hq.1], by linarith [hq.2]⟩
    obtain ⟨ep', -, -⟩ := eq_moving (a := b) (q := p) hc (τ := t + 1)
      ⟨by linarith [hp.1], by linarith [hp.2]⟩
    rcases h.sep_pass hd hlt with ⟨k, hk⟩ | e | e
    · left
      refine ⟨k, ?_⟩
      have hq' : (q : ℝ) = p + (n * k : ℤ) := by exact_mod_cast (by omega : q = p + n * k)
      have := injOn_moving hc (q := q) (a := b)
        (sub_ne_zero.1 (abs_pos.1 (two_pos.trans_le (h.step_snd q).1)))
        (x₁ := s + 1) ⟨by linarith [hq.1], by linarith [hq.2]⟩
        (x₂ := t + 2 * ((n * k : ℤ) : ℝ) + 1) ⟨by linarith [hp.1], by linarith [hp.2]⟩
        (hy.trans (h.stair_shift_eq d c t k).2.symm)
      linarith
    · exact absurd hy (e.ne eq' (smoothTransition.nonneg _) (smoothTransition.le_one _) ep'
        (smoothTransition.nonneg _) (smoothTransition.le_one _))
    · right
      have winq : s ∈ Icc (2 * (q : ℝ) - 1) (2 * q + 2) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
      have winp : t ∈ Icc (2 * (p : ℝ) - 1) (2 * p + 2) := ⟨by linarith [hp.1], by linarith [hp.2]⟩
      -- far from the ends of the part of `s`, or else of that of `t`
      by_cases hfar : 3 / 4 ≤ |stair b (shift c (s + 1)) - b q| ∧
          3 / 4 ≤ |stair b (shift c (s + 1)) - b (q + 1)|
      · refine ⟨s, t, Or.inl ⟨rfl, rfl⟩, Or.inr ?_⟩
        rcases e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨q, p, h₁, h₂, hq, winp, hfar.1, hfar.2, Or.inl hp⟩
        · exact Or.inr ⟨q, p, h₁, h₂, hq, winp, hfar.1, hfar.2, Or.inl hp⟩
      obtain ⟨u, hu, hnear⟩ : ∃ u, (u = q ∨ u = q + 1) ∧
          |stair b (shift c (s + 1)) - b u| < 3 / 4 := by
        rcases not_and_or.1 hfar with g | g
        · exact ⟨q, Or.inl rfl, not_le.1 g⟩
        · exact ⟨q + 1, Or.inr rfl, not_le.1 g⟩
      have far : ∀ v, (v = p ∨ v = p + 1) → 3 / 4 ≤ |stair b (shift c (t + 1)) - b v| := by
        intro v hv
        have h2 : 2 ≤ |b u - b v| := by
          rcases e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact h.two_le_ends' h₁ h₂ hu hv
          · exact h.swap.two_le_ends' h₁ h₂ hu hv
        rw [← hy]
        have := abs_sub_le (b u) (stair b (shift c (s + 1))) (b v)
        rw [abs_sub_comm (b u) (stair b (shift c (s + 1)))] at this
        linarith
      refine ⟨t, s, Or.inr ⟨rfl, rfl⟩, Or.inr ?_⟩
      rcases e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inr ⟨p, q, h₂, h₁, hp, winq, far p (Or.inl rfl), far (p + 1) (Or.inr rfl),
          Or.inl hq⟩
      · exact Or.inl ⟨p, q, h₂, h₁, hp, winq, far p (Or.inl rfl), far (p + 1) (Or.inr rfl),
          Or.inl hq⟩
  · exact (h.vertical_horizontal hd hc hc' hq hp hx hy).imp_right fun hh =>
      ⟨s, t, Or.inl ⟨rfl, rfl⟩, hh⟩
  · refine (h.vertical_horizontal hd hc hc' hp hq hx.symm hy.symm).imp ?_ fun hh =>
      ⟨t, s, Or.inr ⟨rfl, rfl⟩, hh⟩
    rintro ⟨k, hk⟩
    exact ⟨-k, by push_cast at hk ⊢; linarith⟩
  · left
    have hlt : |b (q + 1) - b (p + 1)| < 2 := by
      have e1 := abs_le.1 (Grid.RoundStair.abs_sub_le hb hc (q := q + 1) (τ := s + 1)
        ⟨by push_cast; linarith [hq.1], by push_cast; linarith [hq.2]⟩)
      have e2 := abs_le.1 (Grid.RoundStair.abs_sub_le hb hc (q := p + 1) (τ := t + 1)
        ⟨by push_cast; linarith [hp.1], by push_cast; linarith [hp.2]⟩)
      rw [hy] at e1
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    obtain ⟨k, hk⟩ := h.sep_snd _ _ hlt
    refine ⟨k, ?_⟩
    have hq' : (q : ℝ) = p + (n * k : ℤ) := by exact_mod_cast (by omega : q = p + n * k)
    have := injOn_moving hc (q := q) (a := pass n a q₀ d)
      (sub_ne_zero.1 (abs_pos.1 (four_pos.trans_le (h.step_pass hd q).1)))
      (x₁ := s) hq (x₂ := t + 2 * ((n * k : ℤ) : ℝ)) ⟨by linarith [hp.1], by linarith [hp.2]⟩
      (hx.trans (h.stair_shift_eq d c t k).1.symm)
    linarith

end LowDimensionalTopology.GridPicture
