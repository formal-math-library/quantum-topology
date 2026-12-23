/-
Corner data with two neighbouring vertical parts exchanged.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Isotopy
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Passing.Basic

/-!
# Exchanging neighbouring vertical parts

Let the vertical part `q₁` stand one to the right of `q₀`, their ends in four different rows.
Spread by a factor eight and drawn to the middle between them, the data are passing data, and
those displaced by `-3/2` and `3/2` have the orders of the given and of the exchanged data.

* `LowDimensionalTopology.GridPicture.exchange`: the exchanged sequence.
* `LowDimensionalTopology.GridPicture.IsAdjacent`: the hypotheses on the two parts.
* `LowDimensionalTopology.GridPicture.IsAdjacent.isPassing`: the spread data are passing data.
-/

open Real Set Grid.RoundStair

noncomputable section

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {K : ℝ} {a b : ℤ → ℝ} {q₀ q₁ : ℤ}

/-- The sequence with one added at the class of `q₀` and one taken away at that of `q₁`. -/
def exchange (n : ℕ) (a : ℤ → ℝ) (q₀ q₁ q : ℤ) : ℝ :=
  a q + (classBump n q₀ q - classBump n q₁ q)

/-- The data spread by eight, the classes of `q₀` and `q₁` drawn to the middle between them. -/
def spread (n : ℕ) (a : ℤ → ℝ) (q₀ q₁ q : ℤ) : ℝ :=
  8 * a q + 4 * (classBump n q₀ q - classBump n q₁ q)

/-- Corner data in which the part `q₁` stands one to the right of the part `q₀`, neither part
next to the other along the sequence. -/
structure IsAdjacent (n : ℕ) (K : ℝ) (a b : ℤ → ℝ) (q₀ q₁ : ℤ) : Prop where
  corners : IsCorners n K a b
  eq_fst : a q₁ = a q₀ + 1
  not_succ : ¬ (n : ℤ) ∣ q₁ - (q₀ + 1)
  not_pred : ¬ (n : ℤ) ∣ q₀ - (q₁ + 1)

namespace IsAdjacent

/-- The three kinds of vertical parts. -/
theorem cases (h : IsAdjacent n K a b q₀ q₁) (q : ℤ) :
    ((n : ℤ) ∣ q - q₀ ∧ a q = a q₀ ∧ classBump n q₀ q = 1 ∧ classBump n q₁ q = 0) ∨
    ((n : ℤ) ∣ q - q₁ ∧ a q = a q₀ + 1 ∧ classBump n q₀ q = 0 ∧ classBump n q₁ q = 1) ∨
    ((a q ≤ a q₀ - 1 ∨ a q₀ + 2 ≤ a q) ∧ classBump n q₀ q = 0 ∧ classBump n q₁ q = 0) := by
  have h' := h.corners
  have hne : ¬ ((n : ℤ) ∣ q - q₀ ∧ (n : ℤ) ∣ q - q₁) := fun ⟨e₀, e₁⟩ => by
    have := (IsPassing.congr_of_dvd h'.periodic_fst e₀).symm.trans
      (IsPassing.congr_of_dvd h'.periodic_fst e₁)
    linarith [h.eq_fst]
  by_cases e₀ : (n : ℤ) ∣ q - q₀
  · exact Or.inl ⟨e₀, IsPassing.congr_of_dvd h'.periodic_fst e₀, classBump_of_dvd e₀,
      classBump_of_not_dvd fun e₁ => hne ⟨e₀, e₁⟩⟩
  by_cases e₁ : (n : ℤ) ∣ q - q₁
  · exact Or.inr (Or.inl ⟨e₁, (IsPassing.congr_of_dvd h'.periodic_fst e₁).trans h.eq_fst,
      classBump_of_not_dvd e₀, classBump_of_dvd e₁⟩)
  refine Or.inr (Or.inr ⟨?_, classBump_of_not_dvd e₀, classBump_of_not_dvd e₁⟩)
  have d₀ : ¬ |a q - a q₀| < 1 := fun e => e₀ (h'.sep_fst _ _ e)
  have d₁ : ¬ |a q - a q₁| < 1 := fun e => e₁ (h'.sep_fst _ _ e)
  rw [h.eq_fst] at d₁
  rw [abs_lt] at d₀ d₁
  rcases le_or_gt (a q) (a q₀ - 1) with l | l
  · exact Or.inl l
  refine Or.inr (not_lt.1 fun r => ?_)
  rcases le_or_gt (a q₀ + 1) (a q) with g | g
  · exact d₁ ⟨by linarith, by linarith⟩
  · exact d₀ ⟨by linarith, by linarith⟩

/-- Two steps apart along the sequence the vertical parts stand at different places. -/
theorem one_le_sub (h : IsAdjacent n K a b q₀ q₁) {u v : ℤ} (huv : ¬ (n : ℤ) ∣ u - v) :
    1 ≤ a u - a v ∨ 1 ≤ a v - a u := by
  have : ¬ |a u - a v| < 1 := fun e => huv (h.corners.sep_fst _ _ e)
  rcases le_abs.1 (not_lt.1 this) with g | g
  · exact Or.inl g
  · exact Or.inr (by linarith)

/-- The spread data are passing data. -/
theorem isPassing (h : IsAdjacent n K a b q₀ q₁) :
    IsPassing n (8 * K + 12) (spread n a q₀ q₁) (fun q => 8 * b q) q₀ q₁ where
  periodic_fst q := by simp only [spread, h.corners.periodic_fst, classBump_add]
  periodic_snd q := by simp only [h.corners.periodic_snd]
  eq_fst := by
    have hnd : ¬ (n : ℤ) ∣ q₁ - q₀ := fun e => by
      have := IsPassing.congr_of_dvd h.corners.periodic_fst e
      linarith [h.eq_fst]
    simp only [spread, h.eq_fst, classBump_of_dvd (show (n : ℤ) ∣ q₀ - q₀ by simp),
      classBump_of_dvd (show (n : ℤ) ∣ q₁ - q₁ by simp), classBump_of_not_dvd hnd,
      classBump_of_not_dvd (fun e => hnd (dvd_sub_comm.1 e) : ¬ (n : ℤ) ∣ q₀ - q₁)]
    ring
  not_dvd e := by
    have := IsPassing.congr_of_dvd h.corners.periodic_fst e
    linarith [h.eq_fst]
  step_fst q := by
    obtain ⟨l, r⟩ := h.corners.step_fst q
    have hu : |spread n a q₀ q₁ (q + 1) - spread n a q₀ q₁ q| + 2 ≤ 8 * K + 12 := by
      simp only [spread]
      have h₁ := classBump_mem n q₀ q
      have h₂ := classBump_mem n q₁ q
      have h₃ := classBump_mem n q₀ (q + 1)
      have h₄ := classBump_mem n q₁ (q + 1)
      obtain ⟨r₁, r₂⟩ := abs_le.1 r
      rw [← le_sub_iff_add_le, abs_le]
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2]
    refine ⟨?_, hu⟩
    rcases h.cases (q + 1) with ⟨g, x, u, v⟩ | ⟨g, x, u, v⟩ | ⟨x, u, v⟩ <;>
      rcases h.cases q with ⟨g', x', u', v'⟩ | ⟨g', x', u', v'⟩ | ⟨x', u', v'⟩ <;>
      simp only [spread, u, v, u', v'] <;>
      first
      | (exfalso; rw [x, x', sub_self, abs_zero] at l; linarith)
      | (exfalso
         exact h.not_pred (by
          rw [show q₀ - (q₁ + 1) = q - q₁ - (q + 1 - q₀) by ring]; exact dvd_sub g' g))
      | (exfalso
         exact h.not_succ (by
          rw [show q₁ - (q₀ + 1) = q - q₀ - (q + 1 - q₁) by ring]; exact dvd_sub g' g))
      | (rcases le_abs.1 l with s | s
         · rw [le_abs]; left; rcases x with x | x <;> rcases x' with x' | x' <;> linarith
         · rw [le_abs]; right; rcases x with x | x <;> rcases x' with x' | x' <;> linarith)
      | (rw [le_abs]; rcases x with x | x
         · right; linarith
         · left; linarith)
      | (rw [le_abs]; rcases x' with x' | x'
         · left; linarith
         · right; linarith)
  step_snd q := by
    obtain ⟨l, r⟩ := h.corners.step_snd q
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    constructor <;> linarith
  sep_fst u v hlt := by
    by_cases huv : (n : ℤ) ∣ u - v
    · exact Or.inl huv
    refine Or.inr (Or.inr ?_)
    obtain ⟨s₁, s₂⟩ := abs_lt.1 hlt
    have hd := h.one_le_sub huv
    rcases h.cases u with ⟨g, x, y, z⟩ | ⟨g, x, y, z⟩ | ⟨x, y, z⟩ <;>
      rcases h.cases v with ⟨g', x', y', z'⟩ | ⟨g', x', y', z'⟩ | ⟨x', y', z'⟩ <;>
      simp only [spread, y, z, y', z'] at s₁ s₂ <;>
      first
      | exact Or.inl ⟨g, g'⟩
      | exact Or.inr ⟨g, g'⟩
      | (exfalso; rcases hd with hd | hd <;> linarith)
  sep_snd u v hlt := h.corners.sep_snd u v (by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at hlt
    linarith [abs_nonneg (b u - b v)])

/-- The exchanged data are corner data. -/
theorem isCorners_exchange (h : IsAdjacent n K a b q₀ q₁) :
    IsCorners n (K + 2) (exchange n a q₀ q₁) b where
  periodic_fst q := by simp only [exchange, h.corners.periodic_fst, classBump_add]
  periodic_snd := h.corners.periodic_snd
  step_fst q := by
    obtain ⟨l, r⟩ := h.corners.step_fst q
    obtain ⟨r₁, r₂⟩ := abs_le.1 r
    refine ⟨?_, ?_⟩
    · rcases h.cases (q + 1) with ⟨g, x, u, v⟩ | ⟨g, x, u, v⟩ | ⟨x, u, v⟩ <;>
        rcases h.cases q with ⟨g', x', u', v'⟩ | ⟨g', x', u', v'⟩ | ⟨x', u', v'⟩ <;>
        simp only [exchange, u, v, u', v'] <;>
        first
        | (exfalso; rw [x, x', sub_self, abs_zero] at l; linarith)
        | (simpa using l)
        | (rw [x, x']; norm_num)
        | (rw [le_abs]; rcases x with x | x
           · right; linarith
           · left; linarith)
        | (rw [le_abs]; rcases x' with x' | x'
           · left; linarith
           · right; linarith)
    · simp only [exchange]
      have h₁ := classBump_mem n q₀ q
      have h₂ := classBump_mem n q₁ q
      have h₃ := classBump_mem n q₀ (q + 1)
      have h₄ := classBump_mem n q₁ (q + 1)
      rw [abs_le]
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2]
  step_snd q := ⟨(h.corners.step_snd q).1, by linarith [(h.corners.step_snd q).2]⟩
  sep_fst u v hlt := by
    by_contra huv
    obtain ⟨s₁, s₂⟩ := abs_lt.1 hlt
    have hd := h.one_le_sub huv
    rcases h.cases u with ⟨g, x, y, z⟩ | ⟨g, x, y, z⟩ | ⟨x, y, z⟩ <;>
      rcases h.cases v with ⟨g', x', y', z'⟩ | ⟨g', x', y', z'⟩ | ⟨x', y', z'⟩ <;>
      simp only [exchange, y, z, y', z'] at s₁ s₂ <;>
      first
      | (rcases hd with hd | hd <;> linarith)
      | (rcases x with x | x <;> linarith)
      | (rcases x' with x' | x' <;> linarith)
  sep_snd := h.corners.sep_snd

/-- The displaced spread data are corner data with the order of the given data for negative and of
the exchanged data for positive displacement. -/
theorem isCorners_pass (h : IsAdjacent n K a b q₀ q₁) {d : ℝ} (hd : |d| = 3 / 2) :
    IsCorners n (8 * K + 12) (pass n (spread n a q₀ q₁) q₀ d) fun q => 8 * b q where
  periodic_fst q := by simp only [pass, h.isPassing.periodic_fst, classBump_add]
  periodic_snd := h.isPassing.periodic_snd
  step_fst q := by
    have := h.isPassing.step_pass (d := d) (by rw [hd]; norm_num) q
    exact ⟨by linarith, this.2⟩
  step_snd q := ⟨by linarith [(h.isPassing.step_snd q).1], (h.isPassing.step_snd q).2⟩
  sep_fst u v hlt := by
    by_contra huv
    obtain ⟨s₁, s₂⟩ := abs_lt.1 hlt
    have hd' := h.one_le_sub huv
    obtain ⟨d₁, d₂⟩ := abs_le.1 hd.le
    rcases h.cases u with ⟨g, x, y, z⟩ | ⟨g, x, y, z⟩ | ⟨x, y, z⟩ <;>
      rcases h.cases v with ⟨g', x', y', z'⟩ | ⟨g', x', y', z'⟩ | ⟨x', y', z'⟩ <;>
      simp only [pass, spread, y, z, y', z'] at s₁ s₂ <;>
      first
      | (rcases hd' with hd' | hd' <;> linarith)
      | (rcases abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 2) |>.1 hd with e | e <;> linarith)
  sep_snd u v hlt := h.isPassing.sep_snd u v (by linarith)

/-- A negative displacement keeps the order. -/
theorem pass_lt_iff (h : IsAdjacent n K a b q₀ q₁) (u v : ℤ) :
    a u < a v ↔ pass n (spread n a q₀ q₁) q₀ (-(3 / 2)) u <
      pass n (spread n a q₀ q₁) q₀ (-(3 / 2)) v := by
  rcases h.cases u with ⟨g, x, y, z⟩ | ⟨g, x, y, z⟩ | ⟨x, y, z⟩ <;>
    rcases h.cases v with ⟨g', x', y', z'⟩ | ⟨g', x', y', z'⟩ | ⟨x', y', z'⟩ <;>
    simp only [pass, spread, y, z, y', z'] <;>
    first
    | (constructor <;> intro <;> linarith)
    | (rcases x with x | x <;> constructor <;> intro <;> linarith)
    | (rcases x' with x' | x' <;> constructor <;> intro <;> linarith)

/-- A positive displacement has the exchanged order. -/
theorem exchange_lt_iff (h : IsAdjacent n K a b q₀ q₁) (u v : ℤ) :
    exchange n a q₀ q₁ u < exchange n a q₀ q₁ v ↔
      pass n (spread n a q₀ q₁) q₀ (3 / 2) u < pass n (spread n a q₀ q₁) q₀ (3 / 2) v := by
  rcases h.cases u with ⟨g, x, y, z⟩ | ⟨g, x, y, z⟩ | ⟨x, y, z⟩ <;>
    rcases h.cases v with ⟨g', x', y', z'⟩ | ⟨g', x', y', z'⟩ | ⟨x', y', z'⟩ <;>
    simp only [exchange, pass, spread, y, z, y', z'] <;>
    first
    | (constructor <;> intro <;> linarith)
    | (rcases x with x | x <;> constructor <;> intro <;> linarith)
    | (rcases x' with x' | x' <;> constructor <;> intro <;> linarith)

end IsAdjacent

end LowDimensionalTopology.GridPicture
