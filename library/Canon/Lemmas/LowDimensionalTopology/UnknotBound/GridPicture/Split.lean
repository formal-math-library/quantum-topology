/-
A vertical part next to the one before it, split by a jog.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Exchange
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.JogColumn

/-!
# Splitting a part next to its neighbour

Let the vertical part `n - 1` of corner data stand one to the right of the part `n - 2`, with
which it shares a horizontal part.  Spread out, with the columns of the part `n - 2` at `0` and the
common row at `0`, the part `n - 1` is split by a jog into a short one at `va` and the rest at
`vb`, the short jog in the row at distance one, on the side of the other end of the part.

* `LowDimensionalTopology.GridPicture.IsPairData`: the hypotheses on the data.
* `LowDimensionalTopology.GridPicture.splitColumns`, `splitRows`, `splitLevels`: the split data.
* `LowDimensionalTopology.GridPicture.IsPairData.exists_isCorners_split`: they are corner data.
-/

open Real Set Grid.RoundStair

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {K : ℝ} {a b lev : ℤ → ℝ} {va vb c : ℝ} {q q' : ℤ}

/-- The part `n - 1` stands one to the right of the part `n - 2`. -/
structure IsPairData (n : ℕ) (K : ℝ) (a b : ℤ → ℝ) : Prop where
  three_le : 3 ≤ n
  corners : IsCorners n K a b
  eq_fst : a (n - 1) = a (n - 2) + 1

/-- The places of the other columns, those to the right measured from the part `n - 1`. -/
noncomputable def splitPlace (n : ℕ) (a : ℤ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ a (n - 2) then 10 * (x - a (n - 2)) else 10 * (x - (a (n - 2) + 1))

/-- The columns after the split: the short part at `va`, the rest of the part at `vb`. -/
noncomputable def splitColumns (n : ℕ) (a : ℤ → ℝ) (va vb : ℝ) (q : ℤ) : ℝ :=
  let r := q % ((n + 1 : ℕ) : ℤ)
  if r + 1 = n then va else if r = n then vb else splitPlace n a (a r)

/-- The rows after the split: the jog at distance one from the common row. -/
noncomputable def splitRows (n : ℕ) (b : ℤ → ℝ) (q : ℤ) : ℝ :=
  let r := q % ((n + 1 : ℕ) : ℤ)
  if r = n then (if b (n - 1) < b 0 then 1 else -1) else 10 * (b r - b (n - 1))

/-- The levels after the split: the short part at `c`, the jog at that of the common row. -/
noncomputable def splitLevels (n : ℕ) (lev : ℤ → ℝ) (c : ℝ) (m : ℤ) : ℝ :=
  let r := m % (2 * ((n + 1 : ℕ) : ℤ))
  if r = 2 * n - 2 then c else if r ≤ 2 * n - 3 then lev r else lev (r - 2)

/-- Periodic sequences whose terms of a period are one apart are corner data. -/
theorem exists_isCorners {N : ℕ} (hN : 2 ≤ N) {A B : ℤ → ℝ} (pA : ∀ q, A (q + N) = A q)
    (pB : ∀ q, B (q + N) = B q)
    (sA : ∀ q q' : ℤ, 0 ≤ q → q < N → 0 ≤ q' → q' < N → q ≠ q' → 1 ≤ |A q - A q'|)
    (sB : ∀ q q' : ℤ, 0 ≤ q → q < N → 0 ≤ q' → q' < N → q ≠ q' → 1 ≤ |B q - B q'|) :
    ∃ K, IsCorners N K A B := by
  have hN' : (0 : ℤ) < N := by omega
  have red : ∀ {f : ℤ → ℝ}, (∀ q, f (q + N) = f q) → ∀ q, f q = f (q % N) := fun hf q => by
    conv_lhs => rw [← Int.emod_add_mul_ediv q N]
    exact add_mul_eq hf _ _
  have sep : ∀ {f : ℤ → ℝ}, (∀ q, f (q + N) = f q) →
      (∀ q q' : ℤ, 0 ≤ q → q < N → 0 ≤ q' → q' < N → q ≠ q' → 1 ≤ |f q - f q'|) →
      ∀ q q', |f q - f q'| < 1 → (N : ℤ) ∣ q - q' := by
    intro f hf hs q q' hlt
    by_contra hd
    refine absurd hlt (not_lt.2 ?_)
    rw [red hf q, red hf q']
    exact hs _ _ (Int.emod_nonneg q hN'.ne') (Int.emod_lt_of_pos q hN')
      (Int.emod_nonneg q' hN'.ne') (Int.emod_lt_of_pos q' hN')
      fun e => hd (Int.ModEq.dvd (Eq.symm e))
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ q, |A q| ≤ M ∧ |B q| ≤ M := by
    refine ⟨∑ r ∈ Finset.Ico (0 : ℤ) N, (|A r| + |B r|), fun q => ?_⟩
    have := Finset.single_le_sum (f := fun r => |A r| + |B r|) (fun i _ => by positivity)
      (Finset.mem_Ico.2 ⟨Int.emod_nonneg q hN'.ne', Int.emod_lt_of_pos q hN'⟩)
    rw [red pA q, red pB q]
    constructor <;> linarith [abs_nonneg (A (q % N)), abs_nonneg (B (q % N))]
  have step : ∀ {f : ℤ → ℝ}, (∀ q q', |f q - f q'| < 1 → (N : ℤ) ∣ q - q') →
      (∀ q, |f q| ≤ M) → ∀ q, 1 ≤ |f (q + 1) - f q| ∧ |f (q + 1) - f q| ≤ 2 * M := by
    intro f hs hb q
    refine ⟨not_lt.1 fun e => ?_, by linarith [abs_sub (f (q + 1)) (f q), hb q, hb (q + 1)]⟩
    have := Int.le_of_dvd one_pos (show (N : ℤ) ∣ 1 by simpa using hs _ _ e)
    omega
  exact ⟨2 * M, pA, pB, step (sep pA sA) fun q => (hM q).1, step (sep pB sB) fun q => (hM q).2,
    sep pA sA, sep pB sB⟩

/-- The split data are periodic. -/
theorem periodic_split (n : ℕ) (a b lev : ℤ → ℝ) (va vb c : ℝ) :
    (∀ q, splitColumns n a va vb (q + (n + 1 : ℕ)) = splitColumns n a va vb q) ∧
      (∀ q, splitRows n b (q + (n + 1 : ℕ)) = splitRows n b q) ∧
      ∀ m, splitLevels n lev c (m + 2 * (n + 1 : ℕ)) = splitLevels n lev c m :=
  ⟨fun q => by simp only [splitColumns, Int.add_emod_right],
    fun q => by simp only [splitRows, Int.add_emod_right],
    fun m => by simp only [splitLevels, Int.add_emod_right]⟩

/-- The split columns in the first period. -/
theorem splitColumns_eq (h0 : 0 ≤ q) (h1 : q ≤ n) : splitColumns n a va vb q =
    if q + 1 = n then va else if q = n then vb else splitPlace n a (a q) := by
  simp only [splitColumns, Int.emod_eq_of_lt h0 (show q < ((n + 1 : ℕ) : ℤ) by omega)]

/-- The split rows in the first period. -/
theorem splitRows_eq (h0 : 0 ≤ q) (h1 : q ≤ n) : splitRows n b q =
    if q = n then (if b (n - 1) < b 0 then 1 else -1) else 10 * (b q - b (n - 1)) := by
  simp only [splitRows, Int.emod_eq_of_lt h0 (show q < ((n + 1 : ℕ) : ℤ) by omega)]

/-- The split levels in the first period. -/
theorem splitLevels_eq {m : ℤ} (h0 : 0 ≤ m) (h1 : m < 2 * (n + 1)) : splitLevels n lev c m =
    if m = 2 * n - 2 then c else if m ≤ 2 * n - 3 then lev m else lev (m - 2) := by
  simp only [splitLevels,
    Int.emod_eq_of_lt h0 (show m < 2 * ((n + 1 : ℕ) : ℤ) by push_cast; omega)]

namespace IsPairData

/-- The parts of a period stand at different places. -/
theorem apart (h : IsPairData n K a b) (h0 : 0 ≤ q) (h1 : q < n) (h0' : 0 ≤ q') (h1' : q' < n)
    (hne : q ≠ q') : 1 ≤ |a q - a q'| ∧ 1 ≤ |b q - b q'| := by
  have : ¬ (n : ℤ) ∣ q - q' := fun e => hne (by
    have := Int.eq_zero_of_abs_lt_dvd e (abs_lt.2 ⟨by omega, by omega⟩)
    omega)
  exact ⟨not_lt.1 fun e => this (h.corners.sep_fst _ _ e),
    not_lt.1 fun e => this (h.corners.sep_snd _ _ e)⟩

/-- Another column is outside the box, on its old side. -/
theorem place_far (h : IsPairData n K a b) (h0 : 0 ≤ q) (h1 : q + 2 < n) :
    splitPlace n a (a q) ≤ -10 ∧ a q + 1 ≤ a (n - 2) ∨
      10 ≤ splitPlace n a (a q) ∧ a (n - 2) + 2 ≤ a q := by
  have h3 := h.three_le
  have e1 := (h.apart h0 (by omega) (q' := n - 2) (by omega) (by omega) (by omega)).1
  have e2 := (h.apart h0 (by omega) (q' := n - 1) (by omega) (by omega) (by omega)).1
  rw [h.eq_fst] at e2
  unfold splitPlace
  rcases le_or_gt (a q) (a (n - 2)) with g | g
  · rw [if_pos g]
    rcases le_abs.1 e1 with e | e
    · linarith
    · exact Or.inl ⟨by linarith, by linarith⟩
  · rw [if_neg g.not_ge]
    rcases le_abs.1 e2 with e | e
    · exact Or.inr ⟨by linarith, by linarith⟩
    · rcases le_abs.1 e1 with e' | e' <;> linarith

/-- The column of the part `n - 2` is at zero. -/
theorem place_zero (h : IsPairData n K a b) :
    splitColumns n a va vb (n - 2) = 0 := by
  have h3 := h.three_le
  rw [splitColumns_eq (by omega) (by omega), if_neg (by omega), if_neg (by omega), splitPlace,
    if_pos le_rfl, sub_self, mul_zero]

/-- The other rows are outside the box. -/
theorem rows_far (h : IsPairData n K a b) (h0 : 0 ≤ q) (h1 : q + 1 < n) :
    10 ≤ |splitRows n b q| := by
  have h3 := h.three_le
  have e := (h.apart h0 (by omega) (q' := n - 1) (by omega) (by omega) (by omega)).2
  rw [splitRows_eq h0 (by omega), if_neg (by omega), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 10)]
  linarith

/-- The common row and that of the jog. -/
theorem rows_near (h : IsPairData n K a b) :
    splitRows n b (n - 1) = 0 ∧ |splitRows n b n| = 1 := by
  have h3 := h.three_le
  refine ⟨?_, ?_⟩
  · rw [splitRows_eq (by omega) (by omega), if_neg (by omega), sub_self, mul_zero]
  · rw [splitRows_eq (by omega) le_rfl, if_pos rfl]
    split_ifs <;> norm_num

/-- The jog is on the side of the other end of the split part. -/
theorem jog_side (h : IsPairData n K a b) :
    (splitRows n b n = 1 ∧ 10 ≤ splitRows n b 0) ∨
      (splitRows n b n = -1 ∧ splitRows n b 0 ≤ -10) := by
  have h3 := h.three_le
  have e := h.rows_far (q := 0) le_rfl (by omega)
  rw [splitRows_eq (q := 0) le_rfl (by omega), if_neg (by omega)] at e ⊢
  rw [splitRows_eq (q := (n : ℤ)) (by omega) le_rfl, if_pos rfl]
  split_ifs with g
  · refine Or.inl ⟨rfl, ?_⟩
    rcases le_abs.1 e with e | e <;> linarith
  · refine Or.inr ⟨rfl, ?_⟩
    rcases le_abs.1 e with e | e <;> linarith

/-- **The split data are corner data.** -/
theorem exists_isCorners_split (h : IsPairData n K a b) (ha : 1 ≤ |va| ∧ |va| ≤ 3)
    (hb : 1 ≤ |vb| ∧ |vb| ≤ 3) (hab : 1 ≤ |va - vb|) :
    ∃ K', IsCorners (n + 1) K' (splitColumns n a va vb) (splitRows n b) := by
  have h3 := h.three_le
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  refine exists_isCorners (by omega) (periodic_split n a b a va vb 0).1
    (periodic_split n a b a va vb 0).2.1 (fun q q' h0 h1 h0' h1' hne => ?_)
    fun q q' h0 h1 h0' h1' hne => ?_
  · have kind : ∀ r : ℤ, 0 ≤ r → r < ((n + 1 : ℕ) : ℤ) →
        (r + 1 = n ∧ splitColumns n a va vb r = va) ∨ (r = n ∧ splitColumns n a va vb r = vb) ∨
        (r + 2 = n ∧ splitColumns n a va vb r = 0) ∨
        (r + 2 < n ∧ splitColumns n a va vb r = splitPlace n a (a r) ∧
          10 ≤ |splitColumns n a va vb r|) := by
      intro r r0 r1
      rcases (by omega : r + 1 = n ∨ r = n ∨ r + 2 = n ∨ r + 2 < n) with g | g | g | g
      · exact Or.inl ⟨g, by rw [splitColumns_eq r0 (by omega), if_pos g]⟩
      · exact Or.inr (Or.inl
          ⟨g, by rw [splitColumns_eq r0 (by omega), if_neg (by omega), if_pos g]⟩)
      · exact Or.inr (Or.inr (Or.inl
          ⟨g, by rw [show r = (n : ℤ) - 2 by omega]; exact h.place_zero⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨g, ?_, ?_⟩))
        · rw [splitColumns_eq r0 (by omega), if_neg (by omega), if_neg (by omega)]
        · rw [splitColumns_eq r0 (by omega), if_neg (by omega), if_neg (by omega), le_abs]
          rcases h.place_far r0 g with ⟨e, -⟩ | ⟨e, -⟩
          · exact Or.inr (by linarith)
          · exact Or.inl e
    rcases kind q h0 h1 with ⟨g, e⟩ | ⟨g, e⟩ | ⟨g, e⟩ | ⟨g, e, e10⟩ <;>
      rcases kind q' h0' h1' with ⟨g', e'⟩ | ⟨g', e'⟩ | ⟨g', e'⟩ | ⟨g', e', e10'⟩
    all_goals first
      | (exfalso; omega)
      | (rw [e, e']; first
          | assumption
          | (rw [abs_sub_comm]; assumption)
          | (simpa using a1)
          | (simpa using b1))
      | (have := abs_sub_abs_le_abs_sub (splitColumns n a va vb q) (splitColumns n a va vb q')
         rw [e'] at this ⊢
         first
          | linarith
          | (rw [abs_zero] at this; linarith))
      | (have := abs_sub_abs_le_abs_sub (splitColumns n a va vb q') (splitColumns n a va vb q)
         rw [abs_sub_comm (splitColumns n a va vb q) (splitColumns n a va vb q')]
         rw [e] at this ⊢
         first
          | linarith
          | (rw [abs_zero] at this; linarith))
      | skip
    have d := (h.apart h0 (by omega) h0' (by omega) hne).1
    rw [e, e']
    rcases h.place_far h0 g with ⟨u, u'⟩ | ⟨u, u'⟩ <;>
      rcases h.place_far h0' g' with ⟨v, v'⟩ | ⟨v, v'⟩
    · rw [splitPlace, if_pos (by linarith), splitPlace, if_pos (by linarith), ← mul_sub, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 10), sub_sub_sub_cancel_right]
      linarith
    · exact le_abs.2 (Or.inr (by linarith))
    · exact le_abs.2 (Or.inl (by linarith))
    · rw [splitPlace, if_neg (by linarith), splitPlace, if_neg (by linarith), ← mul_sub, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 10), sub_sub_sub_cancel_right]
      linarith
  · obtain ⟨z, o⟩ := h.rows_near
    have kind : ∀ r : ℤ, 0 ≤ r → r < ((n + 1 : ℕ) : ℤ) →
        r = n ∨ (r + 1 = n ∧ splitRows n b r = 0) ∨
          (r + 1 < n ∧ 10 ≤ |splitRows n b r| ∧ splitRows n b r = 10 * (b r - b (n - 1))) := by
      intro r r0 r1
      rcases (by omega : r = n ∨ r + 1 = n ∨ r + 1 < n) with g | g | g
      · exact Or.inl g
      · exact Or.inr (Or.inl ⟨g, by rw [show r = (n : ℤ) - 1 by omega]; exact z⟩)
      · exact Or.inr (Or.inr ⟨g, h.rows_far r0 g,
          by rw [splitRows_eq r0 (by omega), if_neg (by omega)]⟩)
    rcases kind q h0 h1 with g | ⟨g, e⟩ | ⟨g, e, f⟩ <;>
      rcases kind q' h0' h1' with g' | ⟨g', e'⟩ | ⟨g', e', f'⟩
    · omega
    · rw [g, e', sub_zero, o]
    · have := abs_sub_abs_le_abs_sub (splitRows n b q') (splitRows n b q)
      rw [abs_sub_comm]
      rw [g] at this ⊢
      linarith
    · rw [g', e, zero_sub, abs_neg, o]
    · omega
    · rw [e, zero_sub, abs_neg]
      linarith
    · have := abs_sub_abs_le_abs_sub (splitRows n b q) (splitRows n b q')
      rw [g'] at this ⊢
      linarith
    · rw [e', sub_zero]
      linarith
    · rw [f, f', ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
        sub_sub_sub_cancel_right]
      linarith [(h.apart h0 (by omega) h0' (by omega) hne).2]

end IsPairData

end LowDimensionalTopology.GridPicture
