/-
A jog between neighbouring rows does not change the picture.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.StepIsotopy

/-!
# Jogs

Let the last horizontal segment of corner data have a jog: a short vertical part between two
neighbouring rows, in a column between the columns of the two ends.  Removing the jog gives corner
data whose pictures, with the levels of the other parts, are plane isotopic to those with the jog.
Only the order of rows and columns matters, so all data are used up to order.

* `LowDimensionalTopology.GridPicture.IsJog`: data with a jog in the last segment.
* `LowDimensionalTopology.GridPicture.IsJog.planeIsotopic`: the pictures are plane isotopic.
-/

open Real Set Grid.RoundStair

open scoped Real

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {K : ℝ} {a b lev a' b' lev' : ℤ → ℝ} {D D' : Diagram.PlaneDiagram 1}

/-- The part `n` of the data of period `n + 1` is a jog: its two rows are neighbours and its
column is between the columns of the parts before and after it. -/
structure IsJog (n : ℕ) (K : ℝ) (a' b' : ℤ → ℝ) : Prop where
  two_le : 2 ≤ n
  corners : IsCorners (n + 1) K a' b'
  between : Strictly (a' n) (a' (n - 1)) (a' 0)
  no_row : ∀ q : ℤ, 1 ≤ q → q < n → ¬ Strictly (b' q) (b' n) (b' 0)

/-- Data with the same order of rows and columns have the same crossings. -/
theorem crosses_congr {A B : ℤ → ℝ} (ha : ∀ q q', a q < a q' ↔ A q < A q')
    (hb : ∀ q q', b q < b q' ↔ B q < B q') (q p : ℤ) : Crosses a b q p ↔ Crosses A B q p := by
  simp only [Crosses, Strictly, ha, hb]

/-- Levels of data are levels of data in the same order. -/
theorem IsLevels.of_sameOrder {A B : ℤ → ℝ} (hl : IsLevels n a b lev)
    (ha : ∀ q q', a q < a q' ↔ A q < A q') (hb : ∀ q q', b q < b q' ↔ B q < B q') :
    IsLevels n A B lev :=
  ⟨hl.periodic, fun q p hx => hl.ne q p ((crosses_congr ha hb q p).2 hx)⟩

/-- Pictures of data in the same order are plane isotopic. -/
theorem planeIsotopic_of_same_order {A B : ℤ → ℝ} {K' : ℝ} (h : IsCorners n K a b)
    (h' : IsCorners n K' A B) (ha : ∀ q q', a q < a q' ↔ A q < A q')
    (hb : ∀ q q', b q < b q' ↔ B q < B q') (hD : IsPicture n a b lev D)
    (hD' : IsPicture n A B lev D') : D.PlaneIsotopic D' := by
  obtain ⟨-, -, -, -, -, -, -, hl, -, -⟩ := id hD
  refine planeIsotopic_of_isDeformable hD hD' (isDeformable_of_sameOrder (K := max K K')
    ⟨h.periodic_fst, h.periodic_snd,
      fun q => ⟨(h.step_fst q).1, (h.step_fst q).2.trans (le_max_left _ _)⟩,
      fun q => ⟨(h.step_snd q).1, (h.step_snd q).2.trans (le_max_left _ _)⟩, h.sep_fst, h.sep_snd⟩
    ⟨h'.periodic_fst, h'.periodic_snd,
      fun q => ⟨(h'.step_fst q).1, (h'.step_fst q).2.trans (le_max_right _ _)⟩,
      fun q => ⟨(h'.step_snd q).1, (h'.step_snd q).2.trans (le_max_right _ _)⟩,
      h'.sep_fst, h'.sep_snd⟩ ha hb) fun q p hx _ => mul_self_pos.2 (sub_ne_zero.2 (hl.ne q p hx))

namespace IsJog

/-- **A jog does not change the picture.**  Pictures of data with a jog and of the data without
it, up to the order of rows and columns and with the levels of the parts kept, are plane
isotopic. -/
theorem planeIsotopic {Ko : ℝ} (h : IsJog n K a' b') (ho : IsCorners n Ko a b)
    (ha : ∀ q q' : ℤ, 0 ≤ q → q < n → 0 ≤ q' → q' < n → (a q < a q' ↔ a' q < a' q'))
    (hb : ∀ q q' : ℤ, 0 ≤ q → q < n → 0 ≤ q' → q' < n → (b q < b q' ↔ b' q < b' q'))
    (hD : IsPicture n a b lev D) (hD' : IsPicture (n + 1) a' b' lev' D')
    (hlev : ∀ m : ℤ, 0 ≤ m → m < 2 * n → lev' m = lev m)
    (hlast : lev' (2 * n + 1) = lev (2 * n - 1)) : D.PlaneIsotopic D' := by
  obtain ⟨-, -, -, hn, -, -, -, hl, -, -⟩ := id hD
  obtain ⟨-, -, -, -, -, -, -, hl', -, -⟩ := id hD'
  have h2 := h.two_le
  have hn' : (0 : ℤ) < n := by omega
  have hC := h.corners
  -- old and new data, spread
  let A : ℤ → ℝ := fun q => 20 * a' (q % n)
  let B : ℤ → ℝ := fun q => 20 * b' (q % n)
  let A' : ℤ → ℝ := fun q => 20 * a' q
  let σ : ℝ := if b' 0 < b' n then 1 else -1
  let B' : ℤ → ℝ := fun q => if ((n + 1 : ℕ) : ℤ) ∣ q - n then 20 * b' 0 + σ else 20 * b' q
  have hper : ∀ {f : ℤ → ℝ}, (∀ q, f (q + n) = f q) → ∀ q, f q = f (q % n) := fun hf q => by
    conv_lhs => rw [← Int.emod_add_mul_ediv q n]
    exact add_mul_eq hf _ _
  have mem : ∀ q : ℤ, 0 ≤ q % n ∧ q % n < n := fun q =>
    ⟨Int.emod_nonneg q hn'.ne', Int.emod_lt_of_pos q hn'⟩
  have hmod : ∀ q q', ((n + 1 : ℕ) : ℤ) ∣ q % n - q' % n → (n : ℤ) ∣ q - q' := fun q q' hd => by
    have := Int.eq_zero_of_abs_lt_dvd hd
      (abs_lt.2 ⟨by have := mem q; have := mem q'; omega, by have := mem q; have := mem q'; omega⟩)
    exact Int.ModEq.dvd (show q' % n = q % n by omega)
  -- the orders
  have hσ : σ = 1 ∨ σ = -1 := by
    by_cases g : b' 0 < b' n <;> simp [σ, g]
  have hbn : ∀ q, ¬ ((n + 1 : ℕ) : ℤ) ∣ q - n → B' q = 20 * b' q := fun q g => if_neg g
  have hbn' : ∀ q, ((n + 1 : ℕ) : ℤ) ∣ q - n → B' q = 20 * b' 0 + σ ∧ b' q = b' n := fun q g => by
    refine ⟨if_pos g, ?_⟩
    obtain ⟨j, hj⟩ := g
    rw [show q = (n : ℤ) + ((n + 1 : ℕ) : ℤ) * j by omega]
    exact add_mul_eq hC.periodic_snd _ _
  have far : ∀ q, ¬ ((n + 1 : ℕ) : ℤ) ∣ q - n →
      b' q + 1 ≤ b' n ∧ (20 * b' q + 1 ≤ 20 * b' 0 + σ) ∨
        b' n + 1 ≤ b' q ∧ (20 * b' 0 + σ + 1 ≤ 20 * b' q) := by
    intro q g
    have g1 : 1 ≤ |b' q - b' n| := not_lt.1 fun e => g (hC.sep_snd _ _ e)
    obtain ⟨r, r0, r1, hr⟩ : ∃ r : ℤ, 0 ≤ r ∧ r < n ∧ b' q = b' r := by
      have hN : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
      refine ⟨q % (n + 1 : ℕ), Int.emod_nonneg _ hN.ne', ?_, ?_⟩
      · have := Int.emod_lt_of_pos q hN
        have : q % ((n + 1 : ℕ) : ℤ) ≠ n := fun e => g
          (Int.ModEq.dvd (show (n : ℤ) % ((n + 1 : ℕ) : ℤ) = q % ((n + 1 : ℕ) : ℤ) by
            rw [e, Int.emod_eq_of_lt (by omega) (by omega)]))
        omega
      · conv_lhs => rw [← Int.emod_add_mul_ediv q ((n + 1 : ℕ) : ℤ)]
        exact add_mul_eq hC.periodic_snd _ _
    rw [hr] at g1 ⊢
    have g3 : r ≠ 0 → 1 ≤ |b' r - b' 0| := fun e => not_lt.1 fun e' =>
      e (by
        obtain ⟨j, hj⟩ := hC.sep_snd _ _ e'
        have := Int.eq_zero_of_abs_lt_dvd ⟨j, hj⟩ (abs_lt.2 ⟨by omega, by omega⟩)
        omega)
    rcases eq_or_ne r 0 with rfl | hr0
    · by_cases g' : b' 0 < b' n
      · rcases le_abs.1 g1 with e | e
        · linarith
        · exact Or.inl ⟨by linarith, by simp [σ, g']⟩
      · rcases le_abs.1 g1 with e | e
        · exact Or.inr ⟨by linarith, by simp [σ, g']⟩
        · linarith
    · have g2 := h.no_row r (by omega) r1
      rcases le_abs.1 g1 with e | e <;> rcases le_abs.1 (g3 hr0) with e' | e'
      · exact Or.inr ⟨by linarith, by rcases hσ with s | s <;> rw [s] <;> linarith⟩
      · exact absurd (Or.inl ⟨by linarith, by linarith⟩) g2
      · exact absurd (Or.inr ⟨by linarith, by linarith⟩) g2
      · exact Or.inl ⟨by linarith, by rcases hσ with s | s <;> rw [s] <;> linarith⟩
  have ordB : ∀ q q', b' q < b' q' ↔ B' q < B' q' := by
    intro q q'
    by_cases g : ((n + 1 : ℕ) : ℤ) ∣ q - n <;> by_cases g' : ((n + 1 : ℕ) : ℤ) ∣ q' - n
    · rw [(hbn' q g).1, (hbn' q' g').1, (hbn' q g).2, (hbn' q' g').2]
      simp
    · rw [(hbn' q g).1, (hbn' q g).2, hbn q' g']
      rcases far q' g' with ⟨e, e'⟩ | ⟨e, e'⟩ <;> constructor <;> intro <;> linarith
    · rw [(hbn' q' g').1, (hbn' q' g').2, hbn q g]
      rcases far q g with ⟨e, e'⟩ | ⟨e, e'⟩ <;> constructor <;> intro <;> linarith
    · rw [hbn q g, hbn q' g']
      exact (mul_lt_mul_iff_of_pos_left (by norm_num)).symm
  have ordA : ∀ q q', a' q < a' q' ↔ A' q < A' q' := fun q q' =>
    (mul_lt_mul_iff_of_pos_left (by norm_num)).symm
  -- the spread data are corner data
  have pA' : ∀ q, A' (q + (n + 1 : ℕ)) = A' q := fun q => by simp only [A', hC.periodic_fst]
  have pB' : ∀ q, B' (q + (n + 1 : ℕ)) = B' q := fun q => by
    simp only [B', hC.periodic_snd, add_sub_right_comm, dvd_add_self_right]
  have sB' : ∀ q q', |B' q - B' q'| < 1 → ((n + 1 : ℕ) : ℤ) ∣ q - q' := by
    intro q q' hlt
    by_cases g : ((n + 1 : ℕ) : ℤ) ∣ q - n <;> by_cases g' : ((n + 1 : ℕ) : ℤ) ∣ q' - n
    · rw [show q - q' = q - (n : ℤ) - (q' - n) by ring]
      exact dvd_sub g g'
    · rw [(hbn' q g).1, hbn q' g', abs_lt] at hlt
      rcases far q' g' with ⟨e, e'⟩ | ⟨e, e'⟩ <;> linarith
    · rw [(hbn' q' g').1, hbn q g, abs_lt] at hlt
      rcases far q g with ⟨e, e'⟩ | ⟨e, e'⟩ <;> linarith
    · rw [hbn q g, hbn q' g', ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)] at hlt
      exact hC.sep_snd q q' (by linarith [abs_nonneg (b' q - b' q')])
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ r : ℤ, 0 ≤ r → r ≤ n → |a' r| ≤ M ∧ |b' r| ≤ M := by
    refine ⟨∑ r ∈ Finset.Icc (0 : ℤ) n, (|a' r| + |b' r|), fun r r0 r1 => ?_⟩
    have := Finset.single_le_sum (f := fun r => |a' r| + |b' r|) (fun i _ => by positivity)
      (Finset.mem_Icc.2 ⟨r0, r1⟩)
    constructor <;> linarith [abs_nonneg (a' r), abs_nonneg (b' r)]
  have bd : ∀ {f : ℤ → ℝ}, (∀ q, f (q + (n + 1 : ℕ)) = f q) →
      (∀ r : ℤ, 0 ≤ r → r ≤ n → |f r| ≤ 20 * M + 1) → ∀ q, |f q| ≤ 20 * M + 1 := fun hf h' q => by
    rw [← Int.emod_add_mul_ediv q ((n + 1 : ℕ) : ℤ), add_mul_eq hf]
    have hN : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
    have := Int.emod_lt_of_pos q hN
    exact h' _ (Int.emod_nonneg _ hN.ne') (by omega)
  have bA' := bd pA' fun r r0 r1 => by
    rw [show A' r = 20 * a' r from rfl, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
    linarith [(hM r r0 r1).1]
  have bB' := bd pB' fun r r0 r1 => by
    by_cases g : ((n + 1 : ℕ) : ℤ) ∣ r - n
    · rw [(hbn' r g).1]
      have := abs_le.1 (hM 0 le_rfl (by omega)).2
      rcases hσ with s | s <;> rw [s, abs_le] <;> constructor <;> linarith
    · rw [hbn r g, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
      linarith [(hM r r0 r1).2]
  have bA : ∀ q, |A q| ≤ 20 * M + 1 := fun q => by
    rw [show A q = 20 * a' (q % n) from rfl, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
    linarith [(hM _ (mem q).1 (mem q).2.le).1]
  have bB : ∀ q, |B q| ≤ 20 * M + 1 := fun q => by
    rw [show B q = 20 * b' (q % n) from rfl, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
    linarith [(hM _ (mem q).1 (mem q).2.le).2]
  have step : ∀ {f : ℤ → ℝ} {N : ℤ}, 2 ≤ N → (∀ q q', |f q - f q'| < 1 → N ∣ q - q') →
      (∀ q, |f q| ≤ 20 * M + 1) → ∀ q, 1 ≤ |f (q + 1) - f q| ∧
        |f (q + 1) - f q| ≤ 40 * M + 2 := by
    intro f N hN hs hb q
    refine ⟨not_lt.1 fun e => ?_, by linarith [abs_sub (f (q + 1)) (f q), hb q, hb (q + 1)]⟩
    have := Int.le_of_dvd one_pos (show N ∣ 1 by simpa using hs _ _ e)
    omega
  have sA' : ∀ q q', |A' q - A' q'| < 1 → ((n + 1 : ℕ) : ℤ) ∣ q - q' := fun q q' hlt => by
    rw [show A' q = 20 * a' q from rfl, show A' q' = 20 * a' q' from rfl, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 20)] at hlt
    exact hC.sep_fst q q' (by linarith [abs_nonneg (a' q - a' q')])
  have spread : IsSpread n A B := by
    refine ⟨fun q => by simp [A], fun q => by simp [B], fun q q' hlt => ?_, fun q q' hlt => ?_, h2⟩
    · refine hmod q q' (hC.sep_fst _ _ ?_)
      simp only [A, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)] at hlt
      linarith [abs_nonneg (a' (q % n) - a' (q' % n))]
    · refine hmod q q' (hC.sep_snd _ _ ?_)
      simp only [B, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)] at hlt
      linarith [abs_nonneg (b' (q % n) - b' (q' % n))]
  have cOld : IsCorners n (40 * M + 2) A B :=
    ⟨spread.periodic_fst, spread.periodic_snd,
      step (by omega) (fun q q' e => spread.fst q q' (by linarith)) bA,
      step (by omega) (fun q q' e => spread.snd q q' (by linarith)) bB,
      fun q q' e => spread.fst q q' (by linarith), fun q q' e => spread.snd q q' (by linarith)⟩
  have cNew : IsCorners (n + 1) (40 * M + 2) A' B' :=
    ⟨pA', pB', step (by omega) sA' bA', step (by omega) sB' bB', sA', sB'⟩
  have ordA₀ : ∀ q q', a q < a q' ↔ A q < A q' := fun q q' => by
    rw [hper ho.periodic_fst q, hper ho.periodic_fst q',
      ha _ _ (mem q).1 (mem q).2 (mem q').1 (mem q').2]
    exact (mul_lt_mul_iff_of_pos_left (by norm_num)).symm
  have ordB₀ : ∀ q q', b q < b q' ↔ B q < B q' := fun q q' => by
    rw [hper ho.periodic_snd q, hper ho.periodic_snd q',
      hb _ _ (mem q).1 (mem q).2 (mem q').1 (mem q').2]
    exact (mul_lt_mul_iff_of_pos_left (by norm_num)).symm
  -- the spread data have the step
  have hdvd : ∀ q : ℤ, 0 ≤ q → q < n → ¬ ((n + 1 : ℕ) : ℤ) ∣ q - n := fun q q0 q1 hd => by
    have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  have eA : ∀ q : ℤ, 0 ≤ q → q < n → A q = A' q := fun q q0 q1 => by
    simp only [A, A', Int.emod_eq_of_lt q0 q1]
  have eB0 : B 0 = 20 * b' 0 := by simp [B]
  have hS : IsStepData n (40 * M + 2) A B A' B' := by
    refine ⟨spread, isLoose_of_isCorners cOld, isLoose_of_isCorners cNew,
      fun q q0 q1 => (eA q q0 q1).symm, fun q q0 q1 => ?_, ?_, ?_, ?_⟩
    · rw [hbn q (hdvd q (by omega) q1)]
      simp only [B, Int.emod_eq_of_lt (show 0 ≤ q by omega) q1]
    · rw [show A n = A' 0 by simp [A, A'], eA _ (by omega) (by omega)]
      simpa only [A', Strictly, mul_lt_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 20)]
        using h.between
    · rw [hbn 0 (hdvd 0 le_rfl (by omega)), eB0, sub_self, abs_zero]
      norm_num
    · rw [(hbn' n (by simp)).1, eB0, add_sub_cancel_left]
      rcases hσ with s | s <;> rw [s] <;> norm_num
  obtain ⟨E, hE⟩ := exists_isPicture (isLoose_of_isCorners cOld) (hl.of_sameOrder ordA₀ ordB₀) hn
  obtain ⟨E', hE'⟩ := exists_isPicture (isLoose_of_isCorners cNew) (hl'.of_sameOrder ordA ordB)
    (Nat.succ_pos n)
  exact (planeIsotopic_of_same_order ho cOld ordA₀ ordB₀ hD hE).trans
    ((planeIsotopic_of_step hS hE hE' hlev hlast).trans
      (planeIsotopic_of_same_order hC cNew ordA ordB hD' hE').symm)

end IsJog

end LowDimensionalTopology.GridPicture
