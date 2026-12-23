/-
Closed rectilinear walks and their straight parts.
-/
import Canon.Lemmas.LowDimensionalTopology.Drawing.RectPath
import Mathlib.Data.Finset.Sort
import Mathlib.Order.SuccPred.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring

/-!
# Closed rectilinear walks

A closed walk passes through periodic points with marked corners, turning at every corner and at no
other point.  Between two corners it runs monotonically along a line, and vertical and horizontal
parts alternate.

## Main definitions and results

* `LowDimensionalTopology.IsWalk`, `LowDimensionalTopology.Towards`: closed walks, steps in a direction.
* `LowDimensionalTopology.IsWalk.exists_turns`: the corners numbered, the even parts vertical.
* `LowDimensionalTopology.IsWalk.coord_of_part`: the points of one part.
-/

noncomputable section

namespace LowDimensionalTopology

/-- The point `Q` lies beyond `P` in the direction `r`. -/
def Towards (r : ZMod 4) (P Q : ℝ × ℝ) : Prop := ∃ t : ℝ, 0 < t ∧ Q = P + t • dirVec r

/-- The coordinates of a point in a direction. -/
theorem towards_iff {r : ZMod 4} {P Q : ℝ × ℝ} : Towards r P Q ↔
    r = 0 ∧ Q.1 = P.1 ∧ P.2 < Q.2 ∨ r = 1 ∧ Q.2 = P.2 ∧ Q.1 < P.1 ∨
      r = 2 ∧ Q.1 = P.1 ∧ Q.2 < P.2 ∨ r = 3 ∧ Q.2 = P.2 ∧ P.1 < Q.1 := by
  obtain ⟨x, y⟩ := P
  obtain ⟨x', y'⟩ := Q
  have hr : ∀ r : ZMod 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by decide
  simp only [Towards, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  rcases hr r with rfl | rfl | rfl | rfl <;>
    simp +decide only [dirVec, if_true, if_false, true_and, false_and, or_false, false_or,
      mul_one, mul_zero, add_zero, mul_neg] <;>
    constructor
  all_goals first
    | rintro ⟨t, ht, h1, h2⟩; exact ⟨by linarith, by linarith⟩
    | rintro ⟨h1, h2⟩; first
        | exact ⟨y' - y, by linarith, h1, by linarith⟩
        | exact ⟨x - x', by linarith, by linarith, h1⟩
        | exact ⟨y - y', by linarith, h1, by linarith⟩
        | exact ⟨x' - x, by linarith, by linarith, h1⟩

/-- Steps in one direction add up. -/
theorem Towards.trans {r : ZMod 4} {P Q R : ℝ × ℝ} (h : Towards r P Q) (h' : Towards r Q R) :
    Towards r P R := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨t', ht', rfl⟩ := h'
  exact ⟨t + t', by linarith, by rw [add_smul, add_assoc]⟩

/-- The direction of a step is unique. -/
theorem Towards.unique {r r' : ZMod 4} {P Q : ℝ × ℝ} (h : Towards r P Q) (h' : Towards r' P Q) :
    r = r' := by
  rw [towards_iff] at h h'
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
    rcases h' with ⟨rfl, g1, g2⟩ | ⟨rfl, g1, g2⟩ | ⟨rfl, g1, g2⟩ | ⟨rfl, g1, g2⟩ <;>
      first | rfl | linarith

/-- A step is vertical exactly in the directions north and south. -/
theorem Towards.fst_eq_iff {r : ZMod 4} {P Q : ℝ × ℝ} (h : Towards r P Q) :
    P.1 = Q.1 ↔ r = 0 ∨ r = 2 := by
  rw [towards_iff] at h
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
    simp +decide [h1] <;> intro e <;> linarith

/-- An axis step has a direction. -/
theorem Axis.exists_towards {P Q : ℝ × ℝ} (h : Axis P Q) : ∃ r, Towards r P Q := by
  simp only [towards_iff]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases h2.lt_or_gt with g | g
    · exact ⟨0, Or.inl ⟨rfl, h1.symm, g⟩⟩
    · exact ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, h1.symm, g⟩))⟩
  · rcases h1.lt_or_gt with g | g
    · exact ⟨3, Or.inr (Or.inr (Or.inr ⟨rfl, h2.symm, g⟩))⟩
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, h2.symm, g⟩)⟩

/-- The periodic points `Z` form a closed rectilinear walk with the corners `C`. -/
structure IsWalk (N : ℕ) (Z : ℤ → ℝ × ℝ) (C : ℤ → Prop) : Prop where
  /-- The period is positive. -/
  pos : 0 < N
  /-- The points are periodic. -/
  periodic : ∀ k, Z (k + N) = Z k
  /-- The corners are periodic. -/
  periodic_corner : ∀ k, C (k + N) ↔ C k
  /-- Every step is parallel to an axis. -/
  axis : ∀ k, Axis (Z k) (Z (k + 1))
  /-- The walk turns at the corners. -/
  turn : ∀ k, C (k + 1) → ((Z k).1 = (Z (k + 1)).1 ↔ (Z (k + 1)).1 ≠ (Z (k + 2)).1)
  /-- The walk runs straight on elsewhere. -/
  straight : ∀ k, ¬ C (k + 1) → ∃ r, Towards r (Z k) (Z (k + 1)) ∧ Towards r (Z (k + 1)) (Z (k + 2))

namespace IsWalk

variable {N : ℕ} {Z : ℤ → ℝ × ℝ} {C : ℤ → Prop} {n : ℕ} {j : ℤ → ℤ}

/-- Between two corners the walk keeps its direction. -/
theorem exists_towards_between (h : IsWalk N Z C) {k₀ k₁ : ℤ}
    (hno : ∀ k, k₀ < k → k < k₁ → ¬ C k) :
    ∃ r, ∀ k k', k₀ ≤ k → k < k' → k' ≤ k₁ → Towards r (Z k) (Z k') := by
  obtain ⟨r, hr⟩ := (h.axis k₀).exists_towards
  have hstep : ∀ k, k₀ ≤ k → k + 1 ≤ k₁ → Towards r (Z k) (Z (k + 1)) := by
    intro k hk
    induction k, hk using Int.leInduction with
    | base => exact fun _ => hr
    | succ k hk ih =>
      intro hk1
      obtain ⟨r', g, g'⟩ := h.straight k (hno _ (by omega) (by omega))
      rw [(ih (by omega)).unique g, add_assoc]
      exact g'
  refine ⟨r, fun k k' hk hkk hk' => ?_⟩
  have aux : ∀ k', k + 1 ≤ k' → k' ≤ k₁ → Towards r (Z k) (Z k') := by
    intro k' hkk
    induction k', hkk using Int.leInduction with
    | base => exact hstep k hk
    | succ l hl ih => exact fun hl1 => (ih (by omega)).trans (hstep l (by omega) hl1)
  exact aux k' (by omega) hk'

/-- A closed walk has a corner. -/
theorem exists_corner (h : IsWalk N Z C) : ∃ k, C k := by
  by_contra! hno
  obtain ⟨r, hr⟩ := h.exists_towards_between (k₀ := 0) (k₁ := N) fun k _ _ => hno k
  have g := hr 0 N le_rfl (Int.natCast_pos.2 h.pos) le_rfl
  rw [← zero_add (N : ℤ), h.periodic, towards_iff] at g
  rcases g with ⟨-, -, g⟩ | ⟨-, -, g⟩ | ⟨-, -, g⟩ | ⟨-, -, g⟩ <;> exact lt_irrefl _ g

open Classical in
/-- The corners, numbered in their order. -/
private theorem exists_enum (h : IsWalk N Z C) :
    ∃ (M : ℕ) (j : ℤ → ℤ), 0 < M ∧ M = ((Finset.range N).filter fun k : ℕ => C (k : ℤ)).card ∧
      StrictMono j ∧ (∀ i, j (i + M) = j i + N) ∧ ∀ k, C k ↔ ∃ i, j i = k := by
  set S := (Finset.range N).filter fun k : ℕ => C (k : ℤ) with hS
  have hN : (0 : ℤ) < N := Int.natCast_pos.2 h.pos
  have hper : ∀ (k l : ℤ), C (k + N * l) ↔ C k := by
    intro k l
    induction l using Int.induction_on generalizing k with
    | zero => simp
    | succ m ih => rw [mul_add, mul_one, ← add_assoc, h.periodic_corner, ih]
    | pred m ih =>
      rw [← h.periodic_corner, show k + N * (-(m : ℤ) - 1) + N = k + N * -(m : ℤ) by ring, ih]
  have hmem : ∀ k, C k → (k % N).toNat ∈ S := by
    intro k hk
    have h1 := Int.emod_nonneg k hN.ne'
    have h2 := Int.emod_lt_of_pos k hN
    rw [hS, Finset.mem_filter, Finset.mem_range, Int.toNat_of_nonneg h1]
    refine ⟨by omega, ?_⟩
    rwa [← hper _ (k / N), Int.emod_add_mul_ediv]
  have hM : 0 < S.card := Finset.card_pos.2
    (h.exists_corner.elim fun k hk => ⟨_, hmem k hk⟩)
  have hM' : (0 : ℤ) < S.card := Int.natCast_pos.2 hM
  let e := S.orderEmbOfFin rfl
  let res : ℤ → Fin S.card := fun i => ⟨(i % S.card).toNat, by
    have := Int.emod_nonneg i hM'.ne'
    have := Int.emod_lt_of_pos i hM'
    omega⟩
  let j : ℤ → ℤ := fun i => N * (i / S.card) + (e (res i) : ℕ)
  have hj : ∀ (i l : ℤ), 0 ≤ i → i < S.card → j (i + S.card * l) = N * l + (e (res i) : ℕ) := by
    intro i l h0 h1
    have e1 : (i + S.card * l) / S.card = l := by
      rw [Int.add_mul_ediv_left _ _ hM'.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]
    have e2 : res (i + S.card * l) = res i := by
      simp only [res, Int.add_mul_emod_self_left]
    simp only [j, e1, e2]
  have he : ∀ x, (e x : ℕ) < N := fun x =>
    Finset.mem_range.1 (Finset.mem_filter.1 (S.orderEmbOfFin_mem rfl x)).1
  refine ⟨S.card, j, hM, rfl, strictMono_int_of_lt_succ fun i => ?_, fun i => ?_, fun k => ?_⟩
  · have h1 := Int.emod_add_mul_ediv i S.card
    have h0 := Int.emod_nonneg i hM'.ne'
    have h2 := Int.emod_lt_of_pos i hM'
    rcases lt_or_eq_of_le (show i % S.card + 1 ≤ S.card by omega) with g | g
    · rw [← h1, hj _ _ h0 h2, add_right_comm, hj _ _ (by omega) g]
      have : res (i % S.card) < res (i % S.card + 1) := by
        simp only [res, Fin.lt_def, Int.emod_eq_of_lt h0 h2,
          Int.emod_eq_of_lt (show 0 ≤ i % S.card + 1 by omega) g]
        omega
      have := e.strictMono this
      omega
    · have e1 : i + 1 = 0 + S.card * (i / S.card + 1) := by rw [mul_add]; omega
      rw [e1, hj 0 _ le_rfl hM', ← h1, hj _ _ h0 h2, h1, mul_add, mul_one]
      have := he (res (i % S.card))
      omega
  · simp only [j, res, Int.add_emod_right,
      show (i + (S.card : ℤ)) / S.card = i / S.card + 1 from
        Int.add_ediv_of_dvd_right dvd_rfl |>.trans
        (by rw [Int.ediv_self hM'.ne'])]
    ring
  · constructor
    · intro hk
      obtain ⟨x, hx⟩ : (k % N).toNat ∈ Set.range e := by
        rw [S.range_orderEmbOfFin rfl]; exact hmem k hk
      refine ⟨(x.val : ℤ) + S.card * (k / N), ?_⟩
      rw [hj _ _ (Int.natCast_nonneg _) (Int.ofNat_lt.2 x.isLt)]
      have hr : res (x.val : ℤ) = x := Fin.ext (by
        simp [res, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 x.isLt)])
      rw [hr, hx, Int.toNat_of_nonneg (Int.emod_nonneg k hN.ne'), add_comm,
        Int.emod_add_mul_ediv]
    · rintro ⟨i, rfl⟩
      have hC := (Finset.mem_filter.1 (S.orderEmbOfFin_mem rfl (res i))).2
      show C (N * (i / S.card) + (e (res i) : ℕ))
      rw [add_comm, hper]
      exact hC

open Classical in
/-- **The corners in their order.**  The corners are numbered so that the parts after the even ones
are vertical and those after the odd ones horizontal. -/
theorem exists_turns (h : IsWalk N Z C) :
    ∃ (n : ℕ) (j : ℤ → ℤ), 0 < n ∧ 2 * n = ((Finset.range N).filter fun k : ℕ => C (k : ℤ)).card ∧
      StrictMono j ∧ (∀ i, j (i + 2 * n) = j i + N) ∧ (∀ k, C k ↔ ∃ i, j i = k) ∧
      ∀ i, (Z (j i)).1 = (Z (j i + 1)).1 ↔ Even i := by
  obtain ⟨M, j, hM, hcard, hmono, hper, hC⟩ := h.exists_enum
  -- the parts alternate
  have halt : ∀ i, (Z (j (i + 1))).1 = (Z (j (i + 1) + 1)).1 ↔ ¬ (Z (j i)).1 = (Z (j i + 1)).1 := by
    intro i
    have hlt := hmono (show i < i + 1 by omega)
    obtain ⟨r, hr⟩ := h.exists_towards_between (k₀ := j i) (k₁ := j (i + 1)) fun k h1 h2 hk => by
      obtain ⟨l, rfl⟩ := (hC k).1 hk
      have := hmono.lt_iff_lt.1 h1
      have := hmono.lt_iff_lt.1 h2
      omega
    have e := (hr (j (i + 1) - 1) (j (i + 1)) (by omega) (by omega) le_rfl).fst_eq_iff.trans
      (hr (j i) (j i + 1) le_rfl (by omega) (by omega)).fst_eq_iff.symm
    have ht := h.turn (j (i + 1) - 1) (by rw [sub_add_cancel]; exact (hC _).2 ⟨_, rfl⟩)
    rw [sub_add_cancel, show j (i + 1) - 1 + 2 = j (i + 1) + 1 by ring] at ht
    tauto
  obtain ⟨s, hs⟩ : ∃ s : ℤ, (Z (j s)).1 = (Z (j s + 1)).1 := by
    by_cases h0 : (Z (j 0)).1 = (Z (j 0 + 1)).1
    · exact ⟨0, h0⟩
    · exact ⟨1, by simpa using (halt 0).2 h0⟩
  have hpar : ∀ i, (Z (j (i + s))).1 = (Z (j (i + s) + 1)).1 ↔ Even i := by
    intro i
    induction i using Int.induction_on with
    | zero => simpa using hs
    | succ k ih => rw [add_right_comm, halt, ih, Int.even_add_one]
    | pred k ih =>
      have e := halt (-(k : ℤ) - 1 + s)
      rw [show -(k : ℤ) - 1 + s + 1 = -(k : ℤ) + s by ring, ih] at e
      rw [Int.even_sub]
      simp only [Int.not_even_one, iff_false]
      tauto
  have hper2 : ∀ i, (Z (j (i + M))).1 = (Z (j (i + M) + 1)).1 ↔
      (Z (j i)).1 = (Z (j i + 1)).1 := fun i => by
    rw [hper, h.periodic, add_right_comm, h.periodic]
  obtain ⟨n, rfl⟩ : Even M := by
    have e := hper2 (0 + s)
    rw [hpar, add_right_comm, hpar, zero_add, Int.even_coe_nat] at e
    simpa using e
  refine ⟨n, fun i => j (i + s), by omega, by omega, fun a b hab => hmono (by omega), fun i => ?_,
    fun k => (hC k).trans ⟨fun ⟨i, hi⟩ =>
      ⟨i - s, by show j (i - s + s) = k; rw [sub_add_cancel]; exact hi⟩,
      fun ⟨i, hi⟩ => ⟨_, hi⟩⟩, hpar⟩
  have := hper (i + s)
  push_cast at this
  rw [← this]
  ring_nf

/-- **The points of a part.**  The points of a vertical part share the abscissa of its ends and
follow their order; likewise for horizontal parts. -/
theorem coord_of_part (h : IsWalk N Z C) (hmono : StrictMono j) (hC : ∀ k, C k ↔ ∃ i, j i = k)
    (hpar : ∀ i, (Z (j i)).1 = (Z (j i + 1)).1 ↔ Even i) {i k k' : ℤ} (hk : j i ≤ k)
    (hkk : k < k') (hk' : k' ≤ j (i + 1)) :
    (Even i → (Z k).1 = (Z (j i)).1 ∧ (Z k').1 = (Z (j i)).1 ∧
        0 < ((Z (j (i + 1))).2 - (Z (j i)).2) * ((Z k').2 - (Z k).2)) ∧
      (¬ Even i → (Z k).2 = (Z (j i)).2 ∧ (Z k').2 = (Z (j i)).2 ∧
        0 < ((Z (j (i + 1))).1 - (Z (j i)).1) * ((Z k').1 - (Z k).1)) := by
  have hlt := hmono (show i < i + 1 by omega)
  obtain ⟨r, hr⟩ := h.exists_towards_between (k₀ := j i) (k₁ := j (i + 1)) fun k h1 h2 hk => by
    obtain ⟨l, rfl⟩ := (hC k).1 hk
    have := hmono.lt_iff_lt.1 h1
    have := hmono.lt_iff_lt.1 h2
    omega
  have hv := (hr (j i) (j i + 1) le_rfl (by omega) (by omega)).fst_eq_iff
  rw [hpar i] at hv
  have g2 := towards_iff.1 (hr k k' hk hkk hk')
  have g3 := towards_iff.1 (hr (j i) (j (i + 1)) le_rfl hlt le_rfl)
  have g1 : k = j i ∨ Towards r (Z (j i)) (Z k) := by
    rcases hk.eq_or_lt with e | e
    · exact Or.inl e.symm
    · exact Or.inr (hr _ _ le_rfl e (by omega))
  simp only [towards_iff] at g1
  constructor <;> intro hi <;>
    rcases g2 with ⟨rfl, a1, a2⟩ | ⟨rfl, a1, a2⟩ | ⟨rfl, a1, a2⟩ | ⟨rfl, a1, a2⟩
  all_goals simp +decide [hi] at hv
  all_goals simp +decide at g1 g3
  all_goals
    rcases g1 with rfl | ⟨b1, b2⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> first | linarith | nlinarith

end IsWalk

end LowDimensionalTopology
