/-
The corner coordinates of a closed walk on a board.
-/
import Canon.Lemmas.LowDimensionalTopology.Drawing.Board
import Canon.Lemmas.LowDimensionalTopology.Drawing.Walk
import Canon.Lemmas.Grid.RoundedPair

/-!
# Corner coordinates of a walk

The abscissas of the vertical parts and the ordinates of the horizontal parts of a walk are periodic
sequences.  If the corners form a board, these sequences take different values in a period and
segments cross only at crossing points of the board.

## Main definitions and results

* `LowDimensionalTopology.turnX`, `LowDimensionalTopology.turnY`: the two sequences.
* `LowDimensionalTopology.IsWalk.exists_cornerData`: the corners numbered, with the facts from the board.
* `LowDimensionalTopology.IsWalk.strictly_of_part`: a point inside a part.
-/

open Grid.RoundStair

noncomputable section

namespace LowDimensionalTopology

/-- The abscissa of the `q`-th vertical part. -/
def turnX (Z : ℤ → ℝ × ℝ) (j : ℤ → ℤ) (q : ℤ) : ℝ := (Z (j (2 * q))).1

/-- The ordinate at the start of the `q`-th vertical part. -/
def turnY (Z : ℤ → ℝ × ℝ) (j : ℤ → ℤ) (q : ℤ) : ℝ := (Z (j (2 * q))).2

variable {N n : ℕ} {Z : ℤ → ℝ × ℝ} {C : ℤ → Prop} {j : ℤ → ℤ}

/-- The corners numbered, with the even parts vertical. -/
structure IsTurns (N n : ℕ) (Z : ℤ → ℝ × ℝ) (C : ℤ → Prop) (j : ℤ → ℤ) : Prop where
  /-- The points form a walk. -/
  walk : IsWalk N Z C
  /-- The numbering is increasing. -/
  strictMono : StrictMono j
  /-- A period has `2 n` corners. -/
  periodic : ∀ i, j (i + 2 * n) = j i + N
  /-- The numbers exhaust the corners. -/
  corner_iff : ∀ k, C k ↔ ∃ i, j i = k
  /-- The even parts are vertical. -/
  parity : ∀ i, (Z (j i)).1 = (Z (j i + 1)).1 ↔ Even i

namespace IsTurns

/-- Every point lies in a part. -/
theorem exists_part (h : IsTurns N n Z C j) (k : ℤ) : ∃ i, j i ≤ k ∧ k < j (i + 1) := by
  have hle : ∀ i : ℤ, i ≤ 0 → j i ≤ j 0 + i := by
    intro i hi
    induction i, hi using Int.leInductionDown with
    | base => simp
    | pred i hi ih => have := h.strictMono (show i - 1 < i by omega); omega
  have hge : ∀ i : ℤ, 0 ≤ i → j 0 + i ≤ j i := by
    intro i hi
    induction i, hi using Int.leInduction with
    | base => simp
    | succ i hi ih => have := h.strictMono (show i < i + 1 by omega); omega
  obtain ⟨i, hi, hmax⟩ := Int.exists_greatest_of_bdd (P := fun i => j i ≤ k)
    ⟨max 0 (k - j 0), fun i hi => by
      rcases le_total i 0 with g | g
      · exact g.trans (le_max_left _ _)
      · exact le_trans (by have := hge i g; omega) (le_max_right _ _)⟩
    ⟨min 0 (k - j 0), le_trans (hle _ (min_le_left _ _)) (by omega)⟩
  exact ⟨i, hi, not_le.1 fun g => by have := hmax (i + 1) g; omega⟩

/-- The ends of the vertical part `q`. -/
theorem turn_odd (h : IsTurns N n Z C j) (q : ℤ) :
    (Z (j (2 * q + 1))).1 = turnX Z j q ∧ (Z (j (2 * q + 1))).2 = turnY Z j (q + 1) := by
  have h1 := h.walk.coord_of_part h.strictMono h.corner_iff h.parity (i := 2 * q) le_rfl
    (h.strictMono (by omega)) le_rfl
  have h2 := h.walk.coord_of_part h.strictMono h.corner_iff h.parity (i := 2 * q + 1) le_rfl
    (h.strictMono (by omega)) le_rfl
  obtain ⟨-, e1, -⟩ := h1.1 (even_two_mul q)
  obtain ⟨-, e2, -⟩ := h2.2 (by simp [parity_simps])
  refine ⟨e1, ?_⟩
  rw [turnY, ← e2]
  congr 3
  ring

/-- The coordinates of consecutive parts differ. -/
theorem turn_ne (h : IsTurns N n Z C j) (q : ℤ) :
    turnX Z j (q + 1) ≠ turnX Z j q ∧ turnY Z j (q + 1) ≠ turnY Z j q := by
  have h1 := (h.walk.coord_of_part h.strictMono h.corner_iff h.parity (i := 2 * q) le_rfl
    (h.strictMono (by omega)) le_rfl).1 (even_two_mul q)
  have h2 := (h.walk.coord_of_part h.strictMono h.corner_iff h.parity (i := 2 * q + 1) le_rfl
    (h.strictMono (by omega)) le_rfl).2 (by simp [parity_simps])
  obtain ⟨e1, e2⟩ := h.turn_odd q
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have h3 := h2.2.2
    rw [e1, show 2 * q + 1 + 1 = 2 * (q + 1) by ring,
      show (Z (j (2 * (q + 1)))).1 = turnX Z j (q + 1) from rfl, e, sub_self, zero_mul] at h3
    exact lt_irrefl _ h3
  · have h3 := h1.2.2
    rw [e2, show (Z (j (2 * q))).2 = turnY Z j q from rfl, e, sub_self, zero_mul] at h3
    exact lt_irrefl _ h3

/-- A point inside a part lies strictly between its ends and follows the order of the part. -/
theorem strictly_of_part (h : IsTurns N n Z C j) {k : ℤ} (q : ℤ) :
    (j (2 * q) < k → k < j (2 * q + 1) →
      (Z k).1 = turnX Z j q ∧ Strictly (Z k).2 (turnY Z j q) (turnY Z j (q + 1)) ∧
        ∀ k', k < k' → k' ≤ j (2 * q + 1) →
          0 < (turnY Z j (q + 1) - turnY Z j q) * ((Z k').2 - (Z k).2)) ∧
      (j (2 * q + 1) < k → k < j (2 * q + 2) →
      (Z k).2 = turnY Z j (q + 1) ∧ Strictly (Z k).1 (turnX Z j q) (turnX Z j (q + 1)) ∧
        ∀ k', k < k' → k' ≤ j (2 * q + 2) →
          0 < (turnX Z j (q + 1) - turnX Z j q) * ((Z k').1 - (Z k).1)) := by
  obtain ⟨e1, e2⟩ := h.turn_odd q
  constructor <;> intro hl hr
  · have key : ∀ a b, j (2 * q) ≤ a → a < b → b ≤ j (2 * q + 1) →
        (Z a).1 = turnX Z j q ∧ 0 < (turnY Z j (q + 1) - turnY Z j q) * ((Z b).2 - (Z a).2) := by
      intro a b ha hab hb
      obtain ⟨g1, -, g2⟩ := (h.walk.coord_of_part h.strictMono h.corner_iff h.parity
        (i := 2 * q) ha hab hb).1 (even_two_mul q)
      rw [e2] at g2
      exact ⟨g1, g2⟩
    obtain ⟨g1, g2⟩ := key k _ hl.le hr le_rfl
    obtain ⟨-, g3⟩ := key _ k le_rfl hl hr.le
    refine ⟨g1, ?_, fun k' hk hk' => (key k k' hl.le hk hk').2⟩
    rw [e2] at g2
    change 0 < (_ - (Z (j (2 * q))).2) * ((Z k).2 - (Z (j (2 * q))).2) at g3
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos g3 with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inl ⟨by unfold turnY; linarith, by
        have := (pos_and_pos_or_neg_and_neg_of_mul_pos g2).resolve_right fun g => by
          unfold turnY at g a1; linarith [g.1]
        linarith [this.2]⟩
    · exact Or.inr ⟨by
        have := (pos_and_pos_or_neg_and_neg_of_mul_pos g2).resolve_left fun g => by
          unfold turnY at g a1; linarith [g.1]
        linarith [this.2], by unfold turnY; linarith⟩
  · have e : 2 * q + 1 + 1 = 2 * q + 2 := by ring
    have ex : (Z (j (2 * q + 2))).1 = turnX Z j (q + 1) := by rw [turnX, mul_add, mul_one]
    have key : ∀ a b, j (2 * q + 1) ≤ a → a < b → b ≤ j (2 * q + 2) →
        (Z a).2 = turnY Z j (q + 1) ∧
          0 < (turnX Z j (q + 1) - turnX Z j q) * ((Z b).1 - (Z a).1) := by
      intro a b ha hab hb
      obtain ⟨g1, -, g2⟩ := (h.walk.coord_of_part h.strictMono h.corner_iff h.parity
        (i := 2 * q + 1) ha hab (e ▸ hb)).2 (by simp [parity_simps])
      rw [e1, e, ex] at g2
      exact ⟨g1.trans e2, g2⟩
    obtain ⟨g1, g2⟩ := key k _ hl.le hr le_rfl
    obtain ⟨-, g3⟩ := key _ k le_rfl hl hr.le
    refine ⟨g1, ?_, fun k' hk hk' => (key k k' hl.le hk hk').2⟩
    rw [ex] at g2
    rw [e1] at g3
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos g3 with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inl ⟨by linarith, by
        have := (pos_and_pos_or_neg_and_neg_of_mul_pos g2).resolve_right fun g => by
          linarith [g.1]
        linarith [this.2]⟩
    · exact Or.inr ⟨by
        have := (pos_and_pos_or_neg_and_neg_of_mul_pos g2).resolve_left fun g => by
          linarith [g.1]
        linarith [this.2], by linarith⟩

/-- The part through a point that is no corner is vertical exactly when the walk runs north or
south there. -/
theorem exists_part_of_towards (h : IsTurns N n Z C j) {k : ℤ} (hk : ¬ C k) {r : ZMod 4}
    (hr : Towards r (Z k) (Z (k + 1))) :
    (r = 0 ∨ r = 2) ∧ (∃ q, j (2 * q) < k ∧ k < j (2 * q + 1)) ∨
      ¬ (r = 0 ∨ r = 2) ∧ ∃ p, j (2 * p + 1) < k ∧ k < j (2 * p + 2) := by
  obtain ⟨i, h1, h2⟩ := h.exists_part k
  have h1' : j i < k := h1.lt_of_ne fun e => hk ((h.corner_iff k).2 ⟨i, e⟩)
  obtain ⟨hv, hh⟩ :=
    h.walk.coord_of_part h.strictMono h.corner_iff h.parity h1 (by omega : k < k + 1) (by omega)
  rcases Int.even_or_odd' i with ⟨q, rfl | rfl⟩
  · obtain ⟨a, b, -⟩ := hv (even_two_mul q)
    exact Or.inl ⟨hr.fst_eq_iff.1 (a.trans b.symm), q, h1', h2⟩
  · obtain ⟨-, -, g⟩ := hh (by simp [parity_simps])
    refine Or.inr ⟨fun hr0 => ?_, q, h1', by rwa [add_assoc] at h2⟩
    rw [hr.fst_eq_iff.2 hr0, sub_self, mul_zero] at g
    exact lt_irrefl _ g

/-- The two sequences are periodic. -/
theorem turn_periodic (h : IsTurns N n Z C j) (q : ℤ) :
    turnX Z j (q + n) = turnX Z j q ∧ turnY Z j (q + n) = turnY Z j q := by
  simp [turnX, turnY, mul_add, h.periodic, h.walk.periodic]

end IsTurns

/-- **The corner coordinates of a walk on a board.** -/
theorem IsWalk.exists_cornerData (h : IsWalk N Z C) [DecidablePred C] {pts : Multiset (ℝ × ℝ)}
    {H : ℝ} {X : Set (ℝ × ℝ)} (hboard : IsBoard pts ∅ H X)
    (hpts : ((Finset.range N).filter fun k : ℕ => C (k : ℤ)).val.map (fun k : ℕ => Z (k : ℤ)) =
      pts) :
    ∃ (n : ℕ) (j : ℤ → ℤ), 2 ≤ n ∧ 2 * n = Multiset.card pts ∧ IsTurns N n Z C j ∧
      (∀ i, Z (j i) ∈ pts) ∧
      (∀ q q', turnX Z j q = turnX Z j q' → (n : ℤ) ∣ q - q') ∧
      (∀ q q', turnY Z j q = turnY Z j q' → (n : ℤ) ∣ q - q') ∧
      ∀ q p, Crosses (turnX Z j) (turnY Z j) q p → (turnX Z j q, turnY Z j (p + 1)) ∈ X := by
  obtain ⟨n, j, hn, hcard, hmono, hper, hC, hpar⟩ := h.exists_turns
  have hT : IsTurns N n Z C j := ⟨h, hmono, hper, hC, hpar⟩
  have hNz : (0 : ℤ) < N := Int.natCast_pos.2 h.pos
  have hZper : ∀ k l : ℤ, Z (k + N * l) = Z k := by
    intro k l
    induction l using Int.induction_on generalizing k with
    | zero => simp
    | succ m ih => rw [mul_add, mul_one, ← add_assoc, h.periodic, ih]
    | pred m ih =>
      rw [← h.periodic, show k + N * (-(m : ℤ) - 1) + N = k + N * -(m : ℤ) by ring, ih]
  let res : ℤ → ℕ := fun i => (j i % N).toNat
  have hperl : ∀ i l : ℤ, j (i + 2 * n * l) = j i + N * l := by
    intro i l
    induction l using Int.induction_on generalizing i with
    | zero => simp
    | succ m ih => rw [mul_add, mul_one, ← add_assoc, hper, ih]; ring
    | pred m ih =>
      have e := hper (i + 2 * n * (-(m : ℤ) - 1))
      rw [show i + 2 * (n : ℤ) * (-(m : ℤ) - 1) + 2 * n = i + 2 * n * -(m : ℤ) by ring, ih] at e
      linarith
  have hres : ∀ i, res i ∈ (Finset.range N).filter (fun k : ℕ => C (k : ℤ)) ∧
      Z (res i : ℕ) = Z (j i) := by
    intro i
    have e : ((res i : ℕ) : ℤ) = j (i - 2 * n * (j i / N)) := by
      simp only [res]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hNz.ne'),
        show i - 2 * (n : ℤ) * (j i / N) = i + 2 * n * -(j i / N) by ring, hperl,
        Int.emod_def]
      ring
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, (hC _).2 ⟨_, e.symm⟩⟩, ?_⟩
    · have := Int.emod_lt_of_pos (j i) hNz
      have := Int.emod_nonneg (j i) hNz.ne'
      simp only [res]
      omega
    · simp only [res]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hNz.ne')]
      conv_rhs => rw [← Int.emod_add_mul_ediv (j i) N, hZper]
  have hinj : ∀ i i', res i = res i' → 2 * (n : ℤ) ∣ i - i' := by
    intro i i' e
    obtain ⟨l, hl⟩ : (N : ℤ) ∣ j i - j i' := by
      refine Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 ?_)
      have h1 := Int.emod_nonneg (j i) hNz.ne'
      have h2 := Int.emod_nonneg (j i') hNz.ne'
      simp only [res] at e
      omega
    have e' : j i = j (i' + 2 * n * l) := by rw [hperl]; omega
    exact ⟨l, by rw [hmono.injective e']; ring⟩
  have hmem : ∀ i, Z (j i) ∈ pts := fun i => by
    rw [← hpts, ← (hres i).2]
    exact Multiset.mem_map_of_mem _ (hres i).1
  -- a line holds no two parts
  have hcount : ∀ (f : ℝ × ℝ → ℝ), (∀ v, (pts.map f).count v ≤ 2) → ∀ i i' v,
      f (Z (j i)) = v → f (Z (j (i + 1))) = v → f (Z (j i')) = v → f (Z (j (i' + 1))) = v →
        2 * (n : ℤ) ∣ i - i' ∨ 2 * (n : ℤ) ∣ i - i' - 1 ∨ 2 * (n : ℤ) ∣ i - i' + 1 := by
    intro f hf i i' v a1 a2 a3 a4
    by_contra! hne
    obtain ⟨n1, n2, n3⟩ := hne
    have hsub : ({res i, res (i + 1), res i'} : Finset ℕ) ⊆
        ((Finset.range N).filter fun k : ℕ => C (k : ℤ)).filter fun k : ℕ => v = f (Z (k : ℤ)) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;>
        exact Finset.mem_filter.2 ⟨(hres _).1, by simp [(hres _).2, *]⟩
    have hc : (pts.map f).count v =
        (((Finset.range N).filter fun k : ℕ => C (k : ℤ)).filter fun k : ℕ =>
          v = f (Z (k : ℤ))).card := by
      rw [← hpts, Multiset.map_map, Multiset.count_map]
      rfl
    have h3 : ({res i, res (i + 1), res i'} : Finset ℕ).card = 3 := by
      refine Finset.card_eq_three.2 ⟨_, _, _, fun e => ?_, fun e => n1 (hinj _ _ e),
        fun e => n3 (by have := hinj _ _ e; rwa [show i + 1 - i' = i - i' + 1 by ring] at this),
        rfl⟩
      have := hinj _ _ e
      rw [show i - (i + 1) = -1 by ring, dvd_neg] at this
      have := Int.le_of_dvd one_pos this
      omega
    have := Finset.card_le_card hsub
    have := hf v
    omega
  have hparity : ∀ i, ¬ 2 * (n : ℤ) ∣ 2 * i - 1 ∧ ¬ 2 * (n : ℤ) ∣ 2 * i + 1 := fun i =>
    ⟨fun ⟨l, hl⟩ => by have := congrArg (· % 2) hl; simp [mul_assoc] at this,
      fun ⟨l, hl⟩ => by have := congrArg (· % 2) hl; simp [mul_assoc] at this⟩
  have hdvd : ∀ q q' : ℤ, (2 * (n : ℤ) ∣ 2 * (q - q') ∨ 2 * (n : ℤ) ∣ 2 * (q - q') - 1 ∨
      2 * (n : ℤ) ∣ 2 * (q - q') + 1) → (n : ℤ) ∣ q - q' := by
    rintro q q' (g | g | g)
    exacts [Int.dvd_of_mul_dvd_mul_left two_ne_zero g, absurd g (hparity _).1,
      absurd g (hparity _).2]
  have hn2 : 2 ≤ n := by
    by_contra g
    obtain rfl : n = 1 := by omega
    exact (hT.turn_ne 0).1 (hT.turn_periodic 0).1
  refine ⟨n, j, hn2, ?_, hT, hmem, fun q q' e => hdvd q q' ?_, fun q q' e => hdvd q q' ?_,
    fun q p hx => ?_⟩
  · rw [hcard, ← hpts, Multiset.card_map, Finset.card_val]
    convert rfl
  · have := hcount Prod.fst (fun v => by simpa using hboard.col_le v) (2 * q) (2 * q')
      (turnX Z j q) rfl (hT.turn_odd q).1 e.symm ((hT.turn_odd q').1.trans e.symm)
    simpa only [← mul_sub] using this
  · have hl : ∀ p, (Z (j (2 * p - 1))).2 = turnY Z j p := fun p => by
      have := (hT.turn_odd (p - 1)).2
      rwa [show 2 * (p - 1) + 1 = 2 * p - 1 by ring, sub_add_cancel] at this
    have hr : ∀ p, (Z (j (2 * p - 1 + 1))).2 = turnY Z j p := fun p => by
      rw [sub_add_cancel]; rfl
    have := hcount Prod.snd hboard.row_le (2 * q - 1) (2 * q' - 1)
      (turnY Z j q) (hl q) (hr q) ((hl q').trans e.symm) ((hr q').trans e.symm)
    simpa only [sub_sub_sub_cancel_right, ← mul_sub] using this
  · obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨e1, e2⟩ := hT.turn_odd q
    obtain ⟨f1, f2⟩ := hT.turn_odd p
    obtain ⟨P, hP, Q, hQ, eP, eQ, h3, h4⟩ : ∃ P ∈ pts, ∃ Q ∈ pts, P.1 = turnX Z j q ∧
        Q.1 = turnX Z j q ∧ P.2 < turnY Z j (p + 1) ∧ turnY Z j (p + 1) < Q.2 := by
      rcases hx2 with ⟨g, g'⟩ | ⟨g, g'⟩
      · exact ⟨_, hmem (2 * q), _, hmem (2 * q + 1), rfl, e1, g, e2.symm ▸ g'⟩
      · exact ⟨_, hmem (2 * q + 1), _, hmem (2 * q), e1, rfl, e2.symm ▸ g, g'⟩
    have eS : (Z (j (2 * (p + 1)))).2 = turnY Z j (p + 1) := rfl
    obtain ⟨R, hR, S, hS, eR, eS', h1, h2⟩ : ∃ R ∈ pts, ∃ S ∈ pts, R.2 = turnY Z j (p + 1) ∧
        S.2 = turnY Z j (p + 1) ∧ R.1 < turnX Z j q ∧ turnX Z j q < S.1 := by
      rcases hx1 with ⟨g, g'⟩ | ⟨g, g'⟩
      · exact ⟨_, hmem (2 * p + 1), _, hmem (2 * (p + 1)), f2, eS, f1.symm ▸ g, g'⟩
      · exact ⟨_, hmem (2 * (p + 1)), _, hmem (2 * p + 1), eS, f2, g, f1.symm ▸ g'⟩
    have := hboard.meet P hP Q hQ R hR S hS (eP.trans eQ.symm) (eR.trans eS'.symm)
      (eP.symm ▸ h1) (eP.symm ▸ h2) (eR.symm ▸ h3) (eR.symm ▸ h4)
    rwa [eP, eR] at this

end LowDimensionalTopology
