/-
A polynomial bound on the number of cycles of interval contraction.
-/
import Canon.Lemmas.NormalSurfaces.OrbitCount.Transmission
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Progress of the orbit counting cycles

One cycle selects a pairing that reaches the top and is the widest there, transmits the others by
it and cuts it down.  A stretch of cycles that loses no pairing has length polynomial in the number
of pairings and in the bit length of the largest number.

The proof counts pins, which are upper ends near the top of pairings of nearly full width: a new
selection costs a pin or follows a selection that did, and repeating a selection halves an excess.
So the top drops by a quarter of the selected width within boundedly many cycles, some width drops
by a fixed fraction in `k` times as many, and the product of all widths halves polynomially often.
-/

open Finset

namespace NormalSurfaces.OrbitCount

/-- The pairings `q` follow the pairings `p` by one cycle that selects `j`, merges nothing and
keeps every pairing. -/
structure IsCycle {ι : Type*} (N : ℕ) (p q : ι → Pairing) (j : ι) : Prop where
  normal : ∀ i, (p i).IsNormal ∧ (p i).top ≤ N
  top_le : ∀ i, (p i).top ≤ (p j).top
  width_le : ∀ i, (p i).top = (p j).top → (p i).width ≤ (p j).width
  not_merge : ∀ i, i ≠ j → (p j).canMerge (p i) = false
  moved : ∀ i, i ≠ j → ((p j).transmit (p i)).1 = some (q i)
  cut : ∃ n, n ≤ (p j).top ∧ (p j).cut n = some (q j) ∧
    (∀ i, i ≠ j → (q i).top ≤ n) ∧ ∃ i, i ≠ j ∧ (q i).top = n

namespace IsCycle

variable {ι : Type*} {N : ℕ} {p q r : ι → Pairing} {j j' : ι}

/-- The selected pairing keeps its upper start and kind, and loses as much width as the top
drops. -/
theorem selected_spec (h : IsCycle N p q j) :
    (q j).high = (p j).high ∧ (q j).rev = (p j).rev ∧
      (q j).low + (q j).width ≤ (p j).low + (p j).width ∧
      (q j).top ≤ (p j).top ∧ (q j).width + ((p j).top - (q j).top) = (p j).width ∧
        ((p j).rev = false → (q j).shift = (p j).shift) := by
  obtain ⟨n, h2, h3, -, -⟩ := h.cut
  obtain ⟨-, ht, hb, hd, hr, hs, hw⟩ := Pairing.cut_bounds (h.normal j).1 h2 h3
  exact ⟨hd, hr, hb, ht.le.trans h2, by omega, hs⟩

/-- No width and neither of the upper ends rises. -/
theorem le_spec (h : IsCycle N p q j) (i : ι) :
    (q i).width ≤ (p i).width ∧ (q i).low + (q i).width ≤ (p i).low + (p i).width ∧
      (q i).top ≤ (p i).top := by
  by_cases hi : i = j
  · subst hi
    obtain ⟨-, -, hb, ht, hw, -⟩ := h.selected_spec
    omega
  · obtain ⟨-, hw, hb, ht, -, -⟩ :=
      Pairing.transmit_bounds (h.normal j).1 (h.normal i).1 (h.top_le i) (h.moved i hi)
    exact ⟨hw, hb, ht⟩

/-- In two consecutive cycles the second selection reaches the top left by the first one and is
at least as wide as what is left of the first. -/
theorem next_spec (h : IsCycle N p q j) (h' : IsCycle N q r j') :
    (q j').top = (q j).top ∧ (q j).width ≤ (q j').width ∧ (q j').high ≤ (p j).high := by
  obtain ⟨n, h2, h3, h4, -⟩ := h.cut
  have hn := (Pairing.cut_bounds (h.normal j).1 h2 h3).2.1
  have hle : (q j').top ≤ n := by
    by_cases hj : j' = j
    · rw [hj, hn]
    · exact h4 j' hj
  have hge := h'.top_le j
  have hw := h'.width_le j (by omega)
  have := h.selected_spec.1
  refine ⟨by omega, hw, ?_⟩
  unfold Pairing.top at *
  omega

/-- If a pairing is selected twice in a row, some other pairing reached into its upper
interval. -/
theorem exists_high_le (h : IsCycle N p q j) (h' : IsCycle N q r j) :
    ∃ i, i ≠ j ∧ (p j).high ≤ (q i).high := by
  obtain ⟨n, h2, h3, -, i, hi, hn⟩ := h.cut
  have hn' := (Pairing.cut_bounds (h.normal j).1 h2 h3).2.1
  have := h'.width_le i (by omega)
  have := h.selected_spec.1
  refine ⟨i, hi, ?_⟩
  unfold Pairing.top at *
  omega

/-- An excess that survives two cycles of one selection is positive, and it is halved. -/
theorem excess_step (h : IsCycle N p q j) (h' : IsCycle N q r j) {i : ι} (hi : i ≠ j)
    (hr : (p j).high ≤ (r i).high) :
    (p j).high ≤ (q i).high ∧ (p j).high ≤ (q i).low + (q i).width ∧
      2 * ((r i).low + (r i).width + 1 - (p j).high) ≤
        (q i).low + (q i).width + 1 - (p j).high := by
  have hd := h.selected_spec.1
  rw [← hd] at hr ⊢
  have hqi : (q j).high ≤ (q i).high := by
    by_contra hc
    push Not at hc
    have := h'.moved i hi
    rw [Pairing.transmit_eq_self hc, Option.some.injEq] at this
    rw [← this] at hr
    omega
  obtain ⟨-, -, -, -, hs, -⟩ :=
    Pairing.transmit_bounds (h.normal j).1 (h.normal i).1 (h.top_le i) (h.moved i hi)
  rw [← hd] at hs
  exact ⟨hqi, Pairing.transmit_excess (h'.normal j).1 (h'.normal i).1 (h'.top_le i) hs
    hqi (h'.moved i hi) hr⟩

end IsCycle

/-- The number of upper ends of `p` less than `m / 4` below `base`, counted only if the width
exceeds `3 m / 4`. -/
def pins (base m : ℕ) (p : Pairing) : ℕ :=
  if 3 * m < 4 * p.width then
    (if 4 * base < 4 * (p.low + p.width) + m then 1 else 0) +
      (if 4 * base < 4 * p.top + m then 1 else 0)
  else 0

/-- A translation by less than a quarter of `m`. -/
def IsSmall (m : ℕ) (p : Pairing) : Prop := p.rev = false ∧ 4 * p.shift < m

/-- A pairing has at most two pins. -/
theorem pins_le_two (base m : ℕ) (p : Pairing) : pins base m p ≤ 2 := by
  unfold pins
  split_ifs <;> omega

/-- Lower ends and a smaller width give no more pins. -/
theorem pins_mono {base m : ℕ} {p q : Pairing} (hw : q.width ≤ p.width)
    (hb : q.low + q.width ≤ p.low + p.width)
    (ht : q.top ≤ p.top) : pins base m q ≤ pins base m p := by
  unfold pins
  split_ifs <;> omega

/-- A new selection that is not small sends the previous one down by at least a pin. -/
theorem pins_transmit_lt {base m : ℕ} {j p q : Pairing} (hj : j.IsNormal) (hp : p.IsNormal)
    (htop : p.top ≤ j.top) (hc : j.high ≤ p.high) (h : (j.transmit p).1 = some q)
    (hN : p.top ≤ base) (hj' : j.top ≤ base) (hwj : 3 * m < 4 * j.width)
    (hw : 3 * m < 4 * p.width) (hpin : 4 * base < 4 * p.top + m) (hns : ¬ IsSmall m j) :
    pins base m q < pins base m p := by
  obtain ⟨-, hwq, hbq, htq, -, -⟩ := Pairing.transmit_bounds hj hp htop h
  obtain ⟨hb, ht'⟩ := Pairing.transmit_ends hj hp htop hc h
  have hlow : 4 * ((j.pull p.high p.width).1 + p.width) + m ≤ 4 * base := by
    rcases hr : j.rev with _ | _
    · have hi := Pairing.pull_translation (w := p.width) hj hr hc
      have ht : m ≤ 4 * j.shift := by simpa [IsSmall, hr] using hns
      unfold Pairing.top at *
      omega
    · have hi := Pairing.pull_reversal (x := p.high) hj hr hc hp.1 htop
      unfold Pairing.top at *
      omega
  unfold pins
  split_ifs <;> omega

variable {ι : Type*} (N : ℕ) (P : ℕ → ι → Pairing) (J : ℕ → ι)

/-- A stretch of `T` cycles without loss of a pairing. -/
def IsPhase (T : ℕ) : Prop := ∀ r < T, IsCycle N (P r) (P (r + 1)) (J r)

variable {N P J} {T : ℕ}

namespace IsPhase

/-- No width rises during a phase. -/
theorem width_antitone (h : IsPhase N P J T) {s e : ℕ} (hse : s ≤ e) (he : e ≤ T) (i : ι) :
    (P e i).width ≤ (P s i).width := by
  induction e, hse using Nat.le_induction with
  | base => rfl
  | succ e _ ih => exact ((h e (by omega)).le_spec i).1.trans (ih (by omega))

/-- The top does not rise during a phase. -/
theorem top_antitone (h : IsPhase N P J T) {s e : ℕ} (hse : s ≤ e) (he : e < T) :
    (P e (J e)).top ≤ (P s (J s)).top := by
  induction e, hse using Nat.le_induction with
  | base => rfl
  | succ e _ ih =>
    have h1 := (h e (by omega)).selected_spec
    rw [((h e (by omega)).next_spec (h (e + 1) he)).1]
    exact h1.2.2.2.1.trans (ih (by omega))

/-- A selected width loses at most as much as the top drops. -/
theorem width_add_drop (h : IsPhase N P J T) {s e : ℕ} (hse : s ≤ e) (he : e < T) :
    (P s (J s)).width ≤ (P e (J e)).width + ((P s (J s)).top - (P e (J e)).top) := by
  induction e, hse using Nat.le_induction with
  | base => omega
  | succ e hse ih =>
    have hs := ih (by omega)
    have hd := h.top_antitone hse (by omega)
    obtain ⟨-, -, -, hle, hw, -⟩ := (h e (by omega)).selected_spec
    obtain ⟨ht, hw', -⟩ := (h e (by omega)).next_spec (h (e + 1) he)
    omega

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- When an excess at least halves, the bit count of what is left of it drops. -/
private theorem excessSize_lt {g g' : ℕ} (hg : 0 < g)
    (hg' : g' ≤ if g ≤ 1 then 0 else (g - 1) / 2 + 1) :
    (if g' = 0 then 0 else (g' - 1).size + 1) < if g = 0 then 0 else (g - 1).size + 1 := by
  rw [if_neg (Nat.pos_iff_ne_zero.1 hg)]
  split_ifs with h0
  · omega
  split_ifs at hg' with h1
  · omega
  have hlt : (g' - 1).size < (g - 1).size := by
    have h2 := Nat.lt_size_self (g - 1)
    obtain ⟨l, hl⟩ : ∃ l, (g - 1).size = l + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 (Nat.size_pos.2 (by omega)))
    rw [hl, pow_succ] at h2
    have := Nat.size_le.2 (show g' - 1 < 2 ^ l by omega)
    omega
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- A selection of a small pairing follows one that was not small. -/
private theorem not_isSmall_of_isSmall_next {p q r : ι → Pairing} {j j' : ι} {m : ℕ}
    (hc : IsCycle N p q j) (hc' : IsCycle N q r j') (hne : j' ≠ j)
    (hbig : 3 * m < 4 * (q j).width) (hsmall : IsSmall m (q j')) : ¬ IsSmall m (p j) :=
  fun hs => by
  obtain ⟨hd, hrev, -, htj, hwj, hshift⟩ := hc.selected_spec
  obtain ⟨htop, hwide, hdst⟩ := hc.next_spec hc'
  have hrf := hrev.trans hs.1
  have hsh := hshift hs.1
  obtain ⟨hf, hs4⟩ := hsmall
  have hs4' := hs.2
  have hn := (hc'.normal j').1.low_add_shift
  have hn' := (hc'.normal j).1.low_add_shift
  have := hc'.not_merge j (Ne.symm hne)
  simp only [Pairing.canMerge, hf, hrf, Bool.not_false, Bool.true_and,
    decide_eq_false_iff_not] at this
  unfold Pairing.top at *
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- A strictly falling measure bounds the number of steps. -/
private theorem add_le_of_descent {f : ℕ → ℕ} {s R : ℕ}
    (h : ∀ e, s ≤ e → e < s + R → f (e + 1) < f e) : ∀ d ≤ R, f (s + d) + d ≤ f s := by
  intro d hd
  induction d with
  | zero => simp
  | succ d ih =>
    have := h (s + d) (by omega) (by omega)
    have := ih (by omega)
    rw [← Nat.add_assoc s d 1]
    omega

open Classical in
/-- If the top stays within a quarter of the selected width, the cycles are few. -/
theorem exists_drop (h : IsPhase N P J T) {s : ℕ}
    (hT : s + (4 * Fintype.card ι + 2) * (N.size + 2) < T) :
    ∃ e, s ≤ e ∧ e ≤ s + (4 * Fintype.card ι + 2) * (N.size + 2) ∧
      (P s (J s)).width ≤ 4 * ((P s (J s)).top - (P e (J e)).top) := by
  set R := (4 * Fintype.card ι + 2) * (N.size + 2) with hR
  by_contra! hhigh
  set b := (P s (J s)).top with hb
  set m := (P s (J s)).width with hm
  have hNle : ∀ e i, e < T → (P e i).top ≤ N := fun e i he => ((h e he).normal i).2
  let G : ℕ → ℕ := fun e => univ.sup fun i =>
    if i ≠ J e ∧ (P e (J e)).high ≤ (P (e + 1) i).high then
      (P (e + 1) i).low + (P (e + 1) i).width + 2 - (P e (J e)).high else 0
  let B : ℕ → ℕ := fun g => if g = 0 then 0 else (g - 1).size + 1
  let A : ℕ → ℕ := fun e =>
    2 * ∑ i, pins b m (P (e + 1) i) + if IsSmall m (P e (J e)) then 0 else 1
  let Φ : ℕ → ℕ := fun e => A e * (N.size + 2) + B (G e)
  have hB : ∀ e < T, B (G e) ≤ N.size + 1 := fun e he => by
    have : G e ≤ N + 1 := Finset.sup_le fun i _ => by
      obtain ⟨hw, hb, ht⟩ := (h e he).le_spec i
      have := ((h e he).normal i).1.low_lt_high
      have := hNle e i he
      unfold Pairing.top at *
      split_ifs <;> omega
    simp only [B]
    split_ifs
    · omega
    · exact Nat.succ_le_succ (Nat.size_le_size (by omega))
  have hstep : ∀ e, s ≤ e → e < s + R → Φ (e + 1) < Φ e := by
    intro e hse he
    have he1 : e + 1 < T := by omega
    have hc := h e (by omega)
    have hc' := h (e + 1) he1
    obtain ⟨hd, hrev, -, htj, hwj, hshift⟩ := hc.selected_spec
    obtain ⟨htop, hwide, hdst⟩ := hc.next_spec hc'
    have hbe : (P e (J e)).top ≤ b := h.top_antitone hse (by omega)
    have hwe := h.width_add_drop hse (show e < T by omega)
    have hhi := hhigh (e + 1) (by omega) (by omega)
    have hbig : 3 * m < 4 * (P (e + 1) (J e)).width := by omega
    have hsum : ∑ i, pins b m (P (e + 1 + 1) i) ≤ ∑ i, pins b m (P (e + 1) i) :=
      Finset.sum_le_sum fun i _ =>
        pins_mono (hc'.le_spec i).1 (hc'.le_spec i).2.1 (hc'.le_spec i).2.2
    have hA : ∀ a a' c c' : ℕ, a' < a → c' ≤ N.size + 1 →
        a' * (N.size + 2) + c' < a * (N.size + 2) + c := fun a a' c c' h1 h2 => by nlinarith
    by_cases hJ : J (e + 1) = J e
    · rw [hJ] at hc' htop hwide
      have hAle : A (e + 1) ≤ A e := by
        have hiff : IsSmall m (P (e + 1) (J (e + 1))) ↔ IsSmall m (P e (J e)) := by
          unfold IsSmall
          rw [hJ, hrev]
          refine and_congr_right fun hf => ?_
          rw [hshift hf]
        simp only [A, hiff]
        omega
      obtain ⟨i₀, hi₀, hdi₀⟩ := hc.exists_high_le hc'
      have hGle : ∀ i, i ≠ J e → (P e (J e)).high ≤ (P (e + 1) i).high →
          (P (e + 1) i).low + (P (e + 1) i).width + 2 - (P e (J e)).high ≤ G e := fun i h1 h2 => by
        have := Finset.le_sup (f := fun i =>
          if i ≠ J e ∧ (P e (J e)).high ≤ (P (e + 1) i).high then
            (P (e + 1) i).low + (P (e + 1) i).width + 2 - (P e (J e)).high else 0) (mem_univ i)
        rwa [if_pos ⟨h1, h2⟩] at this
      have hG : 0 < G e := by
        have := hGle i₀ hi₀ hdi₀
        have := ((Pairing.transmit_bounds (hc.normal (J e)).1 (hc.normal i₀).1 (hc.top_le i₀)
          (hc.moved i₀ hi₀)).2.2.2.2.2 hdi₀).2
        omega
      have hG' : G (e + 1) ≤ if G e ≤ 1 then 0 else (G e - 1) / 2 + 1 := by
        refine Finset.sup_le fun i _ => ?_
        rw [hJ, hd]
        split_ifs with hi hg <;> try omega
        all_goals
          obtain ⟨h1, h2, h3⟩ := hc.excess_step hc' hi.1 hi.2
          have := hGle i hi.1 h1
          omega
      have hBlt : B (G (e + 1)) < B (G e) := excessSize_lt hG hG'
      simp only [Φ]
      have := Nat.mul_le_mul_right (N.size + 2) hAle
      omega
    · refine hA _ _ _ _ ?_ (hB (e + 1) he1)
      by_cases hsmall : IsSmall m (P (e + 1) (J (e + 1)))
      · have hns := not_isSmall_of_isSmall_next hc hc' hJ hbig hsmall
        simp only [A, if_pos hsmall, if_neg hns]
        omega
      · have hlt : ∑ i, pins b m (P (e + 1 + 1) i) < ∑ i, pins b m (P (e + 1) i) := by
          refine Finset.sum_lt_sum (fun i _ =>
            pins_mono (hc'.le_spec i).1 (hc'.le_spec i).2.1 (hc'.le_spec i).2.2)
            ⟨J e, mem_univ _, ?_⟩
          exact pins_transmit_lt (hc'.normal _).1 (hc'.normal _).1 (by omega) (by omega)
            (hc'.moved _ (Ne.symm hJ)) (by omega) (by omega) (by omega) hbig (by omega) hsmall
        simp only [A]
        split_ifs <;> omega
  have hdesc := add_le_of_descent hstep
  have hΦ : Φ s < R := by
    have h2 : ∑ i, pins b m (P (s + 1) i) ≤ 2 * Fintype.card ι := by
      calc _ ≤ ∑ _i : ι, 2 := Finset.sum_le_sum fun i _ => pins_le_two _ _ _
        _ = 2 * Fintype.card ι := by simp [Nat.mul_comm]
    have h3 : A s ≤ 4 * Fintype.card ι + 1 := by
      simp only [A]
      split_ifs <;> omega
    have := hB s (by omega)
    simp only [Φ, hR]
    nlinarith
  have := hdesc R le_rfl
  omega

omit [Fintype ι] in
/-- The top drops by no more than the widths lost by the pairings selected meanwhile. -/
theorem drop_le_loss (h : IsPhase N P J T) {s e : ℕ} (S : Finset ι) (hse : s ≤ e) (he : e < T)
    (hS : ∀ r, s ≤ r → r < e → J r ∈ S) :
    (P s (J s)).top - (P e (J e)).top ≤ ∑ i ∈ S, ((P s i).width - (P e i).width) := by
  induction e, hse using Nat.le_induction with
  | base => simp
  | succ e hse ih =>
    have hc := h e (by omega)
    have := ih (by omega) fun r h1 h2 => hS r h1 (by omega)
    obtain ⟨-, -, -, -, hw, -⟩ := hc.selected_spec
    rw [(hc.next_spec (h (e + 1) he)).1]
    have hmem := hS e hse (by omega)
    have hle : ∀ i ∈ S, ((P s i).width - (P e i).width) +
        (if i = J e then (P e (J e)).top - (P (e + 1) (J e)).top else 0) ≤
          (P s i).width - (P (e + 1) i).width := fun i _ => by
      have := (hc.le_spec i).1
      have := h.width_antitone hse (by omega) i
      split_ifs with hi
      · subst hi
        omega
      · omega
    have := Finset.sum_le_sum hle
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' S (J e), if_pos hmem] at this
    omega

/-- Within `k` windows some pairing loses an eighth of a `k`-th part of its width. -/
theorem exists_loss (h : IsPhase N P J T) {s : ℕ}
    (hT : s + Fintype.card ι * ((4 * Fintype.card ι + 2) * (N.size + 2)) < T) :
    ∃ i, (P s i).width ≤ 8 * Fintype.card ι * ((P s i).width -
      (P (s + Fintype.card ι * ((4 * Fintype.card ι + 2) * (N.size + 2))) i).width) := by
  set R := (4 * Fintype.card ι + 2) * (N.size + 2) with hR
  set k := Fintype.card ι with hk
  set E := s + k * R with hE
  by_contra! hno
  suffices H : ∀ n ≤ k, ∀ S : Finset ι, S.card ≤ n →
      ¬ ∀ r, s ≤ r → r ≤ s + n * R → J r ∈ S from
    H k le_rfl univ (by simp [hk]) fun r _ _ => mem_univ _
  intro n hn
  induction n with
  | zero =>
    intro S hS hmem
    have := hmem s le_rfl (by omega)
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hS)] at this
    simp at this
  | succ n ih =>
    intro S hS hmem
    obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image S (fun i => (P s i).width)
      ⟨J s, hmem s le_rfl (by omega)⟩
    have hmul : (n + 1) * R = n * R + R := Nat.succ_mul n R
    have hnk : (n + 1) * R ≤ k * R := Nat.mul_le_mul_right R hn
    by_cases hsel : ∀ r, s ≤ r → r ≤ s + n * R → J r ≠ g
    · refine ih (by omega) (S.erase g) ?_ fun r h1 h2 =>
        Finset.mem_erase.2 ⟨hsel r h1 h2, hmem r h1 (by omega)⟩
      rw [Finset.card_erase_of_mem hg]
      omega
    push Not at hsel
    obtain ⟨r, hr1, hr2, hrg⟩ := hsel
    obtain ⟨e, he1, he2, hdrop⟩ := h.exists_drop (s := r) (by omega)
    have hkpos : 1 ≤ k := by omega
    have hWg : (P s g).width ≤ 2 * (P r (J r)).width := by
      have := h.width_antitone (show r ≤ E by omega) (by omega) g
      have := hno g
      have h1 : (P s g).width - (P E g).width ≤ k * ((P s g).width - (P E g).width) :=
        Nat.le_mul_of_pos_left _ (by omega)
      rw [Nat.mul_assoc] at this
      rw [hrg]
      omega
    have hloss := h.drop_le_loss S (show s ≤ e by omega) (by omega)
      fun r' h1 h2 => hmem r' h1 (by omega)
    have hmono : (P r (J r)).top ≤ (P s (J s)).top := h.top_antitone hr1 (by omega)
    have hlt : 8 * k * ((P s (J s)).top - (P e (J e)).top) < k * (P s g).width := by
      calc 8 * k * ((P s (J s)).top - (P e (J e)).top)
          ≤ 8 * k * ∑ i ∈ S, ((P s i).width - (P E i).width) := by
            refine Nat.mul_le_mul_left _ (hloss.trans (Finset.sum_le_sum fun i _ => ?_))
            have := h.width_antitone (show e ≤ E by omega) (by omega) i
            omega
        _ < ∑ i ∈ S, (P s i).width := by
            rw [Finset.mul_sum]
            exact Finset.sum_lt_sum_of_nonempty ⟨g, hg⟩ fun i _ => hno i
        _ ≤ S.card * (P s g).width := Finset.sum_le_card_nsmul _ _ _ hmax
        _ ≤ k * (P s g).width := Nat.mul_le_mul_right _ (by omega)
    have hfin : (P s g).width ≤ 8 * ((P s (J s)).top - (P e (J e)).top) := by omega
    nlinarith

/-- The product of the widths drops by a factor `1 - 1 / (8 k)` in `k` windows. -/
theorem prod_width_loss (h : IsPhase N P J T) {s : ℕ}
    (hT : s + Fintype.card ι * ((4 * Fintype.card ι + 2) * (N.size + 2)) < T) :
    8 * Fintype.card ι *
        ∏ i, (P (s + Fintype.card ι * ((4 * Fintype.card ι + 2) * (N.size + 2))) i).width ≤
      (8 * Fintype.card ι - 1) * ∏ i, (P s i).width := by
  obtain ⟨g, hg⟩ := h.exists_loss hT
  set E := s + Fintype.card ι * ((4 * Fintype.card ι + 2) * (N.size + 2)) with hE
  set M := 8 * Fintype.card ι with hM
  have hle := h.width_antitone (show s ≤ E by omega) (by omega)
  have hgM : M * (P E g).width + (P s g).width ≤ M * (P s g).width := by
    have := hle g
    calc M * (P E g).width + (P s g).width
        ≤ M * (P E g).width + M * ((P s g).width - (P E g).width) := Nat.add_le_add_left hg _
      _ = M * (P s g).width := by rw [← Nat.mul_add, Nat.add_sub_cancel' this]
  rw [← Finset.mul_prod_erase _ _ (mem_univ g), ← Finset.mul_prod_erase _ _ (mem_univ g)]
  have hrest : ∏ i ∈ univ.erase g, (P E i).width ≤ ∏ i ∈ univ.erase g, (P s i).width :=
    Finset.prod_le_prod' fun i _ => hle i
  calc M * ((P E g).width * ∏ i ∈ univ.erase g, (P E i).width)
      ≤ M * ((P E g).width * ∏ i ∈ univ.erase g, (P s i).width) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrest)
    _ = M * (P E g).width * ∏ i ∈ univ.erase g, (P s i).width := (Nat.mul_assoc _ _ _).symm
    _ ≤ (M - 1) * (P s g).width * ∏ i ∈ univ.erase g, (P s i).width := by
        refine Nat.mul_le_mul_right _ ?_
        rw [Nat.sub_mul, one_mul]
        omega
    _ = _ := Nat.mul_assoc _ _ _

/-- A phase has polynomially many cycles: at most `8 k² (k L + 1) (4 k + 2) (L + 2)` for `k`
pairings below a number of bit length `L`. -/
theorem length_le (h : IsPhase N P J T) :
    T ≤ (Fintype.card ι * N.size + 1) * (8 * Fintype.card ι) *
      (Fintype.card ι * ((4 * Fintype.card ι + 2) * (N.size + 2))) := by
  by_contra! hT
  set k := Fintype.card ι with hk
  set D := k * ((4 * k + 2) * (N.size + 2)) with hD
  set M := 8 * k with hM
  let W : ℕ → ℕ := fun d => ∏ i, (P (d * D) i).width
  have hpos : ∀ d, d * D < T → 0 < W d := fun d hd =>
    Finset.prod_pos fun i _ => ((h _ hd).normal i).1.1
  have hstep : ∀ d, (d + 1) * D < T → M * W (d + 1) ≤ (M - 1) * W d := fun d hd => by
    have := h.prod_width_loss (s := d * D) (by rw [← Nat.succ_mul]; exact hd)
    simp only [W]
    rw [Nat.succ_mul d D]
    exact this
  have hkpos : 0 < k := Fintype.card_pos_iff.2 ⟨J 0⟩
  have hpow : 2 * (M - 1) ^ M ≤ M ^ M := by
    obtain ⟨a, ha⟩ : ∃ a, M = a + 1 := ⟨M - 1, by omega⟩
    have key : ∀ n, a ^ n * (a + n) ≤ a * (a + 1) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := Nat.mul_le_mul_right (a + 1) ih
        rw [pow_succ, pow_succ]
        nlinarith [Nat.zero_le (a ^ n * n)]
    have := key M
    rw [ha] at this ⊢
    rw [Nat.add_sub_cancel]
    have hapos : 0 < a := by omega
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ this) hapos
    have : 2 * a ≤ a + (a + 1) := by omega
    calc a * (2 * a ^ (a + 1)) = a ^ (a + 1) * (2 * a) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  have hblock : ∀ d i, (d + i) * D < T → M ^ i * W (d + i) ≤ (M - 1) ^ i * W d := by
    intro d i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hd
      have h1 := hstep (d + i) (by simpa [Nat.add_assoc] using hd)
      have h2 := ih (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hd)
      calc M ^ (i + 1) * W (d + (i + 1)) = M ^ i * (M * W (d + i + 1)) := by
            rw [pow_succ, Nat.mul_assoc, Nat.add_assoc]
        _ ≤ M ^ i * ((M - 1) * W (d + i)) := Nat.mul_le_mul_left _ h1
        _ = (M - 1) * (M ^ i * W (d + i)) := by ring
        _ ≤ (M - 1) * ((M - 1) ^ i * W d) := Nat.mul_le_mul_left _ h2
        _ = (M - 1) ^ (i + 1) * W d := by ring
  have hhalf : ∀ n, n * M * D < T → 2 ^ n * W (n * M) ≤ W 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [Nat.succ_mul] at hn ⊢
      have h1 := hblock (n * M) M hn
      have h2 := ih (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hn)
      have hMpos : 0 < M ^ M := pow_pos (by omega) _
      refine le_trans ?_ h2
      rw [pow_succ, Nat.mul_assoc]
      refine Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_left ?_ hMpos)
      calc M ^ M * (2 * W (n * M + M)) = 2 * (M ^ M * W (n * M + M)) := by ring
        _ ≤ 2 * ((M - 1) ^ M * W (n * M)) := Nat.mul_le_mul_left _ h1
        _ = 2 * (M - 1) ^ M * W (n * M) := by ring
        _ ≤ M ^ M * W (n * M) := Nat.mul_le_mul_right _ hpow
  have h0 : W 0 ≤ 2 ^ (k * N.size) := by
    simp only [W, Nat.zero_mul]
    calc ∏ i, (P 0 i).width ≤ ∏ _i : ι, 2 ^ N.size := Finset.prod_le_prod' fun i _ => by
          have := ((h 0 (by omega)).normal i).2
          have := Nat.lt_size_self N
          unfold Pairing.top at *
          omega
      _ = 2 ^ (k * N.size) := by simp [← pow_mul, Nat.mul_comm, hk]
  have h1 := (hhalf (k * N.size + 1) hT).trans h0
  have h2 := Nat.mul_le_mul_left (2 ^ (k * N.size + 1)) (hpos _ hT)
  have h3 : 2 ^ (k * N.size) < 2 ^ (k * N.size + 1) := Nat.pow_lt_pow_succ (by norm_num)
  omega

end IsPhase

/-- A number of steps that suffices for `k` pairings below `N`. -/
def fuel (k N : ℕ) : ℕ := 64 * (k + 1) ^ 5 * (Nat.size N + 3) ^ 2

end NormalSurfaces.OrbitCount
