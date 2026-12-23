import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Blocks
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Words
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.BraidForm
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.ModelIdeal

/-!
# The model pretzel knot is a closed braid

Between suitable times the pushed motion of the strands of the model knot passes one crossing
each. The word read off is conjugate to `σ₁^(2n + 1) σ₂ σ₁³ σ₂`, so the model of the
`(-2, 3, 2n + 1)` pretzel knot is the closure of that braid.

## Main definitions

* `Canon.PretzelTwoThree.IsSchedule`: times that separate the crossings of the pushed motion.

## Main results

* `Canon.PretzelTwoThree.isIsotopic_modelKnot_closedLink`
* `Canon.Knot.IsPretzel.isIsotopicUnoriented_modelKnot`: each `(-2, 3, 2n + 1)` pretzel knot is
  the model, orientation aside.
-/

noncomputable section

open Real Set Function Filter
open scoped ContDiff Topology

namespace Canon.PretzelTwoThree

/-- A step takes each value between zero and one inside its interval. -/
lemma exists_step_eq {a b v : ℝ} (hab : a < b) (h0 : 0 < v) (h1 : v < 1) :
    ∃ t ∈ Ioo a b, step a b t = v :=
  intermediate_value_Ioo hab.le (contDiff_step a b).continuous.continuousOn
    ⟨by rwa [step_of_le hab le_rfl], by rwa [step_of_ge hab le_rfl]⟩

lemma step_lt_step {a b s t : ℝ} (hab : a < b) (h : step a b s < step a b t) : s < t :=
  lt_of_not_ge fun hts => absurd (monotone_step hab hts) (not_le.2 h)

/-- A step with a value strictly between zero and one is taken inside its interval. -/
lemma mem_Ioo_of_step_eq {a b t v : ℝ} (hab : a < b) (h : step a b t = v) (h0 : 0 < v)
    (h1 : v < 1) : t ∈ Ioo a b :=
  ⟨step_lt_step hab (by rwa [step_of_le hab le_rfl, h]),
    step_lt_step hab (by rwa [step_of_ge hab le_rfl, h])⟩

/-- The letters passed by the pushed motion, in order: six while the outer point turns once, then
two for each turn of the middle point. -/
def motionBlock (n : ℤ) (i : ℕ) : BraidWord 3 :=
  if i = 0 then [((0 : Fin 2), true)] else if i = 1 then [((1 : Fin 2), true)]
  else if i = 2 then [((1 : Fin 2), true)] else if i = 3 then [((0 : Fin 2), true)]
  else if i = 4 then [((0 : Fin 2), true)] else if i = 5 then [((1 : Fin 2), true)]
  else if i < 6 + 2 * n.natAbs then [((0 : Fin 2), decide (0 < n))] else []

/-- The places of the three points, counted from the left, before the letters of `motionBlock`. -/
def motionOrder (n : ℤ) (i : ℕ) : Equiv.Perm (Fin 3) :=
  if i = 0 then Equiv.swap 1 2 else if i = 1 then finRotate 3
  else if i = 2 then Equiv.swap 0 2 else if i = 3 then finRotate 3
  else if i = 4 then Equiv.swap 1 2 else if i = 5 then finRotate 3
  else if Even i ∨ 6 + 2 * n.natAbs < i then Equiv.swap 0 2 else (finRotate 3)⁻¹

/-- The levels of the three points during the letters of `motionBlock`. -/
def motionLevel (n : ℤ) (i : ℕ) : Fin 3 → ℝ :=
  if i < 2 then ![-1, 1, 0] else if i < 4 then ![2, 1, 0] else if i < 6 then ![-1, 1, 0]
  else if (Even i ↔ 0 < n) then ![2, 1, 0] else ![2, -1, 0]

/-- Times between which the pushed motion passes one letter each. -/
structure IsSchedule (n : ℤ) (T : ℕ → ℝ) : Prop where
  zero : T 0 = 0
  last : T (7 + 2 * n.natAbs) = 1
  lt_succ : ∀ i < 7 + 2 * n.natAbs, T i < T (i + 1)
  first : step 0 (1 / 10) (T 1) = 2 / 3 ∧ T 2 = 11 / 100
  rise : step (12 / 100) (22 / 100) (T 3) = 1 / 6 ∧ step (12 / 100) (22 / 100) (T 4) = 1 / 2 ∧
    step (12 / 100) (22 / 100) (T 5) = 5 / 6
  six : T 6 = 235 / 1000
  turn : ∀ j ≤ 2 * n.natAbs, T (6 + j) ∈ Icc (235 / 1000 : ℝ) (37 / 100) ∧
    (n : ℝ) * step (25 / 100) (35 / 100) (T (6 + j)) = if 0 < n then (j : ℝ) / 2 else -(j / 2)

lemma intCast_eq_natAbs (n : ℤ) :
    (n : ℝ) = if 0 < n then (n.natAbs : ℝ) else -(n.natAbs : ℝ) := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  split_ifs with h
  · rw [abs_of_pos (by exact_mod_cast h)]
  · rw [abs_of_nonpos (by exact_mod_cast not_lt.1 h), neg_neg]

theorem exists_isSchedule (n : ℤ) : ∃ T, IsSchedule n T := by
  set N := n.natAbs with hN
  obtain ⟨e1, h1, v1⟩ := exists_step_eq (a := 0) (b := 1 / 10) (v := 2 / 3) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨e3, h3, v3⟩ := exists_step_eq (a := 12 / 100) (b := 22 / 100) (v := 1 / 6) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨e4, h4, v4⟩ := exists_step_eq (a := 12 / 100) (b := 22 / 100) (v := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨e5, h5, v5⟩ := exists_step_eq (a := 12 / 100) (b := 22 / 100) (v := 5 / 6) (by norm_num)
    (by norm_num) (by norm_num)
  have e34 : e3 < e4 := step_lt_step (by norm_num : (12 : ℝ) / 100 < 22 / 100) (by linarith)
  have e45 : e4 < e5 := step_lt_step (by norm_num : (12 : ℝ) / 100 < 22 / 100) (by linarith)
  have ex : ∀ j : ℕ, ∃ g : ℝ, (j = 0 → g = 235 / 1000) ∧ (0 < j → j = 2 * N → g = 37 / 100) ∧
      (2 * N < j → g = 1) ∧
      (0 < j → j < 2 * N → g ∈ Ioo (25 / 100 : ℝ) (35 / 100) ∧
        step (25 / 100) (35 / 100) g = j / (2 * N)) := fun j => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨235 / 1000, by simp⟩
    rcases lt_trichotomy j (2 * N) with hj | hj | hj
    · have hN0 : (0 : ℝ) < 2 * N := by exact_mod_cast hj0.trans hj
      obtain ⟨t, ht, hv⟩ := exists_step_eq (a := 25 / 100) (b := 35 / 100) (v := j / (2 * N))
        (by norm_num) (div_pos (by exact_mod_cast hj0) hN0)
        (by rw [div_lt_one hN0]; exact_mod_cast hj)
      exact ⟨t, by omega, by omega, by omega, fun _ _ => ⟨ht, hv⟩⟩
    · exact ⟨37 / 100, by omega, fun _ _ => rfl, by omega, by omega⟩
    · exact ⟨1, by omega, by omega, fun _ => rfl, by omega⟩
  choose g g0 gN gE gM using ex
  set T : ℕ → ℝ := fun i => if i = 0 then 0 else if i = 1 then e1 else if i = 2 then 11 / 100
    else if i = 3 then e3 else if i = 4 then e4 else if i = 5 then e5 else g (i - 6) with hT
  have hTg : ∀ j, T (6 + j) = g j := fun j => by
    simp only [hT]
    split_ifs <;> first | omega | rw [Nat.add_sub_cancel_left]
  have hturn : ∀ j ≤ 2 * N, g j ∈ Icc (235 / 1000 : ℝ) (37 / 100) ∧
      (n : ℝ) * step (25 / 100) (35 / 100) (g j) = if 0 < n then (j : ℝ) / 2 else -(j / 2) :=
    fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [g0 0 rfl, step_of_le (by norm_num) (by norm_num)]
      norm_num
    rw [intCast_eq_natAbs n, ← hN]
    rcases hj.eq_or_lt with rfl | hlt
    · rw [gN _ hj0 rfl, step_of_ge (by norm_num) (by norm_num)]
      refine ⟨by norm_num, ?_⟩
      split_ifs <;> push_cast <;> ring
    · obtain ⟨hm, hv⟩ := gM j hj0 hlt
      refine ⟨⟨by linarith [hm.1], by linarith [hm.2]⟩, ?_⟩
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [hv]
      split_ifs <;> field_simp
  refine ⟨T, rfl, ?_, fun i hi => ?_, ⟨v1, rfl⟩, ⟨v3, v4, v5⟩, by
    rw [show 6 = 6 + 0 by rfl, hTg, g0 0 rfl], fun j hj => by
    rw [hTg]; exact hturn j hj⟩
  · rw [show 7 + 2 * N = 6 + (2 * N + 1) by omega, hTg, gE _ (by omega)]
  rcases lt_or_ge i 5 with h | h
  · interval_cases i <;> simp [hT] <;> linarith [h1.1, h1.2, h3.1, h5.2]
  rcases h.eq_or_lt with rfl | h'
  · rw [show 5 + 1 = 6 + 0 by rfl, hTg, g0 0 rfl]
    show e5 < _
    linarith [h5.2]
  obtain ⟨j, rfl⟩ : ∃ j, i = 6 + j := ⟨i - 6, by omega⟩
  rw [add_assoc, hTg, hTg]
  rcases (show j ≤ 2 * N by omega).eq_or_lt with rfl | hlt
  · rw [gE (2 * N + 1) (by omega)]
    linarith [(hturn _ le_rfl).1.2]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [g0 0 rfl]
    rcases (show 0 + 1 ≤ 2 * N by omega).eq_or_lt with e | e
    · rw [gN _ (by omega) e]; norm_num
    · linarith [(gM _ (by omega) e).1.1]
  rcases (show j + 1 ≤ 2 * N by omega).eq_or_lt with e | e
  · rw [gN _ (by omega) e]
    linarith [(gM _ hj0 hlt).1.2]
  · refine step_lt_step (by norm_num : (25 : ℝ) / 100 < 35 / 100) ?_
    rw [(gM _ hj0 hlt).2, (gM _ (by omega) e).2]
    have hN0 : (0 : ℝ) < 2 * N := by exact_mod_cast hj0.trans hlt
    gcongr
    norm_num

lemma idealMotion_of_le (n : ℤ) {u : ℝ} (h : u ∈ Icc (0 : ℝ) (11 / 100)) :
    idealMotion n u = polarPoint 3 (1 / 2 + step 0 (1 / 10) u / 2) := by
  rw [(idealMotion_eq n h.1 (by linarith [h.2])).1,
    step_of_le (t := u) (by norm_num : (12 : ℝ) / 100 < 22 / 100) (by linarith [h.2]), add_zero]

lemma idealMotion_of_ge (n : ℤ) {u : ℝ} (h : u ∈ Icc (11 / 100 : ℝ) (4 / 10)) :
    idealMotion n u = polarPoint 3 (step (12 / 100) (22 / 100) u) := by
  rw [(idealMotion_eq n (by linarith [h.1]) h.2).1,
    step_of_ge (t := u) (by norm_num : (0 : ℝ) < 1 / 10) (by linarith [h.1]),
    show (1 : ℝ) / 2 + 1 / 2 + step (12 / 100) (22 / 100) u =
      step (12 / 100) (22 / 100) u + ((1 : ℤ) : ℝ) by push_cast; ring, polarPoint_add_int]

lemma idealMotion_add_one (n : ℤ) {u : ℝ} (h : u ∈ Icc (0 : ℝ) (4 / 10)) :
    idealMotion n (u + 1) = polarPoint 2 (n * step (25 / 100) (35 / 100) u) := by
  rw [(idealMotion_eq n h.1 h.2).2.1, add_comm (2 : ℝ),
    show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, polarPoint_add_int]

lemma idealMotion_add_one_of_le (n : ℤ) {u : ℝ} (h : u ∈ Icc (0 : ℝ) (25 / 100)) :
    idealMotion n (u + 1) = (2, 0) := by
  rw [idealMotion_add_one n ⟨h.1, by linarith [h.2]⟩, step_of_le (by norm_num) h.2]
  simp [polarPoint]

lemma idealMotion_add_two (n : ℤ) {u : ℝ} (h : u ∈ Icc (0 : ℝ) (4 / 10)) :
    idealMotion n (u + 2) = (1, 0) :=
  (idealMotion_eq n h.1 h.2).2.2

/-- Values that increase along a list of the three places increase with the place. -/
lemma lt_of_three {σ : Equiv.Perm (Fin 3)} {x : Fin 3 → ℝ} (a b c : Fin 3)
    (he : σ a = 0 ∧ σ b = 1 ∧ σ c = 2) (h : x a < x b) (h' : x b < x c) {p q : Fin 3}
    (hpq : σ p < σ q) : x p < x q := by
  have ea : σ.symm 0 = a := (Equiv.symm_apply_eq σ).2 he.1.symm
  have eb : σ.symm 1 = b := (Equiv.symm_apply_eq σ).2 he.2.1.symm
  have ec : σ.symm 2 = c := (Equiv.symm_apply_eq σ).2 he.2.2.symm
  have mono : StrictMono fun i => x (σ.symm i) := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    · simpa [ea, eb] using h
    · simpa [eb, ec] using h'
  simpa using mono hpq

lemma motionOrder_add (n : ℤ) {j : ℕ} (h : j ≤ 2 * n.natAbs) :
    motionOrder n (6 + j) = if Even j then Equiv.swap 0 2 else (finRotate 3)⁻¹ := by
  by_cases he : Even j <;>
    simp only [motionOrder, Nat.even_add, show Even 6 from ⟨3, rfl⟩, he, true_iff, true_or,
      false_or, if_true, if_false] <;>
    split_ifs <;> first | omega | rfl

lemma motionOrder_last (n : ℤ) : motionOrder n (7 + 2 * n.natAbs) = Equiv.swap 0 2 := by
  simp only [motionOrder]
  split_ifs <;> first | omega | rfl

namespace IsSchedule

variable {n : ℤ} {T : ℕ → ℝ}

lemma mem (hT : IsSchedule n T) : T 1 ∈ Ioo (0 : ℝ) (1 / 10) ∧
    T 3 ∈ Ioo (12 / 100 : ℝ) (22 / 100) ∧ T 4 ∈ Ioo (12 / 100 : ℝ) (22 / 100) ∧
    T 5 ∈ Ioo (12 / 100 : ℝ) (22 / 100) :=
  ⟨mem_Ioo_of_step_eq (by norm_num) hT.first.1 (by norm_num) (by norm_num),
    mem_Ioo_of_step_eq (by norm_num) hT.rise.1 (by norm_num) (by norm_num),
    mem_Ioo_of_step_eq (by norm_num) hT.rise.2.1 (by norm_num) (by norm_num),
    mem_Ioo_of_step_eq (by norm_num) hT.rise.2.2 (by norm_num) (by norm_num)⟩

/-- At the times of a schedule the three points stand in the order of `motionOrder`. -/
theorem fst_lt_fst (hT : IsSchedule n T) {i : ℕ} (hi : i ≤ 7 + 2 * n.natAbs) {p q : Fin 3}
    (hpq : motionOrder n i p < motionOrder n i q) :
    (idealMotion n (T i + (p : ℕ))).1 < (idealMotion n (T i + (q : ℕ))).1 := by
  obtain ⟨m1, m3, m4, m5⟩ := hT.mem
  have rest : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) (25 / 100) →
      (idealMotion n (u + 1)).1 = 2 ∧ (idealMotion n (u + 2)).1 = 1 := fun {u} hu =>
    ⟨by rw [idealMotion_add_one_of_le n hu],
      by rw [idealMotion_add_two n ⟨hu.1, by linarith [hu.2]⟩]⟩
  have hcos : cos (2 * π * (1 / 6)) = 1 / 2 ∧ cos (2 * π * (5 / 6)) = 1 / 2 ∧
      cos (2 * π * (1 / 2)) = -1 := by
    refine ⟨by rw [show 2 * π * (1 / 6) = π / 3 by ring, cos_pi_div_three], ?_,
      by rw [show 2 * π * (1 / 2) = π by ring, cos_pi]⟩
    rw [show 2 * π * (5 / 6) = 2 * π - π / 3 by ring, cos_two_pi_sub, cos_pi_div_three]
  rcases lt_or_ge i 6 with h6 | h6
  · interval_cases i
    · obtain ⟨hb, hc⟩ := rest (u := 0) ⟨le_rfl, by norm_num⟩
      have ha : (idealMotion n 0).1 = -3 := by
        rw [idealMotion_of_le n ⟨le_rfl, by norm_num⟩, step_of_le (by norm_num) le_rfl]
        simp only [polarPoint, zero_div, add_zero, hcos.2.2]; norm_num
      rw [hT.zero]
      refine lt_of_three (σ := motionOrder n 0) 0 2 1 ⟨rfl, rfl, rfl⟩ ?_ ?_ hpq
        (x := fun r => (idealMotion n (0 + (r : ℕ))).1) <;>
        simp [ha, hb, hc, -zero_add]
      norm_num
    · obtain ⟨hb, hc⟩ := rest (u := T 1) ⟨m1.1.le, by linarith [m1.2]⟩
      have ha : (idealMotion n (T 1)).1 = 3 / 2 := by
        rw [idealMotion_of_le n ⟨m1.1.le, by linarith [m1.2]⟩, hT.first.1]
        simp only [polarPoint, show (1 : ℝ) / 2 + 2 / 3 / 2 = 5 / 6 by norm_num, hcos.2.1]
        norm_num
      refine lt_of_three (σ := motionOrder n 1) 2 0 1 ⟨rfl, rfl, rfl⟩ ?_ ?_ hpq
        (x := fun r => (idealMotion n (T 1 + (r : ℕ))).1) <;> simp [ha, hb, hc] <;> norm_num
    · obtain ⟨hb, hc⟩ := rest (u := 11 / 100) ⟨by norm_num, by norm_num⟩
      have ha : (idealMotion n (11 / 100)).1 = 3 := by
        rw [idealMotion_of_ge n ⟨le_rfl, by norm_num⟩, step_of_le (by norm_num) (by norm_num)]
        simp [polarPoint]
      rw [hT.first.2]
      refine lt_of_three (σ := motionOrder n 2) 2 1 0 ⟨rfl, rfl, rfl⟩ ?_ ?_ hpq
        (x := fun r => (idealMotion n (11 / 100 + (r : ℕ))).1) <;> simp [ha, hb, hc]
      norm_num
    · obtain ⟨hb, hc⟩ := rest (u := T 3) ⟨by linarith [m3.1], by linarith [m3.2]⟩
      have ha : (idealMotion n (T 3)).1 = 3 / 2 := by
        rw [idealMotion_of_ge n ⟨by linarith [m3.1], by linarith [m3.2]⟩, hT.rise.1]
        simp only [polarPoint, hcos.1]; norm_num
      refine lt_of_three (σ := motionOrder n 3) 2 0 1 ⟨rfl, rfl, rfl⟩ ?_ ?_ hpq
        (x := fun r => (idealMotion n (T 3 + (r : ℕ))).1) <;> simp [ha, hb, hc] <;> norm_num
    · obtain ⟨hb, hc⟩ := rest (u := T 4) ⟨by linarith [m4.1], by linarith [m4.2]⟩
      have ha : (idealMotion n (T 4)).1 = -3 := by
        rw [idealMotion_of_ge n ⟨by linarith [m4.1], by linarith [m4.2]⟩, hT.rise.2.1]
        simp only [polarPoint, hcos.2.2]; norm_num
      refine lt_of_three (σ := motionOrder n 4) 0 2 1 ⟨rfl, rfl, rfl⟩ ?_ ?_ hpq
        (x := fun r => (idealMotion n (T 4 + (r : ℕ))).1) <;> simp [ha, hb, hc]
      norm_num
    · obtain ⟨hb, hc⟩ := rest (u := T 5) ⟨by linarith [m5.1], by linarith [m5.2]⟩
      have ha : (idealMotion n (T 5)).1 = 3 / 2 := by
        rw [idealMotion_of_ge n ⟨by linarith [m5.1], by linarith [m5.2]⟩, hT.rise.2.2]
        simp only [polarPoint, hcos.2.1]; norm_num
      refine lt_of_three (σ := motionOrder n 5) 2 0 1 ⟨rfl, rfl, rfl⟩ ?_ ?_ hpq
        (x := fun r => (idealMotion n (T 5 + (r : ℕ))).1) <;> simp [ha, hb, hc] <;> norm_num
  obtain ⟨j, rfl⟩ : ∃ j, i = 6 + j := ⟨i - 6, by omega⟩
  rcases lt_or_ge (2 * n.natAbs) j with hj | hj
  · obtain rfl : j = 2 * n.natAbs + 1 := by omega
    obtain ⟨ha, hb⟩ := idealMotion_late n (u := 1) (by norm_num) le_rfl (.inr (by norm_num))
    rw [show 6 + (2 * n.natAbs + 1) = 7 + 2 * n.natAbs by omega, motionOrder_last] at hpq
    rw [show 6 + (2 * n.natAbs + 1) = 7 + 2 * n.natAbs by omega, hT.last]
    refine lt_of_three (σ := Equiv.swap 0 2) 2 1 0 ⟨rfl, rfl, rfl⟩ ?_ ?_ hpq
      (x := fun r => (idealMotion n (1 + (r : ℕ))).1) <;> simp [ha, hb]
  obtain ⟨⟨s0, s1⟩, hs⟩ := hT.turn j hj
  set u := T (6 + j)
  have hA : (idealMotion n u).1 = 3 := by
    rw [idealMotion_of_ge n ⟨by linarith, by linarith⟩, step_of_ge (by norm_num) (by linarith)]
    simp [polarPoint]
  have hC : (idealMotion n (u + 2)).1 = 1 := by
    rw [idealMotion_add_two n ⟨by linarith, by linarith⟩]
  have hB : (idealMotion n (u + 1)).1 = 2 * (-1) ^ j := by
    rw [idealMotion_add_one n ⟨by linarith, by linarith⟩, hs]
    simp only [polarPoint]
    rw [show 2 * π * (if 0 < n then (j : ℝ) / 2 else -(j / 2)) =
      if 0 < n then (j : ℝ) * π else -((j : ℝ) * π) by split_ifs <;> ring]
    split_ifs <;> simp [cos_nat_mul_pi]
  rw [motionOrder_add n hj] at hpq
  by_cases he : Even j
  · rw [if_pos he] at hpq
    rw [he.neg_one_pow] at hB
    refine lt_of_three (σ := Equiv.swap 0 2) 2 1 0 ⟨rfl, rfl, rfl⟩ ?_ ?_ hpq
      (x := fun r => (idealMotion n (u + (r : ℕ))).1) <;> simp [hA, hB, hC]
    norm_num
  · rw [if_neg he] at hpq
    rw [(Nat.not_even_iff_odd.1 he).neg_one_pow] at hB
    refine lt_of_three (σ := (finRotate 3)⁻¹) 1 2 0 ⟨rfl, rfl, rfl⟩ ?_ ?_ hpq
      (x := fun r => (idealMotion n (u + (r : ℕ))).1) <;> simp [hA, hB, hC]
    norm_num

/-- A circle point whose horizontal place is within the radius is off the axis. -/
lemma snd_ne_zero {r a : ℝ} (h : (polarPoint r a).1 ^ 2 < r ^ 2) : (polarPoint r a).2 ≠ 0 :=
  fun h0 => by
    have := polarPoint_sq r a
    rw [h0] at this
    linarith

/-- The sine keeps the parity of the half turn. -/
lemma sign_sin_pi_mul (j : ℕ) {z : ℝ} (h : z ∈ Icc (j : ℝ) (j + 1)) :
    (Even j → 0 ≤ sin (π * z)) ∧ (¬Even j → sin (π * z) ≤ 0) := by
  have hs : 0 ≤ sin (π * (z - j)) := sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg pi_pos.le (by linarith [h.1]))
    (mul_le_of_le_one_right pi_pos.le (by linarith [h.2]))
  rw [show π * z = π * (z - j) + (j : ℕ) * π by ring, sin_add_nat_mul_pi]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [e.neg_one_pow]; linarith
  · rw [(Nat.not_even_iff_odd.1 e).neg_one_pow]; linarith

/-- Between two times of a schedule the points over one another lie in the order of
`motionLevel`. -/
theorem levels (hT : IsSchedule n T) {k : ℕ} (hk : k < 7 + 2 * n.natAbs) {t : ℝ}
    (ht : t ∈ Ioo (T k) (T (k + 1))) :
    let A := idealMotion n t
    let B := idealMotion n (t + 1)
    let C := idealMotion n (t + 2)
    let h := motionLevel n k
    (A.1 = B.1 → 0 < (A.2 - B.2) * (h 0 - h 1)) ∧
      (A.1 = C.1 → 0 < (A.2 - C.2) * (h 0 - h 2)) ∧
      (B.1 = C.1 → 0 < (B.2 - C.2) * (h 1 - h 2)) := by
  intro A B C h
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨m1, m3, m4, m5⟩ := hT.mem
  rcases lt_or_ge k 6 with hk6 | hk6
  · obtain ⟨T0, T6⟩ : 0 ≤ T k ∧ T (k + 1) ≤ 235 / 1000 := by
      interval_cases k
      · exact ⟨hT.zero.ge, by linarith [m1.2]⟩
      · exact ⟨m1.1.le, by rw [hT.first.2]; norm_num⟩
      · exact ⟨by rw [hT.first.2]; norm_num, by linarith [m3.2]⟩
      · exact ⟨by linarith [m3.1], by linarith [m4.2]⟩
      · exact ⟨by linarith [m4.1], by linarith [m5.2]⟩
      · exact ⟨by linarith [m5.1], hT.six.le⟩
    have hBC : B = (2, 0) ∧ C = (1, 0) := ⟨idealMotion_add_one_of_le n ⟨by linarith, by linarith⟩,
      idealMotion_add_two n ⟨by linarith, by linarith⟩⟩
    have hA : ∃ a, A = polarPoint 3 a ∧
        (k < 2 → A.2 ≤ 0) ∧ (2 ≤ k → k < 4 → 0 ≤ A.2) ∧ (4 ≤ k → A.2 ≤ 0) := by
      rcases lt_or_ge k 2 with k2 | k2
      · have hu : t ≤ 11 / 100 := by
          interval_cases k
          · linarith [m1.2]
          · linarith [hT.first.2]
        have hA : A = _ := idealMotion_of_le n (u := t) ⟨by linarith, hu⟩
        refine ⟨_, hA, fun _ => ?_, fun p => absurd k2 (by omega), fun p => absurd k2 (by omega)⟩
        rw [hA]
        refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
        have b1 := step_le_one 0 (1 / 10) t
        rw [show 2 * π * (1 / 2 + step 0 (1 / 10) t / 2) = π * step 0 (1 / 10) t + π by ring,
          sin_add_pi, neg_nonpos]
        exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (step_nonneg _ _ _))
          (mul_le_of_le_one_right pi_pos.le b1)
      · have hu : 11 / 100 ≤ t := by
          interval_cases k <;> linarith [hT.first.2, m3.1, m4.1, m5.1]
        have hA : A = _ := idealMotion_of_ge n (u := t) ⟨hu, by linarith⟩
        have mono := monotone_step (show (12 : ℝ) / 100 < 22 / 100 by norm_num)
        refine ⟨_, hA, fun p => absurd k2 (by omega), fun _ k4 => ?_, fun k4 => ?_⟩
        · have : step (12 / 100) (22 / 100) t ≤ 1 / 2 := hT.rise.2.1 ▸ mono (by
            interval_cases k
            · linarith [m3.2, step_lt_step (show (12 : ℝ) / 100 < 22 / 100 by norm_num)
                (hT.rise.1.symm ▸ hT.rise.2.1.symm ▸ (by norm_num : (1 : ℝ) / 6 < 1 / 2))]
            · linarith)
          rw [hA]
          exact mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi
            (mul_nonneg two_pi_pos.le (step_nonneg _ _ _)) (by nlinarith [pi_pos]))
        · have : 1 / 2 ≤ step (12 / 100) (22 / 100) t := hT.rise.2.1 ▸ mono (by
            interval_cases k
            · linarith
            · linarith [hT.lt_succ 4 (by omega)])
          rw [hA]
          refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
          rw [show 2 * π * step (12 / 100) (22 / 100) t =
            π * (2 * step (12 / 100) (22 / 100) t - 1) + π by ring, sin_add_pi, neg_nonpos]
          exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (by linarith))
            (mul_le_of_le_one_right pi_pos.le
              (by linarith [step_le_one (12 / 100) (22 / 100) t]))
    obtain ⟨a, ha, s1, s2, s3⟩ := hA
    rw [hBC.1, hBC.2]
    have key : ∀ x : ℝ, x ^ 2 < 9 → A.1 = x → A.2 ≠ 0 := fun x hx e => by
      rw [ha] at e ⊢
      exact snd_ne_zero (by rw [e]; linarith)
    refine ⟨fun e => ?_, fun e => ?_, fun e => by norm_num at e⟩
    all_goals
      have hne0 := key _ (by norm_num) e
      simp only [sub_zero, h, motionLevel]
      rcases lt_or_ge k 2 with k2 | k2
      · rw [if_pos k2]; have := lt_of_le_of_ne (s1 k2) hne0; simp; linarith
      rw [if_neg (not_lt.2 k2)]
      rcases lt_or_ge k 4 with k4 | k4
      · rw [if_pos k4]; have := lt_of_le_of_ne (s2 k2 k4) hne0.symm; simp; linarith
      rw [if_neg (not_lt.2 k4), if_pos hk6]; have := lt_of_le_of_ne (s3 k4) hne0; simp; linarith
  obtain ⟨j, rfl⟩ : ∃ j, k = 6 + j := ⟨k - 6, by omega⟩
  obtain ⟨⟨l0, l1⟩, hl⟩ := hT.turn j (by omega)
  rcases lt_or_ge j (2 * n.natAbs) with hj | hj
  · obtain ⟨⟨r0, r1⟩, hr⟩ := hT.turn (j + 1) hj
    rw [add_assoc] at ht1
    have hA : A = (3, 0) := by
      show idealMotion n t = _
      rw [idealMotion_of_ge n ⟨by linarith, by linarith⟩,
        step_of_ge (by norm_num) (by linarith)]
      simp [polarPoint]
    have hB : B = polarPoint 2 (n * step (25 / 100) (35 / 100) t) :=
      idealMotion_add_one n ⟨by linarith, by linarith⟩
    have hC : C = (1, 0) := idealMotion_add_two n ⟨by linarith, by linarith⟩
    have hx : B.1 ≤ 2 := by
      rw [hB]; exact mul_le_of_le_one_right (by norm_num) (cos_le_one _)
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · rw [hA] at e; simp only at e; linarith
    · rw [hA, hC] at e; norm_num at e
    have hne0 : B.2 ≠ 0 := by
      rw [hC] at e; rw [hB] at e ⊢; exact snd_ne_zero (by rw [e]; norm_num)
    have mono := monotone_step (show (25 : ℝ) / 100 < 35 / 100 by norm_num)
    have m0 := mono ht0.le
    have m1' := mono ht1.le
    push_cast at hr
    rw [hC, sub_zero, hB]
    rw [hB] at hne0
    simp only [polarPoint] at hne0 ⊢
    set s := step (25 / 100) (35 / 100) t
    simp only [h, motionLevel, show ¬6 + j < 2 by omega, show ¬6 + j < 4 by omega,
      show ¬6 + j < 6 by omega, if_false, Nat.even_add, show Even 6 from ⟨3, rfl⟩, true_iff]
    by_cases hn : 0 < n
    · have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn.le
      rw [if_pos hn] at hl hr
      have hz : 2 * ((n : ℝ) * s) ∈ Icc (j : ℝ) (j + 1) := ⟨by
        linarith [mul_le_mul_of_nonneg_left m0 hn'], by
        linarith [mul_le_mul_of_nonneg_left m1' hn']⟩
      obtain ⟨he, ho⟩ := sign_sin_pi_mul j hz
      rw [show 2 * π * (↑n * s) = π * (2 * (↑n * s)) by ring] at hne0 ⊢
      have hne := mul_ne_zero_iff.1 hne0
      by_cases hev : Even j <;> simp [hev, hn]
      · linarith [lt_of_le_of_ne (he hev) hne.2.symm]
      · linarith [lt_of_le_of_ne (ho hev) hne.2]
    · have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hn
      rw [if_neg hn] at hl hr
      have hz : -(2 * ((n : ℝ) * s)) ∈ Icc (j : ℝ) (j + 1) := ⟨by
        linarith [mul_le_mul_of_nonpos_left m0 hn'], by
        linarith [mul_le_mul_of_nonpos_left m1' hn']⟩
      obtain ⟨he, ho⟩ := sign_sin_pi_mul j hz
      rw [show π * -(2 * (↑n * s)) = -(2 * π * (↑n * s)) by ring, sin_neg] at he ho
      have hne := mul_ne_zero_iff.1 hne0
      by_cases hev : Even j <;> simp [hev, hn]
      · linarith [lt_of_le_of_ne (neg_nonneg.1 (he hev)) hne.2]
      · linarith [lt_of_le_of_ne (neg_nonpos.1 (ho hev)) hne.2.symm]
  obtain rfl : j = 2 * n.natAbs := by omega
  rw [show 6 + 2 * n.natAbs + 1 = 7 + 2 * n.natAbs by omega, hT.last] at ht1
  have hcase : n = 0 ∨ 35 / 100 ≤ t := by
    rcases eq_or_ne n 0 with h0 | h0
    · exact .inl h0
    refine .inr (le_trans ?_ ht0.le)
    by_contra hlt
    have hN : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.2 h0
    have e : step (25 / 100) (35 / 100) (T (6 + 2 * n.natAbs)) = 1 := by
      rw [intCast_eq_natAbs n] at hl
      push_cast at hl
      split_ifs at hl <;> nlinarith
    rcases le_or_gt (T (6 + 2 * n.natAbs)) (25 / 100) with hle | hgt
    · rw [step_of_le (by norm_num) hle] at e; norm_num at e
    · rw [step, smoothTransition.eq_one_iff_one_le, le_div_iff₀ (by norm_num)] at e
      linarith
  obtain ⟨hab, hbc⟩ := idealMotion_late n (by linarith) ht1.le hcase
  exact ⟨fun e => absurd e hab.ne', fun e => absurd e (hbc.trans hab).ne',
    fun e => absurd e hbc.ne'⟩

end IsSchedule

lemma motionLevel_injective (n : ℤ) (k : ℕ) : Injective (motionLevel n k) := by
  intro p q e
  simp only [motionLevel] at e
  split_ifs at e <;> fin_cases p <;> fin_cases q <;> first | rfl | norm_num at e

lemma flatten_motionBlock (n : ℤ) :
    (List.ofFn fun k : Fin (7 + 2 * n.natAbs) => motionBlock n k).flatten =
      [((0 : Fin 2), true), (1, true), (1, true), (0, true), (0, true), (1, true)] ++
        List.replicate (2 * n.natAbs) ((0 : Fin 2), decide (0 < n)) := by
  set N := n.natAbs with hN
  have hmap : ∀ (M : ℕ), M ≤ 2 * N →
      ((List.range (6 + M)).map (motionBlock n)).flatten =
        [((0 : Fin 2), true), (1, true), (1, true), (0, true), (0, true), (1, true)] ++
          List.replicate M ((0 : Fin 2), decide (0 < n)) := fun M hM => by
    induction M with
    | zero => rfl
    | succ M ih =>
      have : motionBlock n (6 + M) = [((0 : Fin 2), decide (0 < n))] := by
        simp only [motionBlock]; split_ifs <;> first | omega | rfl
      rw [← add_assoc, List.range_succ, List.map_append, List.flatten_append, ih (by omega),
        List.replicate_succ', ← List.append_assoc]
      simp [this]
  have hlast : motionBlock n (6 + 2 * N) = [] := by
    simp only [motionBlock]; split_ifs <;> first | omega | rfl
  rw [List.ofFn_eq_map,
    show (List.finRange (7 + 2 * N)).map (fun k : Fin _ => motionBlock n k) =
      ((List.finRange (7 + 2 * N)).map Fin.val).map (motionBlock n) by rw [List.map_map]; rfl,
    show (List.finRange (7 + 2 * N)).map Fin.val = List.range (7 + 2 * N) from
      List.ext_getElem (by simp) (by simp), show 7 + 2 * N = 6 + 2 * N + 1 by omega,
    List.range_succ,
    List.map_append, List.flatten_append, hmap _ le_rfl]
  simp [hlast]

/-- The letters of a block carry the places over to the next places. -/
lemma motionOrder_succ (n : ℤ) {k : ℕ} (hk : k < 7 + 2 * n.natAbs) :
    motionOrder n (k + 1) =
      BraidWord.Layer.bottom (BraidWord.Layer.ofWord (motionBlock n k)) * motionOrder n k := by
  simp only [BraidWord.Layer.bottom_ofWord]
  rcases lt_or_ge k 6 with hk6 | hk6
  · interval_cases k <;> simp [motionBlock, motionOrder, BraidGroup.ofWord] <;> decide
  obtain ⟨j, rfl⟩ : ∃ j, k = 6 + j := ⟨k - 6, by omega⟩
  rcases lt_or_ge j (2 * n.natAbs) with hj | hj
  · have hL : motionBlock n (6 + j) = [((0 : Fin 2), decide (0 < n))] := by
      simp only [motionBlock]; split_ifs <;> first | omega | rfl
    rw [hL, add_assoc, motionOrder_add n hj, motionOrder_add n hj.le]
    simp only [Nat.even_add_one]
    by_cases hn : 0 < n <;> by_cases he : Even j <;>
      simp [hn, he, BraidGroup.ofWord] <;> decide
  · obtain rfl : j = 2 * n.natAbs := by omega
    have hL : motionBlock n (6 + 2 * n.natAbs) = [] := by
      simp only [motionBlock]; split_ifs <;> first | omega | rfl
    rw [hL, show 6 + 2 * n.natAbs + 1 = 7 + 2 * n.natAbs by omega, motionOrder_last,
      motionOrder_add n le_rfl, if_pos (even_two.mul_right _)]
    simp [BraidGroup.ofWord]

/-- The strand in front at each letter has the higher level. -/
lemma motionLevel_backPlace_lt (n : ℤ) {k : ℕ} (hk : k < 7 + 2 * n.natAbs)
    {l : Fin (3 - 1) × Bool} (hl : l ∈ motionBlock n k) :
    motionLevel n k ((motionOrder n k).symm (BraidWord.backPlace l)) <
      motionLevel n k ((motionOrder n k).symm (BraidWord.frontPlace l)) := by
  rcases lt_or_ge k 6 with hk6 | hk6
  · interval_cases k <;>
      simp [motionBlock] at hl <;> subst hl <;>
      simp [motionOrder, motionLevel, BraidWord.backPlace, BraidWord.frontPlace, BraidGroup.left,
        BraidGroup.right, Equiv.swap_apply_def, finRotate_symm_apply]
  obtain ⟨j, rfl⟩ : ∃ j, k = 6 + j := ⟨k - 6, by omega⟩
  simp only [motionBlock] at hl
  split_ifs at hl <;> first | omega | (simp at hl; done) | skip
  obtain rfl := List.mem_singleton.1 hl
  rw [motionOrder_add n (show j ≤ 2 * n.natAbs by omega)]
  simp only [motionLevel, show ¬6 + j < 2 by omega, show ¬6 + j < 4 by omega,
    show ¬6 + j < 6 by omega, if_false, Nat.even_add, show Even 6 from ⟨3, rfl⟩, true_iff]
  by_cases he : Even j <;> by_cases hn : 0 < n <;>
    simp [he, hn, BraidWord.backPlace, BraidWord.frontPlace, BraidGroup.left, BraidGroup.right,
      Equiv.Perm.inv_def, Equiv.swap_apply_def]

/-- The model knot is the closed link of the word read off its pushed motion. -/
theorem isIsotopic_modelKnot_motionWord (n : ℤ) :
    (modelKnot n).1.IsIsotopic (BraidWord.closedLink (n := 3)
      ([((0 : Fin 2), true), (1, true), (1, true), (0, true), (0, true), (1, true)] ++
        List.replicate (2 * n.natAbs) ((0 : Fin 2), decide (0 < n)))) := by
  obtain ⟨T, hT⟩ := exists_isSchedule n
  refine (isIsotopic_idealSystem n).trans ?_
  rw [← flatten_motionBlock n]
  refine StrandSystem.isIsotopic_closedLink_of_blocks _ (τ := fun i => T i)
    (Fin.strictMono_iff_lt_succ.2 fun i => hT.lt_succ i i.isLt) hT.zero hT.last
    (fun k => motionBlock n k) (h := fun k => motionLevel n k)
    (fun k => motionLevel_injective n k) ⟨fun i p q e => ?_, fun k t ht p q hne he => ?_⟩
    (fun i => motionOrder n i) (fun i p q => hT.fst_lt_fst (by omega)) (fun k => ?_)
    (fun k => motionOrder_succ n k.isLt) (fun k l hl => motionLevel_backPlace_lt n k.isLt hl)
  · by_contra hne
    rcases lt_or_gt_of_ne ((motionOrder n i).injective.ne hne) with hl | hl
    · exact (hT.fst_lt_fst (by omega) hl).ne e
    · exact (hT.fst_lt_fst (by omega) hl).ne' e
  · obtain ⟨ab, ac, bc⟩ := hT.levels k.isLt (t := t) (by simpa using ht)
    change (idealMotion n (t + (p : ℕ))).1 = (idealMotion n (t + (q : ℕ))).1 at he
    show 0 < ((idealMotion n (t + (p : ℕ))).2 - (idealMotion n (t + (q : ℕ))).2) *
      (motionLevel n k p - motionLevel n k q)
    fin_cases p <;> fin_cases q <;>
      first
        | exact absurd rfl hne
        | (simp at he ⊢
           first
             | nlinarith [ab he]
             | nlinarith [ac he]
             | nlinarith [bc he]
             | nlinarith [ab he.symm]
             | nlinarith [ac he.symm]
             | nlinarith [bc he.symm])
  · simp only [BraidWord.IsApart, motionBlock]
    split_ifs <;> simp

open BraidWord BraidGroup in
/-- The model of the `(-2, 3, 2n + 1)` pretzel knot is the closed braid
`σ₁^(2n + 1) σ₂ σ₁³ σ₂`. -/
theorem isIsotopic_modelKnot_closedLink (n : ℤ) :
    (modelKnot n).1.IsIsotopic (PretzelTwoThree.braidWord n).closedLink := by
  refine (isIsotopic_modelKnot_motionWord n).trans ?_
  rw [PretzelTwoThree.braidWord]
  set a : BraidGroup 3 := σ 0 with ha
  set c : BraidGroup 3 := σ 1 with hc
  have hpow : ∀ (z : ℤ), BraidGroup.ofWord (n := 3)
      (List.replicate z.natAbs ((0 : Fin 2), decide (0 < z))) = a ^ z := fun z => by
    rcases lt_or_ge 0 z with hz | hz
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz.le
      simp [BraidGroup.ofWord, show 0 < k by omega, a]
    · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hz
      simp [BraidGroup.ofWord, show ¬((k : ℤ) < 0) by omega, a]
  have hbr : a * c * a = c * a * c := σ_braid (i := (0 : Fin (3 - 1))) (j := 1) rfl
  have hcomm : Commute a (c * a * a * c) := by
    show a * (c * a * a * c) = c * a * a * c * a
    calc a * (c * a * a * c) = a * c * a * (a * c) := by simp [mul_assoc]
      _ = c * a * c * (a * c) := by rw [hbr]
      _ = c * a * (c * a * c) := by simp [mul_assoc]
      _ = c * a * (a * c * a) := by rw [← hbr]
      _ = c * a * a * c * a := by simp [mul_assoc]
  refine (isIsotopic_closedLink_conj (a * c * a⁻¹)⁻¹ ?_).symm
  have e1 := hpow (2 * n + 1)
  have e2 : BraidGroup.ofWord (n := 3)
      (List.replicate (2 * n.natAbs) ((0 : Fin 2), decide (0 < n))) = a ^ (2 * n) := by
    rw [← hpow (2 * n), Int.natAbs_mul]
    simp
  rw [ofWord_append (n := 3), ofWord_append (n := 3), e1, e2]
  simp only [ofWord_cons (n := 3), ofWord_nil (n := 3), cond_true, mul_one]
  show (a * (c * (c * (a * (a * c))))) * a ^ (2 * n) = _
  have hk := (hcomm.zpow_left (2 * n)).eq
  rw [inv_inv, eq_comm, mul_inv_eq_iff_eq_mul]
  calc a * c * a⁻¹ * (a ^ (2 * n + 1) * (c * (a * (a * (a * c))))) =
        a * c * (a ^ (2 * n) * (c * (a * (a * (a * c))))) := by
        rw [zpow_add_one, ((Commute.refl a).zpow_left (2 * n)).eq]; simp [mul_assoc]
    _ = a * c * (a ^ (2 * n) * (c * a * a * c) * (c⁻¹ * (a * c))) := by simp [mul_assoc]
    _ = a * c * ((c * a * a * c) * a ^ (2 * n) * (c⁻¹ * (a * c))) := by rw [hk]
    _ = _ := by
      have : c⁻¹ * (a * c) = a * (c * a⁻¹) := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc c, ← mul_assoc (c * a), ← hbr]
        simp [mul_assoc]
      rw [this]
      simp [mul_assoc]

end Canon.PretzelTwoThree

namespace Canon

/-- A `(-2, 3, 2n + 1)` pretzel knot is the model knot, orientation aside. -/
theorem Knot.IsPretzel.isIsotopicUnoriented_modelKnot {n : ℤ} {K : Knot}
    (h : K.IsPretzel [-2, 3, 2 * n + 1]) :
    K.1.IsIsotopicUnoriented (PretzelTwoThree.modelKnot n).1 :=
  h.isIsotopicUnoriented_closedLink.symm.trans
    (PretzelTwoThree.isIsotopic_modelKnot_closedLink n).symm.isIsotopicUnoriented

end Canon

end
