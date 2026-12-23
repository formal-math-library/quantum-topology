import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.GermAngles
import Canon.Other.Proofs.Lemmas.Knot.PolygonDiagram.Totals

/-!
# The quarter turns along a component of a drawing

From a place of a component that is no visit, the quarter turns of the push-offs into the two
surfaces are counted along the component, one on each step that leaves or enters a visit. Between
the places the count runs linearly, or jumps by halves at the two ends of such a step. A half turn
on either count is a twist that is whole exactly at the visits.

## Main definitions

* `Canon.LinkDiagram.PathDrawing.turnSum`, `Canon.LinkDiagram.PathDrawing.turnProgress`,
  `Canon.LinkDiagram.PathDrawing.turnMean`, `Canon.LinkDiagram.PathDrawing.visitTime`.

## Main results

* `Canon.LinkDiagram.PathDrawing.exists_progress_step`: both counts on one step.
* `Canon.LinkDiagram.PathDrawing.isTwistLift_turnProgress`
-/

noncomputable section

open Set Function Finset Real
open Canon.Flyping (ramp shiftExtend IsTwistLift)

namespace Canon.LinkDiagram.PathDrawing

variable {D : LinkDiagram} (P : D.PathDrawing) (i : Fin P.numPolygons) (a : ℕ)

/-- The quarter turns on the first `j` steps from a place of a component. -/
def turnSum (j : ℕ) : ℤ := ∑ l ∈ Finset.range j, P.turnStep (P.place i (a + l))

/-- The count of quarter turns in the parameter, linear on each step. -/
def turnProgress : ℝ → ℝ :=
  shiftExtend (2 * P.visitCount i) fun t => ∑ l ∈ Finset.range (P.size i),
    (P.turnStep (P.place i (a + l)) : ℝ) * ramp ((l : ℝ) / P.size i) ((l + 1 : ℝ) / P.size i) t

/-- The count of quarter turns that stands halfway inside each step. -/
def turnMean (t : ℝ) : ℝ :=
  (P.turnProgress i a (⌊(P.size i : ℝ) * t⌋ / P.size i) +
    P.turnProgress i a (⌈(P.size i : ℝ) * t⌉ / P.size i)) / 2

/-- The step at which the count first reaches the odd number `2 * l + 1`. -/
def visitTime (l : ℕ) : ℕ := sInf {j | (2 * l + 1 : ℤ) ≤ P.turnSum i a j}

variable {P i a}

/-- A step that leaves a visit is a quarter turn. -/
theorem turnStep_of_visit {x : P.Place} (h : (x.2 : ℕ) = 0) : P.turnStep x = 1 := by
  rw [turnStep, if_pos h, if_neg]
  · rfl
  rw [show P.next x = P.nextFun x from rfl, nextFun,
    dif_pos (by have := P.two_le_length x.1; omega)]
  simp

/-- The count grows by nought or one on each step. -/
theorem turnSum_succ (j : ℕ) :
    P.turnSum i a (j + 1) = P.turnSum i a j + P.turnStep (P.place i (a + j)) := by
  rw [turnSum, Finset.sum_range_succ]
  rfl

/-- The count does not go down. -/
theorem turnSum_mono : Monotone (P.turnSum i a) := monotone_nat_of_le_succ fun j => by
  rw [turnSum_succ]
  rcases P.turnStep_mem (P.place i (a + j)) with h | h <;> omega

/-- The visit that starts the path of a place is on its component. -/
theorem mk_atVisit (x : P.Place) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid P.next) (P.atVisit x.1) = Quotient.mk _ x := by
  obtain ⟨w, b, hb⟩ := x
  have key : ∀ c (hc : c < P.length w), P.next^[c] (P.atVisit w) = ⟨w, c, hc⟩ := by
    intro c
    induction c with
    | zero => exact fun _ => rfl
    | succ c ih =>
      intro hc
      rw [iterate_succ_apply', ih (by omega),
        show P.next ⟨w, c, _⟩ = P.nextFun ⟨w, c, Nat.lt_of_succ_lt hc⟩ from rfl, nextFun,
        dif_pos hc]
  refine Quotient.sound ⟨(b : ℤ), ?_⟩
  rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
  exact key b hb

/-- Every component is visited. -/
theorem visitCount_pos : 0 < P.visitCount i :=
  Nat.card_pos_iff.2 ⟨⟨⟨_, (mk_atVisit _).trans (P.mk_place i 0)⟩⟩, inferInstance⟩

/-- Round the component there are two quarter turns for each visit. -/
theorem turnSum_size : P.turnSum i a (P.size i) = 2 * P.visitCount i := by
  have key : ∀ b, P.turnSum i (b + 1) (P.size i) = P.turnSum i b (P.size i) := fun b => by
    have h := sum_range_succ' (fun l => P.turnStep (P.place i (b + l))) (P.size i)
    rw [sum_range_succ, P.place_add_size, add_zero] at h
    simp only [turnSum, add_right_comm b 1, add_assoc]
    simpa using h.symm
  induction a with
  | zero => simpa [turnSum] using P.sum_turnStep i
  | succ b ih => rw [key, ih]

/-- From a place that is no visit the count is odd just at the visits. -/
theorem odd_turnSum_iff (ha : ((P.place i a).2 : ℕ) ≠ 0) (j : ℕ) :
    Odd (P.turnSum i a j) ↔ ((P.place i (a + j)).2 : ℕ) = 0 := by
  induction j with
  | zero => simp [turnSum, ha]
  | succ j ih =>
    rw [turnSum_succ, ← add_assoc, place_succ]
    by_cases h1 : ((P.place i (a + j)).2 : ℕ) = 0
    · have h2 : ((P.next (P.place i (a + j))).2 : ℕ) ≠ 0 := by
        rw [show P.next (P.place i (a + j)) = P.nextFun (P.place i (a + j)) from rfl, nextFun,
          dif_pos (by have := P.two_le_length (P.place i (a + j)).1; omega)]
        simp
      rw [turnStep_of_visit h1]
      simp [ih, h1, h2]
    · by_cases h2 : ((P.next (P.place i (a + j))).2 : ℕ) = 0
      · simp only [turnStep, h1, h2, if_false, if_true, zero_add, iff_true]
        exact (Int.not_odd_iff_even.1 fun h => h1 (ih.1 h)).add_one
      · simp [turnStep, h1, h2, ih]

/-- Spokes with quarter turns in the forward sense stand at the count. -/
theorem IsQuarterTurning.modEq_turnSum {S : P.Place → EuclideanSpace ℝ (Fin 3)} {e : P.Place → ℤ}
    (h : P.IsQuarterTurning S e 1) (j : ℕ) :
    e (P.place i (a + j)) ≡ e (P.place i a) + P.turnSum i a j [ZMOD 4] := by
  induction j with
  | zero => simp [turnSum]
  | succ j ih =>
    rw [turnSum_succ, ← add_assoc a, place_succ, ← add_assoc]
    refine (h.next_eq _).trans ?_
    rw [one_mul]
    exact ih.add_right _

/-- The ramps of the count fit at the ends of the period. -/
private theorem turnRamp_fit :
    (∑ l ∈ Finset.range (P.size i), (P.turnStep (P.place i (a + l)) : ℝ) *
      ramp ((l : ℝ) / P.size i) ((l + 1 : ℝ) / P.size i) 1) =
    (∑ l ∈ Finset.range (P.size i), (P.turnStep (P.place i (a + l)) : ℝ) *
      ramp ((l : ℝ) / P.size i) ((l + 1 : ℝ) / P.size i) 0) + 2 * P.visitCount i := by
  have hm : (0 : ℝ) < P.size i := Nat.cast_pos.2 (P.size_pos i)
  have hlt : ∀ l : ℕ, (l : ℝ) / P.size i < (l + 1 : ℝ) / P.size i := fun l =>
    (div_lt_div_iff_of_pos_right hm).2 (lt_add_one _)
  have h := congrArg (Int.cast (R := ℝ)) (turnSum_size (P := P) (i := i) (a := a))
  simp only [turnSum, Int.cast_sum] at h
  push_cast at h
  rw [← h, Finset.sum_eq_zero (f := fun l => _ * ramp _ _ (0 : ℝ)) fun l _ => by
    rw [Flyping.ramp_of_le (hlt l) (by positivity), mul_zero], zero_add]
  exact Finset.sum_congr rfl fun l hl => by
    rw [Flyping.ramp_of_ge (hlt l) (by
      rw [div_le_one hm]; exact_mod_cast Finset.mem_range.1 hl), mul_one]

variable (P i a) in
/-- The linear count is continuous. -/
theorem continuous_turnProgress : Continuous (P.turnProgress i a) := by
  exact Flyping.continuous_shiftExtend (continuous_finsetSum _ fun l _ =>
    continuous_const.mul (Flyping.continuous_ramp _ _)) turnRamp_fit

/-- The linear count gains twice the number of visits in a period. -/
theorem turnProgress_add_one (x : ℝ) :
    P.turnProgress i a (x + 1) = P.turnProgress i a x + 2 * P.visitCount i :=
  Flyping.shiftExtend_add_one x

/-- The halfway count gains as much. -/
theorem turnMean_add_one (x : ℝ) :
    P.turnMean i a (x + 1) = P.turnMean i a x + 2 * P.visitCount i := by
  have hm : (P.size i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (P.size_pos i).ne'
  have key : ∀ z : ℤ, ((z + (P.size i : ℤ) : ℤ) : ℝ) / P.size i = (z : ℝ) / P.size i + 1 :=
    fun z => by push_cast; field_simp
  rw [turnMean, turnMean, mul_add, mul_one, ← Int.cast_natCast (R := ℝ), Int.floor_add_intCast,
    Int.ceil_add_intCast, Int.cast_natCast, key, key, turnProgress_add_one, turnProgress_add_one]
  ring

/-- The count at the parameters of the first period. -/
theorem turnProgress_of_lt {j : ℕ} (hj : j < P.size i) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    P.turnProgress i a ((j + τ) / P.size i) =
      P.turnSum i a j + τ * P.turnStep (P.place i (a + j)) := by
  have hm : (0 : ℝ) < P.size i := Nat.cast_pos.2 (P.size_pos i)
  have hlt : ∀ l : ℕ, (l : ℝ) / P.size i < (l + 1 : ℝ) / P.size i := fun l =>
    (div_lt_div_iff_of_pos_right hm).2 (lt_add_one _)
  have hmem : ((j : ℝ) + τ) / P.size i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith [hτ.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) hm.le, ?_⟩
    rw [div_le_one hm]
    have : (j : ℝ) + 1 ≤ P.size i := by exact_mod_cast hj
    linarith [hτ.2]
  have hfit : ∀ l < P.size i, (P.turnStep (P.place i (a + l)) : ℝ) *
      ramp ((l : ℝ) / P.size i) ((l + 1 : ℝ) / P.size i) ((j + τ) / P.size i) =
      if l < j then (P.turnStep (P.place i (a + l)) : ℝ)
      else if l = j then τ * P.turnStep (P.place i (a + l)) else 0 := fun l _ => by
    split_ifs with h1 h2
    · rw [Flyping.ramp_of_ge (hlt l) ((div_le_div_iff_of_pos_right hm).2 (by
        have : (l : ℝ) + 1 ≤ j := by exact_mod_cast h1
        linarith [hτ.1])), mul_one]
    · subst h2
      rw [Flyping.ramp_of_mem (hlt l) ⟨(div_le_div_iff_of_pos_right hm).2 (by linarith [hτ.1]),
        (div_le_div_iff_of_pos_right hm).2 (by linarith [hτ.2])⟩]
      field_simp
      ring
    · rw [Flyping.ramp_of_le (hlt l) ((div_le_div_iff_of_pos_right hm).2 (by
        have : (j : ℝ) + 1 ≤ l := by exact_mod_cast (show j + 1 ≤ l by omega)
        linarith [hτ.2])), mul_zero]
  rw [turnProgress, Flyping.shiftExtend_of_mem turnRamp_fit hmem,
    Finset.sum_congr rfl fun l hl => hfit l (Finset.mem_range.1 hl)]
  obtain ⟨d, hd⟩ : ∃ d, P.size i = j + 1 + d := ⟨P.size i - (j + 1), by omega⟩
  rw [hd, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_eq_zero (s := Finset.range d)
    fun l _ => by rw [if_neg (by omega), if_neg (by omega)], add_zero, if_neg (lt_irrefl j),
    if_pos rfl, turnSum, Int.cast_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun l hl => if_pos (Finset.mem_range.1 hl))

/-- **The counts on one step.** On each step both counts start at a whole number, odd just at the
visits, and grow by that step's quarters: linearly, or by halves at both ends. -/
theorem exists_progress_step (ha : ((P.place i a).2 : ℕ) ≠ 0) (j : ℤ) :
    let k := (j % (P.size i : ℤ)).toNat
    ∃ s : ℤ, (Odd s ↔ ((P.place i (a + k)).2 : ℕ) = 0) ∧
      (∀ {S : P.Place → EuclideanSpace ℝ (Fin 3)} {e : P.Place → ℤ},
        P.IsQuarterTurning S e 1 →
          e (P.place i (a + k)) ≡ e (P.place i a) + s [ZMOD 4]) ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        P.turnProgress i a ((j + τ) / P.size i) =
            s + τ * P.turnStep (P.place i (a + k)) ∧
          P.turnMean i a ((j + τ) / P.size i) =
            s + (if τ = 0 then 0 else if τ = 1 then 1 else 1 / 2) *
              P.turnStep (P.place i (a + k)) := by
  have hm : (0 : ℤ) < P.size i := by exact_mod_cast P.size_pos i
  have hm' : (P.size i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (P.size_pos i).ne'
  set c := j / (P.size i : ℤ) with hc
  intro k
  have hk0 : (k : ℤ) = j % (P.size i : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg j hm.ne')
  have hkm : k < P.size i := by have := Int.emod_lt_of_pos j hm; omega
  have hj : j = (k : ℤ) + (P.size i : ℤ) * c := by rw [hk0]; exact (Int.emod_add_mul_ediv _ _).symm
  have hper := fun y => Flyping.add_intCast_of_add_one
    (turnProgress_add_one (P := P) (i := i) (a := a)) y c
  set s := P.turnSum i a k + 2 * P.visitCount i * c
  have hval : ∀ τ ∈ Set.Icc (0 : ℝ) 1, P.turnProgress i a ((j + τ) / P.size i) =
      s + τ * P.turnStep (P.place i (a + k)) := fun τ hτ => by
    rw [show ((j : ℝ) + τ) / P.size i = ((k : ℝ) + τ) / P.size i + c by
      rw [hj]; push_cast; field_simp; ring, hper, turnProgress_of_lt hkm hτ]
    push_cast [s]
    ring
  refine ⟨s, ?_, fun hq => ?_, fun τ hτ => ⟨hval τ hτ, ?_⟩⟩
  · rw [← odd_turnSum_iff ha, show s = P.turnSum i a k + 2 * (P.visitCount i * c) by
      simp only [s]; ring]
    simp [Int.odd_add]
  · obtain ⟨w, hw⟩ := hq.even_visitCount i
    refine (hq.modEq_turnSum k).trans (Int.ModEq.add_left _ ?_)
    rw [Int.modEq_iff_dvd]
    exact ⟨w * c, by simp only [s, hw]; push_cast; ring⟩
  · have h0 := hval 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hval 1 ⟨zero_le_one, le_rfl⟩
    rw [add_zero, zero_mul, add_zero] at h0
    rw [one_mul] at h1
    have hx : (P.size i : ℝ) * ((j + τ) / P.size i) = j + τ := mul_div_cancel₀ _ hm'
    rw [turnMean, hx]
    rcases hτ.1.eq_or_lt with rfl | hτ0
    · rw [add_zero, Int.floor_intCast, Int.ceil_intCast, h0, if_pos rfl]
      ring
    rcases hτ.2.eq_or_lt with rfl | hτ1
    · rw [show (j : ℝ) + 1 = ((j + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast,
        Int.ceil_intCast, if_neg one_ne_zero, if_pos rfl]
      push_cast
      rw [h1]
      ring
    · rw [Int.floor_intCast_add, Int.ceil_intCast_add, Int.floor_eq_zero_iff.2 ⟨hτ0.le, hτ1⟩,
        show ⌈τ⌉ = 1 from Int.ceil_eq_iff.2 ⟨by simpa using hτ0, by simpa using hτ1.le⟩,
        if_neg hτ0.ne', if_neg hτ1.ne, add_zero]
      push_cast
      rw [h0, h1]
      ring

/-- The step of the first `2 * l + 1` quarters is a visit inside the period, reached once. -/
theorem visitTime_spec (ha : ((P.place i a).2 : ℕ) ≠ 0) {l : ℕ} (hl : l < P.visitCount i) :
    0 < P.visitTime i a l ∧ P.visitTime i a l < P.size i ∧
      P.turnSum i a (P.visitTime i a l) = 2 * l + 1 ∧
      ∀ j, P.turnSum i a j = 2 * l + 1 → j = P.visitTime i a l := by
  have hmem : P.size i ∈ {j | (2 * l + 1 : ℤ) ≤ P.turnSum i a j} := by
    show (2 * l + 1 : ℤ) ≤ _
    rw [turnSum_size]
    omega
  have hle : P.visitTime i a l ≤ P.size i := Nat.sInf_le hmem
  have hj : (2 * l + 1 : ℤ) ≤ P.turnSum i a (P.visitTime i a l) := Nat.sInf_mem ⟨_, hmem⟩
  have h0 : 0 < P.visitTime i a l := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h, turnSum, Finset.sum_range_zero] at hj
    omega
  have heq : P.turnSum i a (P.visitTime i a l) = 2 * l + 1 := by
    refine le_antisymm ?_ hj
    obtain ⟨b, hb⟩ : ∃ b, P.visitTime i a l = b + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
    have : ¬(2 * l + 1 : ℤ) ≤ P.turnSum i a b :=
      Nat.notMem_of_lt_sInf (show b < P.visitTime i a l by omega)
    rw [hb, turnSum_succ]
    rcases P.turnStep_mem (P.place i (a + b)) with h | h <;> omega
  refine ⟨h0, hle.lt_of_ne fun e => ?_, heq, fun j hj' => ?_⟩
  · rw [e, turnSum_size] at heq
    omega
  · refine le_antisymm (not_lt.1 fun hlt => ?_) (Nat.sInf_le hj'.ge)
    have hv : ((P.place i (a + P.visitTime i a l)).2 : ℕ) = 0 :=
      (odd_turnSum_iff ha _).1 (heq ▸ ⟨l, rfl⟩)
    have := turnSum_mono (P := P) (i := i) (a := a) (Nat.succ_le_of_lt hlt)
    rw [turnSum_succ, turnStep_of_visit hv, heq, hj'] at this
    omega

/-- The visits of a period are the steps so reached. -/
theorem exists_visitTime_eq (ha : ((P.place i a).2 : ℕ) ≠ 0) {j : ℕ} (hj : j < P.size i) :
    ((P.place i (a + j)).2 : ℕ) = 0 ↔ ∃ l < P.visitCount i, P.visitTime i a l = j := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (odd_turnSum_iff ha j).2 h
    have h0 : P.turnSum i a 0 ≤ P.turnSum i a j := turnSum_mono j.zero_le
    have h1 := turnSum_mono (P := P) (i := i) (a := a) (Nat.succ_le_of_lt hj)
    rw [turnSum_succ, turnStep_of_visit h, turnSum_size] at h1
    simp only [turnSum, Finset.sum_range_zero] at h0
    refine ⟨z.toNat, by simp only [turnSum] at hz h1; omega, ((visitTime_spec ha (by
      simp only [turnSum] at hz h1; omega)).2.2.2 j ?_).symm⟩
    simp only [turnSum] at hz h1 ⊢
    omega
  · rintro ⟨l, hl, rfl⟩
    exact (odd_turnSum_iff ha _).1 ((visitTime_spec ha hl).2.2.1 ▸ ⟨l, rfl⟩)

/-- The visits come in order. -/
theorem visitTime_lt (ha : ((P.place i a).2 : ℕ) ≠ 0) {l : ℕ} (hl : l + 1 < P.visitCount i) :
    P.visitTime i a l < P.visitTime i a (l + 1) := by
  by_contra h
  have h' := turnSum_mono (P := P) (i := i) (a := a) (not_lt.1 h)
  rw [(visitTime_spec ha (Nat.lt_of_succ_lt hl)).2.2.1, (visitTime_spec ha hl).2.2.1] at h'
  omega

/-- **A half turn on the count is a twist with the visits as times.** -/
theorem isTwistLift_turnProgress (ha : ((P.place i a).2 : ℕ) ≠ 0) :
    IsTwistLift (P.visitCount i - 1)
      (fun l => (((P.visitTime i a l : ℚ) / P.size i : ℚ) : ℝ))
      fun t => π * P.turnProgress i a t - π := by
  have hv := visitCount_pos (P := P) (i := i)
  have hm : (0 : ℝ) < P.size i := Nat.cast_pos.2 (P.size_pos i)
  have hnat : ∀ j < P.size i, P.turnProgress i a ((j : ℝ) / P.size i) = P.turnSum i a j :=
    fun j hj => by simpa using turnProgress_of_lt hj (τ := 0) ⟨le_rfl, zero_le_one⟩
  have h0 : P.turnProgress i a 0 = 0 := by simpa [turnSum] using hnat 0 (P.size_pos i)
  refine ⟨(continuous_const.mul (continuous_turnProgress P i a)).sub continuous_const,
    fun x => ?_, ?_, fun l hl => ?_, fun x hx k hk => ?_⟩
  · rw [turnProgress_add_one]
    push_cast [Nat.cast_sub (show 1 ≤ P.visitCount i from hv)]
    ring
  · rw [h0]
    constructor <;> linarith [pi_pos]
  · obtain ⟨-, hlt, heq, -⟩ := visitTime_spec ha (show l < P.visitCount i by omega)
    push_cast
    rw [hnat _ hlt, heq]
    push_cast
    ring
  have hk' : P.turnProgress i a x = 2 * k + 1 := by
    have : π * (P.turnProgress i a x - (2 * k + 1)) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left pi_ne_zero]
  rcases hx.2.eq_or_lt with rfl | hx1
  · exfalso
    have := turnProgress_add_one (P := P) (i := i) (a := a) 0
    rw [zero_add, hk', h0, zero_add] at this
    have : (2 * k + 1 : ℤ) = 2 * (P.visitCount i : ℤ) := by exact_mod_cast this
    omega
  obtain ⟨j, τ, hj, hτ, rfl⟩ : ∃ (j : ℕ) (τ : ℝ), j < P.size i ∧ τ ∈ Set.Ico (0 : ℝ) 1 ∧
      x = ((j : ℝ) + τ) / P.size i := by
    refine ⟨⌊(P.size i : ℝ) * x⌋₊, (P.size i : ℝ) * x - ⌊(P.size i : ℝ) * x⌋₊, ?_,
      ⟨sub_nonneg.2 (Nat.floor_le (mul_nonneg hm.le hx.1)), ?_⟩, ?_⟩
    · rw [Nat.floor_lt (mul_nonneg hm.le hx.1)]
      nlinarith
    · linarith [Nat.lt_floor_add_one ((P.size i : ℝ) * x)]
    · rw [add_sub_cancel, mul_div_cancel_left₀ _ hm.ne']
  rw [turnProgress_of_lt hj ⟨hτ.1, hτ.2.le⟩] at hk'
  rcases P.turnStep_mem (P.place i (a + j)) with h | h <;> rw [h] at hk' <;> push_cast at hk'
  · rw [mul_zero, add_zero] at hk'
    have hodd : P.turnSum i a j = 2 * k + 1 := by exact_mod_cast hk'
    have := turnStep_of_visit ((odd_turnSum_iff ha j).1 ⟨k, hodd⟩)
    omega
  · have hz : ((2 * k + 1 - P.turnSum i a j : ℤ) : ℝ) = τ := by push_cast; linarith
    have l1 : (0 : ℤ) ≤ 2 * k + 1 - P.turnSum i a j := by exact_mod_cast (hz ▸ hτ.1)
    have l2 : 2 * k + 1 - P.turnSum i a j < (1 : ℤ) := by exact_mod_cast (hz ▸ hτ.2)
    have hodd : P.turnSum i a j = 2 * k + 1 := by omega
    have hτ0 : τ = 0 := by rw [← hz, hodd]; simp
    subst hτ0
    obtain ⟨l, hl, rfl⟩ := (exists_visitTime_eq ha hj).1 ((odd_turnSum_iff ha j).1 ⟨k, hodd⟩)
    exact ⟨l, by omega, by push_cast; ring⟩

end Canon.LinkDiagram.PathDrawing
