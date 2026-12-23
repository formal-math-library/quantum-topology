import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.GermAngles
import Mathlib.Algebra.Field.Subfield.Basic

/-!
# The wanted angles of the two strips

The carried strip is the black one of the source, and it has to lean to the white side first on
the first edge. So its angle is the front angle read from the other side, `π - front`, and the
angle of its companion in the white surface is `π - back`, the twist more.

## Main definitions

* `Canon.Flyping.GermSchedule.carried`, `Canon.Flyping.GermSchedule.companion`

## Main results

* `Canon.Flyping.GermSchedule.sin_carried_eq_zero_iff`,
  `Canon.Flyping.GermSchedule.exists_levelTimes`
* `Canon.Flyping.GermSchedule.cos_carried_twistCrossing`,
  `Canon.Flyping.GermSchedule.cos_carried_edge`
-/

noncomputable section

open Set Real Finset

namespace Canon.Flyping.GermSchedule

variable (S : GermSchedule)

/-- The wanted angle of the carried strip. -/
def carried (x : ℝ) : ℝ := π - S.front x

/-- The wanted angle of the companion of the carried strip. -/
def companion (x : ℝ) : ℝ := π - S.back x

/-- The companion is the twist ahead of the carried strip. -/
theorem companion_sub_twist (x : ℝ) : S.companion x - S.twist x = S.carried x := by
  simp only [companion, carried, back]
  ring

/-- The companion's angle is continuous. -/
theorem continuous_companion : Continuous S.companion :=
  continuous_const.sub S.continuous_back

/-- The carried strip's angle is continuous. -/
theorem continuous_carried : Continuous S.carried :=
  continuous_const.sub S.continuous_front

/-- The turns of the companion in a period. -/
theorem companion_add_one (x : ℝ) :
    S.companion (x + 1) = S.companion x +
      2 * π * ((((S.lastVisit + 1) + (S.halfEdges + 1) : ℕ) - (S.degree : ℤ) : ℤ) : ℝ) := by
  simp only [companion, S.back_add_one]
  push_cast
  ring

/-- A whole number of periods changes neither sine nor cosine of the two angles. -/
theorem sin_cos_add_intCast (c : Bool) (x : ℝ) (n : ℤ) :
    sin ((bif c then S.carried else S.companion) (x + n)) =
        sin ((bif c then S.carried else S.companion) x) ∧
      cos ((bif c then S.carried else S.companion) (x + n)) =
        cos ((bif c then S.carried else S.companion) x) := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ y, (bif c then S.carried else S.companion) (y + 1) =
      (bif c then S.carried else S.companion) y + 2 * π * k := by
    cases c
    · exact ⟨_, S.companion_add_one⟩
    · refine ⟨(S.halfEdges + 1 : ℕ) - (S.degree : ℤ), fun y => ?_⟩
      simp only [cond_true, carried, S.front_add_one]
      push_cast
      ring
  rw [add_intCast_of_add_one hk,
    show (n : ℝ) * (2 * π * k) = ((n * k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
    sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

/-- The heights of the carried strip are those of the front strip. -/
theorem sin_carried (x : ℝ) : sin (S.carried x) = sin (S.front x) := sin_pi_sub _

/-- The carried strip leans to the other side than the front strip. -/
theorem cos_carried (x : ℝ) : cos (S.carried x) = -cos (S.front x) := cos_pi_sub _

/-- The carried strip is level at the crossings of the twist interval and in the middle of the
intervals of the later edges only. -/
theorem sin_carried_eq_zero_iff {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    sin (S.carried x) = 0 ↔ (∃ l < S.twistSteps, x = S.twistCrossing l) ∨
      ∃ j ≤ 2 * S.halfEdges, x = (S.edgeStart j + S.edgeEnd j) / 2 := by
  rw [sin_carried, S.sin_front_eq_zero_iff hx]

/-- At the visits of the other drawing both strips point up. -/
theorem sin_carried_visit {l : ℕ} (hl : l ≤ S.lastVisit) :
    sin (S.carried (S.z l)) = 1 ∧ sin (S.companion (S.z l)) = 1 := by
  obtain ⟨h0, h1⟩ := S.z_mem hl
  have hf : S.front (S.z l) = π / 2 := by
    rw [S.front_of_le h0.le (by linarith [S.twistStart_lt, S.twistEnd_lt, S.close_lt]),
      ramp_of_le S.twistStart_lt h1.le]
    ring
  refine ⟨by rw [sin_carried, hf, sin_pi_div_two], ?_⟩
  rw [companion, sin_pi_sub, back, hf, S.isTwistLift_twist.value l hl,
    show π / 2 - 2 * π * l = π / 2 + ((-l : ℤ) : ℝ) * (2 * π) by push_cast; ring,
    sin_add_int_mul_two_pi, sin_pi_div_two]

/-- If the times are rational, so are the times at which one of the two strips is level; these
are finitely many up to whole shifts, inside the first interval or one of a later edge. -/
theorem exists_levelTimes
    (hz : ∀ l ≤ S.lastVisit, S.z l ∈ (Rat.castHom ℝ).fieldRange)
    (hts : S.twistStart ∈ (Rat.castHom ℝ).fieldRange)
    (hte : S.twistEnd ∈ (Rat.castHom ℝ).fieldRange) (hc : S.close ∈ (Rat.castHom ℝ).fieldRange)
    (he : ∀ j ≤ 2 * S.halfEdges, S.edgeStart j ∈ (Rat.castHom ℝ).fieldRange ∧
      S.edgeEnd j ∈ (Rat.castHom ℝ).fieldRange) :
    ∃ A : Finset ℚ, (∀ y ∈ A, (y : ℝ) ∈ Icc (0 : ℝ) 1 ∧
        (sin (S.carried y) = 0 ∨ sin (S.companion y) = 0) ∧
        ((y : ℝ) ∈ Ioo (S.z 0) S.close ∨
          ∃ j ≤ 2 * S.halfEdges, (y : ℝ) ∈ Ioo (S.edgeStart j) (S.edgeEnd j))) ∧
      ∀ x : ℝ, sin (S.carried x) = 0 ∨ sin (S.companion x) = 0 →
        ∃ y ∈ A, ∃ m : ℤ, x = y + m := by
  classical
  let Zero : ℝ → Prop := fun x => x ∈ Icc (0 : ℝ) 1 ∧
    (sin (S.carried x) = 0 ∨ sin (S.companion x) = 0)
  have hcases : ∀ x, Zero x → (x ∈ (Rat.castHom ℝ).fieldRange) ∧
      (x ∈ Ioo (S.z 0) S.close ∨
        ∃ j ≤ 2 * S.halfEdges, x ∈ Ioo (S.edgeStart j) (S.edgeEnd j)) := by
    rintro x ⟨hx, h⟩
    have o1 := S.z_lt_twistStart
    have o2 := S.twistStart_lt
    have o3 := S.twistEnd_lt
    have hcast : ∀ k : ℕ, (k : ℝ) ∈ (Rat.castHom ℝ).fieldRange := natCast_mem _
    have first : ∀ {y : ℝ}, S.z 0 < y → y < S.close → y ∈ Ioo (S.z 0) S.close := fun a b => ⟨a, b⟩
    have twist : ∀ l < S.twistSteps, S.twistCrossing l ∈ (Rat.castHom ℝ).fieldRange ∧
        S.twistCrossing l ∈ Ioo (S.z 0) S.close := fun l hl => by
      obtain ⟨a, b⟩ := S.twistCrossing_mem hl
      refine ⟨?_, first (by linarith [S.z_le (Nat.zero_le S.lastVisit) le_rfl]) (by linarith)⟩
      exact add_mem hts (mul_mem (sub_mem hte hts) (div_mem
        (by exact_mod_cast hcast (2 * l + 1)) (by exact_mod_cast hcast (2 * S.twistSteps))))
    have edge : ∀ j ≤ 2 * S.halfEdges, ∀ w : ℚ, 0 < w → w < 1 →
        S.edgeStart j + (w : ℝ) * (S.edgeEnd j - S.edgeStart j) ∈ (Rat.castHom ℝ).fieldRange ∧
        S.edgeStart j + (w : ℝ) * (S.edgeEnd j - S.edgeStart j) ∈
          Ioo (S.edgeStart j) (S.edgeEnd j) := fun j hj w hw hw' => by
      have h1 : (0 : ℝ) < w := by exact_mod_cast hw
      have h2 : (w : ℝ) < 1 := by exact_mod_cast hw'
      have h3 := sub_pos.2 (S.edgeStart_lt j hj)
      refine ⟨add_mem (he j hj).1 (mul_mem ⟨w, rfl⟩ (sub_mem (he j hj).2 (he j hj).1)), ?_, ?_⟩ <;>
        nlinarith
    rcases h with h | h
    · rcases (S.sin_carried_eq_zero_iff hx).1 h with ⟨l, hl, rfl⟩ | ⟨j, hj, rfl⟩
      · exact ⟨(twist l hl).1, .inl (twist l hl).2⟩
      · obtain ⟨a, b⟩ := edge j hj (1 / 2) (by norm_num) (by norm_num)
        rw [show (S.edgeStart j + S.edgeEnd j) / 2 =
          S.edgeStart j + ((1 / 2 : ℚ) : ℝ) * (S.edgeEnd j - S.edgeStart j) by push_cast; ring]
        exact ⟨a, .inr ⟨j, hj, b⟩⟩
    · rw [companion, sin_pi_sub, S.sin_back_eq_zero_iff hx] at h
      rcases h with ⟨i, hi, h⟩ | rfl | ⟨l, hl, rfl⟩ | rfl | ⟨j, hj, rfl⟩
      · have hi' := S.z_lt i hi
        have h0 := S.z_le i.zero_le hi.le
        have h1 := (S.z_mem (show i + 1 ≤ S.lastVisit from hi)).2
        have hmem : ∀ w : ℚ, S.z i + (w : ℝ) * (S.z (i + 1) - S.z i) ∈
            (Rat.castHom ℝ).fieldRange := fun w =>
          add_mem (hz i hi.le) (mul_mem ⟨w, rfl⟩ (sub_mem (hz _ hi) (hz i hi.le)))
        rcases h with rfl | rfl
        · refine ⟨?_, .inl (first (by linarith) (by linarith))⟩
          convert hmem (1 / 4) using 1
          push_cast; ring
        · refine ⟨?_, .inl (first (by linarith) (by linarith))⟩
          convert hmem (3 / 4) using 1
          push_cast; ring
      · exact ⟨div_mem (add_mem (hz _ le_rfl) hts) (by exact_mod_cast hcast 2), .inl (first
          (by linarith [S.z_le (Nat.zero_le S.lastVisit) le_rfl]) (by linarith))⟩
      · exact ⟨(twist l hl).1, .inl (twist l hl).2⟩
      · exact ⟨add_mem hte (div_mem (mul_mem (by exact_mod_cast hcast 2) (sub_mem hc hte))
            (by exact_mod_cast hcast 3)), .inl (first
          (by linarith [S.z_le (Nat.zero_le S.lastVisit) le_rfl]) (by linarith))⟩
      · obtain ⟨a, b⟩ := edge j hj (3 / 4) (by norm_num) (by norm_num)
        rw [show S.edgeStart j + 3 * (S.edgeEnd j - S.edgeStart j) / 4 =
          S.edgeStart j + ((3 / 4 : ℚ) : ℝ) * (S.edgeEnd j - S.edgeStart j) by push_cast; ring]
        exact ⟨a, .inr ⟨j, hj, b⟩⟩
  -- finitely many
  have hfin : {x | Zero x}.Finite := by
    refine (((((Set.finite_Iio S.twistSteps).image S.twistCrossing).union
      ((Set.finite_Iic (2 * S.halfEdges)).image fun j => (S.edgeStart j + S.edgeEnd j) / 2)).union
      (((Set.finite_Iio S.lastVisit).image fun i => S.z i + (S.z (i + 1) - S.z i) / 4).union
      ((Set.finite_Iio S.lastVisit).image fun i => S.z i + 3 * (S.z (i + 1) - S.z i) / 4))).union
      (((Set.finite_Iic (2 * S.halfEdges)).image fun j =>
        S.edgeStart j + 3 * (S.edgeEnd j - S.edgeStart j) / 4).union
      (Set.toFinite {(S.z S.lastVisit + S.twistStart) / 2,
        S.twistEnd + 2 * (S.close - S.twistEnd) / 3}))).subset ?_
    rintro x ⟨hx, h | h⟩
    · rcases (S.sin_carried_eq_zero_iff hx).1 h with ⟨l, hl, rfl⟩ | ⟨j, hj, rfl⟩
      exacts [.inl (.inl (.inl ⟨l, hl, rfl⟩)), .inl (.inl (.inr ⟨j, hj, rfl⟩))]
    · rw [companion, sin_pi_sub, S.sin_back_eq_zero_iff hx] at h
      rcases h with ⟨i, hi, rfl | rfl⟩ | rfl | ⟨l, hl, rfl⟩ | rfl | ⟨j, hj, rfl⟩
      exacts [.inl (.inr (.inl ⟨i, hi, rfl⟩)), .inl (.inr (.inr ⟨i, hi, rfl⟩)),
        .inr (.inr (by simp)), .inl (.inl (.inl ⟨l, hl, rfl⟩)), .inr (.inr (by simp)),
        .inr (.inl ⟨j, hj, rfl⟩)]
  refine ⟨hfin.toFinset.preimage (Rat.cast : ℚ → ℝ) (Rat.cast_injective.injOn), fun y hy => ?_,
    fun x hx => ?_⟩
  · have hy' : Zero y := by simpa using hy
    exact ⟨hy'.1, hy'.2, (hcases _ hy').2⟩
  · have hsin : ∀ (f : ℝ → ℝ) (c : ℤ), (∀ t, f (t + 1) = f t + 2 * π * c) → sin (f x) = 0 →
        sin (f (Int.fract x)) = 0 := fun f c hf h0 => by
      have := add_intCast_of_add_one hf (Int.fract x) ⌊x⌋
      rw [Int.fract_add_floor] at this
      rwa [this, show (⌊x⌋ : ℝ) * (2 * π * c) = ((⌊x⌋ * c : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        sin_add_int_mul_two_pi] at h0
    have h0 : Zero (Int.fract x) := by
      refine ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, hx.imp (fun h => ?_) fun h => ?_⟩
      · refine hsin S.carried ((S.halfEdges + 1 : ℕ) - (S.degree : ℤ)) (fun t => ?_) h
        simp only [carried, S.front_add_one]
        push_cast
        ring
      · exact hsin S.companion _ S.companion_add_one h
    obtain ⟨⟨q, hq⟩, -⟩ := hcases _ h0
    refine ⟨q, ?_, ⌊x⌋, ?_⟩
    · simp only [Finset.mem_preimage, Set.Finite.mem_toFinset]
      rwa [show (q : ℝ) = Int.fract x from hq]
    · rw [show (q : ℝ) = Int.fract x from hq, Int.fract_add_floor]

/-- Before the twist interval the carried strip points up. -/
theorem sin_carried_start {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ S.twistStart) :
    sin (S.carried x) = 1 := by
  rw [sin_carried, S.front_of_le hx
    (by linarith [S.twistStart_lt, S.twistEnd_lt, S.close_lt]),
    ramp_of_le S.twistStart_lt hx', mul_zero, add_zero, sin_pi_div_two]

/-- At the crossings of the twist interval the carried strip leans to the left first and then to
each side in turn; if the degree vanishes, once, to the right. -/
theorem cos_carried_twistCrossing {l : ℕ} (hl : l < S.twistSteps) :
    cos (S.carried (S.twistCrossing l)) = if S.degree = 0 then -1 else (-1) ^ l := by
  rw [cos_carried, S.cos_front_twistCrossing hl]
  split_ifs <;> simp [pow_succ]

/-- On the later edges the carried strip leans to the left and to the right in turn. -/
theorem cos_carried_edge {j : ℕ} (hj : j ≤ 2 * S.halfEdges) :
    cos (S.carried ((S.edgeStart j + S.edgeEnd j) / 2)) = (-1) ^ j := by
  rw [cos_carried, S.cos_front_edge hj]
  simp [pow_succ]

end Canon.Flyping.GermSchedule
