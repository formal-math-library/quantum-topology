import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.ScheduleChanges
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# The sides of the level times of a schedule

The strips lean to the white side in just two kinds of level times, all on the first edge: the
companion once between two visits of the other drawing and one of the two strips at each
crossing of the twist interval. All other level times lean to the black side. Next to a visit the
carried strip stands and the companion passes from one side to the other.

## Main definitions

* `Canon.Flyping.GermSchedule.visitZero`, `Canon.Flyping.GermSchedule.LeansWhite`

## Main results

* `Canon.Flyping.GermSchedule.level_cases`
* `Canon.Flyping.GermSchedule.eventually_visit_sides`
-/

noncomputable section

open Set Real Filter Topology

namespace Canon.Flyping.GermSchedule

variable (S : GermSchedule)

/-- The time between two visits of the other drawing at which the companion leans to white. -/
def visitZero (l : ℕ) : ℝ := S.z l + 3 * (S.z (l + 1) - S.z l) / 4

/-- The level times of a period at which the carried strip (`true`) or the companion (`false`)
leans to white. -/
def LeansWhite (c : Bool) (x : ℝ) : Prop :=
  (c = false ∧ ∃ l < S.lastVisit, x = S.visitZero l) ∨
    ∃ m < S.twistSteps, x = S.twistCrossing m ∧ (c = true ↔ ¬(Odd m ∨ S.degree = 0))

theorem visitZero_mem {l : ℕ} (hl : l < S.lastVisit) :
    S.visitZero l ∈ Ioo (S.z l) (S.z (l + 1)) := by
  have := S.z_lt l hl
  unfold visitZero
  constructor <;> linarith

/-- **The sides of the level times.** On the first edge they are those of `LeansWhite` and the
others; on the later edges all lean to black. -/
theorem level_cases (c : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (h : sin ((bif c then S.carried else S.companion) x) = 0) :
    (S.z 0 < x ∧ x < S.close ∧
      (S.LeansWhite c x ↔ 0 < cos ((bif c then S.carried else S.companion) x)))
      ∨ ∃ j ≤ 2 * S.halfEdges, x ∈ Ioo (S.edgeStart j) (S.edgeEnd j) ∧ ¬S.LeansWhite c x ∧
        0 < (-1 : ℝ) ^ j * cos ((bif c then S.carried else S.companion) x) := by
  have o1 := S.z_lt_twistStart
  have o2 := S.twistStart_lt
  have o3 := S.twistEnd_lt
  have hfar : ∀ {d : Bool} {y : ℝ}, S.close < y → ¬S.LeansWhite d y := fun {d y} hy hW => by
    rcases hW with ⟨-, l, hl, rfl⟩ | ⟨m, hm, rfl, -⟩
    · linarith [(S.visitZero_mem hl).2, S.z_le (show l + 1 ≤ S.lastVisit from hl) le_rfl]
    · linarith [(S.twistCrossing_mem hm).2]
  have htwist : ∀ m < S.twistSteps, S.z S.lastVisit < S.twistCrossing m ∧
      S.z 0 < S.twistCrossing m ∧ S.twistCrossing m < S.close := fun m hm => by
    have := S.twistCrossing_mem hm
    have := S.z_le (Nat.zero_le S.lastVisit) le_rfl
    exact ⟨by linarith [this, (S.twistCrossing_mem hm).1],
      by linarith [(S.twistCrossing_mem hm).1], by linarith [(S.twistCrossing_mem hm).2]⟩
  have hinj : ∀ {m m' : ℕ}, S.twistCrossing m = S.twistCrossing m' → m = m' := fun {m m'} e => by
    have h1 := mul_left_cancel₀ (sub_pos.2 o2).ne' (add_left_cancel e)
    rw [div_left_inj' (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 S.twistSteps_pos.ne'))] at h1
    exact_mod_cast (show (m : ℝ) = m' by linarith)
  cases c
  · rw [cond_false, companion, sin_pi_sub, S.sin_back_eq_zero_iff hx] at h
    simp only [cond_false, companion, cos_pi_sub]
    rcases h with ⟨i, hi, hxi⟩ | rfl | ⟨m, hm, rfl⟩ | rfl | ⟨j, hj, rfl⟩
    · have hw := S.z_lt i hi
      have h0 := S.z_le (Nat.zero_le i) hi.le
      have h1 := S.z_le (show i + 1 ≤ S.lastVisit from hi) le_rfl
      obtain ⟨c1, c3⟩ := S.cos_back_visit hi
      refine .inl ⟨by rcases hxi with rfl | rfl <;> linarith,
        by rcases hxi with rfl | rfl <;> linarith, ?_⟩
      rcases hxi with rfl | rfl
      · simp only [c1, Left.neg_pos_iff, not_lt_of_ge zero_le_one, iff_false]
        rintro (⟨-, l, hl, e⟩ | ⟨m, hm, e, -⟩)
        · have hl' := S.z_lt l hl
          unfold visitZero at e
          rcases lt_trichotomy i l with g | rfl | g
          · linarith [S.z_le (show i + 1 ≤ l from g) hl.le]
          · linarith
          · linarith [S.z_le (show l + 1 ≤ i from g) hi.le]
        · linarith [(htwist m hm).1]
      · simp only [c3, neg_neg, zero_lt_one, iff_true]
        exact .inl ⟨rfl, i, hi, rfl⟩
    · have h0 := S.z_le (Nat.zero_le S.lastVisit) le_rfl
      refine .inl ⟨by linarith, by linarith, ?_⟩
      simp only [S.cos_back_last_close.1, Left.neg_pos_iff, not_lt_of_ge zero_le_one, iff_false]
      rintro (⟨-, l, hl, e⟩ | ⟨m, hm, e, -⟩)
      · linarith [(S.visitZero_mem hl).2, S.z_le (show l + 1 ≤ S.lastVisit from hl) le_rfl]
      · linarith [(S.twistCrossing_mem hm).1]
    · refine .inl ⟨(htwist m hm).2.1, (htwist m hm).2.2, ?_⟩
      have hc := S.cos_carried_twistCrossing hm
      rw [cos_carried] at hc
      rw [S.cos_back_twistCrossing hm, neg_neg,
        show cos (S.front (S.twistCrossing m)) = -(-cos (S.front (S.twistCrossing m))) by ring, hc]
      constructor
      · rintro (⟨-, l, hl, e⟩ | ⟨m', hm', e, hiff⟩)
        · linarith [(S.visitZero_mem hl).2, S.z_le (show l + 1 ≤ S.lastVisit from hl) le_rfl,
            (htwist m hm).1]
        · obtain rfl := hinj e
          simp only [Bool.false_eq_true, false_iff, not_not] at hiff
          split_ifs with hd
          · norm_num
          · rw [(hiff.resolve_right hd).neg_one_pow]
            norm_num
      · intro hpos
        refine .inr ⟨m, hm, rfl, ?_⟩
        simp only [Bool.false_eq_true, false_iff, not_not]
        split_ifs at hpos with hd
        · exact .inr hd
        · rcases Nat.even_or_odd m with he | ho
          · rw [he.neg_one_pow] at hpos
            norm_num at hpos
          · exact .inl ho
    · have h0 := S.z_le (Nat.zero_le S.lastVisit) le_rfl
      refine .inl ⟨by linarith, by linarith, ?_⟩
      simp only [S.cos_back_last_close.2, Left.neg_pos_iff, not_lt_of_ge zero_le_one, iff_false]
      rintro (⟨-, l, hl, e⟩ | ⟨m, hm, e, -⟩)
      · linarith [(S.visitZero_mem hl).2, S.z_le (show l + 1 ≤ S.lastVisit from hl) le_rfl]
      · linarith [(S.twistCrossing_mem hm).2]
    · have hw := sub_pos.2 (S.edgeStart_lt j hj)
      refine .inr ⟨j, hj, ⟨by linarith, by linarith⟩,
        hfar (by linarith [(S.edge_mem hj).1]), ?_⟩
      rw [S.cos_back_edge hj, pow_succ]
      rcases neg_one_pow_eq_or ℝ j with g | g <;> rw [g] <;> norm_num
  · rw [cond_true, S.sin_carried_eq_zero_iff hx] at h
    simp only [cond_true]
    rcases h with ⟨m, hm, rfl⟩ | ⟨j, hj, rfl⟩
    · refine .inl ⟨(htwist m hm).2.1, (htwist m hm).2.2, ?_⟩
      rw [S.cos_carried_twistCrossing hm]
      constructor
      · rintro (⟨g, -⟩ | ⟨m', hm', e, hiff⟩)
        · cases g
        · obtain rfl := hinj e
          obtain ⟨hodd, hd⟩ := not_or.1 (hiff.1 rfl)
          rw [if_neg hd, (Nat.not_odd_iff_even.1 hodd).neg_one_pow]
          exact zero_lt_one
      · intro hpos
        refine .inr ⟨m, hm, rfl, iff_of_true rfl ?_⟩
        split_ifs at hpos with hd
        · norm_num at hpos
        · rintro (ho | g)
          · rw [ho.neg_one_pow] at hpos
            norm_num at hpos
          · exact hd g
    · have hw := sub_pos.2 (S.edgeStart_lt j hj)
      refine .inr ⟨j, hj, ⟨by linarith, by linarith⟩,
        hfar (by linarith [(S.edge_mem hj).1]), ?_⟩
      rw [S.cos_carried_edge hj, ← pow_add, Even.neg_one_pow ⟨j, rfl⟩]
      exact zero_lt_one

/-- The times that lean to white are level. -/
theorem LeansWhite.sin_eq_zero {c : Bool} {x : ℝ} (h : S.LeansWhite c x) :
    x ∈ Icc (0 : ℝ) 1 ∧ sin ((bif c then S.carried else S.companion) x) = 0 := by
  have h2 := S.twistEnd_lt
  have h3 := S.close_lt_one
  rcases h with ⟨rfl, l, hl, rfl⟩ | ⟨m, hm, rfl, -⟩
  · have h4 := S.visitZero_mem hl
    have h5 := (S.z_mem (show l + 1 ≤ S.lastVisit from hl)).2
    have h6 := (S.z_mem hl.le).1
    have hx : S.visitZero l ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [h4.1], by linarith [h4.2, S.twistStart_lt]⟩
    refine ⟨hx, ?_⟩
    rw [cond_false, companion, sin_pi_sub, S.sin_back_eq_zero_iff hx]
    exact .inl ⟨l, hl, .inr rfl⟩
  · have h4 := S.twistCrossing_mem hm
    have hx : S.twistCrossing m ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [h4.1, S.twistStart_pos], by linarith [h4.2]⟩
    refine ⟨hx, ?_⟩
    cases c
    · rw [cond_false, companion, sin_pi_sub, S.sin_back_eq_zero_iff hx]
      exact .inr (.inr (.inl ⟨m, hm, rfl⟩))
    · rw [cond_true, S.sin_carried_eq_zero_iff hx]
      exact .inl ⟨m, hm, rfl⟩

/-- The times that lean to white are before the end of the period. -/
theorem LeansWhite.lt_one {c : Bool} {x : ℝ} (h : S.LeansWhite c x) : x < 1 := by
  have h2 := S.twistEnd_lt
  have h3 := S.close_lt_one
  rcases h with ⟨-, l, hl, rfl⟩ | ⟨m, hm, rfl, -⟩
  · linarith [(S.visitZero_mem hl).2, (S.z_mem (show l + 1 ≤ S.lastVisit from hl)).2,
      S.twistStart_lt]
  · linarith [(S.twistCrossing_mem hm).2]

/-- Only one strip leans to white at a time. -/
theorem LeansWhite.not_leansWhite {c : Bool} {x : ℝ} (h : S.LeansWhite c x) :
    ¬S.LeansWhite (!c) x := by
  have hsep : ∀ l < S.lastVisit, ∀ m < S.twistSteps, S.visitZero l ≠ S.twistCrossing m :=
    fun l hl m hm => by
      refine ne_of_lt ?_
      linarith [(S.visitZero_mem hl).2, (S.twistCrossing_mem hm).1, S.z_lt_twistStart,
        S.z_le (show l + 1 ≤ S.lastVisit from hl) le_rfl]
  rintro h'
  rcases h with ⟨rfl, l, hl, rfl⟩ | ⟨m, hm, rfl, hiff⟩
  · rcases h' with ⟨h', -⟩ | ⟨m', hm', e, -⟩
    · exact absurd h' (by decide)
    · exact hsep l hl m' hm' e
  · rcases h' with ⟨-, l, hl, e⟩ | ⟨m', hm', e, hiff'⟩
    · exact hsep l hl m hm e.symm
    · obtain rfl : m = m' := by
        have h1 := mul_left_cancel₀ (sub_pos.2 S.twistStart_lt).ne' (add_left_cancel e)
        rw [div_left_inj' (mul_ne_zero two_ne_zero
          (Nat.cast_ne_zero.2 S.twistSteps_pos.ne'))] at h1
        exact_mod_cast (show (m : ℝ) = m' by linarith)
      cases c <;> simp at hiff hiff' <;> tauto

/-- The level times in an interval are finitely many. -/
theorem finite_levelTimes (a b : ℝ) :
    {x | x ∈ Icc a b ∧ ∃ c : Bool, sin ((bif c then S.carried else S.companion) x) = 0}.Finite := by
  suffices h : ∀ c : Bool,
      {x | x ∈ Icc a b ∧ sin ((bif c then S.carried else S.companion) x) = 0}.Finite by
    refine ((h true).union (h false)).subset ?_
    rintro x ⟨hx, _ | _, h⟩
    exacts [.inr ⟨hx, h⟩, .inl ⟨hx, h⟩]
  intro c
  set f := fun x => sin ((bif c then S.carried else S.companion) x)
  have hnear : ∀ x ∈ Icc a b, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, f y = 0 → y = x := fun x _ => by
    by_cases hx : f x = 0
    · obtain ⟨δ, hδ, hδ0⟩ := ((S.eventually_height_changes c hx).and self_mem_nhdsWithin).exists
      refine ⟨δ, hδ0, fun y hy hy0 => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      rcases lt_trichotomy y x with g | g | g
      · have := hδ y ⟨by linarith, g⟩ (x + δ) ⟨by linarith [hδ0], le_rfl⟩
        simp [f] at hy0
        simp [hy0] at this
      · exact g
      · have := hδ (x - δ) ⟨le_rfl, by linarith [hδ0]⟩ y ⟨g, by linarith⟩
        simp [f] at hy0
        simp [hy0] at this
    · have hf : ContinuousAt f x := by
        refine Continuous.continuousAt ?_
        cases c
        · exact continuous_sin.comp S.continuous_companion
        · exact continuous_sin.comp (continuous_const.sub S.continuous_front)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hf.eventually_ne hx)
      exact ⟨δ, hδ, fun y hy hy0 => absurd hy0 (hball y hy)⟩
  choose! δ hδ hball using hnear
  obtain ⟨t, ht, hcover⟩ := isCompact_Icc.elim_nhds_subcover (fun x => Metric.ball x (δ x))
    fun x hx => Metric.ball_mem_nhds x (hδ x hx)
  refine t.finite_toSet.subset fun y ⟨hy, hy0⟩ => ?_
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcover hy)
  rw [hball x (ht x hx) y hyx hy0]
  exact hx

/-- **Next to a visit** both strips point up, the carried one straight, and the companion passes
from one side to the other. -/
theorem eventually_visit_sides {l : ℕ} (hl : l ≤ S.lastVisit) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ x ∈ Icc (S.z l - δ) (S.z l + δ), cos (S.carried x) = 0 ∧ 0 < sin (S.carried x) ∧
        0 < sin (S.companion x)) ∧
      ∀ s ∈ Ico (S.z l - δ) (S.z l), ∀ u ∈ Ioc (S.z l) (S.z l + δ),
        cos (S.companion s) * cos (S.companion u) < 0 := by
  have o1 := S.z_lt_twistStart
  have o2 := S.twistStart_lt
  have o4 := S.close_lt
  have o5 := S.close_lt_one
  have hz := S.z_mem hl
  -- on either side the back angle falls at a constant rate
  obtain ⟨a, A, hA, ha, hback₀⟩ : ∃ a A : ℝ, 0 < A ∧ a < S.z l ∧ 0 ≤ a ∧
      ∀ x ∈ Icc a (S.z l), S.back x = π / 2 - 2 * π * l + A * (S.z l - x) := by
    rcases l.eq_zero_or_pos with rfl | hl0
    · refine ⟨0, π / 4 / S.z 0, div_pos (by positivity) hz.1, hz.1, le_rfl, fun x hx => ?_⟩
      rw [back, S.front_of_le hx.1 (by linarith [hx.2, hz.2, S.twistEnd_lt]),
        ramp_of_le o2 (by linarith [hx.2, hz.2]),
        S.twist_of_mem ⟨hx.1, by linarith [hx.2, hz.2, S.twistEnd_lt]⟩,
        S.twistBase_of_le ⟨hx.1, hx.2⟩]
      have := hz.1.ne'
      field_simp
      ring
    · obtain ⟨i, rfl⟩ : ∃ i, l = i + 1 := ⟨l - 1, by omega⟩
      have hw := sub_pos.2 (S.z_lt i hl)
      refine ⟨S.z i, 2 * π / (S.z (i + 1) - S.z i), div_pos (by positivity) hw, by linarith,
        (S.z_mem (show i ≤ S.lastVisit by omega)).1.le, fun x hx => ?_⟩
      rw [S.back_of_mem_visit hl ⟨hx.1, hx.2⟩]
      push_cast
      field_simp
      ring
  obtain ⟨b, B, hB, hb, hb', hback₁⟩ : ∃ b B : ℝ, 0 < B ∧ S.z l < b ∧ b ≤ S.twistStart ∧
      ∀ x ∈ Icc (S.z l) b, S.back x = π / 2 - 2 * π * l - B * (x - S.z l) := by
    rcases hl.lt_or_eq with hl' | rfl
    · have hw := sub_pos.2 (S.z_lt l hl')
      refine ⟨S.z (l + 1), 2 * π / (S.z (l + 1) - S.z l), div_pos (by positivity) hw, by linarith,
        (S.z_mem (show l + 1 ≤ S.lastVisit from hl')).2.le, fun x hx => ?_⟩
      rw [S.back_of_mem_visit hl' hx]
      field_simp
      ring
    · refine ⟨S.twistStart, π / (S.twistStart - S.z S.lastVisit),
        div_pos pi_pos (sub_pos.2 o1), o1, le_rfl, fun x hx => ?_⟩
      have := (sub_pos.2 o1).ne'
      rw [S.back_of_ge hx.1 (by linarith [hx.2, S.twistEnd_lt]),
        S.front_of_le (by linarith [hx.1, hz.1]) (by linarith [hx.2, S.twistEnd_lt]),
        ramp_of_le o2 hx.2, ramp_of_mem o1 hx, ramp_of_le S.twistEnd_lt (by linarith [hx.2])]
      field_simp
      ring
  have hp := pi_pos
  have small : ∀ C : ℝ, 0 < C → ∀ᶠ δ in 𝓝[>] (0 : ℝ), C * δ < π / 2 := fun C hC => by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π / 2 / C by positivity)] with δ hδ
    calc C * δ < C * (π / 2 / C) := mul_lt_mul_of_pos_left hδ.2 hC
      _ = π / 2 := by field_simp
  filter_upwards [small A hA, small B hB, Ioo_mem_nhdsGT (sub_pos.2 ha),
    Ioo_mem_nhdsGT (sub_pos.2 hb)] with δ hδA hδB hδa hδb
  have hcomp₀ : ∀ x ∈ Icc (S.z l - δ) (S.z l),
      sin (S.companion x) = cos (A * (S.z l - x)) ∧
        cos (S.companion x) = sin (A * (S.z l - x)) := fun x hx => by
    rw [companion, sin_pi_sub, cos_pi_sub, hback₀.2 x ⟨by linarith [hx.1, hδa.2], hx.2⟩,
      show π / 2 - 2 * π * l + A * (S.z l - x) =
        A * (S.z l - x) + π / 2 - (l : ℝ) * (2 * π) by ring,
      sin_sub_nat_mul_two_pi, cos_sub_nat_mul_two_pi, sin_add_pi_div_two, cos_add_pi_div_two]
    exact ⟨rfl, neg_neg _⟩
  have hcomp₁ : ∀ x ∈ Icc (S.z l) (S.z l + δ),
      sin (S.companion x) = cos (B * (x - S.z l)) ∧
        cos (S.companion x) = -sin (B * (x - S.z l)) := fun x hx => by
    rw [companion, sin_pi_sub, cos_pi_sub, hback₁ x ⟨hx.1, by linarith [hx.2, hδb.2]⟩,
      show π / 2 - 2 * π * l - B * (x - S.z l) =
        π / 2 - B * (x - S.z l) - (l : ℝ) * (2 * π) by ring,
      sin_sub_nat_mul_two_pi, cos_sub_nat_mul_two_pi, sin_pi_div_two_sub, cos_pi_div_two_sub]
    exact ⟨rfl, rfl⟩
  refine ⟨fun x hx => ?_, fun s hs u hu => ?_⟩
  · have hfront : S.front x = π / 2 := by
      rw [S.front_of_le (by linarith [hx.1, hδa.2, hback₀.1]) 
        (by linarith [hx.2, hδb.2, S.twistEnd_lt]),
        ramp_of_le o2 (by linarith [hx.2, hδb.2])]
      ring
    refine ⟨by rw [cos_carried, hfront, cos_pi_div_two, neg_zero],
      by rw [sin_carried, hfront, sin_pi_div_two]; exact zero_lt_one, ?_⟩
    rcases le_total x (S.z l) with g | g
    · rw [(hcomp₀ x ⟨hx.1, g⟩).1]
      exact cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith [hx.1]⟩
    · rw [(hcomp₁ x ⟨g, hx.2⟩).1]
      exact cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith [hx.2]⟩
  · rw [(hcomp₀ s ⟨hs.1, hs.2.le⟩).2, (hcomp₁ u ⟨hu.1.le, hu.2⟩).2, mul_neg, Left.neg_neg_iff]
    exact mul_pos (sin_pos_of_pos_of_lt_pi (mul_pos hA (sub_pos.2 hs.2)) (by nlinarith [hs.1]))
      (sin_pos_of_pos_of_lt_pi (mul_pos hB (sub_pos.2 hu.1)) (by nlinarith [hu.2]))

end Canon.Flyping.GermSchedule
