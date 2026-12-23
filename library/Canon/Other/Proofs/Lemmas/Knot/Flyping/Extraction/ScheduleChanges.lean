import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.GermTarget
import Mathlib.Topology.Order.Real

/-!
# The angles of a schedule change sides where they are level

Near each time at which the carried strip or its companion is level its angle is affine in the
time and not constant, so its height changes sign there.

## Main results

* `Canon.Flyping.GermSchedule.eventually_height_changes`
-/

noncomputable section

open Real Set Filter
open scoped Topology

namespace Canon.Flyping.GermSchedule

variable (S : GermSchedule)

/-- An angle affine and not constant near a level time changes its side there. -/
theorem sign_change_of_affine {g : ℝ → ℝ} {x a b A B : ℝ} (hx : x ∈ Ioo a b)
    (hg : ∀ s ∈ Ioo a b, g s = A + B * s) (hB : B ≠ 0) (h0 : sin (g x) = 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Ico (x - δ) x, ∀ u ∈ Ioc x (x + δ),
      sin (g s) * sin (g u) < 0 := by
  have hB' : 0 < |B| := abs_pos.2 hB
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (min (x - a) (b - x)) (π / 2 / |B|) from
    lt_min (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)) (by positivity))] with δ hδ s hs u hu
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hδa : δ < x - a := hδ1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδb : δ < b - x := hδ1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδp : |B| * δ < π / 2 := by
    rw [← lt_div_iff₀' hB']
    exact hδ1.trans_le (min_le_right _ _)
  have hsin : ∀ t ∈ Icc (x - δ) (x + δ), sin (g t) = cos (g x) * sin (B * (t - x)) := fun t ht => by
    rw [hg t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      show A + B * t = g x + B * (t - x) by rw [hg x hx]; ring, sin_add, h0]
    ring
  have hcos : cos (g x) * cos (g x) = 1 := by
    have := sin_sq_add_cos_sq (g x)
    rw [h0] at this
    linarith
  rw [hsin s ⟨hs.1, by linarith [hs.2]⟩, hsin u ⟨by linarith [hu.1], hu.2⟩,
    show cos (g x) * sin (B * (s - x)) * (cos (g x) * sin (B * (u - x))) =
      cos (g x) * cos (g x) * (sin (B * (s - x)) * sin (B * (u - x))) by ring, hcos, one_mul]
  have hp := pi_pos
  rcases hB.lt_or_gt with hn | hp'
  · rw [abs_of_neg hn] at hδp
    have h1 : B * (u - x) < 0 := mul_neg_of_neg_of_pos hn (sub_pos.2 hu.1)
    have h2 : 0 < B * (s - x) := mul_pos_of_neg_of_neg hn (sub_neg.2 hs.2)
    exact mul_neg_of_pos_of_neg (sin_pos_of_pos_of_lt_pi h2 (by nlinarith [hs.1]))
      (sin_neg_of_neg_of_neg_pi_lt h1 (by nlinarith [hu.2]))
  · rw [abs_of_pos hp'] at hδp
    have h1 : B * (s - x) < 0 := mul_neg_of_pos_of_neg hp' (sub_neg.2 hs.2)
    have h2 : 0 < B * (u - x) := mul_pos hp' (sub_pos.2 hu.1)
    exact mul_neg_of_neg_of_pos (sin_neg_of_neg_of_neg_pi_lt h1 (by nlinarith [hs.1]))
      (sin_pos_of_pos_of_lt_pi h2 (by nlinarith [hu.2]))

/-- The front angle turns in the twist interval and in each later one at a constant speed. -/
theorem exists_front_affine {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (h0 : sin (S.front x) = 0) :
    ∃ a b A B : ℝ, x ∈ Ioo a b ∧ B ≠ 0 ∧ ∀ s ∈ Ioo a b, S.front s = A + B * s := by
  have hp := pi_ne_zero
  rcases (S.sin_front_eq_zero_iff hx).1 h0 with ⟨l, hl, rfl⟩ | ⟨j, hj, rfl⟩
  · have hw := sub_pos.2 S.twistStart_lt
    refine ⟨S.twistStart, S.twistEnd,
      π / 2 - (2 * S.degree - 1) * π * S.twistStart / (S.twistEnd - S.twistStart),
      (2 * S.degree - 1) * π / (S.twistEnd - S.twistStart), S.twistCrossing_mem hl, ?_,
      fun s hs => ?_⟩
    · refine div_ne_zero (mul_ne_zero ?_ hp) hw.ne'
      exact_mod_cast (show (2 * (S.degree : ℤ) - 1) ≠ 0 by omega)
    · rw [S.front_of_le (S.twistStart_pos.le.trans hs.1.le)
        (by linarith [hs.2, S.twistEnd_lt, S.close_lt]),
        ramp_of_mem S.twistStart_lt (Ioo_subset_Icc_self hs)]
      field_simp
      ring
  · have hw := sub_pos.2 (S.edgeStart_lt j hj)
    refine ⟨S.edgeStart j, S.edgeEnd j,
      π / 2 + π * (2 * S.degree - 1 - j + S.edgeStart j / (S.edgeEnd j - S.edgeStart j)),
      -(π / (S.edgeEnd j - S.edgeStart j)), ⟨by linarith, by linarith⟩,
      neg_ne_zero.2 (div_ne_zero hp hw.ne'), fun s hs => ?_⟩
    rw [S.front_of_mem_edge hj (Ioo_subset_Icc_self hs)]
    field_simp
    ring

/-- The back angle turns at a constant speed near each of its level times. -/
theorem exists_back_affine {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (h0 : sin (S.back x) = 0) :
    ∃ a b A B : ℝ, x ∈ Ioo a b ∧ B ≠ 0 ∧ ∀ s ∈ Ioo a b, S.back s = A + B * s := by
  have hp := pi_ne_zero
  have o0 := (S.z_mem le_rfl).1
  have o1 := S.z_lt_twistStart
  have o2 := S.twistStart_lt
  have o3 := S.twistEnd_lt
  have o4 := S.close_lt
  have o5 := S.close_lt_one
  rcases (S.sin_back_eq_zero_iff hx).1 h0 with
    ⟨i, hi, hxi⟩ | rfl | ⟨l, hl, rfl⟩ | rfl | ⟨j, hj, rfl⟩
  · have hw := sub_pos.2 (S.z_lt i hi)
    refine ⟨S.z i, S.z (i + 1), π / 2 - 2 * π * (i - S.z i / (S.z (i + 1) - S.z i)),
      -(2 * π / (S.z (i + 1) - S.z i)), ?_, neg_ne_zero.2 (div_ne_zero (by positivity) hw.ne'),
      fun s hs => ?_⟩
    · rcases hxi with rfl | rfl <;> constructor <;> linarith
    · rw [S.back_of_mem_visit hi (Ioo_subset_Icc_self hs)]
      field_simp
      ring
  · have hw := sub_pos.2 o1
    refine ⟨S.z S.lastVisit, S.twistStart,
      π / 2 - 2 * π * S.lastVisit + π * S.z S.lastVisit / (S.twistStart - S.z S.lastVisit),
      -(π / (S.twistStart - S.z S.lastVisit)), ⟨by linarith, by linarith⟩,
      neg_ne_zero.2 (div_ne_zero hp hw.ne'), fun s hs => ?_⟩
    rw [S.back_of_ge hs.1.le (by linarith [hs.2]),
      S.front_of_le (by linarith [hs.1]) (by linarith [hs.2]),
      ramp_of_le o2 hs.2.le, ramp_of_mem o1 (Ioo_subset_Icc_self hs),
      ramp_of_le o3 (by linarith [hs.2])]
    field_simp
    ring
  · have hw := sub_pos.2 o2
    refine ⟨S.twistStart, S.twistEnd, π / 2 - 2 * π * S.lastVisit - π -
        (2 * S.degree - 1) * π * S.twistStart / (S.twistEnd - S.twistStart),
      (2 * S.degree - 1) * π / (S.twistEnd - S.twistStart), S.twistCrossing_mem hl, ?_,
      fun s hs => ?_⟩
    · refine div_ne_zero (mul_ne_zero ?_ hp) hw.ne'
      exact_mod_cast (show (2 * (S.degree : ℤ) - 1) ≠ 0 by omega)
    · rw [S.back_of_ge (by linarith [hs.1]) (by linarith [hs.2]),
        S.front_of_le (by linarith [hs.1]) (by linarith [hs.2]),
        ramp_of_mem o2 (Ioo_subset_Icc_self hs), ramp_of_ge o1 hs.1.le, ramp_of_le o3 hs.2.le]
      field_simp
      ring
  · have hw := sub_pos.2 o3
    refine ⟨S.twistEnd, S.close, π / 2 + (2 * S.degree - 1) * π - 2 * π * S.lastVisit - π +
        3 * π / 4 * S.twistEnd / (S.close - S.twistEnd),
      -(3 * π / 4 / (S.close - S.twistEnd)), ⟨by linarith, by linarith⟩,
      neg_ne_zero.2 (div_ne_zero (by positivity) hw.ne'), fun s hs => ?_⟩
    rw [S.back_of_ge (by linarith [hs.1]) (by linarith [hs.2]),
      S.front_of_le (by linarith [hs.1]) (by linarith [hs.2]),
      ramp_of_ge o2 hs.1.le, ramp_of_ge o1 (by linarith [hs.1]),
      ramp_of_mem o3 (Ioo_subset_Icc_self hs)]
    field_simp
    ring
  · have hw := sub_pos.2 (S.edgeStart_lt j hj)
    have h1 := (S.edge_mem hj).1
    have h2 := (S.edge_mem hj).2
    refine ⟨S.edgeStart j, S.edgeEnd j,
      π / 2 + π * (2 * S.degree - 1 - j + S.edgeStart j / (S.edgeEnd j - S.edgeStart j)) -
        2 * π * S.lastVisit - π - 3 * π / 4,
      -(π / (S.edgeEnd j - S.edgeStart j)), ⟨by linarith, by linarith⟩,
      neg_ne_zero.2 (div_ne_zero hp hw.ne'), fun s hs => ?_⟩
    rw [S.back_of_ge (by linarith [hs.1]) (by linarith [hs.2]),
      S.front_of_mem_edge hj (Ioo_subset_Icc_self hs), ramp_of_ge o1 (by linarith [hs.1]),
      ramp_of_ge o3 (by linarith [hs.1])]
    field_simp
    ring

/-- **The heights change sign where they vanish**, for both strips. -/
theorem eventually_height_changes (c : Bool) {x : ℝ}
    (hx : sin ((bif c then S.carried else S.companion) x) = 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Ico (x - δ) x, ∀ u ∈ Ioc x (x + δ),
      sin ((bif c then S.carried else S.companion) s) *
        sin ((bif c then S.carried else S.companion) u) < 0 := by
  obtain ⟨g, k, hg1, hsin, haff⟩ : ∃ (g : ℝ → ℝ) (k : ℤ), (∀ y, g (y + 1) = g y + 2 * π * k) ∧
      (∀ y, sin ((bif c then S.carried else S.companion) y) = sin (g y)) ∧
      ∀ y ∈ Icc (0 : ℝ) 1, sin (g y) = 0 →
        ∃ a b A B : ℝ, y ∈ Ioo a b ∧ B ≠ 0 ∧ ∀ s ∈ Ioo a b, g s = A + B * s := by
    cases c
    · refine ⟨S.back, (S.degree : ℤ) - (S.halfEdges + 1) - (S.lastVisit + 1), fun y => ?_,
        fun y => by rw [cond_false, companion, sin_pi_sub], fun y hy => S.exists_back_affine hy⟩
      rw [S.back_add_one]
      push_cast
      ring
    · refine ⟨S.front, (S.degree : ℤ) - (S.halfEdges + 1), fun y => ?_,
        fun y => by rw [cond_true, sin_carried], fun y hy => S.exists_front_affine hy⟩
      rw [S.front_add_one]
      push_cast
      ring
  have hshift : ∀ y, sin (g y) = sin (g (y - ⌊x⌋)) := fun y => by
    conv_lhs => rw [← sub_add_cancel y (⌊x⌋ : ℝ)]
    rw [add_intCast_of_add_one hg1, show (⌊x⌋ : ℝ) * (2 * π * k) =
      ((⌊x⌋ * k : ℤ) : ℝ) * (2 * π) by push_cast; ring, sin_add_int_mul_two_pi]
  simp only [hsin] at hx ⊢
  have h0 : sin (g (x - ⌊x⌋)) = 0 := by rw [← hshift]; exact hx
  obtain ⟨a, b, A, B, hmem, hB, hg⟩ :=
    haff (x - ⌊x⌋) ⟨sub_nonneg.2 (Int.floor_le x), (Int.fract_lt_one x).le⟩ h0
  filter_upwards [sign_change_of_affine hmem hg hB h0] with δ hδ s hs u hu
  rw [hshift s, hshift u]
  exact hδ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ _ ⟨by linarith [hu.1], by linarith [hu.2]⟩

end Canon.Flyping.GermSchedule
