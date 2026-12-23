import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Cutting an arch, in a half plane

In the plane of an arch, with the distance from its axis as first coordinate and the position along
it as second, a meridian is the point `(1, 0)` and its tube the disc of radius `1/3` round it.
Taking away the disc of radius `1/6` and cutting along the segment from the axis to the disc gives
the complement of two cones with apices `(0, ±1/2)` and tops at `(·, ±1)` of radius `1/2`: the map
`cut` goes from that complement onto the cut half plane. Above the tops it keeps the first
coordinate.

## Main definitions

* `Canon.CraneYetter.ArchModel.cut`: the map

## Main results

* `Canon.CraneYetter.ArchModel.cut_mem`, `cut_eq_iff`, `exists_cut_eq`: onto, and injective up to
  the reflection of the cones
-/

noncomputable section

open Set

namespace Canon.CraneYetter.ArchModel

/-- The upper edge of the removed disc round the meridian. -/
def bump (r : ℝ) : ℝ := √((1 / 6) ^ 2 - (r - 1) ^ 2)

/-- The height to which the lower edge of the cut half plane is lifted. -/
def lift (r : ℝ) : ℝ := max 0 (min 1 ((7 / 6 - r) * (3 / 2)))

/-- The left edge of the lifted half plane at a height. -/
def edge (u : ℝ) : ℝ := 7 / 6 - 2 / 3 * u

/-- The radius of the cone at a height. -/
def radius (u : ℝ) : ℝ := max 0 (u - 1 / 2)

/-- The first coordinate of the cut above the middle. -/
def cutRadius (r u : ℝ) : ℝ :=
  2 - (2 - r) * (2 - edge (min u 1)) / (2 - radius (min u 1))

/-- The second coordinate of the cut above the middle. -/
def cutHeight (r u : ℝ) : ℝ :=
  bump (cutRadius r u) + (u - lift (cutRadius r u)) * (2 - bump (cutRadius r u)) /
    (2 - lift (cutRadius r u))

/-- The map from the complement of the two cones onto the cut half plane. -/
def cut (p : ℝ × ℝ) : ℝ × ℝ :=
  (cutRadius p.1 |p.2|, if 0 ≤ p.2 then cutHeight p.1 |p.2| else -cutHeight p.1 |p.2|)

/-- The window in which the cut differs from the identity, less the open cones. -/
def outside : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 2 ∧ |p.2| ≤ 2 ∧ ¬(p.1 < |p.2| - 1 / 2 ∧ |p.2| < 1)}

theorem bump_nonneg (r : ℝ) : 0 ≤ bump r := Real.sqrt_nonneg _

theorem bump_le (r : ℝ) : bump r ≤ 1 / 6 :=
  (Real.sqrt_le_iff).2 ⟨by norm_num, by nlinarith [sq_nonneg (r - 1)]⟩

theorem bump_eq_zero_iff {r : ℝ} : bump r = 0 ↔ (1 / 6) ^ 2 ≤ (r - 1) ^ 2 := by
  rw [bump, Real.sqrt_eq_zero']
  constructor <;> intro h <;> linarith

theorem lift_nonneg (r : ℝ) : 0 ≤ lift r := le_max_left _ _

theorem lift_le_one (r : ℝ) : lift r ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- To the right of the left edge at a height the lift is at most that height. -/
theorem lift_le {r u : ℝ} (hu : 0 ≤ u) (h : 1 ≤ u ∨ edge u ≤ r) : lift r ≤ u := by
  rcases h with h | h
  · exact (lift_le_one r).trans h
  · refine max_le hu ((min_le_right _ _).trans ?_)
    rw [edge] at h
    linarith

/-- Where the lift is at most a height below one, the left edge is to the left. -/
theorem edge_le {r u : ℝ} (hu : u < 1) (h : lift r ≤ u) : edge u ≤ r := by
  have h' : min 1 ((7 / 6 - r) * (3 / 2)) ≤ u := (le_max_right _ _).trans h
  rcases min_le_iff.1 h' with h' | h'
  · linarith
  · rw [edge]
    linarith

theorem edge_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : edge u ∈ Icc (1 / 2) (7 / 6) := by
  constructor <;> rw [edge] <;> linarith

theorem radius_nonneg (u : ℝ) : 0 ≤ radius u := le_max_left _ _

theorem radius_min_le (u : ℝ) : radius (min u 1) ≤ 1 / 2 :=
  max_le (by norm_num) (by linarith [min_le_right u 1])

theorem cutRadius_of_one_le {r u : ℝ} (hu : 1 ≤ u) : cutRadius r u = r := by
  rw [cutRadius, min_eq_right hu, edge, radius]
  norm_num

theorem radius_min_le_of_notCone {r u : ℝ} (hr : 0 ≤ r) (h : ¬(r < u - 1 / 2 ∧ u < 1)) :
    radius (min u 1) ≤ r ∨ 1 ≤ u := by
  rcases lt_or_ge u 1 with hu | hu
  · refine .inl ?_
    rw [min_eq_left hu.le]
    exact max_le hr (not_lt.1 fun h' => h ⟨h', hu⟩)
  · exact .inr hu

/-- Above the middle the first coordinate of the cut lies right of the left edge. -/
theorem cutRadius_mem {r u : ℝ} (hu : 0 ≤ u) (hr : r ∈ Icc 0 2)
    (h : ¬(r < u - 1 / 2 ∧ u < 1)) :
    cutRadius r u ∈ Icc 0 2 ∧ (1 ≤ u ∨ edge u ≤ cutRadius r u) := by
  rcases radius_min_le_of_notCone hr.1 h with hF | hu1
  swap
  · exact ⟨(cutRadius_of_one_le hu1).symm ▸ hr, .inl hu1⟩
  rcases le_or_gt 1 u with hu1 | hu1
  · exact ⟨(cutRadius_of_one_le hu1).symm ▸ hr, .inl hu1⟩
  rw [min_eq_left hu1.le] at hF
  obtain ⟨he, he'⟩ := edge_mem hu hu1.le
  have hd : 0 < 2 - radius u := by
    linarith [hr.2, radius_min_le u, min_eq_left hu1.le ▸ radius_min_le u]
  have hlo : edge u ≤ cutRadius r u := by
    rw [cutRadius, min_eq_left hu1.le, le_sub_comm, div_le_iff₀ hd, mul_comm (2 - edge u)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  refine ⟨⟨by linarith, ?_⟩, .inr hlo⟩
  rw [cutRadius, min_eq_left hu1.le, sub_le_self_iff]
  exact div_nonneg (mul_nonneg (by linarith [hr.2]) (by linarith)) hd.le

theorem cutHeight_eq_iff {r r' u u' : ℝ} (h : cutRadius r u = cutRadius r' u') :
    cutHeight r u = cutHeight r' u' ↔ u = u' := by
  have h1 : 2 - bump (cutRadius r u) ≠ 0 := by linarith [bump_le (cutRadius r u)]
  have h2 : 2 - lift (cutRadius r u) ≠ 0 := by linarith [lift_le_one (cutRadius r u)]
  rw [cutHeight, cutHeight, ← h, add_right_inj, div_left_inj' h2, mul_left_inj' h1, sub_left_inj]

theorem cutHeight_mem {r u : ℝ} (hu : 0 ≤ u) (hu2 : u ≤ 2)
    (h : 1 ≤ u ∨ edge u ≤ cutRadius r u) :
    cutHeight r u ∈ Icc (bump (cutRadius r u)) 2 := by
  have hb := bump_le (cutRadius r u)
  have hl := lift_le_one (cutRadius r u)
  have hlu := lift_le hu h
  constructor
  · rw [cutHeight, le_add_iff_nonneg_right]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  · have : (u - lift (cutRadius r u)) * (2 - bump (cutRadius r u)) / (2 - lift (cutRadius r u)) ≤
        2 - bump (cutRadius r u) := by
      rw [div_le_iff₀ (by linarith), mul_comm (2 - bump _)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [cutHeight]
    linarith

theorem abs_cut_snd {p : ℝ × ℝ} (hp : p ∈ outside) :
    |(cut p).2| = cutHeight p.1 |p.2| := by
  obtain ⟨hr, hu, hc⟩ := hp
  have h0 : 0 ≤ cutHeight p.1 |p.2| := (bump_nonneg _).trans
    (cutHeight_mem (abs_nonneg _) hu (cutRadius_mem (abs_nonneg _) hr hc).2).1
  show |ite _ _ _| = _
  split_ifs
  · exact abs_of_nonneg h0
  · rw [abs_neg, abs_of_nonneg h0]

theorem cut_mem {p : ℝ × ℝ} (hp : p ∈ outside) :
    (cut p).1 ∈ Icc 0 2 ∧ |(cut p).2| ≤ 2 ∧
      (1 / 6) ^ 2 ≤ ((cut p).1 - 1) ^ 2 + (cut p).2 ^ 2 := by
  obtain ⟨hρ, h⟩ := cutRadius_mem (abs_nonneg p.2) hp.1 hp.2.2
  obtain ⟨hs, hs'⟩ := cutHeight_mem (abs_nonneg p.2) hp.2.1 h
  refine ⟨hρ, (abs_cut_snd hp).trans_le hs', ?_⟩
  rw [← sq_abs (cut p).2, abs_cut_snd hp]
  have := (Real.sqrt_le_left ((bump_nonneg _).trans hs)).1 hs
  show (1 / 6) ^ 2 ≤ (cutRadius p.1 |p.2| - 1) ^ 2 + _
  linarith

/-- Every point of the window off the disc of radius `1/6` comes from outside the cones. -/
theorem exists_cut_eq {q : ℝ × ℝ} (h1 : q.1 ∈ Icc 0 2) (h2 : |q.2| ≤ 2)
    (h3 : (1 / 6) ^ 2 ≤ (q.1 - 1) ^ 2 + q.2 ^ 2) : ∃ p ∈ outside, cut p = q := by
  obtain ⟨ρ, s⟩ := q
  simp only at h1 h2 h3 ⊢
  have hb : bump ρ ≤ |s| :=
    (Real.sqrt_le_left (abs_nonneg s)).2 (by rw [sq_abs]; linarith)
  have hb2 := bump_le ρ
  have hl := lift_le_one ρ
  set u := lift ρ + (|s| - bump ρ) * (2 - lift ρ) / (2 - bump ρ) with hu
  have hfrac : 0 ≤ (|s| - bump ρ) * (2 - lift ρ) / (2 - bump ρ) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hfrac' : (|s| - bump ρ) * (2 - lift ρ) / (2 - bump ρ) ≤ 2 - lift ρ := by
    rw [div_le_iff₀ (by linarith), mul_comm (2 - lift ρ)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hu0 : 0 ≤ u := by linarith [lift_nonneg ρ]
  have hu2 : u ≤ 2 := by linarith
  set m := min u 1 with hm
  have hF := radius_min_le u
  have he : edge m ≤ 7 / 6 := (edge_mem (le_min hu0 zero_le_one) (min_le_right _ _)).2
  set r := 2 - (2 - ρ) * (2 - radius m) / (2 - edge m) with hr
  have hcr : cutRadius r u = ρ := by
    rw [cutRadius, ← hm, hr]
    have h4 : (2 - edge m : ℝ) ≠ 0 := by linarith
    have h5 : (2 - radius m : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  have hch : cutHeight r u = |s| := by
    rw [cutHeight, hcr, hu]
    have h4 : (2 - lift ρ : ℝ) ≠ 0 := by linarith
    have h5 : (2 - bump ρ : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  -- the bounds on the first coordinate
  have hrr : r ∈ Icc 0 2 ∧ ¬(r < u - 1 / 2 ∧ u < 1) := by
    rcases le_or_gt 1 u with h | h
    · rw [← cutRadius_of_one_le (r := r) h, hcr]
      exact ⟨h1, fun h' => h'.2.not_ge h⟩
    · have hel : edge u ≤ ρ := edge_le h (by linarith)
      rw [hm] at hr he
      rw [min_eq_left h.le] at hr he hF
      have hlo : radius u ≤ r := by
        rw [hr, le_sub_comm, div_le_iff₀ (by linarith), mul_comm (2 - radius u)]
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      refine ⟨⟨(radius_nonneg u).trans hlo, ?_⟩, fun h' => ?_⟩
      · rw [hr, sub_le_self_iff]
        exact div_nonneg (mul_nonneg (by linarith [h1.2]) (by linarith)) (by linarith)
      · linarith [(le_max_right 0 (u - 1 / 2)).trans hlo]
  rcases le_or_gt 0 s with hs | hs
  · refine ⟨(r, u), ⟨hrr.1, by rwa [abs_of_nonneg hu0], by rw [abs_of_nonneg hu0]; exact hrr.2⟩, ?_⟩
    simp [cut, abs_of_nonneg hu0, hu0, hcr, hch, abs_of_nonneg hs]
  · have hu' : ¬ (0 : ℝ) ≤ -u := by
      intro h
      have hu00 : u = 0 := le_antisymm (by linarith) hu0
      have hlift : lift ρ = 0 := by linarith [lift_nonneg ρ]
      have hz : (|s| - bump ρ) * (2 - lift ρ) / (2 - bump ρ) = 0 := by linarith
      rw [hlift, sub_zero, div_eq_zero_iff] at hz
      rcases hz with hz | hz
      · have hbs : bump ρ = |s| := by linarith
        have hρ : edge 0 ≤ ρ := edge_le one_pos hlift.le
        rw [edge] at hρ
        rw [bump_eq_zero_iff.2 (by nlinarith)] at hbs
        exact hs.ne (abs_eq_zero.1 hbs.symm)
      · linarith
    refine ⟨(r, -u), ⟨hrr.1, by rwa [abs_neg, abs_of_nonneg hu0],
      by rw [abs_neg, abs_of_nonneg hu0]; exact hrr.2⟩, ?_⟩
    simp [cut, abs_of_nonneg hu0, hu', hcr, hch, abs_of_neg hs]

/-- Two points with one image are equal or reflected points of the two cones. -/
theorem cut_eq_iff {p p' : ℝ × ℝ} (hp : p ∈ outside) (hp' : p' ∈ outside) :
    cut p = cut p' ↔ p = p' ∨
      (p' = (p.1, -p.2) ∧ |p.2| ∈ Icc (1 / 2) 1 ∧ p.1 ≤ |p.2| - 1 / 2 ∧
        (p.1 = |p.2| - 1 / 2 ∨ |p.2| = 1)) := by
  constructor
  · intro e
    have h1 : cutRadius p.1 |p.2| = cutRadius p'.1 |p'.2| := congrArg Prod.fst e
    have h2 := abs_cut_snd hp
    rw [e, abs_cut_snd hp'] at h2
    have hu := (cutHeight_eq_iff h1).1 h2.symm
    rw [← hu] at h1
    have hd : 2 - edge (min |p.2| 1) ≠ 0 := by
      linarith [(edge_mem (le_min (abs_nonneg p.2) zero_le_one) (min_le_right _ _)).2]
    have hd' : 2 - radius (min |p.2| 1) ≠ 0 := by linarith [radius_min_le |p.2|]
    have hr : p.1 = p'.1 := by
      rw [cutRadius, cutRadius, sub_right_inj, div_left_inj' hd', mul_left_inj' hd] at h1
      linarith
    rcases abs_eq_abs.1 hu with h | h
    · exact .inl (Prod.ext hr h)
    rcases eq_or_ne p.2 0 with h0 | h0
    · exact .inl (Prod.ext hr (by linarith))
    refine .inr ⟨Prod.ext hr.symm (by linarith : p'.2 = -p.2), ?_⟩
    -- the height is zero
    set u := |p.2|
    obtain ⟨hρ, he⟩ := cutRadius_mem (abs_nonneg p.2) hp.1 hp.2.2
    obtain ⟨hs, -⟩ := cutHeight_mem (abs_nonneg p.2) hp.2.1 he
    have hz : cutHeight p.1 u = 0 := by
      have e2 : (if 0 ≤ p.2 then cutHeight p.1 u else -cutHeight p.1 u) =
          if 0 ≤ p'.2 then cutHeight p'.1 |p'.2| else -cutHeight p'.1 |p'.2| := congrArg Prod.snd e
      rw [← hr, ← hu] at e2
      rcases lt_or_gt_of_ne h0 with hn | hn
      · rw [if_neg (not_le.2 hn), if_pos (by linarith : (0 : ℝ) ≤ p'.2)] at e2
        linarith
      · rw [if_pos hn.le, if_neg (by linarith : ¬(0 : ℝ) ≤ p'.2)] at e2
        linarith
    have hbz : bump (cutRadius p.1 u) = 0 :=
      le_antisymm (hs.trans hz.le) (bump_nonneg _)
    have hul : lift (cutRadius p.1 u) = u := by
      rw [cutHeight, hbz, zero_add, sub_zero, div_eq_zero_iff, mul_eq_zero] at hz
      rcases hz with (hz | hz) | hz <;> linarith [lift_le_one (cutRadius p.1 u)]
    have hupos : 0 < u := abs_pos.2 h0
    have hu1 : u ≤ 1 := hul ▸ lift_le_one _
    set ρ := cutRadius p.1 u with hρdef
    have hmax : lift ρ = min 1 ((7 / 6 - ρ) * (3 / 2)) := by
      rw [lift] at hul ⊢
      exact max_eq_right (le_of_lt (lt_max_iff.1 (hul.symm ▸ hupos) |>.resolve_left (lt_irrefl _)))
    rw [hmax] at hul
    have hsq := bump_eq_zero_iff.1 hbz
    have hρ56 : ρ ≤ 5 / 6 := by
      rcases le_or_gt ρ (5 / 6) with h' | h'
      · exact h'
      have := hul ▸ min_le_right 1 ((7 / 6 - ρ) * (3 / 2))
      nlinarith
    have hhalf : 1 / 2 ≤ u := hul ▸ le_min (by norm_num) (by linarith)
    refine ⟨⟨hhalf, hu1⟩, ?_⟩
    have hF : radius u = u - 1 / 2 := max_eq_right (by linarith)
    rcases hu1.lt_or_eq with hlt | heq
    · have hedge : ρ = edge u := by
        rcases min_choice 1 ((7 / 6 - ρ) * (3 / 2)) with hc | hc <;> rw [hc] at hul
        · linarith
        · rw [edge]; linarith
      rw [hρdef, cutRadius, min_eq_left hu1, hF] at hedge
      have : p.1 = u - 1 / 2 := by
        have hd1 : (2 - (u - 1 / 2) : ℝ) ≠ 0 := by linarith
        have he2 : (2 - edge u : ℝ) ≠ 0 := by linarith [(edge_mem (abs_nonneg p.2) hu1).2]
        rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_div_iff hd1, mul_comm (2 - edge u),
          mul_left_inj' he2] at hedge
        linarith
      exact ⟨this.le, .inl this⟩
    · have hρr : ρ = p.1 := cutRadius_of_one_le heq.ge
      have := hul ▸ min_le_right 1 ((7 / 6 - ρ) * (3 / 2))
      refine ⟨by linarith, .inr heq⟩
  · rintro (rfl | ⟨rfl, ⟨hu, hu1⟩, hr, hc⟩)
    · rfl
    have hF : radius |p.2| = |p.2| - 1 / 2 := max_eq_right (by linarith)
    have hρ : cutRadius p.1 |p.2| ≤ 5 / 6 ∧ lift (cutRadius p.1 |p.2|) = |p.2| := by
      rcases hc with hc | hc
      · have : cutRadius p.1 |p.2| = edge |p.2| := by
          rw [cutRadius, min_eq_left hu1, hF, hc,
            mul_div_cancel_left₀ _ (by linarith : (2 - (|p.2| - 1 / 2) : ℝ) ≠ 0), sub_sub_cancel]
        rw [this]
        refine ⟨by rw [edge]; linarith, ?_⟩
        rw [lift, edge, min_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · rw [cutRadius_of_one_le hc.ge]
        refine ⟨by linarith, ?_⟩
        rw [lift, min_eq_left (by linarith), max_eq_right zero_le_one, hc]
    have hs : cutHeight p.1 |p.2| = 0 := by
      rw [cutHeight, hρ.2, bump_eq_zero_iff.2 (by nlinarith [hρ.1])]
      simp
    simp [cut, hs]

theorem cut_of_radius_eq_two (u : ℝ) : cut (2, u) = (2, u) := by
  have h1 : cutRadius 2 |u| = 2 := by simp [cutRadius]
  have h2 : bump 2 = 0 := bump_eq_zero_iff.2 (by norm_num)
  have h3 : lift 2 = 0 := by rw [lift]; norm_num
  have h4 : cutHeight 2 |u| = |u| := by rw [cutHeight, h1, h2, h3]; ring
  simp only [cut, h1, h4]
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h), neg_neg]

theorem cut_of_height_eq_two {r u : ℝ} (hu : |u| = 2) :
    cut (r, u) = (r, u) := by
  have h1 : cutRadius r |u| = r := cutRadius_of_one_le (by rw [hu]; norm_num)
  have h4 : cutHeight r |u| = |u| := by
    rw [cutHeight, h1, hu, mul_comm, mul_div_assoc,
      div_self (by linarith [lift_le_one r] : (2 - lift r : ℝ) ≠ 0)]
    ring
  simp only [cut, h1, h4]
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h), neg_neg]

/-- Above the tops of the cones the first coordinate stays. -/
theorem cut_fst {r u : ℝ} (hu : 1 ≤ |u|) : (cut (r, u)).1 = r := cutRadius_of_one_le hu

/-- Near the axis nothing below the tops comes near it. -/
theorem half_lt_cut_fst {p : ℝ × ℝ} (hp : p ∈ outside) (hu : |p.2| < 1) : 1 / 2 < (cut p).1 := by
  obtain ⟨-, he⟩ := cutRadius_mem (abs_nonneg p.2) hp.1 hp.2.2
  refine lt_of_lt_of_le ?_ (he.resolve_left hu.not_ge)
  rw [edge]
  linarith

/-- A point that goes to the circle of radius `1/6` round the meridian is on the axis. -/
theorem fst_eq_zero_of_dist {p : ℝ × ℝ} (hp : p ∈ outside)
    (h : ((cut p).1 - 1) ^ 2 + (cut p).2 ^ 2 = (1 / 6) ^ 2) : p.1 = 0 := by
  obtain ⟨hρ, he⟩ := cutRadius_mem (abs_nonneg p.2) hp.1 hp.2.2
  obtain ⟨hs, -⟩ := cutHeight_mem (abs_nonneg p.2) hp.2.1 he
  rw [← sq_abs (cut p).2, abs_cut_snd hp] at h
  change (cutRadius p.1 |p.2| - 1) ^ 2 + _ = _ at h
  set u := |p.2| with hu
  set ρ := cutRadius p.1 u with hρdef
  have hsq : (ρ - 1) ^ 2 ≤ (1 / 6) ^ 2 := by nlinarith
  have hsb : cutHeight p.1 u = bump ρ := by
    rw [bump, show (1 / 6) ^ 2 - (ρ - 1) ^ 2 = cutHeight p.1 u ^ 2 by linarith,
      Real.sqrt_sq ((bump_nonneg _).trans hs)]
  obtain ⟨h1, h2⟩ :=
      abs_le.1 ((sq_le_sq).1 hsq |>.trans_eq (abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)))
  have hl : lift ρ = u := by
    have hb := bump_le ρ
    rw [cutHeight, ← hρdef, add_eq_left, div_eq_zero_iff, mul_eq_zero] at hsb
    rcases hsb with (hz | hz) | hz <;> linarith [lift_le_one ρ]
  rw [lift, min_eq_right (by linarith), max_eq_right (by linarith)] at hl
  have hu1 : u ≤ 1 / 2 := by linarith
  have hedge : ρ = edge u := by rw [edge]; linarith
  rw [hρdef, cutRadius, min_eq_left (by linarith : u ≤ 1), radius,
    max_eq_left (by linarith : u - 1 / 2 ≤ 0), sub_zero] at hedge
  have : (0 : ℝ) < 2 - edge u := by
    linarith [(edge_mem (abs_nonneg p.2) (by linarith : u ≤ 1)).2]
  field_simp at hedge
  nlinarith

/-- The axis goes to the axis above the cones and to the circle of radius `1/6` below them. -/
theorem cut_of_fst_eq_zero {u : ℝ} (hp : ((0 : ℝ), u) ∈ outside) :
    (cut (0, u)).1 = 0 ∨ ((cut (0, u)).1 - 1) ^ 2 + (cut (0, u)).2 ^ 2 = (1 / 6) ^ 2 := by
  rcases le_or_gt 1 |u| with h | h
  · exact .inl (cut_fst h)
  have hu : |u| ≤ 1 / 2 := not_lt.1 fun h' => hp.2.2 ⟨by simpa using sub_pos.2 h', h⟩
  refine .inr ?_
  have hρ : cutRadius 0 |u| = edge |u| := by
    rw [cutRadius, min_eq_left h.le, radius, max_eq_left (by linarith : |u| - 1 / 2 ≤ 0)]
    ring
  have hl : lift (edge |u|) = |u| := by
    rw [lift, edge, min_eq_right (by linarith [abs_nonneg u]),
      max_eq_right (by linarith [abs_nonneg u])]
    ring
  rw [← sq_abs (cut (0, u)).2, abs_cut_snd hp]
  change (cutRadius 0 |u| - 1) ^ 2 + _ = _
  rw [cutHeight, hρ, hl, sub_self, zero_mul, zero_div, add_zero, bump,
    Real.sq_sqrt (by rw [edge]; nlinarith [abs_nonneg u])]
  ring

theorem continuous_cutRadius : Continuous fun p : ℝ × ℝ => cutRadius p.1 |p.2| := by
  refine continuous_const.sub (Continuous.div (by unfold edge; fun_prop)
      (by unfold radius; fun_prop)
    fun p => ?_)
  linarith [radius_min_le |p.2|]

theorem continuousOn_cut : ContinuousOn cut outside := by
  have hρ := continuous_cutRadius
  have hl : Continuous lift := by unfold lift; fun_prop
  have hb : Continuous bump := by unfold bump; fun_prop
  have hh : Continuous fun p : ℝ × ℝ => cutHeight p.1 |p.2| := by
    refine (hb.comp hρ).add (Continuous.div ?_ (continuous_const.sub (hl.comp hρ)) fun p => ?_)
    · exact ((continuous_snd.abs).sub (hl.comp hρ)).mul (continuous_const.sub (hb.comp hρ))
    · linarith [lift_le_one (cutRadius p.1 |p.2|)]
  refine hρ.continuousOn.prodMk (ContinuousOn.if ?_ hh.continuousOn hh.neg.continuousOn)
  rintro ⟨r, u⟩ ⟨⟨hr, -, hc⟩, hu⟩
  obtain rfl : u = 0 := by
    have := frontier_le_subset_eq continuous_const continuous_snd hu
    exact this.symm
  simp only [abs_zero] at hc ⊢
  obtain ⟨-, he⟩ := cutRadius_mem le_rfl hr hc
  have he' : edge 0 ≤ cutRadius r 0 := he.resolve_left (by norm_num)
  rw [edge] at he'
  have hb0 : bump (cutRadius r 0) = 0 := bump_eq_zero_iff.2 (by nlinarith)
  have hl0 : lift (cutRadius r 0) = 0 := le_antisymm (lift_le le_rfl he) (lift_nonneg _)
  simp [cutHeight, hb0, hl0]

end Canon.CraneYetter.ArchModel

end
