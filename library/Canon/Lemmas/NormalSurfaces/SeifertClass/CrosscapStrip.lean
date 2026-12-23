/-
The reflected strips about the letters of the band model.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.CrosscapCore

/-!
# The strip across the two sides of a letter

Concentric half circles about the vertex between the two sides of the letter `i`, of radii
between `1/4` and `3/4`, make a strip in the surface.  Going once round, it comes back reflected.

## Main definitions and statements

* `NormalSurfaces.SeifertClass.Crosscap.stripFun`: the strip, over the whole plane.
* `NormalSurfaces.SeifertClass.Crosscap.stripFun_add_one`: it comes back reflected.
* `NormalSurfaces.SeifertClass.Crosscap.isLocallyInjective_stripFun`.
* `NormalSurfaces.SeifertClass.Crosscap.stripFun_mem`: it avoids the discs.

This file contains lemmas and auxiliary definitions only.
-/

open Real Set Metric Function Topology

noncomputable section

namespace NormalSurfaces.SeifertClass.Crosscap

variable {g m : ℕ}

/-- The height of a line of the strip. -/
def stripShift (v : ℝ) : ℝ := arctan v / (2 * π)

/-- The height is less than a quarter in absolute value. -/
theorem stripShift_bounds (v : ℝ) : stripShift v ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := by
  have h1 := neg_pi_div_two_lt_arctan v
  have h2 := arctan_lt_pi_div_two v
  have := pi_pos
  constructor <;> rw [stripShift]
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

/-- Opposite lines have opposite heights. -/
theorem stripShift_neg (v : ℝ) : stripShift (-v) = -stripShift v := by
  rw [stripShift, stripShift, arctan_neg, neg_div]

/-- Different lines have different heights. -/
theorem injective_stripShift : Injective stripShift := fun v w h => by
  refine arctan_injective ?_
  simpa [stripShift, div_left_inj', pi_ne_zero] using h

/-- The height depends continuously on the line. -/
theorem continuous_stripShift : Continuous stripShift := continuous_arctan.div_const _

/-- The strip in the coordinates of the polygon. -/
def stripCoord (i : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if 0 ≤ sin (π * p.1) then
    (1 - (1 / 2 - stripShift p.2) * sin (π * p.1),
      2 * (i : ℝ) + 1 - (1 / 2 - stripShift p.2) * cos (π * p.1))
  else
    (1 + (1 / 2 + stripShift p.2) * sin (π * p.1),
      2 * (i : ℝ) + 1 + (1 / 2 + stripShift p.2) * cos (π * p.1))

/-- The strip lies between the two sides of its letter. -/
theorem stripCoord_mem (i : ℕ) (p : ℝ × ℝ) :
    (stripCoord i p).1 ∈ Ioc (1 / 4 : ℝ) 1 ∧
      (stripCoord i p).2 ∈ Ioo (2 * (i : ℝ) + 1 / 4) (2 * (i : ℝ) + 7 / 4) := by
  obtain ⟨h1, h2⟩ := stripShift_bounds p.2
  have hs1 := sin_le_one (π * p.1)
  have hs2 := neg_one_le_sin (π * p.1)
  have hc1 := cos_le_one (π * p.1)
  have hc2 := neg_one_le_cos (π * p.1)
  unfold stripCoord
  split_ifs with h
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> nlinarith
  · have := not_le.1 h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> nlinarith

variable {B : Type*} {f : closedBall (0 : ℂ) 1 → B}

/-- The strip across the letter `i` in the surface. -/
def stripFun (f : closedBall (0 : ℂ) 1 → B) (g i : ℕ) (p : ℝ × ℝ) : B :=
  f (point g (stripCoord i p).1 (stripCoord i p).2)

/-- The middle line of the strip. -/
theorem stripFun_middle (i : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    stripFun f g i (t, 0) =
      f (point g (1 - sin (π * t) / 2) (2 * (i : ℝ) + 1 - cos (π * t) / 2)) := by
  have h : 0 ≤ sin (π * t) := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le ht.1)
    (mul_le_of_le_one_right pi_pos.le ht.2)
  simp only [stripFun, stripCoord, if_pos h, stripShift, arctan_zero, zero_div, sub_zero]
  congr 2 <;> ring

variable (hg : 0 < g) (hfib : ∀ z w, f z = f w ↔ Relation.EqvGen (Surface.CrosscapRel g) z w)

include hg hfib

/-- Where the strip meets the rim, the two formulas agree. -/
theorem apply_stripCoord_branch (i : Fin g) {t : ℝ} (v : ℝ) (ht : sin t = 0) :
    f (point g (1 - (1 / 2 - stripShift v) * sin t)
        (2 * ((i : ℕ) : ℝ) + 1 - (1 / 2 - stripShift v) * cos t)) =
      f (point g (1 + (1 / 2 + stripShift v) * sin t)
        (2 * ((i : ℕ) : ℝ) + 1 + (1 / 2 + stripShift v) * cos t)) := by
  obtain ⟨h1, h2⟩ := stripShift_bounds v
  rw [ht, mul_zero, mul_zero, sub_zero, add_zero]
  rcases sin_eq_zero_iff_cos_eq.1 ht with hc | hc <;> rw [hc]
  · rw [show 2 * ((i : ℕ) : ℝ) + 1 - (1 / 2 - stripShift v) * 1 =
        2 * ((i : ℕ) : ℝ) + ((0 : Fin 2) : ℕ) + (1 / 2 + stripShift v) by simp; ring,
      show 2 * ((i : ℕ) : ℝ) + 1 + (1 / 2 + stripShift v) * 1 =
        2 * ((i : ℕ) : ℝ) + ((1 : Fin 2) : ℕ) + (1 / 2 + stripShift v) by simp]
    exact (apply_point_side_eq_iff hg hfib ⟨one_pos, le_rfl⟩ ⟨one_pos, le_rfl⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).2 ⟨rfl, rfl, rfl, Or.inr rfl⟩
  · rw [show 2 * ((i : ℕ) : ℝ) + 1 - (1 / 2 - stripShift v) * -1 =
        2 * ((i : ℕ) : ℝ) + ((1 : Fin 2) : ℕ) + (1 / 2 - stripShift v) by simp; ring,
      show 2 * ((i : ℕ) : ℝ) + 1 + (1 / 2 + stripShift v) * -1 =
        2 * ((i : ℕ) : ℝ) + ((0 : Fin 2) : ℕ) + (1 / 2 - stripShift v) by simp; ring]
    exact (apply_point_side_eq_iff hg hfib ⟨one_pos, le_rfl⟩ ⟨one_pos, le_rfl⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).2 ⟨rfl, rfl, rfl, Or.inr rfl⟩

/-- The strip is continuous. -/
theorem continuous_stripFun [TopologicalSpace B] (hf : Continuous f) (i : Fin g) :
    Continuous (stripFun f g i) := by
  have hc := continuous_apply_point (g := g) hf
  have hs : Continuous fun p : ℝ × ℝ => sin (π * p.1) := by fun_prop
  have hv : Continuous fun p : ℝ × ℝ => stripShift p.2 := continuous_stripShift.comp continuous_snd
  have h1 : Continuous fun p : ℝ × ℝ => f (point g (1 - (1 / 2 - stripShift p.2) * sin (π * p.1))
      (2 * ((i : ℕ) : ℝ) + 1 - (1 / 2 - stripShift p.2) * cos (π * p.1))) :=
    hc.comp ((continuous_const.sub ((continuous_const.sub hv).mul hs)).prodMk
      (continuous_const.sub ((continuous_const.sub hv).mul (by fun_prop))))
  have h2 : Continuous fun p : ℝ × ℝ => f (point g (1 + (1 / 2 + stripShift p.2) * sin (π * p.1))
      (2 * ((i : ℕ) : ℝ) + 1 + (1 / 2 + stripShift p.2) * cos (π * p.1))) :=
    hc.comp ((continuous_const.add ((continuous_const.add hv).mul hs)).prodMk
      (continuous_const.add ((continuous_const.add hv).mul (by fun_prop))))
  refine (Continuous.if_le h1 h2 (continuous_const (y := (0 : ℝ))) hs fun p hp =>
    apply_stripCoord_branch hg hfib i p.2 hp.symm).congr fun p => ?_
  simp only [stripFun, stripCoord]
  split_ifs <;> rfl

/-- Going once round, the strip comes back reflected. -/
theorem stripFun_add_one (i : Fin g) (t v : ℝ) :
    stripFun f g i (t + 1, v) = stripFun f g i (t, -v) := by
  have hs : sin (π * (t + 1)) = -sin (π * t) := by rw [mul_add, mul_one, sin_add_pi]
  have hc : cos (π * (t + 1)) = -cos (π * t) := by rw [mul_add, mul_one, cos_add_pi]
  simp only [stripFun, stripCoord, hs, hc, stripShift_neg, neg_nonneg]
  rcases lt_trichotomy (sin (π * t)) 0 with h | h | h
  · rw [if_pos h.le, if_neg (not_le.2 h)]
    congr 2 <;> ring
  · rw [if_pos h.le, if_pos h.ge]
    have key := apply_stripCoord_branch hg hfib i (-v) h
    rw [stripShift_neg] at key
    refine Eq.trans ?_ key.symm
    simp only [h]
    congr 2 <;> ring
  · rw [if_neg (not_le.2 h), if_pos h.le]
    congr 2 <;> ring

/-- The strip after any number of turns. -/
theorem stripFun_add_int (i : Fin g) (n : ℤ) : ∀ t v : ℝ,
    stripFun f g i (t + n, v) = stripFun f g i (t, (-1 : ℝ) ^ n * v) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    intro t v
    push_cast at ih ⊢
    rw [← add_assoc, stripFun_add_one hg hfib, ih, zpow_add_one₀ (by norm_num)]
    ring_nf
  | pred k ih =>
    intro t v
    have h := stripFun_add_one hg hfib i (t + ((-k - 1 : ℤ) : ℝ)) (-v)
    rw [neg_neg] at h
    rw [← h, show t + ((-k - 1 : ℤ) : ℝ) + 1 = t + ((-k : ℤ) : ℝ) by push_cast; ring, ih,
      zpow_sub_one₀ (by norm_num)]
    norm_num

/-- Within one turn the strip takes each value once. -/
theorem eq_of_stripFun_eq (i : Fin g) {t t' v v' : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (ht' : t' ∈ Ico (0 : ℝ) 1) (h : stripFun f g i (t, v) = stripFun f g i (t', v')) :
    t = t' ∧ v = v' := by
  have hmem : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 → π * t ∈ Ico 0 π := fun ht =>
    ⟨mul_nonneg pi_pos.le ht.1, mul_lt_of_lt_one_right pi_pos ht.2⟩
  have hsin : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 → 0 ≤ sin (π * t) := fun ht =>
    sin_nonneg_of_nonneg_of_le_pi (hmem ht).1 (hmem ht).2.le
  have hrim : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 → sin (π * t) = 0 → t = 0 := fun ht h0 => by
    by_contra hne
    exact (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (lt_of_le_of_ne ht.1 (Ne.symm hne)))
      (hmem ht).2).ne' h0
  obtain ⟨hr, hp⟩ := stripCoord_mem i (t, v)
  obtain ⟨hr', hp'⟩ := stripCoord_mem i (t', v')
  obtain ⟨h1, h2⟩ := stripShift_bounds v
  obtain ⟨h1', h2'⟩ := stripShift_bounds v'
  simp only [stripFun, stripCoord, if_pos (hsin ht), if_pos (hsin ht')] at h hr hr' hp hp'
  have he := radius_eq_of_apply_point_eq hg hfib ⟨by linarith [hr.1], hr.2⟩
    ⟨by linarith [hr'.1], hr'.2⟩ h
  rcases eq_or_lt_of_le (hsin ht) with h0 | h0
  · obtain rfl := hrim ht h0.symm
    obtain rfl : t' = 0 := hrim ht' (by
      rw [mul_zero, sin_zero, mul_zero, sub_zero, eq_comm, sub_eq_self] at he
      exact (mul_eq_zero.1 he).resolve_left (by linarith))
    simp only [mul_zero, sin_zero, cos_zero, sub_zero, mul_one] at h
    rw [show 2 * ((i : ℕ) : ℝ) + 1 - (1 / 2 - stripShift v) =
        2 * ((i : ℕ) : ℝ) + ((0 : Fin 2) : ℕ) + (1 / 2 + stripShift v) by simp; ring,
      show 2 * ((i : ℕ) : ℝ) + 1 - (1 / 2 - stripShift v') =
        2 * ((i : ℕ) : ℝ) + ((0 : Fin 2) : ℕ) + (1 / 2 + stripShift v') by simp; ring] at h
    have := ((apply_point_side_eq_iff hg hfib ⟨one_pos, le_rfl⟩ ⟨one_pos, le_rfl⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).1 h).2.1
    exact ⟨rfl, injective_stripShift (by linarith)⟩
  · have hlt : ‖(point g (1 - (1 / 2 - stripShift v) * sin (π * t))
        (2 * ((i : ℕ) : ℝ) + 1 - (1 / 2 - stripShift v) * cos (π * t)) : ℂ)‖ < 1 := by
      rw [norm_point ⟨by linarith [hr.1], hr.2⟩]
      nlinarith
    obtain ⟨-, k, hk⟩ := point_eq_point hg ⟨by linarith [hr.1], hr.2⟩
      ⟨by linarith [hr'.1], hr'.2⟩ (eq_of_apply_eq_of_norm_lt hg hfib hlt h)
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have hcos := eq_of_eq_add_mul hk
      (abs_lt.2 ⟨by linarith [hp.1, hp'.2], by linarith [hp.2, hp'.1]⟩)
    have hR : 1 / 2 - stripShift v = 1 / 2 - stripShift v' := by
      have e1 : (1 / 2 - stripShift v) * sin (π * t) = (1 / 2 - stripShift v') * sin (π * t') := by
        linarith
      have e2 : (1 / 2 - stripShift v) * cos (π * t) = (1 / 2 - stripShift v') * cos (π * t') := by
        linarith
      have e3 : (1 / 2 - stripShift v) ^ 2 = (1 / 2 - stripShift v') ^ 2 := by
        linear_combination ((1 / 2 - stripShift v) * sin (π * t) +
          (1 / 2 - stripShift v') * sin (π * t')) * e1 +
          ((1 / 2 - stripShift v) * cos (π * t) + (1 / 2 - stripShift v') * cos (π * t')) * e2 -
          (1 / 2 - stripShift v) ^ 2 * sin_sq_add_cos_sq (π * t) +
          (1 / 2 - stripShift v') ^ 2 * sin_sq_add_cos_sq (π * t')
      exact (sq_eq_sq₀ (by linarith) (by linarith)).1 e3
    have hv : v = v' := injective_stripShift (by linarith)
    subst hv
    refine ⟨?_, rfl⟩
    have hc : cos (π * t) = cos (π * t') :=
      mul_left_cancel₀ (by linarith : (1 / 2 - stripShift v : ℝ) ≠ 0) (by linarith)
    exact mul_left_cancel₀ pi_ne_zero
      (injOn_cos (Ico_subset_Icc_self (hmem ht)) (Ico_subset_Icc_self (hmem ht')) hc)

/-- **The strip is locally injective.** -/
theorem isLocallyInjective_stripFun (i : Fin g) : IsLocallyInjective (stripFun f g i) := by
  intro p
  refine ⟨Ioo (p.1 - 1 / 2) (p.1 + 1 / 2) ×ˢ univ, isOpen_Ioo.prod isOpen_univ,
    ⟨⟨by linarith, by linarith⟩, mem_univ _⟩, ?_⟩
  rintro ⟨t, v⟩ ⟨ht, -⟩ ⟨t', v'⟩ ⟨ht', -⟩ h
  simp only at ht ht'
  have e : ∀ s w : ℝ, stripFun f g i (s, w) =
      stripFun f g i (Int.fract s, (-1 : ℝ) ^ ⌊s⌋ * w) := fun s w => by
    rw [← stripFun_add_int hg hfib, Int.fract_add_floor]
  rw [e t, e t'] at h
  obtain ⟨h1, h2⟩ := eq_of_stripFun_eq hg hfib i ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h
  obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 h1
  obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by
    have : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩
    exact_mod_cast this)
  obtain rfl : t = t' := by simpa [sub_eq_zero] using hk
  exact Prod.ext rfl (mul_left_cancel₀ (zpow_ne_zero _ (by norm_num)) h2)

/-- A point of the polygon off the columns and outside the central circle is off the discs. -/
theorem apply_point_mem_compl_balls {r t : ℝ}
    (hr : r ∈ Icc (1 / 4 : ℝ) 1) (ht : t ∈ Icc (1 / 4 : ℝ) (2 * g)) :
    f (point g r t) ∈ (⋃ k, (fun v => f (holeDisc g m k v)) '' ball 0 1)ᶜ := by
  rw [mem_compl_iff, mem_iUnion]
  rintro ⟨k, hk⟩
  induction k using Fin.lastCases with
  | last => exact apply_point_notMem_central hg hfib hr hk
  | cast l =>
    obtain ⟨hu, hu'⟩ := holeCentre_bounds l
    rw [apply_point_mem_hole_iff hg hfib l ⟨by linarith [hr.1], hr.2⟩
      ⟨by linarith [ht.1], ht.2⟩, (chordHalf_eq_zero_iff (holeRadius_bounds m).1.le).2
      (le_abs.2 (Or.inl (by linarith [ht.1, (holeRadius_bounds m).1])))] at hk
    linarith [abs_nonneg (r - 1 / 2)]

/-- The strip avoids the discs. -/
theorem stripFun_mem (i : Fin g) (p : ℝ × ℝ) :
    stripFun f g i p ∈ (⋃ k, (fun v => f (holeDisc g m k v)) '' ball 0 1)ᶜ := by
  obtain ⟨hr, ht⟩ := stripCoord_mem i p
  have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  exact apply_point_mem_compl_balls hg hfib ⟨hr.1.le, hr.2⟩
    ⟨by linarith [ht.1, (Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ _)], by linarith [ht.2]⟩

end NormalSurfaces.SeifertClass.Crosscap
