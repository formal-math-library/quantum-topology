/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.TangleCrossing
import Canon.Lemmas.Kontsevich.RoundArcs
import Canon.Lemmas.TangleSkeleton.Strands

/-!
# A half-circle beside a strand with a horizontal inflection

`Tangle.inflectedCup` is the lower half-circle in the box `4 × 2` with, on its left, a climbing
strand whose height has a horizontal inflection at the middle; `Tangle.inflectedCap` has the
upper half-circle in place of the lower one. Neither picture has a double point, and each has two
points where the height is critical.

## Main results

* `Tangle.inflectedCup_critical`, `Tangle.inflectedCap_critical`: the two critical points.
* `Tangle.inflectedCup_left`, `Tangle.inflectedCap_left`: one point lies left of the turning
  point at its level.
-/

open Function Set Real Kontsevich.RoundUnknot
open scoped ContDiff

noncomputable section

/-- The skeleton of a climbing strand with a cup on its right: three points on the top line and
one on the bottom line. -/
def TangleSkeleton.strandCup : TangleSkeleton where
  circles := 0
  arcs := 2
  top := 3
  bottom := 1
  ends :=
    { toFun := fun p => if p.1 = 0 then (if p.2 then .inl 0 else .inr 0)
        else .inl (if p.2 then 2 else 1)
      invFun := Sum.elim (fun k => if k = 0 then (0, true) else (1, decide (k = 2)))
        fun _ => (0, false)
      left_inv := by
        rintro ⟨i, b⟩
        fin_cases i <;> cases b <;> rfl
      right_inv := by
        rintro (k | k) <;> fin_cases k <;> rfl }

/-- The skeleton of a climbing strand with a cap on its right: one point on the top line and
three on the bottom line; the cap starts at the right. -/
def TangleSkeleton.strandCap : TangleSkeleton where
  circles := 0
  arcs := 2
  top := 1
  bottom := 3
  ends :=
    { toFun := fun p => if p.1 = 0 then (if p.2 then .inl 0 else .inr 0)
        else .inr (if p.2 then 1 else 2)
      invFun := Sum.elim (fun _ => (0, true))
        fun k => if k = 0 then (0, false) else (1, decide (k = 1))
      left_inv := by
        rintro ⟨i, b⟩
        fin_cases i <;> cases b <;> rfl
      right_inv := by
        rintro (k | k) <;> fin_cases k <;> rfl }

namespace Tangle

/-- The climbing strand left of the half-circle: its height `1 + 8 (s - 1/2)³` has a horizontal
inflection at the middle, where it moves to the right. -/
def inflectedSideArc (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 / 2 + (2 * s - 1) * (s * (1 - s)) / 4, 0, 1 + 8 * (s - 1 / 2) ^ 3]

/-- The velocity of the strand. -/
theorem hasDerivAt_inflectedSideArc (s : ℝ) :
    HasDerivAt inflectedSideArc
      !₂[(2 * (s * (1 - s)) + (2 * s - 1) * (1 - 2 * s)) / 4, 0, 24 * (s - 1 / 2) ^ 2] s := by
  refine hasDerivAt_vec ?_ (hasDerivAt_const s (0 : ℝ)) ?_
  · exact ((((hasDerivAt_id' s).const_mul 2).sub_const 1).mul
      ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_sub 1)) |>.div_const 4
      |>.const_add (1 / 2)).congr_deriv (by simp only [Pi.mul_apply]; ring)
  · exact ((((hasDerivAt_id' s).sub_const (1 / 2)).fun_pow 3).const_mul 8
      |>.const_add 1).congr_deriv (by simp; ring)

/-- The strand is smooth. -/
theorem contDiff_inflectedSideArc : ContDiff ℝ ∞ inflectedSideArc :=
  contDiff_vec (by fun_prop) contDiff_const (by fun_prop)

/-- The strand is regular. -/
theorem inflectedSideArc_deriv_ne_zero (s : ℝ) : deriv inflectedSideArc s ≠ 0 := by
  intro h
  rw [(hasDerivAt_inflectedSideArc s).deriv] at h
  have h0 : (2 * (s * (1 - s)) + (2 * s - 1) * (1 - 2 * s)) / 4 = (0 : ℝ) := congrArg (· 0) h
  have h2 : 24 * (s - 1 / 2) ^ 2 = (0 : ℝ) := congrArg (· 2) h
  obtain rfl : s = 1 / 2 := by nlinarith [sq_nonneg (s - 1 / 2)]
  norm_num at h0

/-- The strand stays left of `x = 1` and, between its ends, strictly inside the levels. -/
theorem inflectedSideArc_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < inflectedSideArc s 0 ∧ inflectedSideArc s 0 < 1 := by
  obtain ⟨h0, h1⟩ := hs
  have hq : 0 ≤ s * (1 - s) := mul_nonneg h0 (sub_nonneg.2 h1)
  have hq' : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have h2 : |(2 * s - 1) * (s * (1 - s))| ≤ 1 * (1 / 4) := by
    rw [abs_mul, abs_of_nonneg hq]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) hq' hq zero_le_one
  rw [abs_le] at h2
  show 0 < 1 / 2 + (2 * s - 1) * (s * (1 - s)) / 4 ∧
    1 / 2 + (2 * s - 1) * (s * (1 - s)) / 4 < 1
  constructor <;> linarith [h2.1, h2.2]

/-- The height of the strand is injective. -/
theorem inflectedSideArc_injective {s t : ℝ}
    (h : inflectedSideArc s 2 = inflectedSideArc t 2) : s = t := by
  change 1 + 8 * (s - 1 / 2) ^ 3 = 1 + 8 * (t - 1 / 2) ^ 3 at h
  have h3 : (s - 1 / 2) ^ 3 = (t - 1 / 2) ^ 3 := by linarith
  have := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).injective h3
  linarith

/-- Between its ends the strand is inside the box `4 × 2`. -/
theorem inflectedSideArc_box {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    inflectedSideArc s ∈ tangleBoxInterior 4 2 := by
  obtain ⟨h0, h1⟩ := inflectedSideArc_mem ⟨hs.1.le, hs.2.le⟩
  refine ⟨⟨h0, by linarith⟩, ⟨show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num⟩,
    show (0 : ℝ) < 1 + 8 * (s - 1 / 2) ^ 3 ∧ 1 + 8 * (s - 1 / 2) ^ 3 < 2 from ⟨?_, ?_⟩⟩
  · nlinarith [pow_lt_pow_left₀ (show 1 / 2 - s < 1 / 2 by linarith [hs.1]), hs.1, hs.2,
      sq_nonneg (s - 1 / 2), mul_pos hs.1 (sub_pos.2 hs.2)]
  · nlinarith [hs.1, hs.2, sq_nonneg (s - 1 / 2), mul_pos hs.1 (sub_pos.2 hs.2)]

/-- The lower half-circle with an inflected strand on its left. -/
def inflectedCup : Tangle TangleSkeleton.strandCup where
  width := 4
  height := 2
  width_pos := by norm_num
  height_pos := by norm_num
  circ i := i.elim0
  arc := ![inflectedSideArc, minArc]
  circ_contDiff i := i.elim0
  arc_contDiff := (Fin.forall_fin_two
    (p := fun j => ContDiff ℝ ∞ (![inflectedSideArc, minArc] j))).2
    ⟨contDiff_inflectedSideArc, contDiff_minArc⟩
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero := (Fin.forall_fin_two
      (p := fun j => ∀ s ∈ Icc (0 : ℝ) 1, deriv (![inflectedSideArc, minArc] j) s ≠ 0)).2
    ⟨fun s _ => inflectedSideArc_deriv_ne_zero s, fun s _ => by
      show deriv minArc s ≠ 0
      rw [(hasDerivAt_minArc s).deriv]; exact smul_tan_ne_zero _⟩
  injective := by
    suffices H : ∀ (j j' : Fin 2) (s s' : unitInterval), ![inflectedSideArc, minArc] j s =
        ![inflectedSideArc, minArc] j' s' → j = j' ∧ s = s' by
      rintro (⟨i, _⟩ | ⟨j, s⟩) (⟨i', _⟩ | ⟨j', s'⟩) hq
      · exact i.elim0
      · exact i.elim0
      · exact i'.elim0
      · obtain ⟨rfl, rfl⟩ := H j j' s s' hq
        rfl
    intro j j' s s' hq
    have h0 := congrArg (· 0) hq
    have hm : ∀ t : unitInterval, 1 ≤ minArc t 0 := fun t => by
      show 1 ≤ 2 - cos (π * t); linarith [cos_le_one (π * t)]
    fin_cases j <;> fin_cases j' <;> simp at hq h0 ⊢
    · exact Subtype.ext (inflectedSideArc_injective (congrArg (· 2) hq))
    · linarith [(inflectedSideArc_mem s.2).2, hm s']
    · linarith [(inflectedSideArc_mem s'.2).2, hm s]
    · exact Subtype.ext (mul_left_cancel₀ pi_ne_zero
        (injOn_cos (pi_mul_mem_Icc s.2) (pi_mul_mem_Icc s'.2) (by simpa [minArc] using h0)))
  topX := ![1 / 2, 1, 3]
  bottomX := ![1 / 2]
  topX_strictMono := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  bottomX_strictMono := Fin.strictMono_iff_lt_succ.2 fun i => i.elim0
  topX_mem k := by
    fin_cases k
    exacts [show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 4 by norm_num,
      show (0 : ℝ) < 1 ∧ (1 : ℝ) < 4 by norm_num, show (0 : ℝ) < 3 ∧ (3 : ℝ) < 4 by norm_num]
  bottomX_mem k := by
    fin_cases k
    exact show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 4 by norm_num
  arc_end j b := by
    change Fin 2 at j
    fin_cases j <;> cases b
    · show inflectedSideArc 0 = !₂[1 / 2, 0, 0]
      apply vec_ext <;> norm_num
    · show inflectedSideArc 1 = !₂[1 / 2, 0, 2]
      apply vec_ext <;> norm_num
    · show minArc 0 = !₂[1, 0, 2]
      apply vec_ext <;> norm_num
    · show minArc 1 = !₂[3, 0, 2]
      apply vec_ext <;> norm_num
  circ_mem i := i.elim0
  arc_mem := (Fin.forall_fin_two (p := fun j => ∀ s ∈ Ioo (0 : ℝ) 1,
      ![inflectedSideArc, minArc] j s ∈ tangleBoxInterior 4 2)).2
    ⟨fun _ hs => inflectedSideArc_box hs, fun s hs => minT.arc_mem (0 : Fin 1) s hs⟩

/-- The upper half-circle with an inflected strand on its left. -/
def inflectedCap : Tangle TangleSkeleton.strandCap where
  width := 4
  height := 2
  width_pos := by norm_num
  height_pos := by norm_num
  circ i := i.elim0
  arc := ![inflectedSideArc, maxArc]
  circ_contDiff i := i.elim0
  arc_contDiff := (Fin.forall_fin_two
    (p := fun j => ContDiff ℝ ∞ (![inflectedSideArc, maxArc] j))).2
    ⟨contDiff_inflectedSideArc, contDiff_maxArc⟩
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero := (Fin.forall_fin_two
      (p := fun j => ∀ s ∈ Icc (0 : ℝ) 1, deriv (![inflectedSideArc, maxArc] j) s ≠ 0)).2
    ⟨fun s _ => inflectedSideArc_deriv_ne_zero s, fun s _ => by
      show deriv maxArc s ≠ 0
      rw [(hasDerivAt_maxArc s).deriv]; exact smul_tan_ne_zero _⟩
  injective := by
    suffices H : ∀ (j j' : Fin 2) (s s' : unitInterval), ![inflectedSideArc, maxArc] j s =
        ![inflectedSideArc, maxArc] j' s' → j = j' ∧ s = s' by
      rintro (⟨i, _⟩ | ⟨j, s⟩) (⟨i', _⟩ | ⟨j', s'⟩) hq
      · exact i.elim0
      · exact i.elim0
      · exact i'.elim0
      · obtain ⟨rfl, rfl⟩ := H j j' s s' hq
        rfl
    intro j j' s s' hq
    have h0 := congrArg (· 0) hq
    have hm : ∀ t : unitInterval, 1 ≤ maxArc t 0 := fun t => by
      show 1 ≤ 2 + cos (π * t); linarith [neg_one_le_cos (π * t)]
    fin_cases j <;> fin_cases j' <;> simp at hq h0 ⊢
    · exact Subtype.ext (inflectedSideArc_injective (congrArg (· 2) hq))
    · linarith [(inflectedSideArc_mem s.2).2, hm s']
    · linarith [(inflectedSideArc_mem s'.2).2, hm s]
    · exact Subtype.ext (mul_left_cancel₀ pi_ne_zero
        (injOn_cos (pi_mul_mem_Icc s.2) (pi_mul_mem_Icc s'.2) (by simpa [maxArc] using h0)))
  topX := ![1 / 2]
  bottomX := ![1 / 2, 1, 3]
  topX_strictMono := Fin.strictMono_iff_lt_succ.2 fun i => i.elim0
  bottomX_strictMono := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  bottomX_mem k := by
    fin_cases k
    exacts [show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 4 by norm_num,
      show (0 : ℝ) < 1 ∧ (1 : ℝ) < 4 by norm_num, show (0 : ℝ) < 3 ∧ (3 : ℝ) < 4 by norm_num]
  topX_mem k := by
    fin_cases k
    exact show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 4 by norm_num
  arc_end j b := by
    change Fin 2 at j
    fin_cases j <;> cases b
    · show inflectedSideArc 0 = !₂[1 / 2, 0, 0]
      apply vec_ext <;> norm_num
    · show inflectedSideArc 1 = !₂[1 / 2, 0, 2]
      apply vec_ext <;> norm_num
    · show maxArc 0 = !₂[3, 0, 0]
      apply vec_ext <;> norm_num
    · show maxArc 1 = !₂[1, 0, 0]
      apply vec_ext <;> norm_num
  circ_mem i := i.elim0
  arc_mem := (Fin.forall_fin_two (p := fun j => ∀ s ∈ Ioo (0 : ℝ) 1,
      ![inflectedSideArc, maxArc] j s ∈ tangleBoxInterior 4 2)).2
    ⟨fun _ hs => inflectedSideArc_box hs, fun s hs => (maxT 2 one_lt_two).arc_mem (0 : Fin 1) s hs⟩

/-- Both pictures lie in the plane of the diagram, and so do their velocities. -/
theorem inflected_flat :
    (∀ p, inflectedCup.toFun p 1 = 0) ∧ (∀ p, inflectedCap.toFun p 1 = 0) ∧
      (∀ j s, deriv (inflectedCup.arc j) s 1 = 0) ∧ ∀ j s, deriv (inflectedCap.arc j) s 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (⟨i, _⟩ | ⟨j, s⟩)
    · exact i.elim0
    · change Fin 2 at j
      fin_cases j <;> rfl
  · rintro (⟨i, _⟩ | ⟨j, s⟩)
    · exact i.elim0
    · change Fin 2 at j
      fin_cases j <;> rfl
  · intro j s
    change Fin 2 at j
    fin_cases j
    · show deriv inflectedSideArc s 1 = 0
      rw [(hasDerivAt_inflectedSideArc s).deriv]; rfl
    · show deriv minArc s 1 = 0
      rw [(hasDerivAt_minArc s).deriv]; exact smul_tan_one _
  · intro j s
    change Fin 2 at j
    fin_cases j
    · show deriv inflectedSideArc s 1 = 0
      rw [(hasDerivAt_inflectedSideArc s).deriv]; rfl
    · show deriv maxArc s 1 = 0
      rw [(hasDerivAt_maxArc s).deriv]; exact smul_tan_one _

/-- The cup's picture has critical height at the inflection and at the minimum. -/
theorem inflectedCup_critical (j : Fin 2) : inflectedCup.velocity (.inr (j, half)) 2 = 0 := by
  fin_cases j
  · show deriv inflectedSideArc (1 / 2) 2 = 0
    rw [(hasDerivAt_inflectedSideArc _).deriv]
    show (24 : ℝ) * (1 / 2 - 1 / 2) ^ 2 = 0
    norm_num
  · show deriv minArc (1 / 2) 2 = 0
    rw [(hasDerivAt_minArc _).deriv, Kontsevich.RoundUnknot.tan, smul_vec, vec_two]
    simp [← div_eq_mul_inv]

/-- The cap's picture has critical height at the inflection and at the maximum. -/
theorem inflectedCap_critical (j : Fin 2) : inflectedCap.velocity (.inr (j, half)) 2 = 0 := by
  fin_cases j
  · show deriv inflectedSideArc (1 / 2) 2 = 0
    rw [(hasDerivAt_inflectedSideArc _).deriv]
    show (24 : ℝ) * (1 / 2 - 1 / 2) ^ 2 = 0
    norm_num
  · show deriv maxArc (1 / 2) 2 = 0
    rw [(hasDerivAt_maxArc _).deriv, Kontsevich.RoundUnknot.tan, smul_vec, vec_two]
    simp [← div_eq_mul_inv]

/-- One point lies left of the minimum at its level: the middle of the strand. -/
theorem inflectedCup_left :
    {r | (inflectedCup.projection r).2 = (inflectedCup.projection (.inr ((1 : Fin 2), half))).2 ∧
      (inflectedCup.projection r).1 < (inflectedCup.projection (.inr ((1 : Fin 2), half))).1} =
    {.inr ((0 : Fin 2), half)} := by
  ext r
  rcases r with ⟨i, _⟩ | ⟨j, s⟩
  · exact i.elim0
  change Fin 2 at j
  have hp : π * (1 / 2) = π / 2 := by ring
  simp only [mem_ofPred_eq, mem_singleton_iff]
  fin_cases j
  · change (1 + 8 * ((s : ℝ) - 1 / 2) ^ 3 = 2 - Real.sin (π * (1 / 2)) ∧
      inflectedSideArc s 0 < 2 - Real.cos (π * (1 / 2))) ↔ _
    rw [hp, sin_pi_div_two, cos_pi_div_two]
    refine ⟨fun h => congrArg Sum.inr (Prod.ext rfl (Subtype.ext ?_)), fun h => ?_⟩
    · exact inflectedSideArc_injective
        (show 1 + 8 * ((s : ℝ) - 1 / 2) ^ 3 = 1 + 8 * (1 / 2 - 1 / 2) ^ 3 by linarith [h.1])
    · obtain rfl := (Prod.mk.inj (Sum.inr_injective h)).2
      exact ⟨by norm_num [half], by linarith [(inflectedSideArc_mem half.2).2]⟩
  · change (2 - Real.sin (π * s) = 2 - Real.sin (π * (1 / 2)) ∧
      2 - Real.cos (π * s) < 2 - Real.cos (π * (1 / 2))) ↔ _
    rw [hp, sin_pi_div_two, cos_pi_div_two]
    refine ⟨fun h => ?_, fun h => absurd (Prod.mk.inj (Sum.inr_injective h)).1
      (fun e => absurd (congrArg Fin.val e) (by norm_num))⟩
    exfalso
    nlinarith [sin_sq_add_cos_sq (π * s), h.1, h.2]

/-- One point lies left of the maximum at its level: the middle of the strand. -/
theorem inflectedCap_left :
    {r | (inflectedCap.projection r).2 = (inflectedCap.projection (.inr ((1 : Fin 2), half))).2 ∧
      (inflectedCap.projection r).1 < (inflectedCap.projection (.inr ((1 : Fin 2), half))).1} =
    {.inr ((0 : Fin 2), half)} := by
  ext r
  rcases r with ⟨i, _⟩ | ⟨j, s⟩
  · exact i.elim0
  change Fin 2 at j
  have hp : π * (1 / 2) = π / 2 := by ring
  simp only [mem_ofPred_eq, mem_singleton_iff]
  fin_cases j
  · change (1 + 8 * ((s : ℝ) - 1 / 2) ^ 3 = Real.sin (π * (1 / 2)) ∧
      inflectedSideArc s 0 < 2 + Real.cos (π * (1 / 2))) ↔ _
    rw [hp, sin_pi_div_two, cos_pi_div_two]
    refine ⟨fun h => congrArg Sum.inr (Prod.ext rfl (Subtype.ext ?_)), fun h => ?_⟩
    · exact inflectedSideArc_injective
        (show 1 + 8 * ((s : ℝ) - 1 / 2) ^ 3 = 1 + 8 * (1 / 2 - 1 / 2) ^ 3 by linarith [h.1])
    · obtain rfl := (Prod.mk.inj (Sum.inr_injective h)).2
      exact ⟨by norm_num [half], by linarith [(inflectedSideArc_mem half.2).2]⟩
  · change (Real.sin (π * s) = Real.sin (π * (1 / 2)) ∧
      2 + Real.cos (π * s) < 2 + Real.cos (π * (1 / 2))) ↔ _
    rw [hp, sin_pi_div_two, cos_pi_div_two]
    refine ⟨fun h => ?_, fun h => absurd (Prod.mk.inj (Sum.inr_injective h)).1
      (fun e => absurd (congrArg Fin.val e) (by norm_num))⟩
    exfalso
    nlinarith [sin_sq_add_cos_sq (π * s), h.1, h.2]

end Tangle
