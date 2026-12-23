/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.ArcHeights
import Canon.Lemmas.QuantumTrace.Lead.SwapChartDefs
import Canon.Lemmas.QuantumTrace.Unique.ArcSwap
import Canon.Lemmas.Skein.Cut.HeightExchange

/-!
# Vertical arcs with heights in normal form, in the box of a chart

Towards the exchange of two consecutive ends `u`, `v` of a family of vertical bands over
pairwise disjoint arcs of a surface (`Canon/Lemmas/QuantumTrace/Lead/SwapExchange.lean`), this
file studies the bands whose heights are in normal form: constant near the ends, the arc of `v`
at the height `0` near its end and the arc of `u` descending from the height `1` to the height
`0` near its end.  If a half-disc chart of the surface shows the two arcs as two lines `x₁ = yu`
and `x₁ = yv`, and the other arcs enter it only where their height is far from `0`
(`Skein.EndSwap.IsSwapBox`), then in the box of the chart the bands are the standard picture of
two strands, outside the box they do not depend on which of the two ends carries the descent,
and their ends are the two standard ends in the box and ends outside the box.

## Main definitions and statements

* `Skein.EndSwap.swapHeight g u c`: heights which are constant near the ends, with the values
  `g`, except for a descent from the height `g u + 1` at the end `u`.
* `Skein.EndSwap.IsSwapBox`: the hypotheses on a chart and on the values `g` under which the
  bands with these heights are the standard pictures in the box of the chart.
* `Skein.EndSwap.IsSwapBox.inter_box`, `Skein.EndSwap.IsSwapBox.sdiff_box`,
  `Skein.EndSwap.IsSwapBox.bandEnds_eq`: the bands inside the box, outside the box, and their
  ends.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

open KRel (fromEnd)

namespace EndSwap

variable {m : ℕ}

/-! ### Heights in normal form -/

/-- The height which is constant near the two ends of every arc, with the value `g p` near the
end `p`, except that along the arc of the end `u` it descends from `g u + 1` at the end to
`g u` at the distance `c` from the end. -/
def swapHeight (g : Fin m × Bool → ℝ) (u : Fin m × Bool) (c : ℝ) (j : Fin m) (t : ℝ) : ℝ :=
  endFlatHeight (g (j, false)) (g (j, true)) t +
    if u.1 = j then Real.smoothTransition (1 - fromEnd u.2 t / c) else 0

/-- The heights in normal form are smooth. -/
theorem contDiff_swapHeight (g : Fin m × Bool → ℝ) (u : Fin m × Bool) (c : ℝ) (j : Fin m) :
    ContDiff ℝ ∞ (swapHeight g u c j) := by
  have hfe : ContDiff ℝ ∞ (fromEnd u.2) := by
    cases u.2
    · exact contDiff_id
    · exact contDiff_const.sub contDiff_id
  refine (contDiff_endFlatHeight _ _).add ?_
  by_cases hj : u.1 = j
  · simp only [if_pos hj]
    exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (hfe.div_const c))
  · simp only [if_neg hj]
    exact contDiff_const

/-- The distance of a parameter in `[0, 1]` from an end. -/
theorem abs_sub_endParam (e : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |t - endParam e| = fromEnd e t := by
  cases e
  · simp [endParam, abs_of_nonneg ht.1]
  · have : t - 1 ≤ 0 := by linarith [ht.2]
    simp [endParam, abs_of_nonpos this]

/-- Within `1 / 3` of one end of an arc, the distance from the other end is at least `2 / 3`. -/
theorem le_fromEnd_not (e : Bool) {t : ℝ} (ht : |t - endParam e| ≤ 1 / 3) :
    2 / 3 ≤ fromEnd (!e) t := by
  have h := abs_le.1 ht
  cases e
  · simp only [endParam, cond_false, sub_zero] at h
    simp only [Bool.not_false, KRel.fromEnd_true]
    linarith [h.2]
  · simp only [endParam, cond_true] at h
    simp only [Bool.not_true, KRel.fromEnd_false]
    linarith [h.1]

/-- At a distance at least `c` from the end `u`, the descent has reached its lower level. -/
theorem smoothTransition_fromEnd_eq_zero {c τ : ℝ} (hc : 0 < c) (hτ : c ≤ τ) :
    Real.smoothTransition (1 - τ / c) = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have : 1 ≤ τ / c := (one_le_div hc).2 hτ
    linarith)

/-- Near an end other than `u` the height in normal form is the value of `g` at this end. -/
theorem swapHeight_of_abs_le (g : Fin m × Bool → ℝ) {u : Fin m × Bool} {c : ℝ} (hc : 0 < c)
    (hc' : c ≤ 1 / 9) {p : Fin m × Bool} (hp : p ≠ u) {t : ℝ}
    (ht : |t - endParam p.2| ≤ 1 / 3) : swapHeight g u c p.1 t = g p := by
  rw [swapHeight, endFlatHeight_eq_of_abs_le g p ht]
  by_cases hj : u.1 = p.1
  · have hu2 : u.2 = !p.2 := by
      have hne : u.2 ≠ p.2 := fun h2 => hp (Prod.ext hj.symm h2.symm)
      cases hu : u.2 <;> cases hp2 : p.2 <;> simp_all
    rw [if_pos hj, hu2, smoothTransition_fromEnd_eq_zero hc
      (by linarith [le_fromEnd_not p.2 ht]), add_zero]
  · rw [if_neg hj, add_zero]

/-- Along the arc of the end `u`, within `3 c` of the end, the height in normal form is the
standard descent from `1` to `0`, if `g u = 0`. -/
theorem swapHeight_fromEnd {g : Fin m × Bool → ℝ} {u : Fin m × Bool} {c : ℝ} (hc : 0 < c)
    (hc' : c ≤ 1 / 9) (hg : g u = 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 3) :
    swapHeight g u c u.1 (fromEnd u.2 (c * x)) = Real.smoothTransition (1 - x) := by
  have hcx : c * x ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hc.le hx.1, by nlinarith [hx.1, hx.2]⟩
  have hflat : endFlatHeight (g (u.1, false)) (g (u.1, true)) (fromEnd u.2 (c * x)) = g u := by
    refine endFlatHeight_eq_of_abs_le g u ?_
    rw [abs_sub_endParam u.2 (KRel.fromEnd_mem_Icc u.2 hcx), KRel.fromEnd_fromEnd]
    nlinarith [hx.1, hx.2]
  rw [swapHeight, hflat, hg, zero_add, if_pos rfl, KRel.fromEnd_fromEnd,
    mul_div_cancel_left₀ x hc.ne']

/-- The height in normal form at an end: `g u + 1` at the end `u`, and the value of `g` at every
other end. -/
theorem swapHeight_endParam (g : Fin m × Bool → ℝ) {u : Fin m × Bool} {c : ℝ} (hc : 0 < c)
    (hc' : c ≤ 1 / 9) (p : Fin m × Bool) :
    swapHeight g u c p.1 (endParam p.2) = if p = u then g u + 1 else g p := by
  by_cases hp : p = u
  · subst hp
    have hflat : endFlatHeight (g (p.1, false)) (g (p.1, true)) (endParam p.2) = g p :=
      endFlatHeight_eq_of_abs_le g p (by rw [sub_self, abs_zero]; norm_num)
    have h0 : fromEnd p.2 (endParam p.2) = 0 := by
      rw [← KRel.fromEnd_zero, KRel.fromEnd_fromEnd]
    rw [if_pos rfl, swapHeight, hflat, if_pos rfl, h0, zero_div, sub_zero,
      Real.smoothTransition.one_of_one_le le_rfl]
  · rw [if_neg hp]
    exact swapHeight_of_abs_le g hc hc' hp (by rw [sub_self, abs_zero]; norm_num)

/-- Two heights in normal form with the same values `g` and descents at the ends `u` and `v`
differ only within `cu` of the end `u` or within `cv` of the end `v`. -/
theorem swapHeight_eq_swapHeight_or (g : Fin m × Bool → ℝ) {u v : Fin m × Bool} {cu cv : ℝ}
    (hcu : 0 < cu) (hcv : 0 < cv) (j : Fin m) (t : ℝ) :
    swapHeight g u cu j t = swapHeight g v cv j t ∨ (u.1 = j ∧ fromEnd u.2 t < cu) ∨
      (v.1 = j ∧ fromEnd v.2 t < cv) := by
  by_cases h1 : u.1 = j ∧ fromEnd u.2 t < cu
  · exact Or.inr (Or.inl h1)
  by_cases h2 : v.1 = j ∧ fromEnd v.2 t < cv
  · exact Or.inr (Or.inr h2)
  left
  have e1 : (if u.1 = j then Real.smoothTransition (1 - fromEnd u.2 t / cu) else 0) = 0 := by
    by_cases hj : u.1 = j
    · rw [if_pos hj, smoothTransition_fromEnd_eq_zero hcu (not_lt.1 fun h => h1 ⟨hj, h⟩)]
    · rw [if_neg hj]
  have e2 : (if v.1 = j then Real.smoothTransition (1 - fromEnd v.2 t / cv) else 0) = 0 := by
    by_cases hj : v.1 = j
    · rw [if_pos hj, smoothTransition_fromEnd_eq_zero hcv (not_lt.1 fun h => h2 ⟨hj, h⟩)]
    · rw [if_neg hj]
  rw [swapHeight, swapHeight, e1, e2]

/-! ### The bands in the box of a chart -/

variable {S : Type*} {γ : Fin m → ℝ → S} {ψ : EuclideanHalfSpace 2 → S}
  {u v : Fin m × Bool} {yu yv cu cv : ℝ} {g : Fin m × Bool → ℝ}

/-- The vertical bands of half-width `1 / 4` over the arcs `γ`, with the heights in normal
form. -/
def swapBands (γ : Fin m → ℝ → S) (g : Fin m × Bool → ℝ) (u : Fin m × Bool) (c : ℝ) :
    Fin m → ℝ × ℝ → S × ℝ :=
  fun j => verticalBand (γ j) (swapHeight g u c j) (1 / 4)

/-- The chart `ψ` and the values `g` put the bands with the heights in normal form, with the
descent at the end `u`, in standard position: in the standard half-disc of `ψ` the arc of `u` is
the line `x₁ = yu` and the arc of `v` the line `x₁ = yv`, the coordinate `x₀` being
proportional to the distance of the parameter from the end; the values of `g` at `u` and `v`
are `0`; and the arcs enter the half-disc elsewhere only near ends at which the value of `g` is
larger than `13 / 4` in absolute value, so that the bands are outside the box there. -/
structure IsSwapBox (γ : Fin m → ℝ → S) (ψ : EuclideanHalfSpace 2 → S) (u v : Fin m × Bool)
    (yu yv cu cv : ℝ) (g : Fin m × Bool → ℝ) : Prop where
  injOn : InjOn ψ standardHalfDisc
  ne : u ≠ v
  abs_le_left : |yu| ≤ 3
  abs_le_right : |yv| ≤ 3
  pos_left : 0 < cu
  pos_right : 0 < cv
  le_left : cu ≤ 1 / 9
  le_right : cv ≤ 1 / 9
  left : ∀ x ∈ Icc (0 : ℝ) 3, ψ (halfPlanePt x yu) = γ u.1 (fromEnd u.2 (cu * x))
  right : ∀ x ∈ Icc (0 : ℝ) 3, ψ (halfPlanePt x yv) = γ v.1 (fromEnd v.2 (cv * x))
  mem_imp : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, γ j t ∈ ψ '' standardHalfDisc →
    (j = u.1 ∧ ∃ x ∈ Icc (0 : ℝ) 3, t = fromEnd u.2 (cu * x)) ∨
    (j = v.1 ∧ ∃ x ∈ Icc (0 : ℝ) 3, t = fromEnd v.2 (cv * x)) ∨
    ∃ e : Bool, (j, e) ≠ u ∧ (j, e) ≠ v ∧ |t - endParam e| ≤ 1 / 3 ∧ 13 / 4 < |g (j, e)|
  left_eq : g u = 0
  right_eq : g v = 0

/-- The two ends of a chart in standard position can be exchanged. -/
theorem IsSwapBox.symm (hB : IsSwapBox γ ψ u v yu yv cu cv g) :
    IsSwapBox γ ψ v u yv yu cv cu g where
  injOn := hB.injOn
  ne := hB.ne.symm
  abs_le_left := hB.abs_le_right
  abs_le_right := hB.abs_le_left
  pos_left := hB.pos_right
  pos_right := hB.pos_left
  le_left := hB.le_right
  le_right := hB.le_left
  left := hB.right
  right := hB.left
  mem_imp := fun j t ht hmem => by
    rcases hB.mem_imp j t ht hmem with h | h | ⟨e, h1, h2, h3⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨e, h2, h1, h3⟩)
  left_eq := hB.right_eq
  right_eq := hB.left_eq

/-- A point of the bands is a point of one of the vertical bands over the arcs. -/
theorem mem_bandSystemSet_swapBands {c : ℝ} {P : S × ℝ} :
    P ∈ bandSystemSet (fun i : Fin 0 => i.elim0) (swapBands γ g u c) ↔
      ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
        P = (γ j t, swapHeight g u c j t + 1 / 4 * s) := by
  rw [bandSystemSet, bandSet_fin_zero, empty_union, arcBandSet, mem_iUnion]
  constructor
  · rintro ⟨j, ⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    exact ⟨j, t, ht, s, hs, rfl⟩
  · rintro ⟨j, t, ht, s, hs, rfl⟩
    exact ⟨j, (t, s), ⟨ht, hs⟩, rfl⟩

/-- The point of the arc of `u` at the distance `τ < cu`, or of the arc of `v` at the distance
`τ < cv`, from the end is a point of the corresponding line of the chart. -/
theorem IsSwapBox.exists_eq_fromEnd (hB : IsSwapBox γ ψ u v yu yv cu cv g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hlt : fromEnd u.2 t < cu) :
    ∃ x ∈ Icc (0 : ℝ) 1, t = fromEnd u.2 (cu * x) := by
  have h0 := (KRel.fromEnd_mem_Icc u.2 ht).1
  refine ⟨fromEnd u.2 t / cu, ⟨div_nonneg h0 hB.pos_left.le,
    (div_le_one hB.pos_left).2 hlt.le⟩, ?_⟩
  rw [mul_div_cancel₀ _ hB.pos_left.ne', KRel.fromEnd_fromEnd]

/-- The heights of the descent stay in the box. -/
theorem abs_smoothTransition_add_le (x : ℝ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    Real.smoothTransition x + 1 / 4 * s ∈ Icc (-3 : ℝ) 3 := by
  have h0 := Real.smoothTransition.nonneg x
  have h1 := Real.smoothTransition.le_one x
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- The points of the arc of `u` within `cu` of the end, at the heights of the bands in normal
form with the descent at `u`, lie in the box of the chart. -/
theorem IsSwapBox.mem_box_left (hB : IsSwapBox γ ψ u v yu yv cu cv g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hlt : fromEnd u.2 t < cu) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    (γ u.1 t, swapHeight g u cu u.1 t + 1 / 4 * s) ∈ Prod.map ψ id '' standardHalfBall := by
  obtain ⟨x, hx, rfl⟩ := hB.exists_eq_fromEnd ht hlt
  have hx3 : x ∈ Icc (0 : ℝ) 3 := ⟨hx.1, by linarith [hx.2]⟩
  rw [swapHeight_fromEnd hB.pos_left hB.le_left hB.left_eq hx3, ← hB.left x hx3]
  exact ⟨(halfPlanePt x yu, Real.smoothTransition (1 - x) + 1 / 4 * s),
    ⟨halfPlanePt_mem_standardHalfDisc hx3.2 hB.abs_le_left, abs_smoothTransition_add_le _ hs⟩, rfl⟩

/-- The points of the arc of `v` within `cv` of the end, at the heights of the bands in normal
form with the descent at `u`, lie in the box of the chart. -/
theorem IsSwapBox.mem_box_right (hB : IsSwapBox γ ψ u v yu yv cu cv g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hlt : fromEnd v.2 t < cv) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    (γ v.1 t, swapHeight g u cu v.1 t + 1 / 4 * s) ∈ Prod.map ψ id '' standardHalfBall := by
  have hflat : swapHeight g u cu v.1 t = g v :=
    swapHeight_of_abs_le g hB.pos_left hB.le_left hB.ne.symm (by
      rw [abs_sub_endParam v.2 ht]
      linarith [hB.le_right])
  obtain ⟨x, hx, rfl⟩ := hB.symm.exists_eq_fromEnd ht hlt
  have hx3 : x ∈ Icc (0 : ℝ) 3 := ⟨hx.1, by linarith [hx.2]⟩
  rw [hflat, hB.right_eq, ← hB.right x hx3]
  exact ⟨(halfPlanePt x yv, 0 + 1 / 4 * s),
    ⟨halfPlanePt_mem_standardHalfDisc hx3.2 hB.abs_le_right,
      ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩, rfl⟩

/-- Outside the box of the chart, the bands in normal form with the descent at `u` are bands in
normal form with the descent at `v`. -/
theorem IsSwapBox.sdiff_box_subset (hB : IsSwapBox γ ψ u v yu yv cu cv g) :
    bandSystemSet (fun i : Fin 0 => i.elim0) (swapBands γ g u cu) \
        Prod.map ψ id '' standardHalfBall ⊆
      bandSystemSet (fun i : Fin 0 => i.elim0) (swapBands γ g v cv) \
        Prod.map ψ id '' standardHalfBall := by
  rintro P ⟨hP, hPbox⟩
  obtain ⟨j, t, ht, s, hs, rfl⟩ := mem_bandSystemSet_swapBands.1 hP
  refine ⟨mem_bandSystemSet_swapBands.2 ⟨j, t, ht, s, hs, ?_⟩, hPbox⟩
  rcases swapHeight_eq_swapHeight_or g (u := u) (v := v) hB.pos_left hB.pos_right j t with
    h | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [h]
  · exact absurd (hB.mem_box_left ht h hs) hPbox
  · exact absurd (hB.mem_box_right ht h hs) hPbox

/-- Outside the box of the chart, the bands in normal form with the descent at `u` and those
with the descent at `v` coincide. -/
theorem IsSwapBox.sdiff_box (hB : IsSwapBox γ ψ u v yu yv cu cv g) :
    bandSystemSet (fun i : Fin 0 => i.elim0) (swapBands γ g u cu) \
        Prod.map ψ id '' standardHalfBall =
      bandSystemSet (fun i : Fin 0 => i.elim0) (swapBands γ g v cv) \
        Prod.map ψ id '' standardHalfBall :=
  Subset.antisymm hB.sdiff_box_subset hB.symm.sdiff_box_subset

/-- **The bands in the box.**  Inside the box of the chart, the bands in normal form with the
descent at `u` are the two standard strands: the ribbon over the line `x₁ = yu` which descends
from the height `1` to the height `0`, and the ribbon over the line `x₁ = yv` at the height
`0`. -/
theorem IsSwapBox.inter_box (hB : IsSwapBox γ ψ u v yu yv cu cv g) :
    bandSystemSet (fun i : Fin 0 => i.elim0) (swapBands γ g u cu) ∩
        Prod.map ψ id '' standardHalfBall =
      Prod.map ψ id '' (({p : EuclideanHalfSpace 2 × ℝ | p.1.1 1 = yu ∧
          |p.2 - Real.smoothTransition (1 - p.1.1 0)| ≤ 1 / 4} ∪
        {p | p.1.1 1 = yv ∧ |p.2| ≤ 1 / 4}) ∩ standardHalfBall) := by
  apply Subset.antisymm
  · rintro _ ⟨hP, ⟨x, h⟩, ⟨hx, hh⟩, rfl⟩
    obtain ⟨j, t, ht, s, hs, e⟩ := mem_bandSystemSet_swapBands.1 hP
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    simp only [id] at e2
    have hs4 : |1 / 4 * s| ≤ 1 / 4 := by
      rw [abs_le]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨(x, h), ⟨?_, hx, hh⟩, rfl⟩
    rcases hB.mem_imp j t ht ⟨x, hx, e1⟩ with ⟨rfl, x', hx', rfl⟩ | ⟨rfl, x', hx', rfl⟩ |
      ⟨b, hbu, hbv, hb, hfar⟩
    · -- on the line of `u`
      have hxe : x = halfPlanePt x' yu :=
        hB.injOn hx (halfPlanePt_mem_standardHalfDisc hx'.2 hB.abs_le_left)
          (e1.trans (hB.left x' hx').symm)
      have h0 : x.1 0 = x' := by
        rw [hxe, halfPlanePt_val_zero, max_eq_left hx'.1]
      have h1 : x.1 1 = yu := by rw [hxe, halfPlanePt_val_one]
      rw [swapHeight_fromEnd hB.pos_left hB.le_left hB.left_eq hx'] at e2
      refine Or.inl ⟨h1, ?_⟩
      change |h - Real.smoothTransition (1 - x.1 0)| ≤ 1 / 4
      rw [h0, e2, add_sub_cancel_left]
      exact hs4
    · -- on the line of `v`
      have hxe : x = halfPlanePt x' yv :=
        hB.injOn hx (halfPlanePt_mem_standardHalfDisc hx'.2 hB.abs_le_right)
          (e1.trans (hB.right x' hx').symm)
      have h1 : x.1 1 = yv := by rw [hxe, halfPlanePt_val_one]
      have hcx : cv * x' ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hB.pos_right.le hx'.1, by nlinarith [hx'.1, hx'.2, hB.le_right]⟩
      have hflat : swapHeight g u cu v.1 (fromEnd v.2 (cv * x')) = g v :=
        swapHeight_of_abs_le g hB.pos_left hB.le_left hB.ne.symm (by
          rw [abs_sub_endParam v.2 (KRel.fromEnd_mem_Icc v.2 hcx), KRel.fromEnd_fromEnd]
          nlinarith [hx'.1, hx'.2, hB.le_right])
      rw [hflat, hB.right_eq, zero_add] at e2
      refine Or.inr ⟨h1, ?_⟩
      change |h| ≤ 1 / 4
      rw [e2]
      exact hs4
    · -- near another end the bands are outside the box
      exfalso
      have hflat : swapHeight g u cu j t = g (j, b) :=
        swapHeight_of_abs_le g hB.pos_left hB.le_left (p := (j, b)) hbu hb
      rw [hflat] at e2
      have hh' := abs_le.1 hs4
      rcases lt_abs.1 hfar with h3 | h3
      · linarith [hh.2, hh'.1]
      · linarith [hh.1, hh'.2]
  · rintro _ ⟨⟨x, h⟩, ⟨hxh | hxh, hx, hh⟩, rfl⟩
    · -- the descending ribbon
      obtain ⟨h1, h2⟩ := hxh
      have hx0 : x.1 0 ∈ Icc (0 : ℝ) 3 := ⟨x.2, (abs_le.1 (hx 0)).2⟩
      have hxe : x = halfPlanePt (x.1 0) yu :=
        halfPlane_ext (by rw [halfPlanePt_val_zero, max_eq_left hx0.1])
          (by rw [halfPlanePt_val_one]; exact h1)
      have hcx : cu * x.1 0 ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hB.pos_left.le hx0.1, by nlinarith [hx0.1, hx0.2, hB.le_left]⟩
      have h2' := abs_le.1 h2
      refine ⟨mem_bandSystemSet_swapBands.2 ⟨u.1, fromEnd u.2 (cu * x.1 0),
        KRel.fromEnd_mem_Icc u.2 hcx, 4 * (h - Real.smoothTransition (1 - x.1 0)),
        ⟨by linarith [h2'.1], by linarith [h2'.2]⟩, ?_⟩, ⟨(x, h), ⟨hx, hh⟩, rfl⟩⟩
      rw [swapHeight_fromEnd hB.pos_left hB.le_left hB.left_eq hx0, ← hB.left _ hx0, ← hxe]
      refine Prod.ext rfl ?_
      change h = _
      ring
    · -- the flat ribbon
      obtain ⟨h1, h2⟩ := hxh
      have hx0 : x.1 0 ∈ Icc (0 : ℝ) 3 := ⟨x.2, (abs_le.1 (hx 0)).2⟩
      have hxe : x = halfPlanePt (x.1 0) yv :=
        halfPlane_ext (by rw [halfPlanePt_val_zero, max_eq_left hx0.1])
          (by rw [halfPlanePt_val_one]; exact h1)
      have hcx : cv * x.1 0 ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hB.pos_right.le hx0.1, by nlinarith [hx0.1, hx0.2, hB.le_right]⟩
      have hflat : swapHeight g u cu v.1 (fromEnd v.2 (cv * x.1 0)) = g v :=
        swapHeight_of_abs_le g hB.pos_left hB.le_left hB.ne.symm (by
          rw [abs_sub_endParam v.2 (KRel.fromEnd_mem_Icc v.2 hcx), KRel.fromEnd_fromEnd]
          nlinarith [hx0.1, hx0.2, hB.le_right])
      have h2' := abs_le.1 h2
      refine ⟨mem_bandSystemSet_swapBands.2 ⟨v.1, fromEnd v.2 (cv * x.1 0),
        KRel.fromEnd_mem_Icc v.2 hcx, 4 * h, ⟨by linarith [h2'.1], by linarith [h2'.2]⟩, ?_⟩,
        ⟨(x, h), ⟨hx, hh⟩, rfl⟩⟩
      rw [hflat, hB.right_eq, ← hB.right _ hx0, ← hxe]
      refine Prod.ext rfl ?_
      change h = _
      ring

/-! ### The ends -/

/-- Two ends of an arc whose parameters are within `1 / 3` of each other are the same end. -/
theorem eq_of_abs_endParam_sub_le {b b' : Bool} (h : |endParam b' - endParam b| ≤ 1 / 3) :
    b = b' := by
  cases b <;> cases b' <;> simp [endParam] at h ⊢ <;> norm_num at h

/-- An end of an arc whose parameter is at a distance at most `1 / 3` from the end `b'` is the
end `b'`. -/
theorem eq_of_endParam_eq_fromEnd {b b' : Bool} {τ : ℝ} (h1 : τ ≤ 1 / 3)
    (h : endParam b = fromEnd b' τ) : b = b' := by
  cases b <;> cases b' <;> simp [endParam] at h ⊢ <;> linarith

/-- An end other than `u` and `v` whose point lies in the standard half-disc of the chart has a
value of `g` larger than `13 / 4` in absolute value. -/
theorem IsSwapBox.lt_abs_of_mem (hB : IsSwapBox γ ψ u v yu yv cu cv g) {e : Fin m × Bool}
    (heu : e ≠ u) (hev : e ≠ v) (hmem : γ e.1 (endParam e.2) ∈ ψ '' standardHalfDisc) :
    13 / 4 < |g e| := by
  have hmemI : endParam e.2 ∈ Icc (0 : ℝ) 1 := by
    cases e.2
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  rcases hB.mem_imp e.1 _ hmemI hmem with ⟨h1, x, hx, h2⟩ | ⟨h1, x, hx, h2⟩ | ⟨b, hbu, hbv, hb, hfar⟩
  · exact absurd (Prod.ext h1 (eq_of_endParam_eq_fromEnd
      (by nlinarith [hx.1, hx.2, hB.le_left, hB.pos_left]) h2)) heu
  · exact absurd (Prod.ext h1 (eq_of_endParam_eq_fromEnd
      (by nlinarith [hx.1, hx.2, hB.le_right, hB.pos_right]) h2)) hev
  · rw [eq_of_abs_endParam_sub_le hb] at hfar
    exact hfar

variable {L : Type*}

/-- The ends of the bands in normal form, other than `u` and `v`, which carry the label `l`. -/
def otherEnds (γ : Fin m → ℝ → S) (g : Fin m × Bool → ℝ) (σ : Fin m → Bool → L)
    (u v : Fin m × Bool) (l : L) : Set (S × ℝ) :=
  {P | ∃ e : Fin m × Bool, e ≠ u ∧ e ≠ v ∧ σ e.1 e.2 = l ∧
    ∃ s ∈ Icc (-1 : ℝ) 1, P = (γ e.1 (endParam e.2), g e + 1 / 4 * s)}

/-- The ends other than `u` and `v` do not depend on the order of `u` and `v`. -/
theorem otherEnds_comm (γ : Fin m → ℝ → S) (g : Fin m × Bool → ℝ) (σ : Fin m → Bool → L)
    (u v : Fin m × Bool) : otherEnds γ g σ u v = otherEnds γ g σ v u := by
  funext l
  ext P
  constructor
  · rintro ⟨e, h1, h2, h3⟩
    exact ⟨e, h2, h1, h3⟩
  · rintro ⟨e, h1, h2, h3⟩
    exact ⟨e, h2, h1, h3⟩

/-- The ends other than `u` and `v` depend only on the labels of the ends other than `u` and
`v`. -/
theorem otherEnds_congr (γ : Fin m → ℝ → S) (g : Fin m × Bool → ℝ) {σ σ' : Fin m → Bool → L}
    {u v : Fin m × Bool} (hσ : ∀ e : Fin m × Bool, e ≠ u → e ≠ v → σ' e.1 e.2 = σ e.1 e.2) :
    otherEnds γ g σ' u v = otherEnds γ g σ u v := by
  funext l
  ext P
  constructor
  · rintro ⟨e, h1, h2, h3, h4⟩
    exact ⟨e, h1, h2, (hσ e h1 h2).symm.trans h3, h4⟩
  · rintro ⟨e, h1, h2, h3, h4⟩
    exact ⟨e, h1, h2, (hσ e h1 h2).trans h3, h4⟩

/-- The ends other than `u` and `v` lie outside the box of the chart. -/
theorem IsSwapBox.disjoint_otherEnds (hB : IsSwapBox γ ψ u v yu yv cu cv g)
    (σ : Fin m → Bool → L) (l : L) :
    Disjoint (otherEnds γ g σ u v l) (Prod.map ψ id '' standardHalfBall) := by
  rw [Set.disjoint_left]
  rintro _ ⟨e, heu, hev, -, s, hs, rfl⟩ ⟨⟨x, h⟩, ⟨hx, hh⟩, hxh⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj hxh
  simp only [id] at e2
  have hfar := hB.lt_abs_of_mem heu hev ⟨x, hx, e1⟩
  rcases lt_abs.1 hfar with h3 | h3
  · linarith [hh.2, hs.1]
  · linarith [hh.1, hs.2]

/-- **The state of the bands in normal form**: the ends other than `u` and `v`, the end `u` at
the height `1` over the boundary point `(0, yu)` of the chart and the end `v` at the height `0`
over the boundary point `(0, yv)`. -/
theorem IsSwapBox.bandEnds_eq (hB : IsSwapBox γ ψ u v yu yv cu cv g) (σ : Fin m → Bool → L) :
    bandEnds (swapBands γ g u cu) σ = addEnds (otherEnds γ g σ u v)
      (Prod.map ψ id '' {p : EuclideanHalfSpace 2 × ℝ |
        p.1.1 0 = 0 ∧ p.1.1 1 = yu ∧ |p.2 - 1| ≤ 1 / 4})
      (Prod.map ψ id '' {p : EuclideanHalfSpace 2 × ℝ | p.1.1 0 = 0 ∧ p.1.1 1 = yv ∧ |p.2| ≤ 1 / 4})
      (σ u.1 u.2) (σ v.1 v.2) := by
  have h03 : (0 : ℝ) ∈ Icc (0 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  have hu0 : ψ (halfPlanePt 0 yu) = γ u.1 (endParam u.2) := by
    rw [hB.left 0 h03, mul_zero, KRel.fromEnd_zero]
  have hv0 : ψ (halfPlanePt 0 yv) = γ v.1 (endParam v.2) := by
    rw [hB.right 0 h03, mul_zero, KRel.fromEnd_zero]
  have hval : ∀ (e : Fin m × Bool) (s : ℝ), swapBands γ g u cu e.1 (endParam e.2, s) =
      (γ e.1 (endParam e.2), (if e = u then g u + 1 else g e) + 1 / 4 * s) := fun e s => by
    rw [← swapHeight_endParam g hB.pos_left hB.le_left e]
    rfl
  funext l
  ext P
  rw [mem_bandEnds_iff]
  constructor
  · rintro ⟨e, hl, s, hs, rfl⟩
    rw [hval]
    by_cases heu : e = u
    · subst heu
      refine Or.inl (Or.inr ⟨⟨(halfPlanePt 0 yu, 1 + 1 / 4 * s), ⟨?_, ?_, ?_⟩, ?_⟩, hl⟩)
      · rw [halfPlanePt_val_zero, max_self]
      · rw [halfPlanePt_val_one]
      · change |1 + 1 / 4 * s - 1| ≤ 1 / 4
        rw [abs_le]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · rw [if_pos rfl, hB.left_eq, zero_add]
        exact Prod.ext hu0 rfl
    · rw [if_neg heu]
      by_cases hev : e = v
      · subst hev
        refine Or.inr ⟨⟨(halfPlanePt 0 yv, 1 / 4 * s), ⟨?_, ?_, ?_⟩, ?_⟩, hl⟩
        · rw [halfPlanePt_val_zero, max_self]
        · rw [halfPlanePt_val_one]
        · change |1 / 4 * s| ≤ 1 / 4
          rw [abs_le]
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        · rw [hB.right_eq, zero_add]
          exact Prod.ext hv0 rfl
      · exact Or.inl (Or.inl ⟨e, heu, hev, hl, s, hs, rfl⟩)
  · rintro ((⟨e, heu, hev, hl, s, hs, rfl⟩ | ⟨⟨⟨x, h⟩, ⟨h0, h1, h2⟩, rfl⟩, hl⟩) |
      ⟨⟨⟨x, h⟩, ⟨h0, h1, h2⟩, rfl⟩, hl⟩)
    · refine ⟨e, hl, s, hs, ?_⟩
      rw [hval, if_neg heu]
    · have h2' := abs_le.1 h2
      have hx : x = halfPlanePt 0 yu := eq_halfPlanePt_zero h0 h1
      refine ⟨u, hl, 4 * (h - 1), ⟨by linarith [h2'.1], by linarith [h2'.2]⟩, ?_⟩
      rw [hval, if_pos rfl, hB.left_eq, zero_add, hx, ← hu0]
      refine Prod.ext rfl ?_
      change 1 + 1 / 4 * (4 * (h - 1)) = h
      ring
    · have h2' := abs_le.1 h2
      have hx : x = halfPlanePt 0 yv := eq_halfPlanePt_zero h0 h1
      refine ⟨v, hl, 4 * h, ⟨by linarith [h2'.1], by linarith [h2'.2]⟩, ?_⟩
      rw [hval, if_neg hB.ne.symm, hB.right_eq, zero_add, hx, ← hv0]
      refine Prod.ext rfl ?_
      change 1 / 4 * (4 * h) = h
      ring

end EndSwap

end Skein
