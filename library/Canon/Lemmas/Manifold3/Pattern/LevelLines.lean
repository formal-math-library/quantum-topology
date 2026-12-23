/-
Lines in a plane or a strip that keep to bounded levels.
-/
import Canon.Lemmas.Brouwer.FixedPoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Level lines in a plane or a strip

A closed connected set that runs from left to right between two levels separates the points above
from those below, by the theorem of Poincaré and Miranda.  Hence a closed connected part of a plane
or a strip that is open off a family of disjoint level lines and lies on one side of each of its
lines has at most two lines; with the edges of the strip it has exactly two, unless it is the
whole plane.

## Main definitions

* `Manifold3.Pattern.IsLevelLine`: a line between two levels inside a strip.
* `Manifold3.Pattern.aboveLine`, `Manifold3.Pattern.belowLine`: the two sides of a line.

## Main results

* `Manifold3.Pattern.exists_eq_of_crossing`: crossing curves meet.
* `Manifold3.Pattern.not_isPreconnected_crossing`: a line separates high from low.
* `Manifold3.Pattern.eq_strip_or_two_borders`: two borders.
-/

noncomputable section

open Set Metric Topology

namespace Manifold3.Pattern

/-! ### Crossing curves -/

private def sqClamp (r : ℝ) : ℝ := max (-1 / 2) (min (1 / 2) r)

private theorem sqClamp_mem (r : ℝ) : sqClamp r ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem sqClamp_fixed {r s : ℝ} (hs : sqClamp (s - r) = s)
    (hlo : s = -1 / 2 → r ≤ 0) (hhi : s = 1 / 2 → 0 ≤ r) : r = 0 := by
  rcases lt_trichotomy r 0 with hr | hr | hr
  · have : s = 1 / 2 := by
      by_contra hne
      have h1 := (sqClamp_mem (s - r)).2
      rw [hs] at h1
      have h2 : s < 1 / 2 := lt_of_le_of_ne h1 hne
      unfold sqClamp at hs
      rcases le_total (1 / 2 : ℝ) (s - r) with h | h
      · rw [min_eq_left h, max_eq_right (by norm_num)] at hs
        linarith
      · rw [min_eq_right h] at hs
        linarith [le_max_right (-1 / 2) (s - r)]
    exact absurd (hhi this) (not_le.2 hr)
  · exact hr
  · have : s = -1 / 2 := by
      by_contra hne
      have h1 := (sqClamp_mem (s - r)).1
      rw [hs] at h1
      have h2 : -1 / 2 < s := lt_of_le_of_ne h1 (Ne.symm hne)
      unfold sqClamp at hs
      rcases le_total (s - r) (-1 / 2 : ℝ) with h | h
      · rw [min_eq_right (by linarith), max_eq_left h] at hs
        linarith
      · rw [max_eq_right (le_min (by norm_num) h)] at hs
        linarith [min_le_right (1 / 2) (s - r)]
    exact absurd (hlo this) (not_le.2 hr)

/-- **Crossing curves meet**: if the first runs from the left to the right of the second and the
second from below to above the first, they have a common point. -/
theorem exists_eq_of_crossing {u v : ℝ → ℝ × ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hv : ContinuousOn v (Icc 0 1)) (hl : ∀ t ∈ Icc (0 : ℝ) 1, (u 0).1 ≤ (v t).1)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, (v t).1 ≤ (u 1).1) (hb : ∀ s ∈ Icc (0 : ℝ) 1, (v 0).2 ≤ (u s).2)
    (ht : ∀ s ∈ Icc (0 : ℝ) 1, (u s).2 ≤ (v 1).2) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, u s = v t := by
  have hI : ∀ r, sqClamp r + 1 / 2 ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨by linarith [(sqClamp_mem r).1], by linarith [(sqClamp_mem r).2]⟩
  have hc : Continuous sqClamp := by unfold sqClamp; fun_prop
  let Gx : EuclideanSpace ℝ (Fin 2) → ℝ := fun z =>
    (u (sqClamp (z 0) + 1 / 2)).1 - (v (sqClamp (z 1) + 1 / 2)).1
  let Gy : EuclideanSpace ℝ (Fin 2) → ℝ := fun z =>
    (v (sqClamp (z 1) + 1 / 2)).2 - (u (sqClamp (z 0) + 1 / 2)).2
  have hu' : Continuous fun z : EuclideanSpace ℝ (Fin 2) => u (sqClamp (z 0) + 1 / 2) :=
    hu.comp_continuous (by fun_prop) fun z => hI _
  have hv' : Continuous fun z : EuclideanSpace ℝ (Fin 2) => v (sqClamp (z 1) + 1 / 2) :=
    hv.comp_continuous (by fun_prop) fun z => hI _
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z =>
    WithLp.toLp 2 ![sqClamp (z 0 - Gx z), sqClamp (z 1 - Gy z)]
  have hGxc : Continuous Gx := hu'.fst.sub hv'.fst
  have hGyc : Continuous Gy := hv'.snd.sub hu'.snd
  have hf : Continuous f := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp only
    · exact hc.comp ((PiLp.continuous_apply 2 _ 0).sub hGxc)
    · exact hc.comp ((PiLp.continuous_apply 2 _ 1).sub hGyc)
  obtain ⟨z, -, hz⟩ := Brouwer.exists_fixedPoint_closedBall (f := f) hf.continuousOn
    fun w _ => mem_closedBall_zero_iff.2 (by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_one.2 ?_
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, f, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [(sqClamp_mem (w 0 - Gx w)).1, (sqClamp_mem (w 0 - Gx w)).2,
        (sqClamp_mem (w 1 - Gy w)).1, (sqClamp_mem (w 1 - Gy w)).2])
  have h0 : sqClamp (z 0 - Gx z) = z 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hz
  have h1 : sqClamp (z 1 - Gy z) = z 1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hz
  have hz0 : sqClamp (z 0) = z 0 := by
    obtain ⟨a, b⟩ := h0 ▸ sqClamp_mem (z 0 - Gx z)
    rw [sqClamp, min_eq_right b, max_eq_right a]
  have hz1 : sqClamp (z 1) = z 1 := by
    obtain ⟨a, b⟩ := h1 ▸ sqClamp_mem (z 1 - Gy z)
    rw [sqClamp, min_eq_right b, max_eq_right a]
  have hGx : Gx z = 0 := by
    refine sqClamp_fixed h0 (fun h => ?_) fun h => ?_
    · have := hl _ (hI (z 1))
      rw [show Gx z = (u (z 0 + 1 / 2)).1 - (v (sqClamp (z 1) + 1 / 2)).1 by simp only [Gx, hz0],
        show z 0 + 1 / 2 = 0 by linarith]
      linarith
    · have := hr _ (hI (z 1))
      rw [show Gx z = (u (z 0 + 1 / 2)).1 - (v (sqClamp (z 1) + 1 / 2)).1 by simp only [Gx, hz0],
        show z 0 + 1 / 2 = 1 by linarith]
      linarith
  have hGy : Gy z = 0 := by
    refine sqClamp_fixed h1 (fun h => ?_) fun h => ?_
    · have := hb _ (hI (z 0))
      rw [show Gy z = (v (z 1 + 1 / 2)).2 - (u (sqClamp (z 0) + 1 / 2)).2 by simp only [Gy, hz1],
        show z 1 + 1 / 2 = 0 by linarith]
      linarith
    · have := ht _ (hI (z 0))
      rw [show Gy z = (v (z 1 + 1 / 2)).2 - (u (sqClamp (z 0) + 1 / 2)).2 by simp only [Gy, hz1],
        show z 1 + 1 / 2 = 1 by linarith]
      linarith
  exact ⟨_, hI (z 0), _, hI (z 1),
    Prod.ext (sub_eq_zero.1 hGx) (sub_eq_zero.1 hGy).symm⟩

/-- **A line separates**: a connected set that misses a closed connected set running between two
levels from left to right has no point below it and another above it. -/
theorem not_isPreconnected_crossing {L U : Set (ℝ × ℝ)} (hLc : IsClosed L)
    (hL : IsPreconnected L) (hleft : ∀ N : ℝ, ∃ z ∈ L, z.1 < N)
    (hright : ∀ N : ℝ, ∃ z ∈ L, N < z.1) {a b : ℝ} (hab : ∀ z ∈ L, z.2 ∈ Icc a b)
    (hd : Disjoint U L) {x y : ℝ × ℝ} (hx : x ∈ U) (hy : y ∈ U) (hxa : x.2 < a) (hyb : b < y.2) :
    ¬IsPreconnected U := by
  intro hU
  have hUL : U ⊆ Lᶜ := fun z hz hzL => disjoint_left.1 hd hz hzL
  have hxy : y ∈ connectedComponentIn Lᶜ x := hU.subset_connectedComponentIn hx hUL hy
  have hCo : IsOpen (connectedComponentIn Lᶜ x) := hLc.isOpen_compl.connectedComponentIn
  have hCc : IsConnected (connectedComponentIn Lᶜ x) :=
    isConnected_connectedComponentIn_iff.2 (hUL hx)
  obtain ⟨γ, hγ⟩ := (hCo.isConnected_iff_isPathConnected.1 hCc).joinedIn x
    (mem_connectedComponentIn (hUL hx)) y hxy
  obtain ⟨δ, hδ, hδd⟩ := (Disjoint.exists_thickenings (s := range γ) (t := L)
    (disjoint_left.2 fun z ⟨t, ht⟩ hzL =>
      connectedComponentIn_subset _ _ (hγ t) (ht ▸ hzL)) (isCompact_range γ.continuous) hLc)
  set ε := min δ (min (a - x.2) (y.2 - b))
  have hε : 0 < ε := lt_min hδ (lt_min (sub_pos.2 hxa) (sub_pos.2 hyb))
  have hLU : L ⊆ thickening ε L := self_subset_thickening hε L
  have hTc : IsPreconnected (thickening ε L) := by
    refine isPreconnected_of_forall_pair fun p hp q hq => ?_
    obtain ⟨p', hp', hpp⟩ := mem_thickening_iff.1 hp
    obtain ⟨q', hq', hqq⟩ := mem_thickening_iff.1 hq
    refine ⟨ball p' ε ∪ L ∪ ball q' ε, ?_, .inl (.inl hpp), .inr hqq, ?_⟩
    · exact union_subset (union_subset (ball_subset_thickening hp' ε) hLU)
        (ball_subset_thickening hq' ε)
    · refine ((convex_ball p' ε).isPreconnected.union p' (mem_ball_self hε) hp' hL).union q'
        (.inr hq') (mem_ball_self hε) (convex_ball q' ε).isPreconnected
  obtain ⟨N, hN⟩ := ((isCompact_range γ.continuous).image continuous_fst).bddAbove
  obtain ⟨N', hN'⟩ := ((isCompact_range γ.continuous).image continuous_fst).bddBelow
  obtain ⟨p, hp, hpN⟩ := hleft N'
  obtain ⟨q, hq, hqN⟩ := hright N
  obtain ⟨u, hu⟩ := (isOpen_thickening.isConnected_iff_isPathConnected.1
    ⟨⟨p, hLU hp⟩, hTc⟩).joinedIn p (hLU hp) q (hLU hq)
  have hu2 : ∀ s, x.2 ≤ (u s).2 ∧ (u s).2 ≤ y.2 := fun s => by
    obtain ⟨z, hz, hd⟩ := mem_thickening_iff.1 (hu s)
    have h2 : |(u s).2 - z.2| < ε := by
      refine lt_of_le_of_lt ?_ hd
      rw [← Real.dist_eq, Prod.dist_eq]
      exact le_max_right _ _
    have hz2 := hab z hz
    have h3 : ε ≤ a - x.2 := (min_le_right _ _).trans (min_le_left _ _)
    have h4 : ε ≤ y.2 - b := (min_le_right _ _).trans (min_le_right _ _)
    constructor <;> linarith [abs_lt.1 h2, hz2.1, hz2.2]
  obtain ⟨s, -, t, -, hst⟩ := exists_eq_of_crossing (u := u.extend) (v := γ.extend)
    u.continuous_extend.continuousOn γ.continuous_extend.continuousOn
    (fun t _ => by
      rw [u.extend_zero]
      refine hpN.le.trans (hN' ⟨γ.extend t, ?_, rfl⟩)
      rw [← γ.extend_range]; exact mem_range_self t)
    (fun t _ => by
      rw [u.extend_one]
      refine (hN ⟨γ.extend t, ?_, rfl⟩).trans hqN.le
      rw [← γ.extend_range]; exact mem_range_self t)
    (fun s _ => by
      rw [γ.extend_zero]
      obtain ⟨r, hr⟩ : u.extend s ∈ range u := u.extend_range ▸ mem_range_self s
      exact hr ▸ (hu2 r).1)
    (fun s _ => by
      rw [γ.extend_one]
      obtain ⟨r, hr⟩ : u.extend s ∈ range u := u.extend_range ▸ mem_range_self s
      exact hr ▸ (hu2 r).2)
  obtain ⟨r, hr⟩ : γ.extend t ∈ range γ := γ.extend_range ▸ mem_range_self t
  obtain ⟨r', hr'⟩ : u.extend s ∈ range u := u.extend_range ▸ mem_range_self s
  refine disjoint_left.1 hδd (self_subset_thickening hδ _ (mem_range_self r)) ?_
  exact thickening_mono (min_le_left _ _) L (show γ r ∈ thickening ε L from
    hr.trans (hst.symm.trans hr'.symm) ▸ hu r')

/-! ### Lines in a strip -/

variable {I : Set ℝ} {L M A : Set (ℝ × ℝ)}

/-- A closed connected set running from left to right between two inner levels of a strip. -/
structure IsLevelLine (I : Set ℝ) (L : Set (ℝ × ℝ)) : Prop where
  /-- It is closed. -/
  isClosed : IsClosed L
  /-- It is connected. -/
  isPreconnected : IsPreconnected L
  /-- It goes to the left for ever. -/
  exists_lt : ∀ N : ℝ, ∃ z ∈ L, z.1 < N
  /-- It goes to the right for ever. -/
  exists_gt : ∀ N : ℝ, ∃ z ∈ L, N < z.1
  /-- It keeps between two inner levels. -/
  exists_bounds : ∃ a b, a ∈ interior I ∧ b ∈ interior I ∧ a ≤ b ∧ ∀ z ∈ L, z.2 ∈ Icc a b

/-- The points joined off the line to points above it. -/
def aboveLine (I : Set ℝ) (L : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {z | ∃ U ⊆ univ ×ˢ I, IsPreconnected U ∧ Disjoint U L ∧ z ∈ U ∧
    ∃ y ∈ U, ∃ b < y.2, ∀ l ∈ L, l.2 ≤ b}

/-- The points joined off the line to points below it. -/
def belowLine (I : Set ℝ) (L : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {z | ∃ U ⊆ univ ×ˢ I, IsPreconnected U ∧ Disjoint U L ∧ z ∈ U ∧
    ∃ y ∈ U, ∃ a > y.2, ∀ l ∈ L, a ≤ l.2}

/-- The edges of a strip, and a family of lines in it. -/
def stripBorders (I : Set ℝ) (𝓛 : Set (Set (ℝ × ℝ))) : Set (Set (ℝ × ℝ)) :=
  𝓛 ∪ (fun t => univ ×ˢ {t}) '' frontier I

/-- A connected set off the line with a point above it is above it. -/
theorem subset_aboveLine {U : Set (ℝ × ℝ)} (hUD : U ⊆ univ ×ˢ I) (hU : IsPreconnected U)
    (hd : Disjoint U L) (h : (U ∩ aboveLine I L).Nonempty) : U ⊆ aboveLine I L := by
  obtain ⟨z, hzU, V, hVD, hV, hVd, hzV, hy⟩ := h
  exact fun w hw => ⟨U ∪ V, union_subset hUD hVD, hU.union z hzU hzV hV,
    disjoint_union_left.2 ⟨hd, hVd⟩, .inl hw, hy.imp fun y hy => ⟨.inr hy.1, hy.2⟩⟩

/-- A connected set off the line with a point below it is below it. -/
theorem subset_belowLine {U : Set (ℝ × ℝ)} (hUD : U ⊆ univ ×ˢ I) (hU : IsPreconnected U)
    (hd : Disjoint U L) (h : (U ∩ belowLine I L).Nonempty) : U ⊆ belowLine I L := by
  obtain ⟨z, hzU, V, hVD, hV, hVd, hzV, hy⟩ := h
  exact fun w hw => ⟨U ∪ V, union_subset hUD hVD, hU.union z hzU hzV hV,
    disjoint_union_left.2 ⟨hd, hVd⟩, .inl hw, hy.imp fun y hy => ⟨.inr hy.1, hy.2⟩⟩

/-- Above a line is connected to a high point, off the line. -/
theorem aboveLine_subset : aboveLine I L ⊆ (univ ×ˢ I) \ L :=
  fun _ ⟨_, hD, _, hd, hz, _⟩ => ⟨hD hz, disjoint_left.1 hd hz⟩

/-- Below a line is connected to a low point, off the line. -/
theorem belowLine_subset : belowLine I L ⊆ (univ ×ˢ I) \ L :=
  fun _ ⟨_, hD, _, hd, hz, _⟩ => ⟨hD hz, disjoint_left.1 hd hz⟩

/-- A point over the levels of the line is above it. -/
theorem mem_aboveLine_of_lt {z : ℝ × ℝ} (hz : z.2 ∈ I) {b : ℝ} (hb : b < z.2)
    (hL : ∀ l ∈ L, l.2 ≤ b) : z ∈ aboveLine I L :=
  ⟨{z}, singleton_subset_iff.2 ⟨mem_univ _, hz⟩, isPreconnected_singleton,
    disjoint_singleton_left.2 fun h => (hL z h).not_gt hb, rfl, z, rfl, b, hb, hL⟩

/-- A point under the levels of the line is below it. -/
theorem mem_belowLine_of_lt {z : ℝ × ℝ} (hz : z.2 ∈ I) {a : ℝ} (ha : z.2 < a)
    (hL : ∀ l ∈ L, a ≤ l.2) : z ∈ belowLine I L :=
  ⟨{z}, singleton_subset_iff.2 ⟨mem_univ _, hz⟩, isPreconnected_singleton,
    disjoint_singleton_left.2 fun h => (hL z h).not_gt ha, rfl, z, rfl, a, ha, hL⟩

/-- An inner level has a level over it. -/
theorem exists_gt_level {b : ℝ} (hb : b ∈ interior I) : ∃ c ∈ I, b < c := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hb)
  exact ⟨b + ε / 2, hball (by simp [abs_of_pos, hε]), by linarith⟩

/-- An inner level has a level under it. -/
theorem exists_lt_level {b : ℝ} (hb : b ∈ interior I) : ∃ c ∈ I, c < b := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hb)
  exact ⟨b - ε / 2, hball (by simp [abs_of_pos, hε]), by linarith⟩

/-- The segment over a point of the base between two levels. -/
theorem isPreconnected_segment (x a b : ℝ) : IsPreconnected ({x} ×ˢ Icc a b : Set (ℝ × ℝ)) :=
  isPreconnected_singleton.prod isPreconnected_Icc

namespace IsLevelLine

/-- A line is not empty. -/
theorem nonempty (h : IsLevelLine I L) : L.Nonempty :=
  let ⟨z, hz, _⟩ := h.exists_lt 0
  ⟨z, hz⟩

/-- A line lies inside the strip. -/
theorem level_mem (h : IsLevelLine I L) (hI : I.OrdConnected) {z : ℝ × ℝ} (hz : z ∈ L) :
    z.2 ∈ interior I := by
  obtain ⟨a, b, ha, hb, _, hL⟩ := h.exists_bounds
  have := hI.interior
  exact this.out ha hb (hL z hz)

/-- A line lies in the strip. -/
theorem subset (h : IsLevelLine I L) (hI : I.OrdConnected) : L ⊆ univ ×ˢ I :=
  fun _ hz => ⟨mem_univ _, interior_subset (h.level_mem hI hz)⟩

/-- No point is both above and below a line. -/
theorem disjoint_above_below (h : IsLevelLine I L) : Disjoint (aboveLine I L) (belowLine I L) := by
  rw [disjoint_left]
  rintro z ⟨U, -, hU, hUd, hzU, y, hy, b, hb, hLb⟩ ⟨V, -, hV, hVd, hzV, x, hx, a, ha, hLa⟩
  exact not_isPreconnected_crossing h.isClosed h.isPreconnected h.exists_lt h.exists_gt
    (fun l hl => ⟨hLa l hl, hLb l hl⟩) (disjoint_union_left.2 ⟨hUd, hVd⟩) (.inr hx) (.inl hy)
    ha hb (hU.union z hzU hzV hV)

/-- Another line is above or below. -/
theorem subset_above_or_below (h : IsLevelLine I L) (hM : IsLevelLine I M) (hI : I.OrdConnected)
    (hd : Disjoint M L) : M ⊆ aboveLine I L ∨ M ⊆ belowLine I L := by
  obtain ⟨a, b, ha, hb, hab, hL⟩ := h.exists_bounds
  obtain ⟨a', b', ha', hb', hab', hM'⟩ := hM.exists_bounds
  obtain ⟨hi, hhi, hgt⟩ := exists_gt_level (show max b b' ∈ interior I by
    rcases max_choice b b' with h | h <;> rw [h] <;> assumption)
  obtain ⟨lo, hlo, hlt⟩ := exists_lt_level (show min a a' ∈ interior I by
    rcases min_choice a a' with h | h <;> rw [h] <;> assumption)
  obtain ⟨z, hz⟩ := h.nonempty
  set T := Prod.mk z.1 ⁻¹' L
  have hTne : T.Nonempty := ⟨z.2, hz⟩
  have hTc : IsClosed T := h.isClosed.preimage (by fun_prop)
  have hTb : BddBelow T := ⟨a, fun t ht => (hL _ ht).1⟩
  have hTa : BddAbove T := ⟨b, fun t ht => (hL _ ht).2⟩
  set t₁ := sInf T
  set t₂ := sSup T
  have ht₁ : (z.1, t₁) ∈ L := hTc.csInf_mem hTne hTb
  have ht₂ : (z.1, t₂) ∈ L := hTc.csSup_mem hTne hTa
  have h1 : lo < t₁ := hlt.trans_le ((min_le_left a a').trans (hL _ ht₁).1)
  have h2 : t₂ < hi := ((hL _ ht₂).2.trans (le_max_left b b')).trans_lt hgt
  set Q := ({z.1} ×ˢ Icc lo t₁ : Set (ℝ × ℝ)) ∪ L ∪ {z.1} ×ˢ Icc t₂ hi
  have hQ : IsPreconnected Q :=
    (((isPreconnected_segment z.1 lo t₁).union (z.1, t₁)
      (show (z.1, t₁) ∈ ({z.1} ×ˢ Icc lo t₁ : Set (ℝ × ℝ)) from ⟨rfl, h1.le, le_rfl⟩) ht₁
      h.isPreconnected).union (z.1, t₂) (.inr ht₂)
      (show (z.1, t₂) ∈ ({z.1} ×ˢ Icc t₂ hi : Set (ℝ × ℝ)) from ⟨rfl, le_rfl, h2.le⟩)
      (isPreconnected_segment z.1 t₂ hi))
  by_contra hno
  refine not_isPreconnected_crossing hM.isClosed hM.isPreconnected hM.exists_lt hM.exists_gt hM'
    ?_ (x := (z.1, lo)) (y := (z.1, hi)) (.inl (.inl ⟨rfl, le_rfl, h1.le⟩))
    (.inr ⟨rfl, h2.le, le_rfl⟩) (hlt.trans_le (min_le_right a a'))
    ((le_max_right b b').trans_lt hgt) hQ
  refine disjoint_left.2 fun m hm hmM => ?_
  have hmL : m ∉ L := disjoint_left.1 hd hmM
  rcases hm with (⟨hm1, hm2⟩ | hm) | ⟨hm1, hm2⟩
  · have hlt' : m.2 < t₁ := lt_of_le_of_ne hm2.2 fun e =>
      hmL (by rw [show m = (z.1, t₁) from Prod.ext hm1 e]; exact ht₁)
    refine hno (.inr (subset_belowLine (hM.subset hI) hM.isPreconnected hd ⟨m, hmM, ?_⟩))
    refine ⟨{z.1} ×ˢ Icc lo m.2, fun w hw => ⟨mem_univ _, hI.out hlo
        (interior_subset (hM.level_mem hI hmM)) hw.2⟩, isPreconnected_segment _ _ _, ?_,
      ⟨hm1, hm2.1, le_rfl⟩, (z.1, lo), ⟨rfl, le_rfl, hm2.1⟩, a,
      hlt.trans_le (min_le_left a a'), fun l hl => (hL l hl).1⟩
    refine disjoint_left.2 fun w hw hwL => (csInf_le hTb ?_).not_gt (hw.2.2.trans_lt hlt')
    show (z.1, w.2) ∈ L
    rwa [show (z.1, w.2) = w from Prod.ext hw.1.symm rfl]
  · exact hmL hm
  · have hlt' : t₂ < m.2 := lt_of_le_of_ne hm2.1 fun e =>
      hmL (by rw [show m = (z.1, t₂) from Prod.ext hm1 e.symm]; exact ht₂)
    refine hno (.inl (subset_aboveLine (hM.subset hI) hM.isPreconnected hd ⟨m, hmM, ?_⟩))
    refine ⟨{z.1} ×ˢ Icc m.2 hi, fun w hw => ⟨mem_univ _, hI.out
        (interior_subset (hM.level_mem hI hmM)) hhi hw.2⟩, isPreconnected_segment _ _ _, ?_,
      ⟨hm1, le_rfl, hm2.2⟩, (z.1, hi), ⟨rfl, hm2.2, le_rfl⟩, b,
      (le_max_left b b').trans_lt hgt, fun l hl => (hL l hl).2⟩
    refine disjoint_left.2 fun w hw hwL => (le_csSup hTa ?_).not_gt (hlt'.trans_le hw.2.1)
    show (z.1, w.2) ∈ L
    rwa [show (z.1, w.2) = w from Prod.ext hw.1.symm rfl]

/-- Of two disjoint lines one is below the other. -/
theorem below_or_below (h : IsLevelLine I L) (hM : IsLevelLine I M) (hI : I.OrdConnected)
    (hd : Disjoint M L) : L ⊆ belowLine I M ∨ M ⊆ belowLine I L := by
  obtain ⟨a, b, ha, hb, -, hL⟩ := h.exists_bounds
  obtain ⟨a', b', ha', hb', -, hM'⟩ := hM.exists_bounds
  obtain ⟨lo, hlo, hlt⟩ := exists_lt_level (show min a a' ∈ interior I by
    rcases min_choice a a' with h | h <;> rw [h] <;> assumption)
  obtain ⟨z, hz⟩ := h.nonempty
  set T := Prod.mk z.1 ⁻¹' (L ∪ M)
  have hTne : T.Nonempty := ⟨z.2, .inl hz⟩
  have hTc : IsClosed T := (h.isClosed.union hM.isClosed).preimage (by fun_prop)
  have hlow : ∀ t ∈ T, lo < t := fun t ht => ht.elim
    (fun ht => hlt.trans_le ((min_le_left a a').trans (hL _ ht).1))
    fun ht => hlt.trans_le ((min_le_right a a').trans (hM' _ ht).1)
  have hTb : BddBelow T := ⟨lo, fun t ht => (hlow t ht).le⟩
  set t₁ := sInf T
  have ht₁ : t₁ ∈ T := hTc.csInf_mem hTne hTb
  have hlo₁ : lo ≤ t₁ := (hlow _ ht₁).le
  have key : ∀ {N N' : Set (ℝ × ℝ)}, IsLevelLine I N → Disjoint N N' → N ⊆ L ∪ M →
      N' ⊆ L ∪ M → (z.1, t₁) ∈ N → (∃ c > lo, ∀ l ∈ N', c ≤ l.2) → N ⊆ belowLine I N' := by
    intro N N' hN hNd hNs hN's htN hbd w hw
    refine ⟨{z.1} ×ˢ Icc lo t₁ ∪ N, union_subset (fun v hv => ⟨mem_univ _, hI.out hlo
      (interior_subset (hN.level_mem hI htN)) hv.2⟩) (hN.subset hI),
      (isPreconnected_segment _ _ _).union (z.1, t₁) ⟨rfl, hlo₁, le_rfl⟩ htN hN.isPreconnected,
      disjoint_union_left.2 ⟨disjoint_left.2 fun v hv hvN' => ?_, hNd⟩, .inr hw,
      (z.1, lo), .inl ⟨rfl, le_rfl, hlo₁⟩, hbd⟩
    have hvT : v.2 ∈ T := by
      show (z.1, v.2) ∈ L ∪ M
      rw [show (z.1, v.2) = v from Prod.ext hv.1.symm rfl]
      exact hN's hvN'
    have hv2 : v.2 = t₁ := le_antisymm hv.2.2 (csInf_le hTb hvT)
    exact disjoint_left.1 hNd htN ((show v = (z.1, t₁) from Prod.ext hv.1 hv2) ▸ hvN')
  exact ht₁.imp
    (fun ht => key h hd.symm subset_union_left subset_union_right ht
      ⟨a', hlt.trans_le (min_le_right a a'), fun l hl => (hM' l hl).1⟩)
    fun ht => key hM hd subset_union_right subset_union_left ht
      ⟨a, hlt.trans_le (min_le_left a a'), fun l hl => (hL l hl).1⟩

/-- Of two disjoint lines one is above the other. -/
theorem above_or_above (h : IsLevelLine I L) (hM : IsLevelLine I M) (hI : I.OrdConnected)
    (hd : Disjoint M L) : L ⊆ aboveLine I M ∨ M ⊆ aboveLine I L := by
  obtain ⟨a, b, ha, hb, -, hL⟩ := h.exists_bounds
  obtain ⟨a', b', ha', hb', -, hM'⟩ := hM.exists_bounds
  obtain ⟨hi, hhi, hgt⟩ := exists_gt_level (show max b b' ∈ interior I by
    rcases max_choice b b' with h | h <;> rw [h] <;> assumption)
  obtain ⟨z, hz⟩ := h.nonempty
  set T := Prod.mk z.1 ⁻¹' (L ∪ M)
  have hTne : T.Nonempty := ⟨z.2, .inl hz⟩
  have hTc : IsClosed T := (h.isClosed.union hM.isClosed).preimage (by fun_prop)
  have hhigh : ∀ t ∈ T, t < hi := fun t ht => ht.elim
    (fun ht => ((hL _ ht).2.trans (le_max_left b b')).trans_lt hgt)
    fun ht => ((hM' _ ht).2.trans (le_max_right b b')).trans_lt hgt
  have hTa : BddAbove T := ⟨hi, fun t ht => (hhigh t ht).le⟩
  set t₂ := sSup T
  have ht₂ : t₂ ∈ T := hTc.csSup_mem hTne hTa
  have hhi₂ : t₂ ≤ hi := (hhigh _ ht₂).le
  have key : ∀ {N N' : Set (ℝ × ℝ)}, IsLevelLine I N → Disjoint N N' → N ⊆ L ∪ M →
      N' ⊆ L ∪ M → (z.1, t₂) ∈ N → (∃ c < hi, ∀ l ∈ N', l.2 ≤ c) → N ⊆ aboveLine I N' := by
    intro N N' hN hNd hNs hN's htN hbd w hw
    refine ⟨{z.1} ×ˢ Icc t₂ hi ∪ N, union_subset (fun v hv => ⟨mem_univ _, hI.out
      (interior_subset (hN.level_mem hI htN)) hhi hv.2⟩) (hN.subset hI),
      (isPreconnected_segment _ _ _).union (z.1, t₂) ⟨rfl, le_rfl, hhi₂⟩ htN hN.isPreconnected,
      disjoint_union_left.2 ⟨disjoint_left.2 fun v hv hvN' => ?_, hNd⟩, .inr hw,
      (z.1, hi), .inl ⟨rfl, hhi₂, le_rfl⟩, hbd⟩
    have hvT : v.2 ∈ T := by
      show (z.1, v.2) ∈ L ∪ M
      rw [show (z.1, v.2) = v from Prod.ext hv.1.symm rfl]
      exact hN's hvN'
    have hv2 : v.2 = t₂ := le_antisymm (le_csSup hTa hvT) hv.2.1
    exact disjoint_left.1 hNd htN ((show v = (z.1, t₂) from Prod.ext hv.1 hv2) ▸ hvN')
  exact ht₂.imp
    (fun ht => key h hd.symm subset_union_left subset_union_right ht
      ⟨b', (le_max_right b b').trans_lt hgt, fun l hl => (hM' l hl).2⟩)
    fun ht => key hM hd subset_union_right subset_union_left ht
      ⟨b, (le_max_left b b').trans_lt hgt, fun l hl => (hL l hl).2⟩

/-- A line under another has it above. -/
theorem subset_below_of_subset_above (h : IsLevelLine I L) (hM : IsLevelLine I M)
    (hI : I.OrdConnected) (hd : Disjoint M L) (hab : M ⊆ aboveLine I L) : L ⊆ belowLine I M :=
  (h.below_or_below hM hI hd).resolve_right fun hbe =>
    let ⟨_, hm⟩ := hM.nonempty
    disjoint_left.1 h.disjoint_above_below (hab hm) (hbe hm)

/-- A line over another has it below. -/
theorem subset_above_of_subset_below (h : IsLevelLine I L) (hM : IsLevelLine I M)
    (hI : I.OrdConnected) (hd : Disjoint M L) (hbe : M ⊆ belowLine I L) : L ⊆ aboveLine I M :=
  (h.above_or_above hM hI hd).resolve_right fun hab =>
    let ⟨_, hm⟩ := hM.nonempty
    disjoint_left.1 h.disjoint_above_below (hab hm) (hbe hm)

end IsLevelLine

/-- The upper side of a line is connected. -/
theorem isPreconnected_aboveLine (hI : I.OrdConnected) :
    IsPreconnected (aboveLine I L) := by
  refine isPreconnected_of_forall_pair fun z hz w hw => ?_
  obtain ⟨U, hUD, hU, hUd, hzU, y, hy, b, hb, hLb⟩ := hz
  obtain ⟨V, hVD, hV, hVd, hwV, x, hx, c, hc, hLc⟩ := hw
  set H : ℝ → Set (ℝ × ℝ) := fun r => univ ×ˢ (I ∩ Ioi r)
  have hH : ∀ r, IsPreconnected (H r) := fun r =>
    isPreconnected_univ.prod (hI.inter ordConnected_Ioi).isPreconnected
  have hHd : ∀ r, (∀ l ∈ L, l.2 ≤ r) → Disjoint (H r) L := fun r hr =>
    disjoint_left.2 fun v hv hvL => (hr v hvL).not_gt hv.2.2
  have hyH : y ∈ H b := ⟨mem_univ _, (hUD hy).2, hb⟩
  have hxH : x ∈ H c := ⟨mem_univ _, (hVD hx).2, hc⟩
  obtain ⟨v, hvb, hvc⟩ : (H b ∩ H c).Nonempty := by
    rcases le_total b c with hle | hle
    · exact ⟨x, ⟨mem_univ _, (hVD hx).2, hle.trans_lt hc⟩, hxH⟩
    · exact ⟨y, hyH, ⟨mem_univ _, (hUD hy).2, hle.trans_lt hb⟩⟩
  refine ⟨(U ∪ H b) ∪ (H c ∪ V), fun q hq => ?_, .inl (.inl hzU), .inr (.inr hwV),
    (hU.union y hy hyH (hH b)).union v (.inr hvb) (.inl hvc) ((hH c).union x hxH hx hV)⟩
  refine ⟨(U ∪ H b) ∪ (H c ∪ V), union_subset (union_subset hUD fun q hq => ⟨hq.1, hq.2.1⟩)
      (union_subset (fun q hq => ⟨hq.1, hq.2.1⟩) hVD),
    (hU.union y hy hyH (hH b)).union v (.inr hvb) (.inl hvc) ((hH c).union x hxH hx hV),
    disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨hUd, hHd b hLb⟩,
      disjoint_union_left.2 ⟨hHd c hLc, hVd⟩⟩, hq, y, .inl (.inl hy), b, hb, hLb⟩

/-- The lower side of a line is connected. -/
theorem isPreconnected_belowLine (hI : I.OrdConnected) :
    IsPreconnected (belowLine I L) := by
  refine isPreconnected_of_forall_pair fun z hz w hw => ?_
  obtain ⟨U, hUD, hU, hUd, hzU, y, hy, b, hb, hLb⟩ := hz
  obtain ⟨V, hVD, hV, hVd, hwV, x, hx, c, hc, hLc⟩ := hw
  set H : ℝ → Set (ℝ × ℝ) := fun r => univ ×ˢ (I ∩ Iio r)
  have hH : ∀ r, IsPreconnected (H r) := fun r =>
    isPreconnected_univ.prod (hI.inter ordConnected_Iio).isPreconnected
  have hHd : ∀ r, (∀ l ∈ L, r ≤ l.2) → Disjoint (H r) L := fun r hr =>
    disjoint_left.2 fun v hv hvL => (hr v hvL).not_gt hv.2.2
  have hyH : y ∈ H b := ⟨mem_univ _, (hUD hy).2, hb⟩
  have hxH : x ∈ H c := ⟨mem_univ _, (hVD hx).2, hc⟩
  obtain ⟨v, hvb, hvc⟩ : (H b ∩ H c).Nonempty := by
    rcases le_total b c with hle | hle
    · exact ⟨y, hyH, ⟨mem_univ _, (hUD hy).2, lt_of_lt_of_le hb hle⟩⟩
    · exact ⟨x, ⟨mem_univ _, (hVD hx).2, lt_of_lt_of_le hc hle⟩, hxH⟩
  refine ⟨(U ∪ H b) ∪ (H c ∪ V), fun q hq => ?_, .inl (.inl hzU), .inr (.inr hwV),
    (hU.union y hy hyH (hH b)).union v (.inr hvb) (.inl hvc) ((hH c).union x hxH hx hV)⟩
  refine ⟨(U ∪ H b) ∪ (H c ∪ V), union_subset (union_subset hUD fun q hq => ⟨hq.1, hq.2.1⟩)
      (union_subset (fun q hq => ⟨hq.1, hq.2.1⟩) hVD),
    (hU.union y hy hyH (hH b)).union v (.inr hvb) (.inl hvc) ((hH c).union x hxH hx hV),
    disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨hUd, hHd b hLb⟩,
      disjoint_union_left.2 ⟨hHd c hLc, hVd⟩⟩, hq, y, .inl (.inl hy), b, hb, hLb⟩

/-- A set on one side of a line has no points arbitrarily high and low. -/
theorem IsLevelLine.not_high_and_low (h : IsLevelLine I L) (hAD : A ⊆ univ ×ˢ I)
    (hside : A \ L ⊆ aboveLine I L ∨ A \ L ⊆ belowLine I L) {x y : ℝ × ℝ} (hx : x ∈ A)
    (hy : y ∈ A) {a b : ℝ} (hab : ∀ l ∈ L, l.2 ∈ Icc a b) (hxa : x.2 < a) (hyb : b < y.2) :
    False := by
  have hxb : x ∈ belowLine I L := mem_belowLine_of_lt (hAD hx).2 hxa fun l hl => (hab l hl).1
  have hya : y ∈ aboveLine I L := mem_aboveLine_of_lt (hAD hy).2 hyb fun l hl => (hab l hl).2
  rcases hside with h' | h'
  · exact disjoint_left.1 h.disjoint_above_below (h' ⟨hx, (belowLine_subset hxb).2⟩) hxb
  · exact disjoint_left.1 h.disjoint_above_below hya (h' ⟨hy, (aboveLine_subset hya).2⟩)

variable {𝓛 : Set (Set (ℝ × ℝ))}

/-- **At most two lines** are in a set that lies on one side of each of its lines. -/
theorem eq_or_eq_of_subset (hI : I.OrdConnected) (hline : ∀ L ∈ 𝓛, IsLevelLine I L)
    (hdisj : 𝓛.PairwiseDisjoint id)
    (hside : ∀ L ∈ 𝓛, L ⊆ A → A \ L ⊆ aboveLine I L ∨ A \ L ⊆ belowLine I L)
    {L M N : Set (ℝ × ℝ)} (hL : L ∈ 𝓛) (hM : M ∈ 𝓛) (hN : N ∈ 𝓛) (hLA : L ⊆ A) (hMA : M ⊆ A)
    (hNA : N ⊆ A) (hne : M ≠ L) : N = L ∨ N = M := by
  suffices key : ∀ {L M : Set (ℝ × ℝ)}, L ∈ 𝓛 → M ∈ 𝓛 → L ⊆ A → M ⊆ A → M ≠ L →
      M ⊆ aboveLine I L → N = L ∨ N = M by
    rcases (hline L hL).subset_above_or_below (hline M hM) hI (hdisj hM hL hne) with h | h
    · exact key hL hM hLA hMA hne h
    · exact (key hM hL hMA hLA hne.symm
        ((hline L hL).subset_above_of_subset_below (hline M hM) hI (hdisj hM hL hne) h)).symm
  intro L M hL hM hLA hMA hne hab
  by_contra! hN'
  have hl := hline L hL
  have hm := hline M hM
  have hn := hline N hN
  obtain ⟨l, hlm⟩ := hl.nonempty
  obtain ⟨m, hmm⟩ := hm.nonempty
  obtain ⟨n, hnm⟩ := hn.nonempty
  have hdiff : ∀ {P Q : Set (ℝ × ℝ)}, P ∈ 𝓛 → Q ∈ 𝓛 → P ≠ Q → P ⊆ A → P ⊆ A \ Q :=
    fun hP hQ hPQ hPA z hz => ⟨hPA hz, disjoint_left.1 (hdisj hP hQ hPQ) hz⟩
  have hNL : N ⊆ aboveLine I L := by
    refine (hdiff hN hL hN'.1 hNA).trans ((hside L hL hLA).resolve_right fun h => ?_)
    exact disjoint_left.1 hl.disjoint_above_below (hab hmm) (h (hdiff hM hL hne hMA hmm))
  have hLM := hl.subset_below_of_subset_above hm hI (hdisj hM hL hne) hab
  have hNM : N ⊆ belowLine I M := by
    refine (hdiff hN hM hN'.2 hNA).trans ((hside M hM hMA).resolve_left fun h => ?_)
    exact disjoint_left.1 hm.disjoint_above_below (h (hdiff hL hM hne.symm hLA hlm)) (hLM hlm)
  have hMN := hm.subset_above_of_subset_below hn hI (hdisj hN hM hN'.2) hNM
  have hLN := hl.subset_below_of_subset_above hn hI (hdisj hN hL hN'.1) hNL
  rcases hside N hN hNA with h | h
  · exact disjoint_left.1 hn.disjoint_above_below
      (h (hdiff hL hN (Ne.symm hN'.1) hLA hlm)) (hLN hlm)
  · exact disjoint_left.1 hn.disjoint_above_below (hMN hmm)
      (h (hdiff hM hN (Ne.symm hN'.2) hMA hmm))

/-- A horizontal translation carries what is above a line above its image. -/
theorem image_aboveLine_subset (c : ℝ) :
    (fun z : ℝ × ℝ => z + (c, 0)) '' aboveLine I L ⊆
      aboveLine I ((fun z : ℝ × ℝ => z + (c, 0)) '' L) := by
  rintro _ ⟨z, ⟨U, hUD, hU, hUd, hzU, y, hy, b, hb, hLb⟩, rfl⟩
  refine ⟨(fun z : ℝ × ℝ => z + (c, 0)) '' U, ?_,
    hU.image _ (by fun_prop : Continuous fun z : ℝ × ℝ => z + (c, 0)).continuousOn,
    (disjoint_image_iff (add_left_injective _)).2 hUd, mem_image_of_mem _ hzU, _,
    mem_image_of_mem _ hy, b, by simpa using hb, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨mem_univ _, by simpa using (hUD hu).2⟩
  · rintro _ ⟨l, hl, rfl⟩
    simpa using hLb l hl

/-- **A horizontal translation that preserves the set and the lines fixes its lines.** -/
theorem translate_line_eq (hI : I.OrdConnected) (hline : ∀ L ∈ 𝓛, IsLevelLine I L)
    (hdisj : 𝓛.PairwiseDisjoint id)
    (hside : ∀ L ∈ 𝓛, L ⊆ A → A \ L ⊆ aboveLine I L ∨ A \ L ⊆ belowLine I L) {c : ℝ}
    (hTA : (fun z : ℝ × ℝ => z + (c, 0)) '' A = A)
    (hT : ∀ L ∈ 𝓛, (fun z : ℝ × ℝ => z + (c, 0)) '' L ∈ 𝓛) (hL : L ∈ 𝓛) (hLA : L ⊆ A) :
    (fun z : ℝ × ℝ => z + (c, 0)) '' L = L := by
  set T := fun z : ℝ × ℝ => z + (c, 0)
  by_contra hne
  have hTL : T '' L ⊆ A := (image_mono hLA).trans hTA.le
  have hTTL : T '' (T '' L) ⊆ A := (image_mono hTL).trans hTA.le
  rcases eq_or_eq_of_subset hI hline hdisj hside hL (hT L hL) (hT _ (hT L hL)) hLA hTL hTTL hne
    with h | h
  · have hl := hline L hL
    have hm := hline _ (hT L hL)
    obtain ⟨l, hlm⟩ := hl.nonempty
    obtain ⟨m, hmm⟩ := hm.nonempty
    rcases hl.subset_above_or_below hm hI (hdisj (hT L hL) hL hne) with hab | hab
    · have h1 := (image_mono hab).trans
        (image_aboveLine_subset c)
      rw [h] at h1
      exact disjoint_left.1 hm.disjoint_above_below (h1 hlm)
        (hl.subset_below_of_subset_above hm hI (hdisj (hT L hL) hL hne) hab hlm)
    · have hab' := hl.subset_above_of_subset_below hm hI (hdisj (hT L hL) hL hne) hab
      have h1 := (image_mono hab').trans
        (image_aboveLine_subset c)
      rw [h] at h1
      exact disjoint_left.1 hl.disjoint_above_below (h1 hmm) (hab hmm)
  · exact hne ((image_injective.2 (add_left_injective _)) h)

/-- **Two borders**: a closed connected part of a plane or a strip, open off a family of lines and
on one side of each of its lines, is the whole plane without lines or has exactly two borders. -/
theorem eq_strip_or_two_borders (hI : I = univ ∨ I = Icc (-1) 1) (hA : IsClosed A)
    (hAD : A ⊆ univ ×ˢ I) (hline : ∀ L ∈ 𝓛, IsLevelLine I L) (hdisj : 𝓛.PairwiseDisjoint id)
    (hin : ∀ L ∈ 𝓛, (A ∩ L).Nonempty → L ⊆ A) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hopen : A \ ⋃₀ 𝓛 = (univ ×ˢ I) ∩ O) (hne : (A \ ⋃₀ 𝓛).Nonempty)
    (hside : ∀ L ∈ 𝓛, L ⊆ A → A \ L ⊆ aboveLine I L ∨ A \ L ⊆ belowLine I L)
    (hends : I = univ → 𝓛.Nonempty → ∀ N : ℝ,
      (∃ L ∈ 𝓛, ∀ z ∈ L, N < z.2) ∧ ∃ L ∈ 𝓛, ∀ z ∈ L, z.2 < N) :
    (A = univ ×ˢ I ∧ Disjoint A (⋃₀ stripBorders I 𝓛)) ∨
      ∃ B ∈ stripBorders I 𝓛, ∃ B' ∈ stripBorders I 𝓛, B ≠ B' ∧
        A ∩ ⋃₀ stripBorders I 𝓛 = B ∪ B' := by
  have hIo : I.OrdConnected := by rcases hI with rfl | rfl <;> infer_instance
  -- connected sets off the lines in `A` that meet the open part lie in `A`
  have hfill : ∀ U ⊆ univ ×ˢ I, IsPreconnected U → (∀ L ∈ 𝓛, L ⊆ A → Disjoint U L) →
      (U ∩ (A \ ⋃₀ 𝓛)).Nonempty → U ⊆ A := by
    intro U hUD hU hoff ⟨z, hzU, hz⟩ w hwU
    by_contra hwA
    have hcover : U ⊆ O ∪ Aᶜ := fun v hv => by
      by_cases hvA : v ∈ A
      · refine .inl (hopen.le ⟨hvA, ?_⟩).2
        rintro ⟨L, hL, hvL⟩
        exact disjoint_left.1 (hoff L hL (hin L hL ⟨v, hvA, hvL⟩)) hv hvL
      · exact .inr hvA
    obtain ⟨v, hvU, hvO, hvA⟩ := hU O Aᶜ hO hA.isOpen_compl hcover
      ⟨z, hzU, (hopen.le hz).2⟩ ⟨w, hwU, hwA⟩
    exact hvA (hopen.ge ⟨hUD hvU, hvO⟩).1
  by_cases hnone : ∀ L ∈ 𝓛, ¬L ⊆ A
  · have hAall : A = univ ×ˢ I := hAD.antisymm <| hfill _ subset_rfl
      (isPreconnected_univ.prod hIo.isPreconnected) (fun L hL hLA => absurd hLA (hnone L hL))
      (let ⟨z, hz⟩ := hne; ⟨z, hAD hz.1, hz⟩)
    have hemp : 𝓛 = ∅ := eq_empty_iff_forall_notMem.2 fun L hL =>
      hnone L hL (hAall ▸ (hline L hL).subset hIo)
    rcases hI with rfl | rfl
    · refine .inl ⟨hAall, ?_⟩
      simp [stripBorders, hemp]
    · refine .inr ⟨univ ×ˢ {-1}, .inr ⟨-1, ?_, rfl⟩, univ ×ˢ {1}, .inr ⟨1, ?_, rfl⟩, ?_, ?_⟩
      · simp [frontier_Icc (show (-1 : ℝ) ≤ 1 by norm_num)]
      · simp [frontier_Icc (show (-1 : ℝ) ≤ 1 by norm_num)]
      · intro h
        have := (Set.ext_iff.1 h (0, -1)).1 ⟨trivial, rfl⟩
        norm_num at this
      · rw [hAall, stripBorders, hemp, empty_union, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1),
          image_pair, sUnion_pair, inter_eq_right]
        rintro z (⟨-, h⟩ | ⟨-, h⟩) <;>
          exact ⟨mem_univ _, by rw [mem_singleton_iff.1 h]; norm_num⟩
  push Not at hnone
  obtain ⟨L, hL, hLA⟩ := hnone
  right
  by_cases hone : ∀ M ∈ 𝓛, M ⊆ A → M = L
  · -- one line: the set reaches the far edge
    have hl := hline L hL
    obtain ⟨a, b, ha, hb, -, hLab⟩ := hl.exists_bounds
    obtain ⟨z, hz⟩ := hne
    have hzL : z ∈ A \ L := ⟨hz.1, fun h => hz.2 ⟨L, hL, h⟩⟩
    have hoffS : ∀ {S : Set (ℝ × ℝ)}, S ⊆ (univ ×ˢ I) \ L →
        ∀ M ∈ 𝓛, M ⊆ A → Disjoint S M := fun hS M hM hMA =>
      disjoint_left.2 fun v hv hvM => (hS hv).2 (hone M hM hMA ▸ hvM)
    rcases hI with rfl | rfl
    · exfalso
      rcases hside L hL hLA with h | h
      · obtain ⟨M, hM, hMb⟩ := (hends rfl ⟨L, hL⟩ b).1
        have hall := hfill _ (fun v hv => (aboveLine_subset hv).1) (isPreconnected_aboveLine hIo)
          (hoffS aboveLine_subset) ⟨z, h hzL, hz⟩
        have hMab : M ⊆ aboveLine univ L := fun v hv =>
          mem_aboveLine_of_lt (mem_univ _) (hMb v hv) fun l hl => (hLab l hl).2
        obtain ⟨v, hv⟩ := (hline M hM).nonempty
        exact (aboveLine_subset (hMab hv)).2 (hone M hM (hMab.trans hall) ▸ hv)
      · obtain ⟨M, hM, hMa⟩ := (hends rfl ⟨L, hL⟩ a).2
        have hall := hfill _ (fun v hv => (belowLine_subset hv).1) (isPreconnected_belowLine hIo)
          (hoffS belowLine_subset) ⟨z, h hzL, hz⟩
        have hMbe : M ⊆ belowLine univ L := fun v hv =>
          mem_belowLine_of_lt (mem_univ _) (hMa v hv) fun l hl => (hLab l hl).1
        obtain ⟨v, hv⟩ := (hline M hM).nonempty
        exact (belowLine_subset (hMbe hv)).2 (hone M hM (hMbe.trans hall) ▸ hv)
    · rw [interior_Icc, mem_Ioo] at ha hb
      have htop : univ ×ˢ {1} ⊆ aboveLine (Icc (-1) 1) L := fun v hv => by
        rw [mem_prod, mem_singleton_iff] at hv
        exact mem_aboveLine_of_lt (by rw [hv.2]; norm_num)
          (by rw [hv.2]; exact hb.2)
          fun l hl => (hLab l hl).2
      have hbot : univ ×ˢ {-1} ⊆ belowLine (Icc (-1) 1) L := fun v hv => by
        rw [mem_prod, mem_singleton_iff] at hv
        exact mem_belowLine_of_lt (by rw [hv.2]; norm_num)
          (by rw [hv.2]; exact ha.1)
          fun l hl => (hLab l hl).1
      have hfr : frontier (Icc (-1 : ℝ) 1) = {-1, 1} := frontier_Icc (by norm_num)
      have hcap : ∀ {T U : Set (ℝ × ℝ)}, T ⊆ U → U ⊆ A → ∀ {T' U' : Set (ℝ × ℝ)}, T' ⊆ U' →
          A \ L ⊆ U → Disjoint U U' → U' ⊆ Lᶜ →
          (∀ B ∈ stripBorders (Icc (-1) 1) 𝓛, B ∈ 𝓛 ∨ B = T ∨ B = T') →
          T ∈ stripBorders (Icc (-1) 1) 𝓛 →
          A ∩ ⋃₀ stripBorders (Icc (-1) 1) 𝓛 = L ∪ T := by
        intro T U hTU hUA T' U' hT'U' hAU hdU hU'L hall hTB
        refine Subset.antisymm ?_ (union_subset (subset_inter hLA (subset_sUnion_of_mem (.inl hL)))
          (subset_inter (hTU.trans hUA) (subset_sUnion_of_mem hTB)))
        rintro v ⟨hvA, B, hB, hvB⟩
        rcases hall B hB with hB | rfl | rfl
        · exact .inl (hone B hB (hin B hB ⟨v, hvA, hvB⟩) ▸ hvB)
        · exact .inr hvB
        · exact absurd (hAU ⟨hvA, hU'L (hT'U' hvB)⟩) (disjoint_right.1 hdU (hT'U' hvB))
      have hB1 : univ ×ˢ {(1 : ℝ)} ∈ stripBorders (Icc (-1 : ℝ) 1) 𝓛 := .inr ⟨1, by simp [hfr], rfl⟩
      have hB0 : univ ×ˢ {(-1 : ℝ)} ∈ stripBorders (Icc (-1 : ℝ) 1) 𝓛 :=
        .inr ⟨-1, by simp [hfr], rfl⟩
      rcases hside L hL hLA with h | h
      · refine ⟨L, .inl hL, _, hB1, fun e => ?_, hcap htop (hfill _
          (fun v hv => (aboveLine_subset hv).1) (isPreconnected_aboveLine hIo)
          (hoffS aboveLine_subset) ⟨z, h hzL, hz⟩) hbot h hl.disjoint_above_below
          (fun v hv => (belowLine_subset hv).2) ?_ hB1⟩
        · obtain ⟨v, hv⟩ := hl.nonempty
          exact (aboveLine_subset (htop (e ▸ hv))).2 hv
        · rintro B (hB | ⟨t, ht, rfl⟩)
          · exact .inl hB
          · rw [hfr] at ht
            rcases ht with rfl | rfl
            exacts [.inr (.inr rfl), .inr (.inl rfl)]
      · refine ⟨L, .inl hL, _, hB0, fun e => ?_, hcap hbot (hfill _
          (fun v hv => (belowLine_subset hv).1) (isPreconnected_belowLine hIo)
          (hoffS belowLine_subset) ⟨z, h hzL, hz⟩) htop h hl.disjoint_above_below.symm
          (fun v hv => (aboveLine_subset hv).2) ?_ hB0⟩
        · obtain ⟨v, hv⟩ := hl.nonempty
          exact (belowLine_subset (hbot (e ▸ hv))).2 hv
        · rintro B (hB | ⟨t, ht, rfl⟩)
          · exact .inl hB
          · rw [hfr] at ht
            rcases ht with rfl | rfl
            exacts [.inr (.inl rfl), .inr (.inr rfl)]
  -- two lines
  push Not at hone
  obtain ⟨M, hM, hMA, hML⟩ := hone
  refine ⟨L, .inl hL, M, .inl hM, hML.symm, Subset.antisymm ?_ (union_subset
    (subset_inter hLA (subset_sUnion_of_mem (.inl hL)))
    (subset_inter hMA (subset_sUnion_of_mem (.inl hM))))⟩
  rintro v ⟨hvA, B, hB | ⟨t, ht, rfl⟩, hvB⟩
  · rcases eq_or_eq_of_subset hIo hline hdisj hside hL hM hB hLA hMA (hin B hB ⟨v, hvA, hvB⟩)
      hML with rfl | rfl
    exacts [.inl hvB, .inr hvB]
  · exfalso
    suffices key : ∀ {L M : Set (ℝ × ℝ)}, L ∈ 𝓛 → M ∈ 𝓛 → L ⊆ A → M ⊆ A → M ≠ L →
        M ⊆ aboveLine I L → False by
      rcases (hline L hL).subset_above_or_below (hline M hM) hIo (hdisj hM hL hML) with h | h
      · exact key hL hM hLA hMA hML h
      · exact key hM hL hMA hLA hML.symm
          ((hline L hL).subset_above_of_subset_below (hline M hM) hIo (hdisj hM hL hML) h)
    intro L M hL hM hLA hMA hne' hab
    rcases hI with rfl | rfl
    · simp at ht
    have hl := hline L hL
    have hm := hline M hM
    obtain ⟨l, hlm⟩ := hl.nonempty
    obtain ⟨m, hmm⟩ := hm.nonempty
    obtain ⟨a, b, ha, hb, -, hLab⟩ := hl.exists_bounds
    obtain ⟨a', b', ha', hb', -, hMab⟩ := hm.exists_bounds
    rw [interior_Icc, mem_Ioo] at ha hb ha' hb'
    rw [frontier_Icc (by norm_num)] at ht
    rw [mem_prod, mem_singleton_iff] at hvB
    have hvI := (hAD hvA).2
    rcases ht with rfl | rfl
    · have hv : v ∈ belowLine (Icc (-1) 1) L :=
        mem_belowLine_of_lt hvI (hvB.2 ▸ ha.1) fun l hl => (hLab l hl).1
      rcases hside L hL hLA with h | h
      · exact disjoint_left.1 hl.disjoint_above_below (h ⟨hvA, (belowLine_subset hv).2⟩) hv
      · exact disjoint_left.1 hl.disjoint_above_below (hab hmm)
          (h ⟨hMA hmm, disjoint_left.1 (hdisj hM hL hne') hmm⟩)
    · have hv : v ∈ aboveLine (Icc (-1) 1) M :=
        mem_aboveLine_of_lt hvI (hvB.2 ▸ hb'.2) fun l hl => (hMab l hl).2
      have hLM := hl.subset_below_of_subset_above hm hIo (hdisj hM hL hne') hab
      rcases hside M hM hMA with h | h
      · exact disjoint_left.1 hm.disjoint_above_below
          (h ⟨hLA hlm, disjoint_left.1 (hdisj hL hM hne'.symm) hlm⟩) (hLM hlm)
      · exact disjoint_left.1 hm.disjoint_above_below hv (h ⟨hvA, (aboveLine_subset hv).2⟩)

/-- **A bar across a strip separates left from right.** -/
theorem not_isPreconnected_across {K U : Set (ℝ × ℝ)} (hK : IsClosed K) (hKc : IsPreconnected K)
    {p q : ℝ × ℝ} (hp : p ∈ K) (hp2 : p.2 = -1) (hq : q ∈ K) (hq2 : q.2 = 1)
    (hUD : U ⊆ univ ×ˢ Icc (-1) 1) (hd : Disjoint U K) {a b : ℝ} (hab : ∀ z ∈ K, z.1 ∈ Icc a b)
    {x y : ℝ × ℝ} (hx : x ∈ U) (hy : y ∈ U) (hxa : x.1 < a) (hyb : b < y.1) :
    ¬IsPreconnected U := by
  intro hU
  set K' := K ∪ {p.1} ×ˢ Iic (-1) ∪ {q.1} ×ˢ Ici 1 with hK'
  have hpm : p ∈ ({p.1} ×ˢ Iic (-1) : Set (ℝ × ℝ)) := ⟨rfl, hp2.le⟩
  have hqm : q ∈ ({q.1} ×ˢ Ici 1 : Set (ℝ × ℝ)) := ⟨rfl, hq2.ge⟩
  have hK'c : IsPreconnected K' :=
    (hKc.union p hp hpm (isPreconnected_singleton.prod isPreconnected_Iic)).union q (.inl hq) hqm
      (isPreconnected_singleton.prod isPreconnected_Ici)
  have hswap : Continuous (Prod.swap : ℝ × ℝ → ℝ × ℝ) := continuous_swap
  refine not_isPreconnected_crossing (L := Prod.swap '' K')
    ((Homeomorph.prodComm ℝ ℝ).isClosed_image.2 ((hK.union
      (isClosed_singleton.prod isClosed_Iic)).union (isClosed_singleton.prod isClosed_Ici)))
    (hK'c.image _ hswap.continuousOn) (fun N => ?_) (fun N => ?_) (a := a) (b := b) ?_
    (U := Prod.swap '' U) ?_ (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) hxa hyb
    (hU.image _ hswap.continuousOn)
  · exact ⟨(min (-1) (N - 1), p.1), ⟨(p.1, min (-1) (N - 1)),
      .inl (.inr ⟨rfl, (min_le_left _ _ : min (-1 : ℝ) (N - 1) ≤ -1)⟩), rfl⟩, (min_le_right _ _).trans_lt (sub_one_lt N)⟩
  · exact ⟨(max 1 (N + 1), q.1), ⟨(q.1, max 1 (N + 1)), .inr ⟨rfl, (le_max_left _ _ : (1 : ℝ) ≤ max 1 (N + 1))⟩, rfl⟩,
      (lt_add_one N).trans_le (le_max_right _ _)⟩
  · rintro _ ⟨z, (hz | ⟨hz, -⟩) | ⟨hz, -⟩, rfl⟩
    · exact hab z hz
    · rw [Prod.snd_swap, show z.1 = p.1 from hz]
      exact hab p hp
    · rw [Prod.snd_swap, show z.1 = q.1 from hz]
      exact hab q hq
  · refine (disjoint_image_iff Prod.swap_injective).2 (disjoint_left.2 fun z hzU => ?_)
    rintro ((hz | ⟨hz1, hz2⟩) | ⟨hz1, hz2⟩)
    · exact disjoint_left.1 hd hzU hz
    · exact disjoint_left.1 hd hzU ((show z = p from
        Prod.ext hz1 ((le_antisymm hz2 (hUD hzU).2.1).trans hp2.symm)) ▸ hp)
    · exact disjoint_left.1 hd hzU ((show z = q from
        Prod.ext hz1 ((le_antisymm (hUD hzU).2.2 hz2).trans hq2.symm)) ▸ hq)

end Manifold3.Pattern
