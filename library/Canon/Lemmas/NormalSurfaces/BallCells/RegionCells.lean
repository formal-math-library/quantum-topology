/-
The cells of a rim loop seen from the chords of a chord system.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.RegionHulls
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Cells and chords

A point of the disc outside a hull lies beyond one of its chords, and an extreme point of what is
left beyond chords lies on the circle.  The cells of a rim loop cover the circle, two meet at ends
only, and a cell off a set of places is on one side of each chord of the set.

* `NormalSurfaces.ChordHull.exists_chord_neg`: a chord between a hull and a point outside.
* `NormalSurfaces.IsRimLoop.sameSide_iff`: sides of chords between places, geometrically.
* `NormalSurfaces.IsRimLoop.exists_cell_neg`: beyond a chord, at each end, is another place.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric

namespace NormalSurfaces

open ChordHull

namespace ChordHull

/-- A point of the disc outside a hull lies beyond one of its chords. -/
theorem exists_chord_neg {U : Set E₂} (hU : U ⊆ sphere 0 1) (hUc : IsCompact U)
    (hint : (interior (convexHull ℝ U)).Nonempty) {z : E₂} (hz : ‖z‖ ≤ 1)
    (hzU : z ∉ convexHull ℝ U) :
    ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ (∀ u ∈ U, 0 ≤ side a b u) ∧ side a b z < 0 := by
  obtain ⟨y, hy⟩ := hint
  set K := convexHull ℝ U
  have hK : IsClosed K := (isCompact_convexHull hUc).isClosed
  have hp : IsPreconnected (segment ℝ y z) := (convex_segment y z).isPreconnected
  obtain ⟨f, hf, hff⟩ : (segment ℝ y z ∩ frontier K).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hsub : segment ℝ y z ⊆ interior K ∪ Kᶜ := by
      intro w hw
      by_cases hwK : w ∈ K
      · left
        by_contra hwi
        exact eq_empty_iff_forall_notMem.1 hne w ⟨hw, subset_closure hwK, hwi⟩
      · exact .inr hwK
    have := hp.subset_left_of_subset_union isOpen_interior hK.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hsub ⟨y, left_mem_segment ℝ y z, hy⟩
    exact hzU (interior_subset (this (right_mem_segment ℝ y z)))
  rcases (mem_frontier_convexHull_iff hU hUc ⟨y, hy⟩).1 hff with
    hfU | ⟨a, ha, b, hb, hab, hpos, hfs⟩
  · exfalso
    have hy1 : ‖y‖ < 1 := by
      have := interior_mono (convexHull_min (hU.trans sphere_subset_closedBall)
        (convex_closedBall _ _)) hy
      rwa [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this
    rcases eq_or_ne f z with rfl | hfz
    · exact hzU (subset_convexHull ℝ U hfU)
    have hfy : f ≠ y := fun e => by
      rw [e] at hfU
      linarith [mem_sphere_zero_iff_norm.1 (hU hfU)]
    have hyz : y ≠ z := fun e => hfy (by rw [← e, segment_same] at hf; exact hf)
    have := openSegment_subset_ball_of_ne (z := (0 : E₂)) (r := 1)
      (mem_closedBall_zero_iff.2 hy1.le) (mem_closedBall_zero_iff.2 hz) hyz
      (mem_openSegment_of_ne_left_right hfy.symm hfz.symm hf)
    rw [mem_ball_zero_iff] at this
    linarith [mem_sphere_zero_iff_norm.1 (hU hfU)]
  refine ⟨a, ha, b, hb, hab, hpos, ?_⟩
  have hy0 : 0 < side a b y := by
    have h0 : 0 ≤ side a b y := convexHull_min hpos (convex_nonneg a b) (interior_subset hy)
    refine h0.lt_of_ne fun e => ?_
    refine
      ((mem_frontier_convexHull_iff hU hUc ⟨y, hy⟩).2 (.inr ⟨a, ha, b, hb, hab, hpos, ?_⟩)).2 hy
    exact mem_segment_of_side_eq_zero (mem_sphere_zero_iff_norm.1 (hU ha))
      (mem_sphere_zero_iff_norm.1 (hU hb)) hab (mem_closedBall_zero_iff.1
        (convexHull_min (hU.trans sphere_subset_closedBall) (convex_closedBall _ _)
          (interior_subset hy))) e.symm
  rw [segment_eq_image_lineMap] at hf hfs
  obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := hf
  obtain ⟨s, -, hs⟩ := hfs
  have h0 : side a b (AffineMap.lineMap y z r) = 0 := by rw [← hs]; simp [side_lineMap]
  rw [side_lineMap] at h0
  rcases hr1.eq_or_lt with rfl | hr1
  · exfalso
    rw [AffineMap.lineMap_apply_one] at hff
    exact hzU (hK.frontier_subset hff)
  · nlinarith [mul_pos (sub_pos.2 hr1) hy0]

/-- A point of an open interval of signs where the side does not vanish: its sign is constant. -/
theorem side_sign_of_preconnected {a b : E₂} {S : Set E₂} (hS : IsPreconnected S)
    (h0 : ∀ u ∈ S, side a b u ≠ 0) {u v : E₂} (hu : u ∈ S) (hv : v ∈ S) :
    0 < side a b u ↔ 0 < side a b v := by
  have key : ∀ {u v}, u ∈ S → v ∈ S → 0 < side a b u → 0 < side a b v := by
    intro u v hu hv h
    by_contra hle
    push Not at hle
    obtain ⟨w, hw, hw0⟩ :=
      hS.intermediate_value hv hu (continuous_side a b).continuousOn ⟨hle, h.le⟩
    exact h0 w hw hw0
  exact ⟨key hu hv, key hv hu⟩

/-- Inside the disc no point is extreme in a finite intersection of half planes whose lines
through the point are one line at most. -/
theorem notMem_extremePoints {ι : Type*} {C : Set ι} (hCfin : C.Finite) (a b : ∀ S ∈ C, E₂)
    (hab : ∀ S hS, a S hS ≠ b S hS) {w : E₂} (hlt : ‖w‖ < 1)
    (hone : ∀ S hS S' hS', side (a S hS) (b S hS) w = 0 → side (a S' hS') (b S' hS') w = 0 →
      S = S') :
    w ∉ extremePoints ℝ {w : E₂ | ‖w‖ ≤ 1 ∧ ∀ S hS, side (a S hS) (b S hS) w ≤ 0} := by
  intro hw
  set K := {w : E₂ | ‖w‖ ≤ 1 ∧ ∀ S hS, side (a S hS) (b S hS) w ≤ 0}
  obtain ⟨hw1, hwK⟩ := hw.1
  obtain ⟨d, hd0, hd⟩ : ∃ d : E₂, d ≠ 0 ∧ ∀ S hS, side (a S hS) (b S hS) w = 0 →
      side (a S hS) (b S hS) (w + d) = 0 := by
    by_cases ht : ∃ S hS, side (a S hS) (b S hS) w = 0
    · obtain ⟨S, hS, h0⟩ := ht
      refine ⟨b S hS - a S hS, sub_ne_zero.2 (hab S hS).symm, fun S' hS' h0' => ?_⟩
      obtain rfl : S = S' := hone S hS S' hS' h0 h0'
      rw [← h0]
      simp [side]
      ring
    · push Not at ht
      exact ⟨EuclideanSpace.single 0 1, by simp, fun S hS h0 => absurd h0 (ht S hS)⟩
  have hev : ∀ᶠ t : ℝ in nhds 0, AffineMap.lineMap w (w + d) t ∈ K := by
    have hcont : Filter.Tendsto (fun t : ℝ => AffineMap.lineMap w (w + d) t) (nhds 0)
        (nhds w) := by
      simpa using (AffineMap.lineMap_continuous
        (p := w) (q := w + d)).tendsto (0 : ℝ)
    have h1 : ∀ᶠ t : ℝ in nhds 0, ∀ S ∈ C, ∀ hS,
        side (a S hS) (b S hS) (AffineMap.lineMap w (w + d) t) ≤ 0 := by
      rw [hCfin.eventually_all]
      intro S hS
      rcases (hwK S hS).lt_or_eq with hlt' | h0
      · filter_upwards [((continuous_side _ _).tendsto w).comp hcont |>.eventually
          (eventually_lt_nhds hlt')] with t ht _ using ht.le
      · refine Filter.Eventually.of_forall fun t _ => le_of_eq ?_
        rw [side_lineMap, h0, hd S hS h0]
        ring
    filter_upwards [h1, hcont.eventually (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 hlt : w ∈ ball (0 : E₂) 1))] with t ht htb
    exact ⟨(mem_ball_zero_iff.1 htb).le, fun S hS => ht S hS hS⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hp := hball (y := ε / 2) (by simp [abs_of_pos hε]; linarith)
  have hm := hball (y := -(ε / 2)) (by simp [abs_of_pos hε]; linarith)
  have hin : w ∈ openSegment ℝ (AffineMap.lineMap w (w + d) (-(ε / 2)))
      (AffineMap.lineMap w (w + d) (ε / 2)) := by
    rw [openSegment_eq_image_lineMap]
    refine ⟨1 / 2, by norm_num, ?_⟩
    simp only [AffineMap.lineMap_apply_module]
    module
  have e := hw.2 hm hp hin
  rw [AffineMap.lineMap_apply_module] at e
  have : (ε / 2) • d = 0 := by
    linear_combination (norm := module) -e
  exact hd0 ((smul_eq_zero.1 this).resolve_left (by linarith))

end ChordHull

namespace IsRimLoop

variable {γ : ℝ → E₂} {M : ℕ} (hγ : IsRimLoop γ M)
include hγ

/-- Parameters less than a period apart are equal when their points are. -/
theorem eq_of_apply_eq {s t : ℝ} (h : γ s = γ t) (hd : |s - t| < M) : s = t := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hd
  rcases le_total s t with hle | hle
  · exact hγ.injOn_Ico s ⟨le_rfl, by linarith [hγ.pos]⟩ ⟨hle, by linarith⟩ h
  · exact hγ.injOn_Ico t ⟨hle, by linarith⟩ ⟨le_rfl, by linarith [hγ.pos]⟩ h

/-- The inside of a cell meets no other cell. -/
theorem notMem_rimCell {j k : ℕ} (hj : j < M) (hk : k < M) (hjk : j ≠ k) {s : ℝ}
    (hs : |s - j| < 1 / 2) : γ s ∉ rimCell γ k := by
  rintro ⟨t, ht, e⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  have hj' : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
  have hk' : (k : ℝ) + 1 ≤ M := by exact_mod_cast hk
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have := hγ.eq_of_apply_eq e
    (abs_lt.2 ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩)
  subst this
  rcases hjk.lt_or_gt with h | h
  · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith [ht.1]
  · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith [ht.2]

/-- The middle of a cell lies in no other cell. -/
theorem centre_notMem {j k : ℕ} (hj : j < M) (hk : k < M) (hjk : j ≠ k) : γ j ∉ rimCell γ k :=
  hγ.notMem_rimCell hj hk hjk (by norm_num)

omit hγ in
/-- The middle of a cell lies in the cell. -/
theorem centre_mem (j : ℕ) : γ j ∈ rimCell γ j :=
  ⟨j, ⟨by linarith, by linarith⟩, rfl⟩

/-- Different places have different middles. -/
theorem centre_ne {j k : ℕ} (hj : j < M) (hk : k < M) (hjk : j ≠ k) : γ j ≠ γ k :=
  fun e => hγ.centre_notMem hj hk hjk (e ▸ centre_mem k)

/-- The cells cover the circle. -/
theorem exists_mem_rimCell {x : E₂} (hx : x ∈ sphere (0 : E₂) 1) :
    ∃ j < M, x ∈ rimCell γ j := by
  obtain ⟨t, ht, rfl⟩ := hγ.exists_mem_Ico (-(1 / 2)) hx
  have h0 : 0 ≤ t + 1 / 2 := by linarith [ht.1]
  refine ⟨⌊t + 1 / 2⌋₊, ?_, t, ⟨?_, ?_⟩, rfl⟩
  · exact (Nat.floor_lt h0).2 (by linarith [ht.2])
  · linarith [Nat.floor_le h0]
  · linarith [Nat.lt_floor_add_one (t + 1 / 2)]

/-- A point where two cells meet lies in no third one. -/
theorem rimCell_inter_three {i j k : ℕ} (hi : i < M) (hj : j < M) (hk : k < M) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) {x : E₂} (hxi : x ∈ rimCell γ i) (hxj : x ∈ rimCell γ j)
    (hxk : x ∈ rimCell γ k) : False := by
  have hend : ∀ {p q}, p < M → q < M → p ≠ q → x ∈ rimCell γ p → x ∈ rimCell γ q →
      x = γ ((p : ℝ) + 1 / 2) ∨ x = γ ((p : ℝ) - 1 / 2) := by
    intro p q hp hq hpq hxp hxq
    obtain ⟨s, hs, rfl⟩ := hxp
    rcases hs.1.eq_or_lt with e | h1
    · exact .inr (e ▸ rfl)
    rcases hs.2.eq_or_lt with e | h2
    · exact .inl (e ▸ rfl)
    exact absurd hxq (hγ.notMem_rimCell hp hq hpq (abs_lt.2 ⟨by linarith, by linarith⟩))
  have hinj : ∀ {p q : ℕ} (c : ℝ), p < M → q < M → γ ((p : ℝ) + c) = γ ((q : ℝ) + c) → p = q := by
    intro p q c hp hq e
    have hp' : (p : ℝ) < M := by exact_mod_cast hp
    have hq' : (q : ℝ) < M := by exact_mod_cast hq
    have := hγ.eq_of_apply_eq e (abs_lt.2 ⟨by linarith [p.cast_nonneg (α := ℝ)],
      by linarith [q.cast_nonneg (α := ℝ)]⟩)
    exact_mod_cast (add_right_cancel this : (p : ℝ) = q)
  simp only [sub_eq_add_neg] at hend
  rcases hend hi hj hij hxi hxj with ei | ei <;> rcases hend hj hi hij.symm hxj hxi with ej | ej <;>
    rcases hend hk hi hik.symm hxk hxi with ek | ek
  all_goals first
    | exact hij (hinj _ hi hj (ei.symm.trans ej))
    | exact hik (hinj _ hi hk (ei.symm.trans ek))
    | exact hjk (hinj _ hj hk (ej.symm.trans ek))

/-- Along a cell that avoids the line of a chord the side has one sign. -/
theorem side_cell_iff {a b : E₂} {j : ℕ} (h : ∀ u ∈ rimCell γ j, side a b u ≠ 0) {u : E₂}
    (hu : u ∈ rimCell γ j) : 0 < side a b u ↔ 0 < side a b (γ j) :=
  side_sign_of_preconnected (isPreconnected_Icc.image γ hγ.continuous.continuousOn) h hu
    (centre_mem j)

/-- A cell whose inside avoids the ends of a chord is on the closed side of its middle. -/
theorem side_cell_nonpos {a b : E₂} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) {j : ℕ}
    (hend : ∀ s : ℝ, |s - j| < 1 / 2 → γ s ≠ a ∧ γ s ≠ b) (hj : side a b (γ j) < 0) {u : E₂}
    (hu : u ∈ rimCell γ j) : side a b u ≤ 0 := by
  have hneg : ∀ s : ℝ, |s - j| < 1 / 2 → side a b (γ s) < 0 := by
    intro s hs
    set S := γ '' Ioo ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2)
    have hS : ∀ v ∈ S, side a b v ≠ 0 := by
      rintro _ ⟨r, hr, rfl⟩ h0
      have hr' := hend r (abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      have h1 := mem_sphere_zero_iff_norm.1 (hγ.mem_sphere r)
      rcases eq_or_eq_of_mem_segment ha hb
        (mem_segment_of_side_eq_zero ha hb hab h1.le h0) h1 with e | e
      exacts [hr'.1 e, hr'.2 e]
    obtain ⟨h1, h2⟩ := abs_lt.1 hs
    have hsS : γ s ∈ S := ⟨s, ⟨by linarith, by linarith⟩, rfl⟩
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (hS _ hsS)
    exact hj.not_gt ((side_sign_of_preconnected (isPreconnected_Ioo.image γ
      hγ.continuous.continuousOn) hS hsS ⟨j, ⟨by linarith, by linarith⟩, rfl⟩).1 h)
  obtain ⟨s, hs, rfl⟩ := hu
  have hmem : s ∈ closure (Ioo ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2)) := by
    rw [closure_Ioo (by linarith)]
    exact hs
  exact le_on_closure (f := fun r => side a b (γ r)) (g := fun _ => 0)
    (fun r hr => (hneg r (abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)).le)
    ((continuous_side a b).comp hγ.continuous).continuousOn continuousOn_const hmem

/-- The middle of a place off the ends of a chord of places is off its line. -/
theorem side_centre_ne_zero {p q k : ℕ} (hp : p < M) (hq : q < M) (hk : k < M) (hpq : p ≠ q)
    (hkp : k ≠ p) (hkq : k ≠ q) : side (γ p) (γ q) (γ k) ≠ 0 := by
  intro h0
  have hp1 := mem_sphere_zero_iff_norm.1 (hγ.mem_sphere p)
  have hq1 := mem_sphere_zero_iff_norm.1 (hγ.mem_sphere q)
  have hk1 := mem_sphere_zero_iff_norm.1 (hγ.mem_sphere k)
  rcases eq_or_eq_of_mem_segment hp1 hq1
    (mem_segment_of_side_eq_zero hp1 hq1 (hγ.centre_ne hp hq hpq) hk1.le h0) hk1 with e | e
  exacts [hγ.centre_ne hk hp hkp e, hγ.centre_ne hk hq hkq e]

/-- Two places are on the same side of a chord of places exactly when their middles are on the
same side of the straight chord. -/
theorem sameSide_iff {p q i j : ℕ} (hp : p < M) (hq : q < M) (hi : i < M) (hj : j < M)
    (hpq : p ≠ q) (hip : i ≠ p) (hiq : i ≠ q) (hjp : j ≠ p) (hjq : j ≠ q) :
    SameSide p q i j ↔
      (0 < side (γ p) (γ q) (γ i) ↔ 0 < side (γ p) (γ q) (γ j)) := by
  wlog hlt : p < q generalizing p q
  · have hnot : ∀ {k}, k < M → k ≠ p → k ≠ q →
        (0 < side (γ q) (γ p) (γ k) ↔ ¬ 0 < side (γ p) (γ q) (γ k)) := by
      intro k hk hkp hkq
      rw [side_swap (γ p) (γ q)]
      have := hγ.side_centre_ne_zero hp hq hk hpq hkp hkq
      refine ⟨fun h1 h2 => by linarith, fun h => ?_⟩
      rcases this.lt_or_gt with h' | h'
      exacts [neg_pos.2 h', absurd h' h]
    have h := this hq hp hpq.symm hiq hip hjq hjp (by omega)
    rw [hnot hi hip hiq, hnot hj hjp hjq, not_iff_not] at h
    exact ⟨fun e => h.1 e.swap, fun e => (h.2 e).swap⟩
  have hlt' : (p : ℝ) < q := by exact_mod_cast hlt
  have hq' : (q : ℝ) < M := by exact_mod_cast hq
  have hne := hγ.centre_ne hp hq hpq
  have hp1 := mem_sphere_zero_iff_norm.1 (hγ.mem_sphere p)
  have hq1 := mem_sphere_zero_iff_norm.1 (hγ.mem_sphere q)
  have hp0 : (0 : ℝ) ≤ p := p.cast_nonneg
  obtain ⟨a', b', hab', hset, hP, hQ⟩ := exists_side hp1 hq1 hne
    (isPreconnected_Ioo.image γ hγ.continuous.continuousOn)
    (isPreconnected_Ioo.image γ hγ.continuous.continuousOn)
    (hγ.image_Ioo_union hlt' (by linarith))
  have hmem : ∀ {k}, k < M → k ≠ p → k ≠ q → (0 < side a' b' (γ k) ↔ p < k ∧ k < q) := by
    intro k hk hkp hkq
    have hk' : (k : ℝ) < M := by exact_mod_cast hk
    refine ⟨fun h => ?_, fun h =>
      hP _ ⟨k, ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩, rfl⟩⟩
    by_contra hc
    refine h.not_gt (hQ _ ?_)
    rcases lt_or_gt_of_ne hkp with h' | h'
    · have : (k : ℝ) < p := by exact_mod_cast h'
      exact ⟨k + M, ⟨by linarith [k.cast_nonneg (α := ℝ)], by linarith⟩, hγ.periodic k⟩
    · have : (q : ℝ) < k := by exact_mod_cast (show q < k by omega)
      exact ⟨k, ⟨this, by linarith⟩, rfl⟩
  have hor : a' = γ p ∧ b' = γ q ∨ a' = γ q ∧ b' = γ p := by
    have ha : a' ∈ ({γ p, γ q} : Set E₂) := hset ▸ mem_insert _ _
    have hb : b' ∈ ({γ p, γ q} : Set E₂) := hset ▸ mem_insert_of_mem _ rfl
    simp only [mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  have hsame : (0 < side a' b' (γ i) ↔ 0 < side a' b' (γ j)) ↔
      (0 < side (γ p) (γ q) (γ i) ↔ 0 < side (γ p) (γ q) (γ j)) := by
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [side_swap (γ p) (γ q) (γ i), side_swap (γ p) (γ q) (γ j), neg_pos, neg_pos]
      have h1 := hγ.side_centre_ne_zero hp hq hi hpq hip hiq
      have h2 := hγ.side_centre_ne_zero hp hq hj hpq hjp hjq
      rcases h1.lt_or_gt with a | a <;> rcases h2.lt_or_gt with b | b <;>
        simp [a, b, a.not_gt, b.not_gt]
  rw [← hsame, hmem hi hip hiq, hmem hj hjp hjq]
  unfold SameSide
  omega

/-- Straight chords of places that cross combinatorially meet. -/
theorem exists_mem_segments {p q i j : ℕ} (hp : p < M) (hq : q < M) (hi : i < M) (hj : j < M)
    (hpq : p ≠ q) (hip : i ≠ p) (hiq : i ≠ q) (hjp : j ≠ p) (hjq : j ≠ q)
    (h : ¬ SameSide p q i j) :
    (segment ℝ (γ p) (γ q) ∩ segment ℝ (γ i) (γ j)).Nonempty := by
  have hsp : IsPreconnected (segment ℝ (γ i) (γ j)) := (convex_segment _ _).isPreconnected
  by_contra hne
  refine h ((hγ.sameSide_iff hp hq hi hj hpq hip hiq hjp hjq).2 ?_)
  refine side_sign_of_preconnected hsp (fun u hu h0 => hne ⟨u, ?_, hu⟩)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  exact mem_segment_of_side_eq_zero (mem_sphere_zero_iff_norm.1 (hγ.mem_sphere p))
    (mem_sphere_zero_iff_norm.1 (hγ.mem_sphere q)) (hγ.centre_ne hp hq hpq)
    (mem_closedBall_zero_iff.1 ((convex_closedBall (0 : E₂) 1).segment_subset
      (sphere_subset_closedBall (hγ.mem_sphere i)) (sphere_subset_closedBall (hγ.mem_sphere j))
      hu)) h0

/-- The ends of a chord of a set of places are not inside the cell of another place. -/
theorem ne_of_mem_rimSet {S : Set ℕ} (hS : ∀ k ∈ S, k < M) {a : E₂} (ha : a ∈ rimSet γ S) {j : ℕ}
    (hj : j < M) (hjS : j ∉ S) {s : ℝ} (hs : |s - j| < 1 / 2) : γ s ≠ a := by
  obtain ⟨k, hk, hak⟩ := mem_iUnion₂.1 ha
  exact fun e => hγ.notMem_rimCell hj (hS k hk) (fun e' => hjS (e' ▸ hk)) hs (e ▸ hak)

/-- Off a set of places the sign of a chord of the set is that of the middle of the cell. -/
theorem side_centre_neg {S : Set ℕ} (hS : ∀ k ∈ S, k < M) {a b : E₂} (ha : a ∈ rimSet γ S)
    (hb : b ∈ rimSet γ S) (hab : a ≠ b) {j : ℕ} (hj : j < M) (hjS : j ∉ S) {u : E₂}
    (hu : u ∈ rimCell γ j) (hun : side a b u < 0) : side a b (γ j) < 0 := by
  have ha1 := mem_sphere_zero_iff_norm.1 (hγ.rimSet_subset S ha)
  have hb1 := mem_sphere_zero_iff_norm.1 (hγ.rimSet_subset S hb)
  have hj0 : |((j : ℝ)) - j| < 1 / 2 := by norm_num
  have hj1 := mem_sphere_zero_iff_norm.1 (hγ.mem_sphere j)
  rcases lt_trichotomy (side a b (γ j)) 0 with h | h | h
  · exact h
  · rcases eq_or_eq_of_mem_segment ha1 hb1 (mem_segment_of_side_eq_zero ha1 hb1 hab hj1.le h) hj1
      with e | e
    exacts [absurd e (hγ.ne_of_mem_rimSet hS ha hj hjS hj0),
      absurd e (hγ.ne_of_mem_rimSet hS hb hj hjS hj0)]
  · have hba := hγ.side_cell_nonpos hb1 ha1 hab.symm (j := j) (fun s hs =>
      ⟨hγ.ne_of_mem_rimSet hS hb hj hjS hs, hγ.ne_of_mem_rimSet hS ha hj hjS hs⟩)
      (by rw [side_swap]; linarith) hu
    rw [side_swap] at hba
    linarith

/-- Beyond each chord of a set of places, next to each of its ends, lies another place. -/
theorem exists_cell_neg {S : Set ℕ} (hS : ∀ k ∈ S, k < M) {a b : E₂} (ha : a ∈ rimSet γ S)
    (hb : b ∈ rimSet γ S) (hab : a ≠ b) (hpos : ∀ u ∈ rimSet γ S, 0 ≤ side a b u) {e : E₂}
    (he : e = a ∨ e = b) :
    ∃ j < M, j ∉ S ∧ e ∈ rimCell γ j ∧ side a b (γ j) < 0 := by
  have ha1 := mem_sphere_zero_iff_norm.1 (hγ.rimSet_subset S ha)
  have hb1 := mem_sphere_zero_iff_norm.1 (hγ.rimSet_subset S hb)
  obtain ⟨c, -, rfl⟩ := hγ.exists_mem_Ico 0 (hγ.rimSet_subset S ha)
  obtain ⟨d, hd, rfl⟩ := hγ.exists_mem_Ico c (hγ.rimSet_subset S hb)
  have hcd : c < d := hd.1.lt_of_ne fun e => hab (e ▸ rfl)
  obtain ⟨v, hv, hv0⟩ := exists_side_pos hb1 ha1 hab.symm
  rw [side_swap, neg_pos] at hv0
  have hv' : v ∈ γ '' Ioo c d ∪ γ '' Ioo d (c + M) := by
    rw [hγ.image_Ioo_union hcd hd.2]
    exact ⟨mem_sphere_zero_iff_norm.2 hv, fun h => by rcases h with rfl | rfl <;> simp at hv0⟩
  have hclo : e ∈ closure {u | u ∈ sphere (0 : E₂) 1 ∧ side (γ c) (γ d) u < 0} := by
    have key : ∀ {l r : ℝ}, l < r → (∃ u ∈ γ '' Ioo l r, side (γ c) (γ d) u < 0) →
        γ '' Ioo l r ⊆ sphere 0 1 \ {γ c, γ d} → ∀ e ∈ Icc l r,
        γ e ∈ closure {u | u ∈ sphere (0 : E₂) 1 ∧ side (γ c) (γ d) u < 0} := by
      intro l r hlr ⟨u, hu, hu0⟩ hsub t ht
      have hall : ∀ w ∈ γ '' Ioo l r, side (γ c) (γ d) w < 0 := by
        rcases side_pos_or_neg ha1 hb1 hab
          (isPreconnected_Ioo.image γ hγ.continuous.continuousOn) hsub with h | h
        exacts [absurd hu0 (h u hu).not_gt, h]
      have hsub' : γ '' Ioo l r ⊆ {u | u ∈ sphere (0 : E₂) 1 ∧ side (γ c) (γ d) u < 0} :=
        fun w hw => ⟨(hsub hw).1, hall w hw⟩
      refine closure_mono hsub' (image_closure_subset_closure_image hγ.continuous ⟨t, ?_, rfl⟩)
      rwa [closure_Ioo hlr.ne]
    have hsub := hγ.image_Ioo_union hcd hd.2
    rcases hv' with h | h
    · have := key hcd ⟨v, h, hv0⟩ (subset_union_left.trans hsub.subset)
      rcases he with rfl | rfl
      exacts [this c ⟨le_rfl, hcd.le⟩, this d ⟨hcd.le, le_rfl⟩]
    · have := key hd.2 ⟨v, h, hv0⟩ (subset_union_right.trans hsub.subset)
      rcases he with rfl | rfl
      exacts [hγ.periodic c ▸ this (c + M) ⟨hd.2.le, le_rfl⟩, this d ⟨le_rfl, hd.2.le⟩]
  set J := {j | j < M ∧ ∃ u ∈ rimCell γ j, side (γ c) (γ d) u < 0}
  have hJ : J.Finite := (finite_Iio M).subset fun j hj => hj.1
  have hsub : {u | u ∈ sphere (0 : E₂) 1 ∧ side (γ c) (γ d) u < 0} ⊆ rimSet γ J := by
    rintro u ⟨hu, hu0⟩
    obtain ⟨j, hj, hju⟩ := hγ.exists_mem_rimCell hu
    exact mem_biUnion ⟨hj, u, hju, hu0⟩ hju
  obtain ⟨j, ⟨hj, u, hu, hu0⟩, hcj⟩ :=
    mem_iUnion₂.1 (closure_minimal hsub (hγ.isCompact_rimSet hJ).isClosed hclo)
  have hjS : j ∉ S := fun hjS => (hpos u (mem_biUnion hjS hu)).not_gt hu0
  exact ⟨j, hj, hjS, hcj, hγ.side_centre_neg hS ha hb hab hj hjS hu hu0⟩

end IsRimLoop

end NormalSurfaces
