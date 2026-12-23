/-
The two colours of a chord system tile the disc.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.RegionCells

/-!
# The two colours tile the disc

The hulls of the regions of a chord system and of the classes of the other places that no chord
separates fill the disc.  A hull of the one kind and a hull of the other kind meet in a chord that
bounds both, or not at all.

* `NormalSurfaces.IsRimLoop.exists_hull_of_mem`: the hulls cover.
* `NormalSurfaces.IsRimLoop.exists_gap_class`: a chord of one colour is a chord of the other.
* `NormalSurfaces.IsRimLoop.hull_inter_dual`: two colours meet in chords.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric

namespace NormalSurfaces

open ChordHull

namespace IsRimLoop

variable {γ : ℝ → E₂} {M : ℕ} (hγ : IsRimLoop γ M)
include hγ

section System

variable {Y : ℕ → Prop} {R : ℕ → ℕ → Prop} (h : IsChordSystem M Y R)
include h

/-- The class of the other places at `j`: those that no chord separates from it. -/
theorem disjoint_hull_segment {x i j : ℕ} (hx : R x x) (hi : i < M) (hj : j < M) (hiY : ¬ Y i)
    (hjY : ¬ Y j) (hu : Unseparated R i j) :
    Disjoint (convexHull ℝ (rimSet γ {k | R x k})) (segment ℝ (γ i) (γ j)) := by
  have hk : ∀ {k}, R x k → k < M ∧ Y k := fun hk => h.mem (h.symm hk)
  have hne : ∀ {k}, R x k → k ≠ i ∧ k ≠ j := fun hk' =>
    ⟨fun e => hiY (e ▸ (hk hk').2), fun e => hjY (e ▸ (hk hk').2)⟩
  rcases eq_or_ne i j with rfl | hij
  · rw [segment_same, disjoint_singleton_right]
    intro hmem
    have := (hγ.hull_inter_sphere _).subset ⟨hmem, hγ.mem_sphere i⟩
    obtain ⟨k, hk', hik⟩ := mem_iUnion₂.1 this
    exact hγ.centre_notMem hi (hk hk').1 (hne hk').1.symm hik
  have hi1 := mem_sphere_zero_iff_norm.1 (hγ.mem_sphere i)
  have hj1 := mem_sphere_zero_iff_norm.1 (hγ.mem_sphere j)
  have hij' := hγ.centre_ne hi hj hij
  have hsame : ∀ u ∈ rimSet γ {k | R x k},
      side (γ i) (γ j) u ≠ 0 ∧ (0 < side (γ i) (γ j) u ↔ 0 < side (γ i) (γ j) (γ x)) := by
    intro u hu'
    obtain ⟨k, hk', huk⟩ := mem_iUnion₂.1 hu'
    have h0 : ∀ v ∈ rimCell γ k, side (γ i) (γ j) v ≠ 0 := by
      intro v hv h0
      have hv1 := mem_sphere_zero_iff_norm.1 (hγ.rimSet_subset _ (mem_biUnion hk' hv))
      rcases eq_or_eq_of_mem_segment hi1 hj1 (mem_segment_of_side_eq_zero hi1 hj1 hij' hv1.le h0)
        hv1 with rfl | rfl
      exacts [hγ.centre_notMem hi (hk hk').1 (hne hk').1.symm hv,
        hγ.centre_notMem hj (hk hk').1 (hne hk').2.symm hv]
    refine ⟨h0 u huk, (hγ.side_cell_iff h0 huk).trans ?_⟩
    refine (hγ.sameSide_iff hi hj (hk hk').1 (hk hx).1 hij (hne hk').1 (hne hk').2 (hne hx).1
      (hne hx).2).1 ?_
    have := hu k x (h.symm hk')
    have := hne hk'
    have := hne hx
    unfold SameSide at *
    omega
  rw [disjoint_left]
  intro v hv hvs
  have hv0 : side (γ i) (γ j) v = 0 := by
    rw [segment_eq_image_lineMap] at hvs
    obtain ⟨r, -, rfl⟩ := hvs
    simp [side_lineMap]
  by_cases hpos : 0 < side (γ i) (γ j) (γ x)
  · have : 0 < side (γ i) (γ j) v :=
      convexHull_min (fun u hu' => (hsame u hu').2.2 hpos) (convex_pos _ _) hv
    linarith
  · have : 0 < side (γ j) (γ i) v := convexHull_min (fun u hu' => by
      rw [mem_ofPred_eq, side_swap, neg_pos]
      exact lt_of_le_of_ne (not_lt.1 fun h' => hpos ((hsame u hu').2.1 h')) (hsame u hu').1)
      (convex_pos _ _) hv
    rw [side_swap] at this
    linarith

/-- Places beyond one chord of every class are not separated. -/
theorem unseparated_of_side_neg {i j : ℕ} (hi : i < M) (hj : j < M) (hiY : ¬ Y i) (hjY : ¬ Y j)
    (hneg : ∀ x, R x x → ∃ a b, (∀ u ∈ rimSet γ {k | R x k}, 0 ≤ side a b u) ∧
      side a b (γ i) < 0 ∧ side a b (γ j) < 0) : Unseparated R i j := by
  intro p q hpq
  by_contra hc
  have hp := h.mem hpq
  have hq := h.mem (h.symm hpq)
  have hne : p ≠ q := fun e => hc (e ▸ sameSide_self p i j)
  obtain ⟨v, hv, hv'⟩ := hγ.exists_mem_segments hp.1 hq.1 hi hj hne
    (fun e => hiY (e ▸ hp.2)) (fun e => hiY (e ▸ hq.2))
    (fun e => hjY (e ▸ hp.2)) (fun e => hjY (e ▸ hq.2)) hc
  obtain ⟨a, b, hpos, hai, haj⟩ := hneg p (h.refl hp.1 hp.2)
  have h1 : 0 ≤ side a b v := (convex_nonneg a b).segment_subset
    (hpos _ (mem_biUnion (h.refl hp.1 hp.2 : R p p) (centre_mem p)))
    (hpos _ (mem_biUnion (hpq : R p q) (centre_mem q))) hv
  have h2 : 0 < side b a v := (convex_pos b a).segment_subset
    (by rw [mem_ofPred_eq, side_swap]; linarith) (by rw [mem_ofPred_eq, side_swap]; linarith) hv'
  rw [side_swap] at h2
  linarith

/-- Classes that meet are equal. -/
theorem class_eq_of_mem {x x' : ℕ} (hx : R x x) (hx' : R x' x') {w : E₂}
    (h1 : w ∈ convexHull ℝ (rimSet γ {k | R x k}))
    (h2 : w ∈ convexHull ℝ (rimSet γ {k | R x' k})) : {k | R x k} = {k | R x' k} := by
  have hR : R x x' :=
    by_contra fun hne => disjoint_left.1 (hγ.disjoint_hulls h hx hx' hne) h1 h2
  exact Set.ext fun k => ⟨fun hk => h.trans (h.symm hR) hk, fun hk => h.trans hR hk⟩

/-- The hulls of the two colours cover the disc. -/
theorem exists_hull_of_mem (hM : 1 < M) {z : E₂} (hz : ‖z‖ ≤ 1)
    (hzY : ∀ x, R x x → z ∉ convexHull ℝ (rimSet γ {k | R x k})) :
    ∃ j < M, ¬ Y j ∧
      z ∈ convexHull ℝ (rimSet γ {i | i < M ∧ ¬ Y i ∧ Unseparated R j i}) := by
  classical
  set C := (fun x => {k | R x k}) '' {x | R x x} with hC
  have hcls : ∀ {x k}, R x k → k < M ∧ Y k := fun hk => h.mem (h.symm hk)
  have hCmem : ∀ S ∈ C, ∀ k ∈ S, k < M ∧ Y k := by
    rintro _ ⟨x, -, rfl⟩ k hk
    exact hcls hk
  have hCfin : C.Finite := ((finite_Iio M).subset fun x hx => (hcls hx).1).image _
  have hex : ∀ S ∈ C, ∃ a ∈ rimSet γ S, ∃ b ∈ rimSet γ S, a ≠ b ∧
      (∀ u ∈ rimSet γ S, 0 ≤ side a b u) ∧ side a b z < 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact exists_chord_neg (hγ.rimSet_subset _)
      (hγ.isCompact_rimSet ((finite_Iio M).subset fun k hk => (hcls (x := x) hk).1))
      (hγ.interior_hull_nonempty hM ⟨x, hx⟩) hz (hzY x hx)
  choose a ha b hb hab hpos hneg using hex
  set K := {w : E₂ | ‖w‖ ≤ 1 ∧ ∀ S hS, side (a S hS) (b S hS) w ≤ 0}
  have hKeq : K = closedBall 0 1 ∩ ⋂ S, ⋂ hS, {w | side (a S hS) (b S hS) w ≤ 0} := by
    ext w; simp [K]
  have hKc : IsCompact K := by
    rw [hKeq]
    exact (isCompact_closedBall _ _).inter_right (isClosed_iInter fun S => isClosed_iInter
      fun hS => isClosed_le (continuous_side _ _) continuous_const)
  have hKv : Convex ℝ K := by
    rw [hKeq]
    exact (convex_closedBall _ _).inter (convex_iInter fun S => convex_iInter fun hS =>
      convex_nonpos _ _)
  have ha1 : ∀ S hS, ‖a S hS‖ = 1 := fun S hS =>
    mem_sphere_zero_iff_norm.1 (hγ.rimSet_subset _ (ha S hS))
  have hb1 : ∀ S hS, ‖b S hS‖ = 1 := fun S hS =>
    mem_sphere_zero_iff_norm.1 (hγ.rimSet_subset _ (hb S hS))
  have hzero : ∀ S hS w, ‖w‖ ≤ 1 → side (a S hS) (b S hS) w = 0 →
      w ∈ segment ℝ (a S hS) (b S hS) := fun S hS w hw h0 =>
    mem_segment_of_side_eq_zero (ha1 S hS) (hb1 S hS) (hab S hS) hw h0
  have hzeroS : ∀ S hS w, ‖w‖ = 1 → side (a S hS) (b S hS) w = 0 → w ∈ rimSet γ S := by
    intro S hS w hw h0
    rcases eq_or_eq_of_mem_segment (ha1 S hS) (hb1 S hS) (hzero S hS w hw.le h0) hw with e | e
    exacts [e ▸ ha S hS, e ▸ hb S hS]
  have hone : ∀ S ∈ C, ∀ S' ∈ C, ∀ w ∈ convexHull ℝ (rimSet γ S),
      w ∈ convexHull ℝ (rimSet γ S') → S = S' := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ w h1 h2
    exact hγ.class_eq_of_mem h hx hx' h1 h2
  set P := {j | j < M ∧ ¬ Y j ∧ ∀ S hS, side (a S hS) (b S hS) (γ j) < 0}
  have hext : extremePoints ℝ K ⊆ rimSet γ P := by
    intro w hw
    obtain ⟨hw1, hwK⟩ := hw.1
    rcases hw1.lt_or_eq with hlt | heq
    · exact absurd hw (notMem_extremePoints hCfin a b hab hlt fun S hS S' hS' h0 h0' =>
        hone S hS S' hS' w
          (segment_subset_convexHull (ha S hS) (hb S hS) (hzero S hS w hw1 h0))
          (segment_subset_convexHull (ha S' hS') (hb S' hS') (hzero S' hS' w hw1 h0')))
    · have hwj : ∀ {j}, j < M → ¬ Y j → w ∈ rimCell γ j → (∀ S hS, w ∈ rimSet γ S →
          side (a S hS) (b S hS) (γ j) < 0) → w ∈ rimSet γ P := by
        intro j hj hjY hwj hspec
        refine mem_biUnion (show j ∈ P from ⟨hj, hjY, fun S hS => ?_⟩) hwj
        by_cases hwS : w ∈ rimSet γ S
        · exact hspec S hS hwS
        · exact hγ.side_centre_neg (fun k hk => (hCmem S hS k hk).1) (ha S hS) (hb S hS)
            (hab S hS) hj (fun hjS => hjY (hCmem S hS j hjS).2) hwj
            ((hwK S hS).lt_of_ne fun e => hwS (hzeroS S hS w heq e))
      by_cases hYw : ∃ k < M, Y k ∧ w ∈ rimCell γ k
      · obtain ⟨k, hk, hYk, hwk⟩ := hYw
        have hkk : R k k := h.refl hk hYk
        have hS : {i | R k i} ∈ C := ⟨k, hkk, rfl⟩
        have hwU : w ∈ rimSet γ {i | R k i} := mem_biUnion hkk hwk
        have h0 : side (a _ hS) (b _ hS) w = 0 := le_antisymm (hwK _ hS) (hpos _ hS w hwU)
        obtain ⟨j, hj, hjS, hwj', hjneg⟩ := hγ.exists_cell_neg (fun i hi => (hcls hi).1)
          (ha _ hS) (hb _ hS) (hab _ hS) (hpos _ hS)
          (eq_or_eq_of_mem_segment (ha1 _ hS) (hb1 _ hS) (hzero _ hS w hw1 h0) heq)
        have hjY : ¬ Y j := by
          intro hY
          have hjj : R j j := h.refl hj hY
          have e := hγ.class_eq_of_mem h hkk hjj (subset_convexHull ℝ _ hwU)
            (subset_convexHull ℝ _ (mem_biUnion hjj hwj'))
          exact hjS (e.symm ▸ hjj : j ∈ {i | R k i})
        refine hwj hj hjY hwj' fun S' hS' hwx => ?_
        obtain rfl := hone S' hS' _ hS w (subset_convexHull ℝ _ hwx) (subset_convexHull ℝ _ hwU)
        exact hjneg
      · push Not at hYw
        obtain ⟨j, hj, hwj'⟩ := hγ.exists_mem_rimCell (mem_sphere_zero_iff_norm.2 heq)
        refine hwj hj (fun hY => hYw j hj hY hwj') hwj' fun S hS hwS => ?_
        obtain ⟨k, hk, hwk⟩ := mem_iUnion₂.1 hwS
        exact absurd hwk (hYw k (hCmem S hS k hk).1 (hCmem S hS k hk).2)
  have hzK : z ∈ K := ⟨hz, fun S hS => (hneg S hS).le⟩
  rw [← closure_convexHull_extremePoints hKc hKv] at hzK
  have hPne : P.Nonempty := by
    obtain ⟨w, hw⟩ : (extremePoints ℝ K).Nonempty :=
      hKc.extremePoints_nonempty ⟨z, hz, fun S hS => (hneg S hS).le⟩
    obtain ⟨j, hj, -⟩ := mem_iUnion₂.1 (hext hw)
    exact ⟨j, hj⟩
  obtain ⟨j, hj⟩ := hPne
  have hsub : P ⊆ {i | i < M ∧ ¬ Y i ∧ Unseparated R j i} := fun i hi =>
    ⟨hi.1, hi.2.1, hγ.unseparated_of_side_neg h hj.1 hi.1 hj.2.1 hi.2.1 fun x hx =>
      ⟨_, _, hpos _ (mem_image_of_mem _ hx), hj.2.2 _ _, hi.2.2 _ _⟩⟩
  refine ⟨j, hj.1, hj.2.1, ?_⟩
  refine closure_minimal (convexHull_mono (hext.trans (rimSet_mono hsub))) ?_ hzK
  exact (isCompact_convexHull (hγ.isCompact_rimSet
    ((finite_Iio M).subset fun i hi => hi.1))).isClosed

/-- The class of the other places beside a chord of a class holds both ends of the chord. -/
theorem exists_gap_class (hM : 1 < M) {x : ℕ} (hx : R x x) {a b : E₂}
    (ha : a ∈ rimSet γ {k | R x k}) (hb : b ∈ rimSet γ {k | R x k}) (hab : a ≠ b)
    (hpos : ∀ u ∈ rimSet γ {k | R x k}, 0 ≤ side a b u) :
    ∃ i < M, ¬ Y i ∧ side a b (γ i) < 0 ∧ a ∈ rimCell γ i ∧
      ∃ i' < M, ¬ Y i' ∧ b ∈ rimCell γ i' ∧ Unseparated R i i' := by
  have hcls : ∀ {x k}, R x k → k < M ∧ Y k := fun hk => h.mem (h.symm hk)
  have hS : ∀ k ∈ {k | R x k}, k < M := fun k hk => (hcls hk).1
  have ha1 := mem_sphere_zero_iff_norm.1 (hγ.rimSet_subset _ ha)
  have hb1 := mem_sphere_zero_iff_norm.1 (hγ.rimSet_subset _ hb)
  obtain ⟨i, hi, hix, hai, hineg⟩ := hγ.exists_cell_neg hS ha hb hab hpos (.inl rfl)
  obtain ⟨i', hi', hix', hbi, hineg'⟩ := hγ.exists_cell_neg hS ha hb hab hpos (.inr rfl)
  have hY : ∀ {e j}, e ∈ rimSet γ {k | R x k} → j < M → j ∉ {k | R x k} → e ∈ rimCell γ j →
      ¬ Y j := by
    intro e j he hj hjx hej hYj
    have hjj : R j j := h.refl hj hYj
    have e' := hγ.class_eq_of_mem h hx hjj (subset_convexHull ℝ _ he)
      (subset_convexHull ℝ _ (mem_biUnion hjj hej))
    exact hjx (e' ▸ hjj)
  have hiY := hY ha hi hix hai
  have hiY' := hY hb hi' hix' hbi
  refine ⟨i, hi, hiY, hineg, hai, i', hi', hiY', hbi,
    hγ.unseparated_of_side_neg h hi hi' hiY hiY' fun y hy => ?_⟩
  by_cases hyx : R x y
  · refine ⟨a, b, fun u hu => hpos u (rimSet_mono (fun k hk => h.trans hyx hk) hu), hineg, hineg'⟩
  have hdis := hγ.disjoint_hulls h hx hy hyx
  have hcpt : IsCompact (rimSet γ {k | R y k}) :=
    hγ.isCompact_rimSet ((finite_Iio M).subset fun k hk => (hcls hk).1)
  obtain ⟨c, hc, d, hd, hcd, hpos', hneg'⟩ := exists_chord_neg (hγ.rimSet_subset _) hcpt
    (hγ.interior_hull_nonempty hM ⟨y, hy⟩) ha1.le
    (disjoint_left.1 hdis (subset_convexHull ℝ _ ha))
  have hball : segment ℝ a b ⊆ closedBall (0 : E₂) 1 := (convex_closedBall _ _).segment_subset
    (mem_closedBall_zero_iff.2 ha1.le) (mem_closedBall_zero_iff.2 hb1.le)
  have hbneg : side c d b < 0 := by
    by_contra hle
    push Not at hle
    obtain ⟨v, hv, hv0⟩ := (convex_segment a b).isPreconnected.intermediate_value
      (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
      (continuous_side c d).continuousOn ⟨hneg'.le, hle⟩
    exact disjoint_left.1 hdis (segment_subset_convexHull ha hb hv)
      (segment_subset_convexHull hc hd (mem_segment_of_side_eq_zero
        (mem_sphere_zero_iff_norm.1 (hγ.rimSet_subset _ hc))
        (mem_sphere_zero_iff_norm.1 (hγ.rimSet_subset _ hd)) hcd
        (mem_closedBall_zero_iff.1 (hball hv)) hv0))
  exact ⟨c, d, hpos',
    hγ.side_centre_neg (fun k hk => (hcls hk).1) hc hd hcd hi (fun hk => hiY (hcls hk).2) hai hneg',
    hγ.side_centre_neg (fun k hk => (hcls hk).1) hc hd hcd hi' (fun hk => hiY' (hcls hk).2) hbi
      hbneg⟩

/-- Hulls of the two colours meet in a chord of both, or not at all. -/
theorem hull_inter_dual (hM : 1 < M) {x j : ℕ} (hx : R x x) (hj : j < M) (hjY : ¬ Y j)
    (hne : (convexHull ℝ (rimSet γ {k | R x k}) ∩
      convexHull ℝ (rimSet γ {i | i < M ∧ ¬ Y i ∧ Unseparated R j i})).Nonempty) :
    ∃ a b, a ≠ b ∧ a ∈ rimSet γ {k | R x k} ∧ b ∈ rimSet γ {k | R x k} ∧
      a ∈ rimSet γ {i | i < M ∧ ¬ Y i ∧ Unseparated R j i} ∧
      b ∈ rimSet γ {i | i < M ∧ ¬ Y i ∧ Unseparated R j i} ∧
      (∀ u ∈ rimSet γ {k | R x k}, 0 ≤ side a b u) ∧
      (∀ u ∈ rimSet γ {i | i < M ∧ ¬ Y i ∧ Unseparated R j i}, side a b u ≤ 0) ∧
      convexHull ℝ (rimSet γ {k | R x k}) ∩
        convexHull ℝ (rimSet γ {i | i < M ∧ ¬ Y i ∧ Unseparated R j i}) = segment ℝ a b := by
  set U := rimSet γ {k | R x k}
  set W := rimSet γ {i | i < M ∧ ¬ Y i ∧ Unseparated R j i}
  have hcls : ∀ {k}, R x k → k < M ∧ Y k := fun hk => h.mem (h.symm hk)
  have hS : ∀ k ∈ {k | R x k}, k < M := fun k hk => (hcls hk).1
  have hjU : γ j ∉ convexHull ℝ U := fun hmem =>
    disjoint_left.1 (hγ.disjoint_hull_segment h hx hj hj hjY hjY
      (fun p q _ => SameSide.refl p q j)) hmem (left_mem_segment ℝ _ _)
  obtain ⟨a, ha, b, hb, hab, hpos, hneg⟩ := exists_chord_neg (hγ.rimSet_subset _)
    (hγ.isCompact_rimSet ((finite_Iio M).subset fun k hk => (hcls hk).1))
    (hγ.interior_hull_nonempty hM ⟨x, hx⟩)
    (mem_sphere_zero_iff_norm.1 (hγ.mem_sphere j)).le hjU
  have ha1 := mem_sphere_zero_iff_norm.1 (hγ.rimSet_subset _ ha)
  have hb1 := mem_sphere_zero_iff_norm.1 (hγ.rimSet_subset _ hb)
  have hcentre : ∀ i ∈ {i | i < M ∧ ¬ Y i ∧ Unseparated R j i}, side a b (γ i) < 0 := by
    rintro i ⟨hi, hiY, hu⟩
    by_contra hle
    push Not at hle
    obtain ⟨v, hv, hv0⟩ := (convex_segment (γ j) (γ i)).isPreconnected.intermediate_value
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      (continuous_side a b).continuousOn ⟨hneg.le, hle⟩
    refine disjoint_left.1 (hγ.disjoint_hull_segment h hx hj hi hjY hiY hu) ?_ hv
    exact segment_subset_convexHull ha hb (mem_segment_of_side_eq_zero ha1 hb1 hab
      (mem_closedBall_zero_iff.1 ((convex_closedBall (0 : E₂) 1).segment_subset
        (sphere_subset_closedBall (hγ.mem_sphere j)) (sphere_subset_closedBall (hγ.mem_sphere i))
        hv)) hv0)
  have hW : ∀ u ∈ W, side a b u ≤ 0 := by
    intro u hu
    obtain ⟨i, hi, hui⟩ := mem_iUnion₂.1 hu
    have hix : i ∉ {k | R x k} := fun hk => hi.2.1 (hcls hk).2
    exact hγ.side_cell_nonpos ha1 hb1 hab (fun s hs =>
      ⟨hγ.ne_of_mem_rimSet hS ha hi.1 hix hs, hγ.ne_of_mem_rimSet hS hb hi.1 hix hs⟩)
      (hcentre i hi) hui
  have hinter : convexHull ℝ U ∩ convexHull ℝ W ⊆ segment ℝ a b := fun v hv =>
    mem_segment_of_side_eq_zero ha1 hb1 hab (mem_closedBall_zero_iff.1
      (convexHull_min ((hγ.rimSet_subset _).trans sphere_subset_closedBall)
        (convex_closedBall _ _) hv.1))
      (le_antisymm (convexHull_min hW (convex_nonpos a b) hv.2)
        (convexHull_min hpos (convex_nonneg a b) hv.1))
  obtain ⟨v, hvU, hvW⟩ := hne
  have hend : a ∈ W ∨ b ∈ W := by
    by_contra hno
    push Not at hno
    have hlt : ∀ u ∈ W, u ∈ {y | 0 < side b a y} := by
      intro u hu
      rw [mem_ofPred_eq, side_swap, neg_pos]
      refine (hW u hu).lt_of_ne fun h0 => ?_
      have hu1 := mem_sphere_zero_iff_norm.1 (hγ.rimSet_subset _ hu)
      rcases eq_or_eq_of_mem_segment ha1 hb1 (mem_segment_of_side_eq_zero ha1 hb1 hab hu1.le h0)
        hu1 with e | e
      exacts [hno.1 (e ▸ hu), hno.2 (e ▸ hu)]
    have h1 : 0 < side b a v := convexHull_min hlt (convex_pos b a) hvW
    have h2 : 0 ≤ side a b v := convexHull_min hpos (convex_nonneg a b) hvU
    rw [side_swap] at h1
    linarith
  obtain ⟨i, hi, hiY, -, hai, i', hi', hiY', hbi, hu⟩ := hγ.exists_gap_class h hM hx ha hb hab hpos
  have hWeq : ∀ {e p}, e ∈ U → e ∈ W → p < M → ¬ Y p → e ∈ rimCell γ p →
      p ∈ {i | i < M ∧ ¬ Y i ∧ Unseparated R j i} := by
    intro e p heU heW hp hpY hep
    obtain ⟨k, hk, hek⟩ := mem_iUnion₂.1 heU
    obtain ⟨q, hq, heq⟩ := mem_iUnion₂.1 heW
    rcases eq_or_ne q p with rfl | hqp
    · exact hq
    · exact absurd (hγ.rimCell_inter_three (hcls hk).1 hq.1 hp
        (fun e' => hq.2.1 (e' ▸ (hcls hk).2)) (fun e' => hpY (e' ▸ (hcls hk).2)) hqp hek heq hep)
        id
  have hboth : a ∈ W ∧ b ∈ W := by
    rcases hend with he | he
    · have hiW := hWeq ha he hi hiY hai
      exact ⟨he, mem_biUnion (show i' ∈ {i | i < M ∧ ¬ Y i ∧ Unseparated R j i} from
        ⟨hi', hiY', fun p q hpq => (hiW.2.2 p q hpq).trans (hu p q hpq)⟩) hbi⟩
    · have hiW := hWeq hb he hi' hiY' hbi
      exact ⟨mem_biUnion (show i ∈ {i | i < M ∧ ¬ Y i ∧ Unseparated R j i} from
        ⟨hi, hiY, fun p q hpq => (hiW.2.2 p q hpq).trans (hu p q hpq).symm⟩) hai, he⟩
  exact ⟨a, b, hab, ha, hb, hboth.1, hboth.2, hpos, hW, hinter.antisymm
    (subset_inter (segment_subset_convexHull ha hb) (segment_subset_convexHull hboth.1 hboth.2))⟩

end System

end IsRimLoop

end NormalSurfaces
