/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Analysis/Normed/Module/Connected.lean
  Copyright (c) 2023 Sébastien Gouëzel. Authors: Sébastien Gouëzel
-/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Connected.PathConnected

/-!
# Pairs of points of a disc away from a countable set

The closed unit disc of the complex plane stays path connected when countably many points are
removed, and so does the space of ordered pairs of distinct points of the disc away from a
countable set.
-/

open Set Metric
open scoped Convex

namespace Complex

/-- Two points of the closed unit disc of the complex plane outside a countable set `s` are
joined by a path in the disc that avoids `s`: a broken line with one corner. -/
theorem joinedIn_closedBall_diff_countable {s : Set ℂ} (hs : s.Countable) {a b : ℂ}
    (ha : a ∈ closedBall (0 : ℂ) 1 \ s) (hb : b ∈ closedBall (0 : ℂ) 1 \ s) :
    JoinedIn (closedBall (0 : ℂ) 1 \ s) a b := by
  have h : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  rcases eq_or_ne a b with rfl | hab
  · exact JoinedIn.refl ha
  let c := (2 : ℝ)⁻¹ • (a + b)
  let x := (2 : ℝ)⁻¹ • (b - a)
  have Ia : c - x = a := by
    simp only [c, x]
    module
  have Ib : c + x = b := by
    simp only [c, x]
    module
  have x_ne_zero : x ≠ 0 := by simpa [x] using sub_ne_zero.2 hab.symm
  obtain ⟨y, hy⟩ : ∃ y, LinearIndependent ℝ ![x, y] :=
    exists_linearIndependent_pair_of_one_lt_rank h x_ne_zero
  have A : Set.Countable {t : ℝ | ([c + x -[ℝ] c + t • y] ∩ s).Nonempty} := by
    apply countable_ofPred_nonempty_of_disjoint _ (fun t ↦ inter_subset_right) hs
    intro t t' htt'
    apply disjoint_iff_inter_eq_empty.2
    have N : {c + x} ∩ s = ∅ := by
      simpa only [singleton_inter_eq_empty, mem_compl_iff, Ib] using hb.2
    rw [inter_assoc, inter_comm s, inter_assoc, inter_self, ← inter_assoc, ← subset_empty_iff, ← N]
    apply inter_subset_inter_left
    apply Eq.subset
    apply segment_inter_eq_endpoint_of_linearIndependent_of_ne hy htt'.symm
  have B : Set.Countable {t : ℝ | ([c - x -[ℝ] c + t • y] ∩ s).Nonempty} := by
    apply countable_ofPred_nonempty_of_disjoint _ (fun t ↦ inter_subset_right) hs
    intro t t' htt'
    apply disjoint_iff_inter_eq_empty.2
    have N : {c - x} ∩ s = ∅ := by
      simpa only [singleton_inter_eq_empty, mem_compl_iff, Ia] using ha.2
    rw [inter_assoc, inter_comm s, inter_assoc, inter_self, ← inter_assoc, ← subset_empty_iff, ← N]
    apply inter_subset_inter_left
    rw [sub_eq_add_neg _ x]
    apply Eq.subset
    apply segment_inter_eq_endpoint_of_linearIndependent_of_ne _ htt'.symm
    convert! hy.units_smul ![-1, 1]
    simp [← List.ofFn_inj]
  -- the midpoint lies in the open disc, so the corner can be taken in the disc
  have hc : c ∈ ball (0 : ℂ) 1 := by
    have hmem := (strictConvex_closedBall ℝ (0 : ℂ) 1) ha.1 hb.1 hab
      (show (0 : ℝ) < 2⁻¹ by norm_num) (show (0 : ℝ) < 2⁻¹ by norm_num) (by norm_num)
    rw [interior_closedBall (0 : ℂ) one_ne_zero] at hmem
    simpa only [c, smul_add] using hmem
  have hopen : IsOpen {t : ℝ | c + t • y ∈ ball (0 : ℂ) 1} :=
    isOpen_ball.preimage (by fun_prop)
  have hmem0 : (0 : ℝ) ∈ {t : ℝ | c + t • y ∈ ball (0 : ℂ) 1} := by
    simpa using hc
  obtain ⟨t, htball, ht⟩ := ((A.union B).dense_compl ℝ).inter_open_nonempty _ hopen ⟨0, hmem0⟩
  let z := c + t • y
  simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_nonempty_iff_eq_empty]
    at ht
  have hz : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall htball
  have JA : JoinedIn (closedBall (0 : ℂ) 1 \ s) a z := by
    apply JoinedIn.of_segment_subset
    refine subset_sdiff.2 ⟨(convex_closedBall (0 : ℂ) 1).segment_subset ha.1 hz, ?_⟩
    rw [disjoint_iff_inter_eq_empty]
    convert! ht.2
    exact Ia.symm
  have JB : JoinedIn (closedBall (0 : ℂ) 1 \ s) b z := by
    apply JoinedIn.of_segment_subset
    refine subset_sdiff.2 ⟨(convex_closedBall (0 : ℂ) 1).segment_subset hb.1 hz, ?_⟩
    rw [disjoint_iff_inter_eq_empty]
    convert! ht.1
    exact Ib.symm
  exact JA.trans JB.symm

/-- Moving the first point of an ordered pair of distinct points of the disc away from a
countable set `s`, along a path that avoids `s` and the second point. -/
theorem joinedIn_closedBall_pairs_left {s : Set ℂ} (hs : s.Countable)
    {x x' y : closedBall (0 : ℂ) 1} (hx : (x : ℂ) ∉ s) (hx' : (x' : ℂ) ∉ s) (hy : (y : ℂ) ∉ s)
    (hxy : x ≠ y) (hx'y : x' ≠ y) :
    JoinedIn {w : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 |
      (w.1 : ℂ) ∉ s ∧ (w.2 : ℂ) ∉ s ∧ w.1 ≠ w.2} (x, y) (x', y) := by
  have hs' : (s ∪ {(y : ℂ)}).Countable := hs.union (countable_singleton _)
  have hxs : (x : ℂ) ∈ closedBall (0 : ℂ) 1 \ (s ∪ {(y : ℂ)}) :=
    ⟨x.2, fun h => h.elim hx fun h => hxy (Subtype.ext h)⟩
  have hx's : (x' : ℂ) ∈ closedBall (0 : ℂ) 1 \ (s ∪ {(y : ℂ)}) :=
    ⟨x'.2, fun h => h.elim hx' fun h => hx'y (Subtype.ext h)⟩
  obtain ⟨γ, hγ⟩ := joinedIn_closedBall_diff_countable hs' hxs hx's
  refine ⟨{ toFun := fun t => (⟨γ t, (hγ t).1⟩, y)
            continuous_toFun := (γ.continuous.subtype_mk _).prodMk continuous_const
            source' := by simp
            target' := by simp }, fun t => ?_⟩
  exact ⟨fun h => (hγ t).2 (Or.inl h), hy, fun h => (hγ t).2 (Or.inr (congrArg Subtype.val h))⟩

/-- Moving the second point of an ordered pair of distinct points of the disc away from a
countable set `s`, along a path that avoids `s` and the first point. -/
theorem joinedIn_closedBall_pairs_right {s : Set ℂ} (hs : s.Countable)
    {x y y' : closedBall (0 : ℂ) 1} (hx : (x : ℂ) ∉ s) (hy : (y : ℂ) ∉ s) (hy' : (y' : ℂ) ∉ s)
    (hxy : x ≠ y) (hxy' : x ≠ y') :
    JoinedIn {w : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 |
      (w.1 : ℂ) ∉ s ∧ (w.2 : ℂ) ∉ s ∧ w.1 ≠ w.2} (x, y) (x, y') := by
  have hs' : (s ∪ {(x : ℂ)}).Countable := hs.union (countable_singleton _)
  have hys : (y : ℂ) ∈ closedBall (0 : ℂ) 1 \ (s ∪ {(x : ℂ)}) :=
    ⟨y.2, fun h => h.elim hy fun h => hxy (Subtype.ext h).symm⟩
  have hy's : (y' : ℂ) ∈ closedBall (0 : ℂ) 1 \ (s ∪ {(x : ℂ)}) :=
    ⟨y'.2, fun h => h.elim hy' fun h => hxy' (Subtype.ext h).symm⟩
  obtain ⟨γ, hγ⟩ := joinedIn_closedBall_diff_countable hs' hys hy's
  refine ⟨{ toFun := fun t => (x, ⟨γ t, (hγ t).1⟩)
            continuous_toFun := continuous_const.prodMk (γ.continuous.subtype_mk _)
            source' := by simp
            target' := by simp }, fun t => ?_⟩
  exact ⟨hx, fun h => (hγ t).2 (Or.inl h),
    fun h => (hγ t).2 (Or.inr (congrArg Subtype.val h).symm)⟩

/-- Any two ordered pairs of distinct points of the closed unit disc away from a countable set
`s` are joined by a path of such pairs. -/
theorem joinedIn_closedBall_pairs {s : Set ℂ} (hs : s.Countable)
    {w w' : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1}
    (hw : (w.1 : ℂ) ∉ s ∧ (w.2 : ℂ) ∉ s ∧ w.1 ≠ w.2)
    (hw' : (w'.1 : ℂ) ∉ s ∧ (w'.2 : ℂ) ∉ s ∧ w'.1 ≠ w'.2) :
    JoinedIn {w : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 |
      (w.1 : ℂ) ∉ s ∧ (w.2 : ℂ) ∉ s ∧ w.1 ≠ w.2} w w' := by
  obtain ⟨x, y⟩ := w
  obtain ⟨x', y'⟩ := w'
  -- an auxiliary point of the open disc away from `s`, `y` and `y'`
  have hc : (s ∪ {(y : ℂ), (y' : ℂ)}).Countable := hs.union ((countable_singleton _).insert _)
  obtain ⟨z, hzball, hz⟩ := (hc.dense_compl ℂ).inter_open_nonempty _ isOpen_ball
    ⟨(0 : ℂ), mem_ball_self one_pos⟩
  let x'' : closedBall (0 : ℂ) 1 := ⟨z, ball_subset_closedBall hzball⟩
  have hx''s : (x'' : ℂ) ∉ s := fun h => hz (Or.inl h)
  have hx''y : x'' ≠ y := fun h => hz (Or.inr (Or.inl (congrArg Subtype.val h)))
  have hx''y' : x'' ≠ y' := fun h => hz (Or.inr (Or.inr (congrArg Subtype.val h)))
  exact ((joinedIn_closedBall_pairs_left hs hw.1 hx''s hw.2.1 hw.2.2 hx''y).trans
    (joinedIn_closedBall_pairs_right hs hx''s hw.2.1 hw'.2.1 hx''y hx''y')).trans
    (joinedIn_closedBall_pairs_left hs hx''s hw'.1 hw'.2.1 hx''y' hw'.2.2)

end Complex
