/-
A curve running through the triangles of a path of triangles.
-/
import Canon.Lemmas.MarkedSurface.ArcCurve.Returns
import Canon.MarkedSurface.SnakeGraph.Crossing
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# The curve of a path of triangles

Every path of triangles in a triangulated marked surface is met by a curve between marked points:
straight pieces in the triangles, from a corner to the middle of the first side crossed, from
middle to middle of the sides crossed, and from the middle of the last one to a corner.

## Main results

* `MarkedSurface.CrossingPath.exists_passesThrough`: the curve.
-/

open Set Metric Topology Surface Surface.TriangleDisc
open scoped Manifold

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {d : ℕ}

/-- **The straight curve between two points through a path of triangles.**  Given a point of the
closed first face and one of the last, neither the middle of a side, a curve runs through the
triangles from the one to the other, straight in each of them. -/
theorem CrossingPath.exists_passesThrough_between (c : CrossingPath R.triangulation.side d)
    {a b : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1) (hb : b ∈ closedBall (0 : ℂ) 1)
    (ha' : ∀ k, a ≠ sideArc k (1 / 2)) (hb' : ∀ k, b ≠ sideArc k (1 / 2))
    (hab : d = 0 → a ≠ b) :
    ∃ (g : ℝ → S) (t : Fin (d + 2) → ℝ) (h : Fin (d + 1) → ℝ → Fin 3 → ℝ),
      c.PassesThrough g t h ∧
        g 0 = discMap (M := (↑M : Set S)) R.triangulation (c.face 0) a ∧
        g 1 = discMap (M := (↑M : Set S)) R.triangulation (c.face (Fin.last d)) b ∧
        h 0 0 = coord a ∧ h (Fin.last d) 1 = coord b ∧
        (a ∉ range corner → b ∉ range corner → ∀ s ∈ Icc (0 : ℝ) 1, g s ∉ (↑M : Set S)) := by
  have hM : (↑M : Set S).Finite := M.finite_toSet
  have hh0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hmid : ∀ k : Fin 3, sideArc k (1 / 2) ∈ closedBall (0 : ℂ) 1 := fun k =>
    sphere_subset_closedBall (sideArc_mem_sphere k ⟨hh0.le, hh1.le⟩)
  -- the ends of the pieces
  let A : Fin (d + 1) → ℂ := Fin.cases a fun i => sideArc (c.entry i) (1 / 2)
  let B : Fin (d + 1) → ℂ := Fin.lastCases b fun i => sideArc (c.exit i) (1 / 2)
  have hA0 : A 0 = a := rfl
  have hAs : ∀ i, A (Fin.succ i) = sideArc (c.entry i) (1 / 2) := fun i => Fin.cases_succ i
  have hBl : B (Fin.last d) = b := Fin.lastCases_last
  have hBc : ∀ i, B (Fin.castSucc i) = sideArc (c.exit i) (1 / 2) := fun i =>
    Fin.lastCases_castSucc i
  have hA : ∀ j, A j ∈ closedBall (0 : ℂ) 1 :=
    Fin.cases (hA0 ▸ ha) fun i => hAs i ▸ hmid _
  have hB : ∀ j, B j ∈ closedBall (0 : ℂ) 1 :=
    Fin.lastCases (hBl ▸ hb) fun i => hBc i ▸ hmid _
  have hne : ∀ j, A j ≠ B j := by
    intro j
    induction j using Fin.cases with
    | zero =>
      rw [hA0]
      rcases Fin.eq_castSucc_or_eq_last (0 : Fin (d + 1)) with ⟨i, hi⟩ | hi
      · rw [hi, hBc]
        exact ha' _
      · rw [hi, hBl]
        exact hab (by simpa using (congrArg Fin.val hi).symm)
    | succ i =>
      intro e
      rw [hAs] at e
      rcases Fin.eq_castSucc_or_eq_last i.succ with ⟨i', hi'⟩ | hi' <;> rw [hi'] at e
      · rw [hBc] at e
        exact c.entry_ne_exit i i' (by simpa using congrArg Fin.val hi')
          (sideArc_eq_sideArc hh0 hh1 e).1
      · rw [hBl] at e
        exact hb' _ e.symm
  have hlink : ∀ i : Fin d,
      discMap (M := (↑M : Set S)) R.triangulation (c.face i.castSucc) (B i.castSucc) =
        discMap (M := (↑M : Set S)) R.triangulation (c.face i.succ) (A i.succ) := fun i => by
    simp only [hBc, hAs]
    exact (discMap_sideArc_eq_iff hh0 hh1 hh0 hh1).2
      (Or.inr ⟨c.exit_ne_entry i, (c.side_exit i).trans (c.side_entry i).symm, by norm_num⟩)
  -- the straight pieces and their parameters
  let seg : Fin (d + 1) → ℝ → ℂ := fun j x => (1 - x) • A j + x • B j
  have hsb : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, seg j x ∈ closedBall (0 : ℂ) 1 := fun j x hx =>
    convex_closedBall 0 1 (hA j) (hB j) (by linarith [hx.2]) hx.1 (by ring)
  have hball : ∀ j, ∀ x ∈ Ioo (0 : ℝ) 1, seg j x ∈ ball (0 : ℂ) 1 := fun j x hx =>
    combo_mem_ball_of_ne (hA j) (hB j) (hne j) (by linarith [hx.2]) hx.1 (by ring)
  have hN : (0 : ℝ) < d + 1 := by positivity
  let t : Fin (d + 2) → ℝ := fun j => (j : ℕ) / ((d : ℝ) + 1)
  let loc : Fin (d + 1) → ℝ → ℝ := fun j s => ((d : ℝ) + 1) * s - (j : ℕ)
  have hloc : ∀ (j : Fin (d + 1)) (s : ℝ),
      (s ∈ Icc (t j.castSucc) (t j.succ) ↔ loc j s ∈ Icc (0 : ℝ) 1) ∧
        (s ∈ Ioo (t j.castSucc) (t j.succ) ↔ loc j s ∈ Ioo (0 : ℝ) 1) := fun j s => by
    simp only [t, loc, mem_Icc, mem_Ioo, Fin.val_castSucc, Fin.val_succ, Nat.cast_succ,
      div_le_iff₀ hN, le_div_iff₀ hN, div_lt_iff₀ hN, lt_div_iff₀ hN]
    constructor <;> constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  let idx : ℝ → Fin (d + 1) := fun s => ⟨min ⌊((d : ℝ) + 1) * s⌋₊ d, by omega⟩
  let w : Fin (d + 1) → ℝ → S := fun j s =>
    discMap (M := (↑M : Set S)) R.triangulation (c.face j) (seg j (loc j s))
  let g : ℝ → S := fun s => w (idx s) s
  have hgw : ∀ (j : Fin (d + 1)), ∀ s ∈ Icc (t j.castSucc) (t j.succ), g s = w j s := by
    intro j s hs
    obtain ⟨ha, hb⟩ := (hloc j s).1.1 hs
    simp only [loc] at ha hb
    rcases eq_or_lt_of_le hb with hb | hb
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      · have hfl : ⌊((d : ℝ) + 1) * s⌋₊ = (i : ℕ) + 1 := by
          rw [show ((d : ℝ) + 1) * s = (((i : ℕ) + 1 : ℕ) : ℝ) by
            simp only [Fin.val_castSucc] at hb; push_cast; linarith, Nat.floor_natCast]
        have hi : idx s = i.succ := Fin.ext (by simp only [idx, Fin.val_succ]; omega)
        have e1 : loc i.castSucc s = 1 := by simp only [loc]; linarith
        have e0 : loc i.succ s = 0 := by
          simp only [loc, Fin.val_succ, Fin.val_castSucc] at e1 ⊢
          push_cast
          linarith
        simp only [g, hi, w, seg, e1, e0, sub_zero, sub_self, one_smul, zero_smul, add_zero,
          zero_add]
        exact (hlink i).symm
      · have hf : (Fin.last d : ℕ) ≤ ⌊((d : ℝ) + 1) * s⌋₊ := Nat.le_floor (by linarith)
        have : idx s = Fin.last d := Fin.ext (by simp only [idx, Fin.val_last] at hf ⊢; omega)
        simp only [g, this]
    · have hfl : ⌊((d : ℝ) + 1) * s⌋₊ = (j : ℕ) :=
        (Nat.floor_eq_iff ((Nat.cast_nonneg (j : ℕ)).trans (by linarith))).2
          ⟨by linarith, by linarith⟩
      have : idx s = j := Fin.ext (by simp only [idx]; omega)
      simp only [g, this]
  have hcover : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Icc (t (idx s).castSucc) (t (idx s).succ) := by
    intro s hs
    refine (hloc _ _).1.2 ?_
    have h0 : 0 ≤ ((d : ℝ) + 1) * s := mul_nonneg hN.le hs.1
    simp only [loc, idx, mem_Icc]
    refine ⟨sub_nonneg.2 ((Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le h0)), ?_⟩
    rcases le_total ⌊((d : ℝ) + 1) * s⌋₊ d with h | h
    · rw [min_eq_left h]
      linarith [(Nat.lt_floor_add_one (((d : ℝ) + 1) * s)).le]
    · rw [min_eq_right h]
      nlinarith [hs.2]
  have hgc : ContinuousOn g (Icc 0 1) := by
    refine ((locallyFinite_of_finite fun j : Fin (d + 1) =>
      Icc (t j.castSucc) (t j.succ)).continuousOn_iUnion (fun j => isClosed_Icc)
      fun j => ContinuousOn.congr ?_ (hgw j)).mono fun s hs => mem_iUnion.2 ⟨_, hcover s hs⟩
    exact (continuousOn_discMap hM _).comp (by simp only [seg, loc]; fun_prop)
      fun s hs => hsb j _ ((hloc j s).1.1 hs)
  have hts : StrictMono t := fun a b hab => by
    simp only [t]
    exact (div_lt_div_iff_of_pos_right hN).2 (Nat.cast_lt.2 hab)
  refine ⟨g, t, fun j s => coord (seg j (loc j s)),
    ⟨hgc, hts, by simp [t], by simp [t]; exact hN.ne', fun j => ?_, fun j s hs => ?_,
      fun i => ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_coord.comp_continuousOn (by simp only [seg, loc]; fun_prop)
  · have hb := hball j _ ((hloc j s).2.1 hs)
    have hx := coord_mem_idealTriangle (ball_subset_closedBall hb) fun ⟨i, hi⟩ => by
      rw [mem_ball_zero_iff, ← hi, norm_corner] at hb
      exact lt_irrefl _ hb
    refine ⟨hx, forall_coord_pos_iff.2 hb, ?_⟩
    rw [hgw j s (Ioo_subset_Icc_self hs)]
    exact (discMap_eq hx).symm
  · have e1 : loc i.castSucc (t i.castSucc.succ) = 1 := by
      simp only [loc, t, Fin.val_succ, Fin.val_castSucc]
      field_simp
      push_cast
      ring
    have e2 : loc i.succ (t i.succ.castSucc) = 0 := by
      simp only [loc, t, Fin.val_succ, Fin.val_castSucc]
      field_simp
      ring
    have side : ∀ k : Fin 3, CrossingPath.OnSide k (coord (sideArc k (1 / 2))) := fun k => by
      rw [coord_sideArc]
      exact ⟨sideAt_add_two k _, by rw [sideAt_self]; norm_num,
        by rw [sideAt_add_one]; norm_num⟩
    simp only [seg, e1, e2, hBc, hAs, sub_zero, sub_self, one_smul, zero_smul, add_zero,
      zero_add]
    exact ⟨side _, side _⟩
  · rw [hgw 0 0 ((hloc 0 0).1.2 (by simp [loc]))]
    simp [w, seg, loc, hA0]
  · rw [hgw (Fin.last d) 1 ((hloc _ 1).1.2 (by simp [loc]))]
    have e : loc (Fin.last d) 1 = 1 := by simp [loc]
    simp [w, seg, e, hBl]
  · simp [seg, loc, hA0]
  · have e : loc (Fin.last d) 1 = 1 := by simp [loc]
    simp [seg, e, hBl]
  · intro hac hbc s hs
    have hAc : ∀ j, A j ∉ range corner :=
      Fin.cases (hA0 ▸ hac) fun i => hAs i ▸ sideArc_notMem_range_corner _ hh0 hh1
    have hBc' : ∀ j, B j ∉ range corner :=
      Fin.lastCases (hBl ▸ hbc) fun i => hBc i ▸ sideArc_notMem_range_corner _ hh0 hh1
    obtain ⟨j, hj⟩ : ∃ j, s ∈ Icc (t (Fin.castSucc j)) (t j.succ) := ⟨_, hcover s hs⟩
    have hl := (hloc j s).1.1 hj
    have hnc : seg j (loc j s) ∉ range corner := by
      rcases eq_or_lt_of_le hl.1 with e | e
      · simpa [seg, ← e] using hAc j
      rcases eq_or_lt_of_le hl.2 with e' | e'
      · simpa [seg, e'] using hBc' j
      rintro ⟨i, hi⟩
      have hb := hball j _ ⟨e, e'⟩
      rw [mem_ball_zero_iff, ← hi, norm_corner] at hb
      exact lt_irrefl _ hb
    rw [hgw j s hj]
    simp only [w, discMap_eq (coord_mem_idealTriangle (hsb j _ hl) hnc)]
    exact (R.triangulation.faceMap _ _).2

/-- **The curve of a path of triangles.**  Every path of triangles is passed through by a curve
from a marked point to a marked point, so its triangles and crossed arcs are those met in order
by a curve. -/
theorem CrossingPath.exists_passesThrough (c : CrossingPath R.triangulation.side d) :
    ∃ (g : ℝ → S) (t : Fin (d + 2) → ℝ) (h : Fin (d + 1) → ℝ → Fin 3 → ℝ),
      c.PassesThrough g t h ∧ g 0 ∈ M ∧ g 1 ∈ M := by
  have hM : (↑M : Set S).Finite := M.finite_toSet
  have hh0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hcor : ∀ i : Fin 3, corner i ∈ closedBall (0 : ℂ) 1 := fun i =>
    mem_closedBall_zero_iff.2 (norm_corner i).le
  have hne : ∀ i k : Fin 3, corner i ≠ sideArc k (1 / 2) := fun i k e =>
    sideArc_notMem_range_corner _ hh0 hh1 ⟨i, e⟩
  obtain ⟨g, t, h, hp, h0, h1, -, -, -⟩ := c.exists_passesThrough_between (hcor 0) (hcor 1)
    (hne 0) (hne 1) fun _ e => by simpa [coord_corner] using congrFun (congrArg coord e) 0
  refine ⟨g, t, h, hp, ?_, ?_⟩
  · rw [h0, discMap_corner]
    exact cornerPoint_mem _ hM _ _
  · rw [h1, discMap_corner]
    exact cornerPoint_mem _ hM _ _

/-- **The closed curve of a closed path of triangles**, through the middle of its first
triangle. -/
theorem CrossingPath.exists_passesThrough_closed (c : CrossingPath R.triangulation.side d)
    (hd : 0 < d) (hc : c.face 0 = c.face (Fin.last d)) :
    ∃ (g : ℝ → S) (t : Fin (d + 2) → ℝ) (h : Fin (d + 1) → ℝ → Fin 3 → ℝ),
      c.PassesThrough g t h ∧ g 0 = g 1 ∧ h 0 0 = h (Fin.last d) 1 ∧ (∀ i, 0 < h 0 0 i) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, g s ∉ (↑M : Set S) := by
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hne : ∀ k : Fin 3, (0 : ℂ) ≠ sideArc k (1 / 2) := fun k e => by
    have h := sideArc_mem_sphere k (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [← e, mem_sphere_zero_iff_norm, norm_zero] at h
    exact zero_ne_one h
  have hnc : (0 : ℂ) ∉ range corner := fun ⟨i, hi⟩ => by
    have h := norm_corner i
    rw [hi, norm_zero] at h
    exact zero_ne_one h
  obtain ⟨g, t, h, hp, e0, e1, f0, f1, hoff⟩ := c.exists_passesThrough_between h0 h0 hne hne
    fun e => absurd e hd.ne'
  exact ⟨g, t, h, hp, by rw [e0, e1, hc], by rw [f0, f1],
    fun i => f0.symm ▸ forall_coord_pos_iff.2 (mem_ball_self one_pos) i, hoff hnc hnc⟩

end MarkedSurface
