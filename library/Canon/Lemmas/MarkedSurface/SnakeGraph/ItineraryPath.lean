/-
The curve of an itinerary without returning pieces runs along a path of triangles.
-/
import Canon.Lemmas.MarkedSurface.ArcCurve.Returns
import Canon.Lemmas.Surface.TriangulationOfSides
import Canon.MarkedSurface.SnakeGraph.Crossing

/-!
# The path of an itinerary

An itinerary without returning pieces enters and leaves each triangle by different sides, so its
triangles and sides form a path of triangles, and its curve, suitably parametrised, runs along
this path.

## Main results

* `MarkedSurface.Itinerary.exists_follows`: the path.
-/

open Set Metric Topology Surface Surface.TriangleDisc
open scoped Manifold

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T}

/-- **The path of an itinerary without returning pieces.**  A representative of the arc runs
along it, and its triangles and sides are those of the itinerary. -/
theorem Itinerary.exists_follows {γ : Arc (𝓡∂ 2) M}
    (Q : Itinerary (M := (↑M : Set S)) R.triangulation) (hrep : γ.IsRepresentative Q.carrier)
    (hn : Q.n ≠ 0) (hret : ∀ j ≤ Q.n, ¬ Q.Returns j) :
    ∃ c : CrossingPath R.triangulation.side Q.n, c.Follows γ := by
  have hM : (↑M : Set S).Finite := M.finite_toSet
  set n := Q.n
  have hlink : ∀ j : Fin n, ∃ k l : Fin 3, ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      (Q.face j, k) ≠ (Q.face (j + 1), l) ∧
      R.triangulation.side (Q.face j) k = R.triangulation.side (Q.face (j + 1)) l ∧
      Q.finish j = sideArc k u ∧ Q.start (j + 1) = sideArc l (1 - u) := fun j =>
    Q.exists_link j j.2
  choose k l u u0 u1 hne hsame hfin hsta using hlink
  have hlab : ∀ j : Fin n, ∃ i, R.triangulation.side (Q.face j) (k j) = Sum.inl i := by
    intro j
    rcases h : R.triangulation.side (Q.face j) (k j) with i | b
    · exact ⟨i, rfl⟩
    · obtain ⟨p, -, hp⟩ := (R.isBoundaryEdge_iff (Sum.inr b)).2 rfl
      exact absurd ((hp (_, _) h).trans (hp (_, _) ((hsame j).symm.trans h)).symm) (hne j)
  choose lab hlab' using hlab
  let c : CrossingPath R.triangulation.side n :=
    { exists_triangulation := R.triangulation.exists_side_eq
      face := fun j => Q.face j
      exit := k
      entry := l
      label := lab
      side_exit := hlab'
      side_entry := fun j => by
        show R.triangulation.side (Q.face (j.succ : Fin (n + 1))) (l j) = _
        rw [Fin.val_succ, ← hsame j]
        exact hlab' j
      exit_ne_entry := fun j => by simpa using hne j
      entry_ne_exit := fun j j' hj e => hret j' (le_of_lt j'.2) ⟨l j,
        ⟨1 - u j, ⟨by linarith [u1 j], by linarith [u0 j]⟩, by rw [← hsta j, hj]⟩,
        ⟨u j', ⟨(u0 j').le, (u1 j').le⟩, by rw [hfin j', e]⟩⟩ }
  have hpiece : ∀ j : Fin (n + 1), ∃ β : ℝ → ℂ, ContinuousOn β (Icc 0 1) ∧ InjOn β (Icc 0 1) ∧
      β '' Icc 0 1 = Q.arc j ∧ β 0 = Q.start j ∧ β 1 = Q.finish j := fun j =>
    Q.isArc j (Nat.le_of_lt_succ j.2)
  choose β hβc hβi hβim hβ0 hβ1 using hpiece
  have hcb : ∀ j : Fin (n + 1), ∀ x ∈ Icc (0 : ℝ) 1, β j x ∈ closedBall (0 : ℂ) 1 :=
    fun j x hx => Q.arc_subset_closedBall (Nat.le_of_lt_succ j.2)
      (hβim j ▸ mem_image_of_mem (β j) hx)
  have hball : ∀ j : Fin (n + 1), ∀ x ∈ Ioo (0 : ℝ) 1, β j x ∈ ball (0 : ℂ) 1 := fun j x hx => by
    rcases Q.subset_disc j (Nat.le_of_lt_succ j.2)
      (hβim j ▸ mem_image_of_mem (β j) (Ioo_subset_Icc_self hx)) with h | h | h
    · exact h
    · exact absurd (hβi j (Ioo_subset_Icc_self hx) (left_mem_Icc.2 zero_le_one)
        (h.trans (hβ0 j).symm)) hx.1.ne'
    · exact absurd (hβi j (Ioo_subset_Icc_self hx) (right_mem_Icc.2 zero_le_one)
        (h.trans (hβ1 j).symm)) hx.2.ne
  -- the parameters
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  let t : Fin (n + 2) → ℝ := fun j => (j : ℕ) / N
  let loc : Fin (n + 1) → ℝ → ℝ := fun j s => N * s - (j : ℕ)
  have hcast : ∀ j : Fin (n + 1), t j.castSucc = (j : ℕ) / N ∧ t j.succ = ((j : ℕ) + 1) / N :=
    fun j => ⟨rfl, by simp [t]⟩
  have hloc : ∀ (j : Fin (n + 1)) (s : ℝ),
      s ∈ Icc (t j.castSucc) (t j.succ) ↔ loc j s ∈ Icc (0 : ℝ) 1 := fun j s => by
    rw [(hcast j).1, (hcast j).2, mem_Icc, mem_Icc, div_le_iff₀ hN, le_div_iff₀ hN]
    constructor <;> rintro ⟨a, b⟩ <;> simp only [loc] at * <;> constructor <;> linarith
  have hloc' : ∀ (j : Fin (n + 1)) (s : ℝ),
      s ∈ Ioo (t j.castSucc) (t j.succ) ↔ loc j s ∈ Ioo (0 : ℝ) 1 := fun j s => by
    rw [(hcast j).1, (hcast j).2, mem_Ioo, mem_Ioo, div_lt_iff₀ hN, lt_div_iff₀ hN]
    constructor <;> rintro ⟨a, b⟩ <;> simp only [loc] at * <;> constructor <;> linarith
  let idx : ℝ → Fin (n + 1) := fun s => ⟨min ⌊N * s⌋₊ n, by omega⟩
  let w : Fin (n + 1) → ℝ → S := fun j s =>
    discMap (M := (↑M : Set S)) R.triangulation (Q.face j) (β j (loc j s))
  let g : ℝ → S := fun s => w (idx s) s
  have hgw : ∀ (j : Fin (n + 1)), ∀ s ∈ Icc (t j.castSucc) (t j.succ), g s = w j s := by
    intro j s hs
    obtain ⟨ha, hb⟩ := (hloc j s).1 hs
    simp only [loc] at ha hb
    have hf : (j : ℕ) ≤ ⌊N * s⌋₊ := Nat.le_floor (by linarith)
    rcases eq_or_lt_of_le hb with hb | hb
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ j.2) with hjn | hjn
      · have : idx s = j := Fin.ext (by simp only [idx]; omega)
        simp only [g, this]
      · have hfl : ⌊N * s⌋₊ = (j : ℕ) + 1 := by
          rw [show N * s = (((j : ℕ) + 1 : ℕ) : ℝ) by push_cast; linarith, Nat.floor_natCast]
        have hi : idx s = ⟨(j : ℕ) + 1, by omega⟩ := Fin.ext (by simp only [idx]; omega)
        have e1 : loc j s = 1 := by simp only [loc]; linarith
        have e0 : loc ⟨(j : ℕ) + 1, by omega⟩ s = 0 := by simp only [loc]; push_cast; linarith
        simp only [g, hi, w, e1, e0, hβ0, hβ1]
        exact Q.discMap_start_succ hjn
    · have hfl : ⌊N * s⌋₊ = (j : ℕ) :=
        (Nat.floor_eq_iff ((Nat.cast_nonneg (j : ℕ)).trans (by linarith))).2
          ⟨by linarith, by linarith⟩
      have : idx s = j := Fin.ext (by simp only [idx]; omega)
      simp only [g, this]
  have hcover : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Icc (t (idx s).castSucc) (t (idx s).succ) := by
    intro s hs
    refine (hloc _ _).2 ?_
    have h0 : 0 ≤ N * s := mul_nonneg hN.le hs.1
    constructor
    · simp only [loc, idx, sub_nonneg]
      exact (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le h0)
    · simp only [loc, idx]
      rcases le_total ⌊N * s⌋₊ n with h | h
      · rw [min_eq_left h]
        linarith [(Nat.lt_floor_add_one (N * s)).le]
      · rw [min_eq_right h]
        have : N * s ≤ N := mul_le_of_le_one_right hN.le hs.2
        linarith
  have hwc : ∀ j : Fin (n + 1), ContinuousOn (w j) (Icc (t j.castSucc) (t j.succ)) := fun j =>
    ((continuousOn_discMap hM _).comp (hβc j) (hcb j)).comp
      (by simp only [loc]; fun_prop) fun s hs => (hloc j s).1 hs
  have hgc : ContinuousOn g (Icc 0 1) := by
    refine ((locallyFinite_of_finite fun j : Fin (n + 1) =>
      Icc (t j.castSucc) (t j.succ)).continuousOn_iUnion (fun j => isClosed_Icc)
      fun j => (hwc j).congr (hgw j)).mono fun s hs => ?_
    exact mem_iUnion.2 ⟨_, hcover s hs⟩
  -- where the points of the curve are
  have hcor : ∀ {j : Fin (n + 1)} {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 → z ∉ range corner →
      discMap (M := (↑M : Set S)) R.triangulation (Q.face j) z ∉ (↑M : Set S) :=
    fun hz hzc hm => hzc ((discMap_mem_iff hM hz).1 hm)
  have hclass : ∀ s ∈ Icc (0 : ℝ) 1,
      (∃ j : Fin (n + 1), loc j s ∈ Ioo (0 : ℝ) 1 ∧ g s = w j s) ∨
      (∃ j : Fin n, loc j.castSucc s = 1 ∧
        g s = discMap (M := (↑M : Set S)) R.triangulation (Q.face j) (Q.finish j)) ∨
      (s = 0 ∨ s = 1) ∧ g s ∈ M := by
    intro s hs
    set j := idx s
    have hj := hcover s hs
    have hgs := hgw j s hj
    obtain ⟨ha, hb⟩ := (hloc j s).1 hj
    rcases eq_or_lt_of_le ha with ha' | ha'
    · have hz : w j s = discMap (M := (↑M : Set S)) R.triangulation (Q.face j) (Q.start j) := by
        simp only [w, ← ha', hβ0]
      rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj0
      · refine Or.inr (Or.inr ⟨Or.inl ?_, ?_⟩)
        · simp only [loc, hj0, Nat.cast_zero, sub_zero] at ha'
          exact (mul_eq_zero.1 ha'.symm).resolve_left hN.ne'
        · rw [hgs, hz, hj0]
          obtain ⟨i, hi⟩ := Q.start_mem
          rw [← hi, discMap_corner]
          exact cornerPoint_mem _ hM _ _
      · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
        have hin : i < n := by omega
        refine Or.inr (Or.inl ⟨⟨i, hin⟩, ?_, ?_⟩)
        · simp only [loc] at ha' ⊢
          rw [hi] at ha'
          simp only [Fin.val_castSucc]
          push_cast at ha'
          linarith
        · rw [hgs, hz, hi]
          exact Q.discMap_start_succ hin
    rcases eq_or_lt_of_le hb with hb' | hb'
    · have hz : w j s = discMap (M := (↑M : Set S)) R.triangulation (Q.face j) (Q.finish j) := by
        simp only [w, hb', hβ1]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ j.2) with hjn | hjn
      · refine Or.inr (Or.inr ⟨Or.inr ?_, ?_⟩)
        · simp only [loc, hjn] at hb'
          exact mul_left_cancel₀ hN.ne' (by simp only [N, mul_one] at *; linarith)
        · rw [hgs, hz, hjn]
          obtain ⟨i, hi⟩ := Q.finish_mem
          rw [← hi, discMap_corner]
          exact cornerPoint_mem _ hM _ _
      · exact Or.inr (Or.inl ⟨⟨j, hjn⟩, hb', hgs.trans hz⟩)
    · exact Or.inl ⟨j, ⟨ha', hb'⟩, hgs⟩
  have hwM : ∀ {j : Fin (n + 1)} {s : ℝ}, loc j s ∈ Ioo (0 : ℝ) 1 → w j s ∉ M := fun {j s} hs =>
    hcor (ball_subset_closedBall (hball j _ hs)) fun ⟨i, hi⟩ => by
      have := mem_ball_zero_iff.1 (hball j _ hs)
      rw [← hi, norm_corner] at this
      exact lt_irrefl _ this
  have hxM : ∀ j : Fin n,
      discMap (M := (↑M : Set S)) R.triangulation (Q.face j) (Q.finish j) ∉ M := fun j =>
    hcor (j := j.castSucc) (mem_closedBall_zero_iff.2 (Q.norm_finish (le_of_lt j.2)).le)
      (Q.finish_mem_sphere_diff j.2).2
  have hsphere : ∀ {j : Fin (n + 1)} {x : ℝ} (i : Fin n), x ∈ Ioo (0 : ℝ) 1 →
      discMap (M := (↑M : Set S)) R.triangulation (Q.face j) (β j x) ≠
        discMap (M := (↑M : Set S)) R.triangulation (Q.face i) (Q.finish i) := by
    intro j x i hx e
    obtain ⟨-, e'⟩ := eq_of_discMap_eq_of_mem_ball hM (hball j x hx)
      (mem_closedBall_zero_iff.2 (Q.norm_finish (le_of_lt i.2)).le) e
    have := mem_ball_zero_iff.1 (hball j x hx)
    rw [e', Q.norm_finish (le_of_lt i.2)] at this
    exact lt_irrefl _ this
  have hlocinj : ∀ j : Fin (n + 1), Function.Injective (loc j) := fun j a b e => by
    simp only [loc, sub_left_inj] at e
    exact mul_left_cancel₀ hN.ne' e
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, g s = g s' →
      s = s' ∨ (s = 0 ∨ s = 1) ∧ (s' = 0 ∨ s' = 1) := by
    intro s hs s' hs' e
    rcases hclass s hs with ⟨j, hj, hg⟩ | ⟨j, hj, hg⟩ | ⟨hj, hg⟩ <;>
      rcases hclass s' hs' with ⟨j', hj', hg'⟩ | ⟨j', hj', hg'⟩ | ⟨hj', hg'⟩
    · left
      have e' : w j s = w j' s' := hg.symm.trans (e.trans hg')
      obtain ⟨hf, hz⟩ := eq_of_discMap_eq_of_mem_ball hM (hball j _ hj)
        (ball_subset_closedBall (hball j' _ hj')) e'
      obtain rfl : j = j' := by
        by_contra hjj
        have h1 := Q.inter_subset j (Nat.le_of_lt_succ j.2) j' (Nat.le_of_lt_succ j'.2)
          (fun h => hjj (Fin.ext h)) hf
          ⟨hβim j ▸ mem_image_of_mem (β j) (Ioo_subset_Icc_self hj),
            hz ▸ hβim j' ▸ mem_image_of_mem (β j') (Ioo_subset_Icc_self hj')⟩
        have := mem_ball_zero_iff.1 (hball j _ hj)
        rw [mem_sphere_zero_iff_norm.1 h1] at this
        exact lt_irrefl _ this
      exact hlocinj j (hβi j (Ioo_subset_Icc_self hj) (Ioo_subset_Icc_self hj') hz)
    · exact absurd (hg.symm.trans (e.trans hg')) (hsphere j' hj)
    · exact absurd (hg ▸ e ▸ hg') (hwM hj)
    · exact absurd (hg'.symm.trans (e.symm.trans hg)) (hsphere j hj')
    · left
      obtain rfl : j = j' :=
        Fin.ext (Q.crossing_injective j j.2 j' j'.2 (hg.symm.trans (e.trans hg')))
      exact hlocinj _ (hj.trans hj'.symm)
    · exact absurd (hg ▸ e ▸ hg') (hxM j)
    · exact absurd (hg' ▸ e.symm ▸ hg) (hwM hj')
    · exact absurd (hg' ▸ e.symm ▸ hg) (hxM j')
    · exact Or.inr ⟨hj, hj'⟩
  have hts : StrictMono t := fun a b hab => by
    simp only [t]
    exact (div_lt_div_iff_of_pos_right hN).2 (Nat.cast_lt.2 hab)
  have h0 : g 0 ∈ M := by
    rcases hclass 0 (left_mem_Icc.2 zero_le_one) with ⟨j, hj, -⟩ | ⟨j, hj, -⟩ | ⟨-, h⟩
    · simp only [loc, mul_zero, zero_sub, mem_Ioo, neg_pos] at hj
      linarith [hj.1, Nat.cast_nonneg (α := ℝ) (j : ℕ)]
    · simp only [loc, mul_zero, zero_sub, Fin.val_castSucc] at hj
      linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
    · exact h
  have h1 : g 1 ∈ M := by
    rcases hclass 1 (right_mem_Icc.2 zero_le_one) with ⟨j, hj, -⟩ | ⟨j, hj, -⟩ | ⟨-, h⟩
    · simp only [loc, mul_one, mem_Ioo, N] at hj
      have : ((j : ℕ) : ℝ) ≤ n := Nat.cast_le.2 (Nat.le_of_lt_succ j.2)
      linarith [hj.2]
    · simp only [loc, mul_one, N, Fin.val_castSucc] at hj
      have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
      linarith
    · exact h
  have hcar : g '' Icc 0 1 = Q.carrier := by
    ext x
    simp only [Itinerary.carrier, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨idx s, Nat.le_of_lt_succ (idx s).2, β (idx s) (loc (idx s) s),
        hβim (idx s) ▸ mem_image_of_mem _ ((hloc _ _).1 (hcover s hs)), rfl⟩
    · rintro ⟨i, hi, z, hz, rfl⟩
      obtain ⟨j, rfl⟩ : ∃ j : Fin (n + 1), (j : ℕ) = i := ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
      rw [← hβim] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have e : loc j (((j : ℕ) + x) / N) = x := by
        simp only [loc]
        field_simp
        ring
      have hmem := (hloc j _).2 (by rwa [e])
      refine ⟨((j : ℕ) + x) / N, ⟨div_nonneg (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) (j : ℕ)])
        hN.le, (div_le_one hN).2 ?_⟩, by rw [hgw j _ hmem]; simp only [w, e]⟩
      have : ((j : ℕ) : ℝ) ≤ n := Nat.cast_le.2 (Nat.le_of_lt_succ j.2)
      simp only [N]
      linarith [hx.2]
  refine ⟨c, g, t, fun j s => coord (β j (loc j s)),
    ⟨hgc, hts, by simp [t], by simp [t, N]; exact hN.ne', fun j => ?_, fun j s hs => ?_,
      fun j => ?_⟩, hcar ▸ hrep, ?_, ?_, h0, h1⟩
  · exact continuous_coord.comp_continuousOn
      ((hβc j).comp (by simp only [loc]; fun_prop) fun s hs => (hloc j s).1 hs)
  · have hb := hball j _ ((hloc' j s).1 hs)
    have hx := coord_mem_idealTriangle (ball_subset_closedBall hb) fun ⟨i, hi⟩ => by
      rw [mem_ball_zero_iff, ← hi, norm_corner] at hb
      exact lt_irrefl _ hb
    refine ⟨hx, forall_coord_pos_iff.2 hb, ?_⟩
    rw [hgw j s (Ioo_subset_Icc_self hs)]
    exact (discMap_eq hx).symm
  · have e1 : loc j.castSucc (t j.castSucc.succ) = 1 := by
      simp only [loc, t, Fin.val_succ, Fin.val_castSucc]
      field_simp
      push_cast
      ring
    have e2 : loc j.succ (t j.succ.castSucc) = 0 := by
      simp only [loc, t, Fin.val_succ, Fin.val_castSucc]
      field_simp
      ring
    have side : ∀ (a : Fin 3) (v : ℝ), 0 < v → v < 1 →
        CrossingPath.OnSide a (coord (sideArc a v)) := fun a v hv0 hv1 => by
      rw [coord_sideArc]
      exact ⟨sideAt_add_two a v, by rw [sideAt_self]; linarith, by rw [sideAt_add_one]; exact hv0⟩
    simp only [e1, e2, hβ0, hβ1, Fin.val_castSucc, Fin.val_succ]
    rw [hfin j, hsta j]
    exact ⟨side _ _ (u0 j) (u1 j), side _ _ (by linarith [u1 j]) (by linarith [u0 j])⟩
  · intro s hs s' hs' e
    rcases hinj s (Ico_subset_Icc_self hs) s' (Ico_subset_Icc_self hs') e with h | ⟨h, h'⟩
    · exact h
    · rw [h.resolve_right hs.2.ne, h'.resolve_right hs'.2.ne]
  · intro s hs s' hs' e
    rcases hinj s (Ioc_subset_Icc_self hs) s' (Ioc_subset_Icc_self hs') e with h | ⟨h, h'⟩
    · exact h
    · rw [h.resolve_left hs.1.ne', h'.resolve_left hs'.1.ne']

end MarkedSurface
