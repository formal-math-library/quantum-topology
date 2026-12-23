/-
Arcs round punctures and the junctions of the strands of a fat map.
-/
import Canon.Lemmas.Surface.FatGraph.CyclicOrder
import Canon.Lemmas.Surface.FatGraph.Pinching

/-!
# Junctions

* `Surface.FatGraph.circleArc`: the path round a puncture by a number of darts.
* `Surface.FatGraph.FatMap.forwardArc_add`: forward arcs add along the cyclic order, as lists.
* `Surface.FatGraph.FatMap.revWalk_junction`: a junction is read backwards as the opposite one.
* `Surface.FatGraph.FatMap.junction_trans`: junctions at one vertex compose up to backtracks.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-! ### Circles of the blown up graph -/

theorem pow_mem_marked {h : H.Dart} (hm : h ∈ H.marked) (n : ℕ) : (H.σ ^ n) h ∈ H.marked :=
  (sameVertex_σ_pow h n).mem_marked.1 hm

theorem blowUp_σ_inl (H : FatGraph) {h : H.Dart} (hm : h ∈ H.marked) :
    H.blowUp.σ (.inl h) = .inr (⟨h, hm⟩, true) :=
  dif_pos hm

theorem blowUp_sameVertex_inl_σ {h : H.Dart} (hm : h ∉ H.marked) :
    H.blowUp.SameVertex (.inl h) (.inl (H.σ h)) := by
  have e : H.blowUp.σ (.inl h) = .inl (H.σ h) := dif_neg hm
  rw [← e]
  exact sameVertex_σ _

theorem blowUp_sameVertex_inl_inr {h : H.Dart} (hm : h ∈ H.marked) :
    H.blowUp.SameVertex (.inl h) (.inr (⟨h, hm⟩, true)) := by
  rw [← H.blowUp_σ_inl hm]
  exact sameVertex_σ _

theorem blowUp_sameVertex_inr_inl (h : {h // h ∈ H.marked}) :
    H.blowUp.SameVertex (.inr (h, false)) (.inl (H.σ h.1)) :=
  sameVertex_σ (G := H.blowUp) (.inr (h, false))

theorem blowUp_sameVertex_inl_pow {h : H.Dart} (hm : h ∉ H.marked) (k : ℕ) :
    H.blowUp.SameVertex (.inl h) (.inl ((H.σ ^ k) h)) := by
  induction k with
  | zero => exact SameVertex.refl _ _
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (blowUp_sameVertex_inl_σ fun hm' =>
      hm ((sameVertex_σ_pow h k).mem_marked.2 hm'))

/-- The darts of a circle of the blown up graph from a dart on by a number of steps; nothing at
an unmarked vertex. -/
def circleArc (H : FatGraph) : ℕ → H.Dart → List H.blowUp.Dart
  | 0, _ => []
  | k + 1, h => if hm : h ∈ H.marked then .inr (⟨h, hm⟩, true) :: H.circleArc k (H.σ h) else []

theorem circleArc_of_notMem {h : H.Dart} (hm : h ∉ H.marked) (k : ℕ) :
    H.circleArc k h = [] := by
  cases k with
  | zero => rfl
  | succ k => exact dif_neg hm

theorem circleArc_add (i j : ℕ) (h : H.Dart) :
    H.circleArc (i + j) h = H.circleArc i h ++ H.circleArc j ((H.σ ^ i) h) := by
  induction i generalizing h with
  | zero => simp [circleArc]
  | succ i ih =>
    by_cases hm : h ∈ H.marked
    · rw [Nat.succ_add, circleArc, circleArc, dif_pos hm, dif_pos hm, ih, pow_succ,
        Equiv.Perm.mul_apply]
      rfl
    · rw [circleArc_of_notMem hm, circleArc_of_notMem hm,
        circleArc_of_notMem fun hm' => hm ((sameVertex_σ_pow h _).mem_marked.2 hm')]
      rfl

theorem isWalk_circleArc (k : ℕ) (h : H.Dart) :
    H.blowUp.IsWalk (.inl h) (H.circleArc k h) (.inl ((H.σ ^ k) h)) := by
  induction k generalizing h with
  | zero => exact isWalk_refl _
  | succ k ih =>
    by_cases hm : h ∈ H.marked
    · rw [circleArc, dif_pos hm, pow_succ, Equiv.Perm.mul_apply]
      exact ⟨blowUp_sameVertex_inl_inr hm,
        (ih (H.σ h)).congr_start (blowUp_sameVertex_inr_inl ⟨h, hm⟩)⟩
    · rw [circleArc_of_notMem hm]
      exact blowUp_sameVertex_inl_pow hm _

theorem range_map_eq_circleArc : ∀ (k : ℕ) (h : H.Dart) (hm : ∀ i, (H.σ ^ i) h ∈ H.marked),
    ((List.range k).map fun i => (.inr (⟨(H.σ ^ i) h, hm i⟩, true) : H.blowUp.Dart)) =
      H.circleArc k h
  | 0, _, _ => rfl
  | k + 1, h, hm => by
    have h0 : h ∈ H.marked := hm 0
    rw [circleArc, dif_pos h0, ← range_map_eq_circleArc k (H.σ h) fun i =>
      pow_mem_marked ((H.σ_mem_marked h).2 h0) i, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    exact congrArg₂ List.cons rfl (List.map_congr_left fun i _ => by
      simp only [Function.comp, Nat.succ_eq_add_one, pow_succ, Equiv.Perm.mul_apply])

namespace FatMap

variable (g : FatMap G H) {x y z m : g.Strands}

theorem forwardArc_eq (x y : g.Strands) :
    g.forwardArc x y = H.circleArc (g.arcLen x y) x.over := by
  unfold forwardArc arcLen
  split_ifs with h h'
  · rfl
  · exact range_map_eq_circleArc _ _ fun i => pow_mem_marked h i
  · rfl
  · rw [circleArc_of_notMem h]

theorem isWalk_forwardArc (h : H.SameVertex x.over y.over) :
    H.blowUp.IsWalk (.inl x.over) (g.forwardArc x y) (.inl y.over) := by
  rw [forwardArc_eq, ← g.pow_arcLen h]
  exact isWalk_circleArc _ _

/-- Forward arcs add along the cyclic order. -/
theorem forwardArc_add (h : CycBtw g.lt x y z) :
    g.forwardArc x y ++ g.forwardArc y z = g.forwardArc x z := by
  rw [forwardArc_eq, forwardArc_eq, forwardArc_eq, ← g.arcLen_add h, circleArc_add,
    g.pow_arcLen (g.sameVertex_over_of_cycBtw h).1]

theorem forwardArc_of_notMem (h : x.over ∉ H.marked) (y : g.Strands) : g.forwardArc x y = [] :=
  dif_neg h

/-! ### The vertices of the subdivided source -/

theorem isMarked_iff_of_sameVertex (h : x.SameVertex y) : x.IsMarked ↔ y.IsMarked :=
  ((g.subdivision_sameVertex x y).2 h).mem_marked

theorem isMarked_first {d : G.Dart} (h : d ∈ G.marked) : (g.first d).IsMarked :=
  ⟨rfl, h⟩

theorem over_of_isMarked (hx : x.IsMarked) : x.over = g.base x.1 := by
  rw [g.eq_first hx.1]
  exact g.over_first x.1

theorem over_mem_marked (hx : x.IsMarked) : x.over ∈ H.marked :=
  g.over_of_isMarked hx ▸ g.base_mem_marked x.1 hx.2

theorem exists_isMarked_over {h : H.Dart} (hm : h ∈ H.marked) :
    ∃ m : g.Strands, m.IsMarked ∧ H.SameVertex m.over h := by
  obtain ⟨d, hd, hv⟩ := g.exists_marked_over h hm
  exact ⟨g.first d, g.isMarked_first hd, by rwa [g.over_first]⟩

/-- Marked strands over one vertex start at one vertex. -/
theorem sameVertex_of_isMarked (hx : x.IsMarked) (hy : y.IsMarked)
    (h : H.SameVertex x.over y.over) : x.SameVertex y := by
  rw [g.over_of_isMarked hx, g.over_of_isMarked hy] at h
  exact .inl ⟨hx.1, hy.1, g.marked_injective _ hx.2 _ hy.2 h⟩

/-! ### Junctions -/

/-- With the marked strands behind, the way between two strands of one vertex is free. -/
theorem isFree_of_cycBtw (hxy : x.SameVertex y) (hx : ¬ x.IsMarked) (hm : m.IsMarked)
    (h : CycBtw g.lt m x y) : g.IsFree x y := by
  intro u hu hbtw
  obtain ⟨hmx, -⟩ := g.sameVertex_over_of_cycBtw h
  obtain ⟨hxu, -⟩ := g.sameVertex_over_of_cycBtw hbtw
  have hum : u.SameVertex m := g.sameVertex_of_isMarked hu hm (hxu.symm.trans hmx.symm)
  exact g.noncrossing x u y m hxy hum (fun e => hx ((g.isMarked_iff_of_sameVertex e).2 hu)) hbtw
    (g.cycBtw_rotate (g.cycBtw_rotate h))

theorem not_isFree_of_cycBtw (hm : m.IsMarked) (h : CycBtw g.lt m x y) : ¬ g.IsFree y x :=
  fun hf => hf m hm (g.cycBtw_rotate (g.cycBtw_rotate h))

/-- The marked strands over the vertex of two strands of one unmarked vertex decide their
order. -/
theorem cycBtw_or_cycBtw_of_isMarked (hxy : x.SameVertex y) (hx : ¬ x.IsMarked) (hne : x ≠ y)
    (hm : m.IsMarked) (hmx : H.SameVertex m.over x.over) :
    CycBtw g.lt m x y ∨ CycBtw g.lt m y x :=
  g.cycBtw_or_cycBtw hmx (hmx.trans (g.sameVertex_over hxy)) (fun e => hx (e ▸ hm))
    (fun e => hx ((g.isMarked_iff_of_sameVertex hxy).2 (e ▸ hm))) hne

theorem junction_self (x : g.Strands) : g.junction x x = [] :=
  if_pos rfl

theorem junction_of_notMem (hxy : x.SameVertex y) (h : x.over ∉ H.marked) :
    g.junction x y = [] := by
  have hy : y.over ∉ H.marked := fun hy => h ((g.sameVertex_over hxy).mem_marked.2 hy)
  unfold junction
  split_ifs <;> simp [g.forwardArc_of_notMem h, g.forwardArc_of_notMem hy]

theorem junction_eq_forwardArc (hxy : x.SameVertex y) (hx : ¬ x.IsMarked) (hm : m.IsMarked)
    (h : CycBtw g.lt m x y) : g.junction x y = g.forwardArc x y := by
  rw [junction, if_neg (g.ne_of_cycBtw h).2.1, if_pos (g.isFree_of_cycBtw hxy hx hm h)]

theorem junction_eq_revWalk_forwardArc (hm : m.IsMarked) (h : CycBtw g.lt m y x) :
    g.junction x y = H.blowUp.revWalk (g.forwardArc y x) := by
  rw [junction, if_neg (g.ne_of_cycBtw h).2.1.symm, if_neg (g.not_isFree_of_cycBtw hm h)]

/-- A junction read backwards is the opposite junction. -/
theorem revWalk_junction (hxy : x.SameVertex y) (hx : ¬ x.IsMarked) :
    H.blowUp.revWalk (g.junction x y) = g.junction y x := by
  rcases eq_or_ne x y with rfl | hne
  · simp [junction_self]
  by_cases hm : x.over ∈ H.marked
  swap
  · rw [g.junction_of_notMem hxy hm, g.junction_of_notMem (strandSameVertex_symm hxy)
      fun hy => hm ((g.sameVertex_over hxy).mem_marked.2 hy)]
    rfl
  obtain ⟨m, hmm, hmv⟩ := g.exists_isMarked_over hm
  have hyx := strandSameVertex_symm hxy
  have hy : ¬ y.IsMarked := fun h => hx ((g.isMarked_iff_of_sameVertex hxy).2 h)
  rcases g.cycBtw_or_cycBtw_of_isMarked hxy hx hne hmm hmv with h | h
  · rw [g.junction_eq_forwardArc hxy hx hmm h, g.junction_eq_revWalk_forwardArc hmm h]
  · rw [g.junction_eq_forwardArc hyx hy hmm h, g.junction_eq_revWalk_forwardArc hmm h,
      revWalk_revWalk]

theorem isWalk_junction (h : H.SameVertex x.over y.over) :
    H.blowUp.IsWalk (.inl x.over) (g.junction x y) (.inl y.over) := by
  unfold junction
  split_ifs with h₁ h₂
  · subst h₁
    exact isWalk_refl _
  · exact g.isWalk_forwardArc h
  · exact (g.isWalk_forwardArc h.symm).revWalk

/-- At a marked vertex of the target a junction is measured from a marked strand. -/
theorem pathEquiv_junction (hxy : x.SameVertex y) (hx : ¬ x.IsMarked) (hm : m.IsMarked)
    (hmx : H.SameVertex m.over x.over) :
    H.blowUp.PathEquiv (g.junction x y)
      (H.blowUp.revWalk (g.forwardArc m x) ++ g.forwardArc m y) := by
  rcases eq_or_ne x y with rfl | hne
  · rw [junction_self]
    exact (pathEquiv_revWalk_self _).symm
  rcases g.cycBtw_or_cycBtw_of_isMarked hxy hx hne hm hmx with h | h
  · rw [g.junction_eq_forwardArc hxy hx hm h, ← g.forwardArc_add h, ← List.append_assoc]
    exact ((pathEquiv_revWalk_self _).append (PathEquiv.refl _)).symm
  · rw [g.junction_eq_revWalk_forwardArc hm h, ← g.forwardArc_add h, revWalk_append,
      List.append_assoc]
    simpa using ((PathEquiv.refl (H.blowUp.revWalk (g.forwardArc y x))).append
      (pathEquiv_revWalk_self (g.forwardArc m y))).symm

/-- Junctions at one unmarked vertex compose up to backtracks. -/
theorem junction_trans (hxy : x.SameVertex y) (hyz : y.SameVertex z) (hx : ¬ x.IsMarked) :
    H.blowUp.PathEquiv (g.junction x y ++ g.junction y z) (g.junction x z) := by
  have hv := g.sameVertex_over hxy
  by_cases hm : x.over ∈ H.marked
  swap
  · rw [g.junction_of_notMem hxy hm, g.junction_of_notMem hyz fun h => hm (hv.mem_marked.2 h),
      g.junction_of_notMem (strandSameVertex_trans hxy hyz) hm]
    rfl
  obtain ⟨m, hmm, hmx⟩ := g.exists_isMarked_over hm
  have hy : ¬ y.IsMarked := fun h => hx ((g.isMarked_iff_of_sameVertex hxy).2 h)
  refine ((g.pathEquiv_junction hxy hx hmm hmx).append
    (g.pathEquiv_junction hyz hy hmm (hmx.trans hv))).trans (PathEquiv.trans ?_
      (g.pathEquiv_junction (strandSameVertex_trans hxy hyz) hx hmm hmx).symm)
  exact pathEquiv_append_revWalk_append _ _ _

end FatMap

end FatGraph

end Surface

end
