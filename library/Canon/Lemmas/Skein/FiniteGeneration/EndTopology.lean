/-
Plane topology of a neighbourhood of a puncture: the curve that cuts off the puncture.
-/
import Canon.Lemmas.Jordan.InnermostCurve

/-!
# The curve that cuts off a puncture

Let `A` be a closed subset of the plane that misses the origin and contains every point far from
the origin, whose frontier is a union of pairwise disjoint Jordan curves along which `A` is
two-sided.  Think of the plane as a chart of a surface around a puncture at the origin, and of
`A` as the part of a sublevel set `f ≤ c` of a proper function, at a regular value `c`, seen in
the chart.  The complement of `A` may be complicated: the component `O` of the origin may surround
islands of `A`, and `A` may contain lakes.  This file shows that there is nevertheless exactly
one of the curves that cuts the puncture off from infinity in the simplest way.

Let `Jordan.farSide A` be the unbounded complementary component of the closure of `O`.  Its
frontier is *one* of the given curves, `σ`; the far side is the outside of `σ`, the origin lies
inside `σ`, and along `σ` the inside of `σ` is the complement of `A`
(`Jordan.IsEndRegion.exists_frontier_farSide_eq`).  So the complement of the inside of `σ` is a
closed set with one boundary curve which agrees with `A` near that curve: islands and lakes have
disappeared.  For two such sets `A ⊆ A'` with disjoint frontiers the curve of `A'` lies inside
the curve of `A` (`Jordan.IsEndRegion.frontier_farSide_subset_inside`).

## Main definitions and statements

* `Jordan.farSide A`: the unbounded complementary component of the closure of the component of
  the origin in the complement of `A`.
* `Jordan.IsEndRegion A J`: the hypotheses on `A` and the curves `J i` listed above.
* `Jordan.IsEndRegion.exists_frontier_farSide_eq`: the frontier of the far side is one of the
  curves.
* `Jordan.farSide_mono`: the far side grows with `A`.
* `Jordan.IsEndRegion.frontier_farSide_subset_inside`: the curves are nested.

This file contains lemmas only; the two definitions are auxiliary notions for them.
-/

open Set Metric

namespace Jordan

/-- The far side of the origin with respect to a closed set `A` of the plane that misses the
origin: the unbounded component of the complement of the closure of the connected component of
the origin in the complement of `A`. -/
def farSide (A : Set ℂ) : Set ℂ := outside (closure (connectedComponentIn Aᶜ 0))

/-- The closed set `A` of the plane is a neighbourhood of infinity with boundary curves `J i`,
off the origin: `A` is closed, misses the origin and has bounded complement; its frontier is the
union of the pairwise disjoint Jordan curves `J i`; every point of the frontier is a limit of
interior points of `A` and has an open neighbourhood `N` in which the complement of `A` and the
interior of `A` are both connected. -/
structure IsEndRegion {ι : Type*} (A : Set ℂ) (J : ι → Set ℂ) : Prop where
  /-- The set is closed. -/
  isClosed : IsClosed A
  /-- The set misses the origin. -/
  zero_notMem : (0 : ℂ) ∉ A
  /-- The set contains all points far from the origin. -/
  isBounded_compl : Bornology.IsBounded Aᶜ
  /-- The boundary curves are Jordan curves. -/
  isJordanCurve : ∀ i, IsJordanCurve (J i)
  /-- The boundary curves are pairwise disjoint. -/
  pairwise_disjoint : Pairwise (Function.onFun Disjoint J)
  /-- The frontier is the union of the boundary curves. -/
  frontier_eq : frontier A = ⋃ i, J i
  /-- Frontier points are limits of interior points. -/
  frontier_subset : frontier A ⊆ closure (interior A)
  /-- The set is two-sided along its frontier. -/
  exists_nhds : ∀ x ∈ frontier A, ∃ N : Set ℂ, IsOpen N ∧ x ∈ N ∧ IsPreconnected (N \ A) ∧
    IsPreconnected (N ∩ interior A)

variable {A A' : Set ℂ}

/-- The closure of the component of the origin in a bounded set is compact. -/
theorem isCompact_closure_connectedComponentIn_zero (hb : Bornology.IsBounded Aᶜ) :
    IsCompact (closure (connectedComponentIn Aᶜ (0 : ℂ))) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (hb.subset (connectedComponentIn_subset _ _)).closure

/-- The far side is open. -/
theorem isOpen_farSide (A : Set ℂ) : IsOpen (farSide A) := isOpen_outside isClosed_closure

/-- The far side is connected. -/
theorem isPreconnected_farSide (hb : Bornology.IsBounded Aᶜ) : IsPreconnected (farSide A) :=
  isPreconnected_outside (isCompact_closure_connectedComponentIn_zero hb)

/-- The far side does not meet the closure of the component of the origin. -/
theorem disjoint_farSide_closure (A : Set ℂ) :
    Disjoint (farSide A) (closure (connectedComponentIn Aᶜ (0 : ℂ))) :=
  disjoint_outside _

/-- The frontier of the component of the origin in the complement of a closed set lies in the
frontier of the set. -/
theorem frontier_connectedComponentIn_subset (hA : IsClosed A) (a : ℂ) :
    frontier (connectedComponentIn Aᶜ a) ⊆ frontier A := by
  intro y hy
  have hO : IsOpen (connectedComponentIn Aᶜ a) := hA.isOpen_compl.connectedComponentIn
  rw [hO.frontier_eq] at hy
  have hyA : y ∈ A := by
    by_contra hyA
    have hyO : IsOpen (connectedComponentIn Aᶜ y) := hA.isOpen_compl.connectedComponentIn
    obtain ⟨z, hzy, hza⟩ := mem_closure_iff.1 hy.1 _ hyO (mem_connectedComponentIn hyA)
    have h1 : connectedComponentIn Aᶜ y = connectedComponentIn Aᶜ z := connectedComponentIn_eq hzy
    have h2 : connectedComponentIn Aᶜ a = connectedComponentIn Aᶜ z := connectedComponentIn_eq hza
    exact hy.2 (h2 ▸ h1 ▸ mem_connectedComponentIn hyA)
  rw [frontier_eq_closure_inter_closure]
  exact ⟨subset_closure hyA, closure_mono (connectedComponentIn_subset _ _) hy.1⟩

/-- The frontier of the far side lies in the frontier of the set. -/
theorem frontier_farSide_subset (hA : IsClosed A) (hb : Bornology.IsBounded Aᶜ) :
    frontier (farSide A) ⊆ frontier A := by
  intro y hy
  have hB := isCompact_closure_connectedComponentIn_zero hb
  have hyB : y ∈ closure (connectedComponentIn Aᶜ (0 : ℂ)) := frontier_outside_subset hB hy
  have hO : IsOpen (connectedComponentIn Aᶜ (0 : ℂ)) := hA.isOpen_compl.connectedComponentIn
  refine frontier_connectedComponentIn_subset hA 0 ?_
  rw [hO.frontier_eq]
  refine ⟨hyB, fun hyO => ?_⟩
  obtain ⟨z, hzO, hzΩ⟩ := mem_closure_iff.1 hy.1 _ hO hyO
  exact (disjoint_farSide_closure A).le_bot ⟨hzΩ, subset_closure hzO⟩

/-- The far side grows with the set. -/
theorem farSide_mono (hb : Bornology.IsBounded Aᶜ) (hb' : Bornology.IsBounded A'ᶜ)
    (h : A ⊆ A') : farSide A ⊆ farSide A' := by
  have hsub : closure (connectedComponentIn A'ᶜ (0 : ℂ)) ⊆
      closure (connectedComponentIn Aᶜ (0 : ℂ)) :=
    closure_mono (connectedComponentIn_mono 0 (compl_subset_compl.2 h))
  have hB := isCompact_closure_connectedComponentIn_zero hb
  have hB' := isCompact_closure_connectedComponentIn_zero hb'
  obtain ⟨R, hR⟩ := hB.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨a, ha⟩ := nonempty_compl_closedBall (0 : ℂ) R
  exact subset_outside_of_isPreconnected (isPreconnected_farSide hb)
    ((disjoint_farSide_closure A).mono_right hsub)
    (compl_closedBall_subset_outside hR ha)
    (compl_closedBall_subset_outside (hsub.trans hR) ha)

namespace IsEndRegion

variable {ι : Type*} {J : ι → Set ℂ}

/-- Along the frontier of the far side, the complement of `A` belongs to the component of the
origin, the interior of `A` to the far side, and the frontier of `A` to the frontier of the far
side. -/
theorem exists_nhds_of_mem_frontier_farSide (h : IsEndRegion A J) {x : ℂ}
    (hx : x ∈ frontier (farSide A)) :
    ∃ N : Set ℂ, IsOpen N ∧ x ∈ N ∧ N \ A ⊆ connectedComponentIn Aᶜ 0 ∧
      N ∩ interior A ⊆ farSide A ∧ N ∩ frontier A ⊆ frontier (farSide A) := by
  have hB := isCompact_closure_connectedComponentIn_zero h.isBounded_compl
  have hxA : x ∈ frontier A := frontier_farSide_subset h.isClosed h.isBounded_compl hx
  obtain ⟨N, hN, hxN, hpos, hneg⟩ := h.exists_nhds x hxA
  have hxB : x ∈ closure (connectedComponentIn Aᶜ (0 : ℂ)) := frontier_outside_subset hB hx
  -- the complement of `A` in `N` lies in the component of the origin
  have h1 : N \ A ⊆ connectedComponentIn Aᶜ 0 := by
    obtain ⟨z, hzN, hzO⟩ := mem_closure_iff.1 hxB N hN hxN
    have hzA : z ∉ A := connectedComponentIn_subset _ _ hzO
    rw [connectedComponentIn_eq hzO]
    exact hpos.subset_connectedComponentIn ⟨hzN, hzA⟩ fun y hy => hy.2
  -- the frontier of `A` in `N` lies in the closure of that component
  have h2 : N ∩ frontier A ⊆ closure (connectedComponentIn Aᶜ (0 : ℂ)) := by
    intro y hy
    have hyc : y ∈ closure A ∩ closure Aᶜ := by
      rw [← frontier_eq_closure_inter_closure]
      exact hy.2
    have hy' : y ∈ N ∩ closure Aᶜ := ⟨hy.1, hyc.2⟩
    exact closure_mono (fun z hz => h1 ⟨hz.1, hz.2⟩) (hN.inter_closure hy')
  -- the far side in `N` lies in the interior of `A`
  have h3 : N ∩ farSide A ⊆ N ∩ interior A := by
    intro z hz
    have hzB : z ∉ closure (connectedComponentIn Aᶜ (0 : ℂ)) := fun hzB =>
      (disjoint_farSide_closure A).le_bot ⟨hz.2, hzB⟩
    have hzA : z ∈ A := by
      by_contra hzA
      exact hzB (subset_closure (h1 ⟨hz.1, hzA⟩))
    refine ⟨hz.1, ?_⟩
    by_contra hzi
    exact hzB (h2 ⟨hz.1, ⟨subset_closure hzA, hzi⟩⟩)
  -- the interior of `A` in `N` lies in the far side
  have hdisj : Disjoint (N ∩ interior A) (closure (connectedComponentIn Aᶜ (0 : ℂ))) := by
    refine (Disjoint.closure_right ?_ isOpen_interior).mono_left inter_subset_right
    exact disjoint_left.2 fun z hz hzO => connectedComponentIn_subset _ _ hzO (interior_subset hz)
  have h4 : N ∩ interior A ⊆ farSide A := by
    obtain ⟨z, hzN, hzΩ⟩ := mem_closure_iff.1 hx.1 N hN hxN
    exact subset_outside_of_isPreconnected hneg hdisj (h3 ⟨hzN, hzΩ⟩) hzΩ
  refine ⟨N, hN, hxN, h1, h4, fun y hy => ?_⟩
  rw [(isOpen_farSide A).frontier_eq]
  refine ⟨?_, fun hyΩ => (disjoint_farSide_closure A).le_bot ⟨hyΩ, h2 hy⟩⟩
  have hy' : y ∈ N ∩ closure (interior A) := ⟨hy.1, h.frontier_subset hy.2⟩
  exact closure_mono h4 (hN.inter_closure hy')

/-- A boundary curve that meets the frontier of the far side lies in it. -/
theorem subset_frontier_farSide (h : IsEndRegion A J) {i : ι} {x : ℂ} (hxJ : x ∈ J i)
    (hx : x ∈ frontier (farSide A)) : J i ⊆ frontier (farSide A) := by
  choose! N hN hxN _ _ hfr using fun y (hy : y ∈ frontier (farSide A)) =>
    h.exists_nhds_of_mem_frontier_farSide hy
  by_contra hcon
  obtain ⟨y, hyJ, hy⟩ := not_subset.1 hcon
  have hJA : J i ⊆ frontier A := h.frontier_eq ▸ subset_iUnion J i
  obtain ⟨z, hzJ, hzU, hzV⟩ := (h.isJordanCurve i).isPreconnected
    (⋃ y ∈ frontier (farSide A), N y) (frontier (farSide A))ᶜ
    (isOpen_biUnion fun y hy => hN y hy) isClosed_frontier.isOpen_compl
    (fun z _ => by
      by_cases hz : z ∈ frontier (farSide A)
      · exact Or.inl (mem_biUnion hz (hxN z hz))
      · exact Or.inr hz)
    ⟨x, hxJ, mem_biUnion hx (hxN x hx)⟩ ⟨y, hyJ, hy⟩
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hzU
  exact hzV (hfr w hw ⟨hzw, hJA hzJ⟩)

/-- The far side lies outside every boundary curve in its frontier, and the component of the
origin lies inside. -/
theorem farSide_subset_outside (h : IsEndRegion A J) {i : ι}
    (hi : J i ⊆ frontier (farSide A)) :
    farSide A ⊆ outside (J i) ∧ connectedComponentIn Aᶜ 0 ⊆ inside (J i) := by
  have hB := isCompact_closure_connectedComponentIn_zero h.isBounded_compl
  have hJ := h.isJordanCurve i
  have hJA : J i ⊆ frontier A := h.frontier_eq ▸ subset_iUnion J i
  have hΩJ : Disjoint (farSide A) (J i) :=
    disjoint_left.2 fun z hzΩ hzJ => by
      have := hi hzJ
      rw [(isOpen_farSide A).frontier_eq] at this
      exact this.2 hzΩ
  -- the far side is unbounded and does not meet the curve
  have hout : farSide A ⊆ outside (J i) := by
    obtain ⟨a, ha⟩ := outside_nonempty hB
    have hsub : farSide A ⊆ connectedComponentIn (J i)ᶜ a :=
      (isPreconnected_farSide h.isBounded_compl).subset_connectedComponentIn ha
        fun z hz hzJ => hΩJ.le_bot ⟨hz, hzJ⟩
    have haJ : a ∈ outside (J i) :=
      ⟨fun haJ => hΩJ.le_bot ⟨ha, haJ⟩, fun hbd => not_isBounded_outside hB (hbd.subset hsub)⟩
    exact subset_outside_of_isPreconnected (isPreconnected_farSide h.isBounded_compl) hΩJ ha haJ
  refine ⟨hout, ?_⟩
  have hOJ : Disjoint (connectedComponentIn Aᶜ (0 : ℂ)) (J i) :=
    disjoint_left.2 fun z hzO hzJ =>
      connectedComponentIn_subset _ _ hzO (frontier_subset_iff_isClosed.2 h.isClosed (hJA hzJ))
  have h0O : (0 : ℂ) ∈ connectedComponentIn Aᶜ (0 : ℂ) := mem_connectedComponentIn h.zero_notMem
  rcases mem_inside_or_mem_outside (fun h0 => hOJ.le_bot ⟨h0O, h0⟩ : (0 : ℂ) ∉ J i) with h0 | h0
  · exact subset_inside_of_isPreconnected isPreconnected_connectedComponentIn hOJ h0O h0
  · exfalso
    have hOout : connectedComponentIn Aᶜ (0 : ℂ) ⊆ outside (J i) :=
      subset_outside_of_isPreconnected isPreconnected_connectedComponentIn hOJ h0O h0
    obtain ⟨x, hx⟩ := hJ.nonempty
    obtain ⟨N, hN, hxN, h1, h4, hfr⟩ := h.exists_nhds_of_mem_frontier_farSide (hi hx)
    have hxin : x ∈ closure (inside (J i)) := by
      rw [hJ.closure_inside]
      exact Or.inr hx
    obtain ⟨z, hzN, hzin⟩ := mem_closure_iff.1 hxin N hN hxN
    have hzout : z ∈ outside (J i) ∪ J i := by
      by_cases hzA : z ∈ A
      · by_cases hzi : z ∈ interior A
        · exact Or.inl (hout (h4 ⟨hzN, hzi⟩))
        · have hzfr : z ∈ frontier (farSide A) := hfr ⟨hzN, ⟨subset_closure hzA, hzi⟩⟩
          rw [← hJ.closure_outside]
          exact closure_mono hout hzfr.1
      · exact Or.inl (hOout (h1 ⟨hzN, hzA⟩))
    rcases hzout with hz | hz
    · exact (disjoint_inside_outside (J i)).le_bot ⟨hzin, hz⟩
    · exact (disjoint_inside (J i)).le_bot ⟨hzin, hz⟩

/-- **The curve that cuts off the puncture.**  For a neighbourhood `A` of infinity with boundary
curves `J i`, off the origin, the frontier of the far side is exactly one of the curves, `J i`.
The far side is the outside of `J i`; the origin, and the whole component of the origin in the
complement of `A`, lie inside `J i`; and every point of `J i` has a neighbourhood `N` in which
the inside of `J i` is the complement of `A`. -/
theorem exists_frontier_farSide_eq (h : IsEndRegion A J) :
    ∃ i, frontier (farSide A) = J i ∧ farSide A = outside (J i) ∧
      connectedComponentIn Aᶜ 0 ⊆ inside (J i) ∧ (0 : ℂ) ∈ inside (J i) ∧
      ∀ x ∈ J i, ∃ N : Set ℂ, IsOpen N ∧ x ∈ N ∧ N ∩ inside (J i) = N \ A := by
  have hB := isCompact_closure_connectedComponentIn_zero h.isBounded_compl
  have h0O : (0 : ℂ) ∈ connectedComponentIn Aᶜ (0 : ℂ) := mem_connectedComponentIn h.zero_notMem
  -- the frontier of the far side is not empty
  have hne : (frontier (farSide A)).Nonempty := by
    rw [nonempty_frontier_iff]
    exact ⟨outside_nonempty hB, fun huniv =>
      (disjoint_farSide_closure A).le_bot ⟨huniv ▸ mem_univ (0 : ℂ), subset_closure h0O⟩⟩
  obtain ⟨x, hx⟩ := hne
  have hxA : x ∈ frontier A := frontier_farSide_subset h.isClosed h.isBounded_compl hx
  rw [h.frontier_eq] at hxA
  obtain ⟨i, hxi⟩ := mem_iUnion.1 hxA
  have hi : J i ⊆ frontier (farSide A) := h.subset_frontier_farSide hxi hx
  obtain ⟨hout, hin⟩ := h.farSide_subset_outside hi
  have hJ := h.isJordanCurve i
  -- no other curve lies in the frontier of the far side
  have hfr : frontier (farSide A) = J i := by
    refine Subset.antisymm (fun y hy => ?_) hi
    have hyA : y ∈ frontier A := frontier_farSide_subset h.isClosed h.isBounded_compl hy
    rw [h.frontier_eq] at hyA
    obtain ⟨j, hyj⟩ := mem_iUnion.1 hyA
    by_cases hij : j = i
    · exact hij ▸ hyj
    exfalso
    have hj : J j ⊆ frontier (farSide A) := h.subset_frontier_farSide hyj hy
    obtain ⟨houtj, hinj⟩ := h.farSide_subset_outside hj
    have hdisj : Disjoint (J j) (J i) := h.pairwise_disjoint hij
    have h1 : J j ⊆ outside (J i) := fun z hz => by
      have hz' : z ∈ closure (outside (J i)) := closure_mono hout (hj hz).1
      rw [hJ.closure_outside] at hz'
      exact hz'.resolve_right fun hzi => hdisj.le_bot ⟨hz, hzi⟩
    have h2 : J i ⊆ outside (J j) := fun z hz => by
      have hz' : z ∈ closure (outside (J j)) := closure_mono houtj (hi hz).1
      rw [(h.isJordanCurve j).closure_outside] at hz'
      exact hz'.resolve_right fun hzj => hdisj.le_bot ⟨hzj, hz⟩
    have h3 : cell (J j) ⊆ outside (J i) := (h.isJordanCurve j).cell_subset_outside h1 h2
    exact (disjoint_inside_outside (J i)).le_bot
      ⟨hin h0O, h3 (inside_subset_cell _ (hinj h0O))⟩
  -- the far side is the whole outside
  have hΩ : farSide A = outside (J i) := by
    refine Subset.antisymm hout ?_
    obtain ⟨a, ha⟩ := outside_nonempty hB
    have hdisj : Disjoint (outside (J i)) (closure (connectedComponentIn Aᶜ (0 : ℂ))) := by
      have hcl : closure (connectedComponentIn Aᶜ (0 : ℂ)) ⊆ inside (J i) ∪ J i := by
        rw [← hJ.closure_inside]
        exact closure_mono hin
      refine disjoint_left.2 fun z hzo hzc => ?_
      rcases hcl hzc with hz | hz
      · exact (disjoint_inside_outside (J i)).le_bot ⟨hz, hzo⟩
      · exact (disjoint_outside (J i)).le_bot ⟨hzo, hz⟩
    exact subset_outside_of_isPreconnected hJ.isConnected_outside.isPreconnected hdisj
      (hout ha) ha
  refine ⟨i, hfr, hΩ, hin, hin h0O, fun x hx => ?_⟩
  obtain ⟨N, hN, hxN, h1, h4, hfrN⟩ := h.exists_nhds_of_mem_frontier_farSide (hi hx)
  refine ⟨N, hN, hxN, Subset.antisymm (fun z hz => ⟨hz.1, fun hzA => ?_⟩)
    fun z hz => ⟨hz.1, hin (h1 hz)⟩⟩
  by_cases hzi : z ∈ interior A
  · exact (disjoint_inside_outside (J i)).le_bot ⟨hz.2, hΩ ▸ h4 ⟨hz.1, hzi⟩⟩
  · have hzJ : z ∈ J i := hfr ▸ hfrN ⟨hz.1, ⟨subset_closure hzA, hzi⟩⟩
    exact (disjoint_inside (J i)).le_bot ⟨hz.2, hzJ⟩

/-- **The curves are nested.**  Let `A ⊆ A'` be two neighbourhoods of infinity with boundary
curves, off the origin, whose frontiers are disjoint.  Then the curve cutting off the puncture
for `A'`, the frontier of its far side, lies inside the one for `A`. -/
theorem frontier_farSide_subset_inside {ι' : Type*} {J' : ι' → Set ℂ} (h : IsEndRegion A J)
    (h' : IsEndRegion A' J') (hAA' : A ⊆ A') (hdisj : Disjoint (frontier A) (frontier A')) :
    frontier (farSide A') ⊆ inside (frontier (farSide A)) := by
  obtain ⟨i, hfr, hΩ, -, -, -⟩ := h.exists_frontier_farSide_eq
  have hmono := farSide_mono h.isBounded_compl h'.isBounded_compl hAA'
  intro z hz
  have hzJ : z ∉ J i := fun hzJ => hdisj.le_bot
    ⟨frontier_farSide_subset h.isClosed h.isBounded_compl (hfr ▸ hzJ),
      frontier_farSide_subset h'.isClosed h'.isBounded_compl hz⟩
  rw [hfr]
  rcases mem_inside_or_mem_outside hzJ with hzin | hzout
  · exact hzin
  · exfalso
    rw [(isOpen_farSide A').frontier_eq] at hz
    exact hz.2 (hmono (hΩ ▸ hzout))

end IsEndRegion

end Jordan
