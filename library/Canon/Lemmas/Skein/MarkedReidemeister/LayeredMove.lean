/-
The moves of marked diagrams as changes of layered arcs in a disc.
-/
import Canon.Diagram.MarkedMoves
import Canon.Lemmas.Diagram.MarkedChart
import Canon.Lemmas.Diagram.MoveCrossings

/-!
# The moves of marked diagrams change layered arcs in a disc

Each of the three moves of marked diagrams on a surface, in either direction, is a case of one
situation: two marked diagrams agree outside finitely many open arcs of the circles, the closed
disc of a chart meets both diagrams exactly in the closed arcs, and in both diagrams the arcs are
layered in the same way.  Where two different arcs meet, the arc with the smaller index passes
over, read in the chart; and along an arc which meets itself the branch passed first passes over
at every double point, or passes under at every double point, the same in both diagrams.

This is the form in which the moves are lifted to the total space of an `I`-bundle: the arcs are
given heights in disjoint layers, the heights running monotonically along an arc, and then the
shadows of the arcs can be changed freely inside the disc.  The pattern is that of plane
diagrams (`Diagram.PlaneDiagram.IsLayeredMove.isDiagramOf_iff`).

## Main definitions

* `Diagram.MarkedDiagram.IsLayeredMove D D' e comp lo hi down`: the diagrams `D` and `D'` differ
  on the layered arcs `[lo κ, hi κ]` of the circles `comp κ` in the disc of the chart `e`.

## Main results

* `Diagram.MarkedDiagram.AddsKink.isLayeredMove`, `AddsBigon.isLayeredMove`,
  `IsMove3.exists_isLayeredMove`: the three moves are of this form, with one, two and three
  arcs.
* `Diagram.MarkedDiagram.exists_isLayeredMove_of_isMove`: so is every move, in either direction.
* `Diagram.MarkedDiagram.IsLayeredMove.eventually_eq_or_mem_source`: near every point of the
  circles the two diagrams agree, or both map the point into the domain of the chart.
-/

open scoped Manifold ContDiff Topology

open Set

namespace Diagram

namespace MarkedDiagram

open PlaneDiagram (OnArc InArc)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}
  {D D' : MarkedDiagram J F n} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

/-! ### Arcs without double points -/

/-- Two parameters of an arc without double points that have the same image are equal. -/
theorem eq_of_arcSelfMeet_eq_empty {i : Fin n} {a b u v : ℝ} (h : D.arcSelfMeet i a b = ∅)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : D i u = D i v) : u = v := by
  by_contra hne
  have hmem : (u, v) ∈ D.arcSelfMeet i a b := ⟨hu, hv, hne, huv⟩
  rw [h] at hmem
  exact hmem

/-- An arc without double points is shorter than the circle. -/
theorem lt_add_two_pi_of_arcSelfMeet_eq_empty {i : Fin n} {a b : ℝ}
    (h : D.arcSelfMeet i a b = ∅) : b < a + 2 * Real.pi := by
  by_contra hab
  have hpi := Real.pi_pos
  have h1 := eq_of_arcSelfMeet_eq_empty h (u := a) (v := a + 2 * Real.pi) ⟨le_rfl, by linarith⟩
    ⟨by linarith, not_lt.1 hab⟩ (D.periodic i a).symm
  linarith

/-- Two arcs of which one has no double point and which meet in exactly one point have no common
point of the circles, if the marks make one of them pass over the other where they meet: a
branch does not pass over itself. -/
theorem not_onArc_of_arcMeet_eq_singleton {i j : Fin n} {a b a' b' : ℝ} {x : ℝ × ℝ}
    (hx : D.arcMeet i a b j a' b' = {x}) (ho : D.OverIn e i x.1 j x.2) {l : Fin n} {u : ℝ}
    (h1 : OnArc i a b l u) (h2 : OnArc j a' b' l u) : False := by
  obtain ⟨rfl, k, hk⟩ := h1
  obtain ⟨rfl, k', hk'⟩ := h2
  have hmem : (u + k * (2 * Real.pi), u + k' * (2 * Real.pi)) ∈ D.arcMeet l a b l a' b' :=
    ⟨hk, hk', by rw [(D.periodic l).int_mul k u, (D.periodic l).int_mul k' u]⟩
  rw [hx] at hmem
  have hxe : x = (u + k * (2 * Real.pi), u + k' * (2 * Real.pi)) := (mem_singleton_iff.1 hmem).symm
  refine not_sameParam_of_planeDet_pos ho ⟨rfl, k - k', ?_⟩
  rw [hxe]
  push_cast
  ring

/-! ### Layered arcs in a disc -/

/-- The marked diagrams `D` and `D'` differ on layered arcs in the disc of the chart `e`.
Finitely many arcs of the circles are given: the arc `κ` is the arc `[lo κ, hi κ]`, shorter than
the circle, of the circle `comp κ`, and no point of the circles lies on two of the arcs.  The two
diagrams agree, with their marks, outside the open arcs; the closed disc of the chart `e` meets
both diagrams exactly in the closed arcs; and both diagrams are layered in the same way: where
two different arcs meet, the arc with the smaller index passes over, read in the chart; and where
the arc `κ` meets itself, the branch passed first passes over exactly if `down κ` holds. -/
structure IsLayeredMove (D D' : MarkedDiagram J F n)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) {q : ℕ} (comp : Fin q → Fin n)
    (lo hi : Fin q → ℝ) (down : Fin q → Prop) : Prop where
  /-- The chart is a smooth chart whose image contains the closed unit disc. -/
  isDiscChart : IsDiscChart J e
  /-- Each arc has positive length. -/
  lo_lt_hi : ∀ κ, lo κ < hi κ
  /-- Each arc is shorter than the circle. -/
  hi_lt : ∀ κ, hi κ < lo κ + 2 * Real.pi
  /-- No point of the circles lies on two different arcs. -/
  not_onArc : ∀ κ μ, κ ≠ μ → ∀ j u, OnArc (comp κ) (lo κ) (hi κ) j u →
    ¬ OnArc (comp μ) (lo μ) (hi μ) j u
  /-- Outside the open arcs the two diagrams have the same curves and the same marks. -/
  eq_off : ∀ j u, (∀ κ, ¬ InArc (comp κ) (lo κ) (hi κ) j u) →
    D' j u = D j u ∧ (D'.IsAhead j u ↔ D.IsAhead j u)
  /-- The disc meets the first diagram exactly in the closed arcs. -/
  mem_disc_iff : ∀ j u, D j u ∈ disc e ↔ ∃ κ, OnArc (comp κ) (lo κ) (hi κ) j u
  /-- The disc meets the second diagram exactly in the closed arcs. -/
  mem_disc_iff' : ∀ j u, D' j u ∈ disc e ↔ ∃ κ, OnArc (comp κ) (lo κ) (hi κ) j u
  /-- In the first diagram an arc passes over the arcs with a larger index. -/
  overIn : ∀ κ μ, κ < μ → ∀ u ∈ Icc (lo κ) (hi κ), ∀ v ∈ Icc (lo μ) (hi μ),
    D (comp κ) u = D (comp μ) v → D.OverIn e (comp κ) u (comp μ) v
  /-- In the second diagram an arc passes over the arcs with a larger index. -/
  overIn' : ∀ κ μ, κ < μ → ∀ u ∈ Icc (lo κ) (hi κ), ∀ v ∈ Icc (lo μ) (hi μ),
    D' (comp κ) u = D' (comp μ) v → D'.OverIn e (comp κ) u (comp μ) v
  /-- Where an arc of the first diagram meets itself, the branch passed first passes over
  exactly if the arc runs downwards. -/
  overIn_iff : ∀ κ, ∀ u ∈ Icc (lo κ) (hi κ), ∀ v ∈ Icc (lo κ) (hi κ), u < v →
    D (comp κ) u = D (comp κ) v → (D.OverIn e (comp κ) u (comp κ) v ↔ down κ)
  /-- Where an arc of the second diagram meets itself, the branch passed first passes over
  exactly if the arc runs downwards. -/
  overIn_iff' : ∀ κ, ∀ u ∈ Icc (lo κ) (hi κ), ∀ v ∈ Icc (lo κ) (hi κ), u < v →
    D' (comp κ) u = D' (comp κ) v → (D'.OverIn e (comp κ) u (comp κ) v ↔ down κ)

namespace IsLayeredMove

variable {q : ℕ} {comp : Fin q → Fin n} {lo hi : Fin q → ℝ} {down : Fin q → Prop}

/-- The relation is symmetric in the two diagrams. -/
theorem symm (h : D.IsLayeredMove D' e comp lo hi down) :
    D'.IsLayeredMove D e comp lo hi down where
  isDiscChart := h.isDiscChart
  lo_lt_hi := h.lo_lt_hi
  hi_lt := h.hi_lt
  not_onArc := h.not_onArc
  eq_off j u hu := ⟨(h.eq_off j u hu).1.symm, (h.eq_off j u hu).2.symm⟩
  mem_disc_iff := h.mem_disc_iff'
  mem_disc_iff' := h.mem_disc_iff
  overIn := h.overIn'
  overIn' := h.overIn
  overIn_iff := h.overIn_iff'
  overIn_iff' := h.overIn_iff

/-- The closed disc of a disc chart lies in the domain of the chart. -/
theorem disc_subset_source (h : D.IsLayeredMove D' e comp lo hi down) : disc e ⊆ e.source := by
  rintro _ ⟨v, hv, rfl⟩
  exact e.map_target (h.isDiscChart.2.2 hv)

/-- The arcs of the first diagram lie in the disc. -/
theorem apply_mem_disc (h : D.IsLayeredMove D' e comp lo hi down) (κ : Fin q) {u : ℝ}
    (hu : u ∈ Icc (lo κ) (hi κ)) : D (comp κ) u ∈ disc e :=
  (h.mem_disc_iff _ u).2 ⟨κ, PlaneDiagram.onArc_of_mem hu⟩

/-- The arcs of the second diagram lie in the disc. -/
theorem apply_mem_disc' (h : D.IsLayeredMove D' e comp lo hi down) (κ : Fin q) {u : ℝ}
    (hu : u ∈ Icc (lo κ) (hi κ)) : D' (comp κ) u ∈ disc e :=
  h.symm.apply_mem_disc κ hu

/-- The points of the `j`-th circle which lie on one of the closed arcs form a closed set. -/
theorem isClosed_setOf_onArc [T2Space F] (h : D.IsLayeredMove D' e comp lo hi down) (j : Fin n) :
    IsClosed {u : ℝ | ∃ κ, OnArc (comp κ) (lo κ) (hi κ) j u} := by
  have hcl : IsClosed (disc e) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (e.continuousOn_symm.mono h.isDiscChart.2.2)).isClosed
  have hset : {u : ℝ | ∃ κ, OnArc (comp κ) (lo κ) (hi κ) j u} = D j ⁻¹' disc e := by
    ext u
    exact (h.mem_disc_iff j u).symm
  rw [hset]
  exact hcl.preimage (D.contMDiff j).continuous

/-- Near a point of the circles which lies on none of the closed arcs, the two diagrams have
the same curves. -/
theorem eventually_eq [T2Space F] (h : D.IsLayeredMove D' e comp lo hi down) {j : Fin n} {u : ℝ}
    (hu : ¬ ∃ κ, OnArc (comp κ) (lo κ) (hi κ) j u) : ∀ᶠ u' in 𝓝 u, D' j u' = D j u' := by
  filter_upwards [(h.isClosed_setOf_onArc j).isOpen_compl.mem_nhds hu] with u' hu'
  exact (h.eq_off j u' fun κ hin => hu' ⟨κ, hin.onArc⟩).1

/-- Near every point of the circles the two diagrams have the same curves, or both diagrams map
the point into the domain of the chart. -/
theorem eventually_eq_or_mem_source [T2Space F] (h : D.IsLayeredMove D' e comp lo hi down)
    (j : Fin n) (u : ℝ) :
    (∀ᶠ u' in 𝓝 u, D' j u' = D j u') ∨ (D j u ∈ e.source ∧ D' j u ∈ e.source) := by
  by_cases hu : ∃ κ, OnArc (comp κ) (lo κ) (hi κ) j u
  · exact Or.inr ⟨h.disc_subset_source ((h.mem_disc_iff j u).2 hu),
      h.disc_subset_source ((h.mem_disc_iff' j u).2 hu)⟩
  · exact Or.inl (h.eventually_eq hu)

end IsLayeredMove

/-! ### The first move -/

/-- **Adding a kink changes one layered arc.**  If the marked diagram `D'` is the marked diagram
`D` with a kink added in the disc of the chart `e`, then the two diagrams differ on one layered
arc: the arc runs downwards exactly if, at the vertex of the kink, the branch passed first
passes over the other. -/
theorem AddsKink.isLayeredMove {i : Fin n} {a b s t : ℝ} (h : D.AddsKink D' e i a b s t) :
    D.IsLayeredMove D' e (fun _ : Fin 1 => i) (fun _ => a) (fun _ => b)
      (fun _ => D'.OverIn e i (min s t) i (max s t)) := by
  obtain ⟨he, hoff, hD, hD', hs, hs'⟩ := h
  have hst : (s, t) ∈ D'.arcSelfMeet i a b := by
    rw [hs']
    exact mem_insert _ _
  have hab : a < b := by
    rcases lt_or_gt_of_ne hst.2.2.1 with h1 | h1
    · exact lt_of_le_of_lt hst.1.1 (lt_of_lt_of_le h1 hst.2.1.2)
    · exact lt_of_le_of_lt hst.2.1.1 (lt_of_lt_of_le h1 hst.1.2)
  have hC : ∀ l u, (∃ _ : Fin 1, OnArc i a b l u) ↔ OnArc i a b l u := fun l u =>
    ⟨fun ⟨_, h1⟩ => h1, fun h1 => ⟨0, h1⟩⟩
  refine ⟨he, fun _ => hab, fun _ => lt_add_two_pi_of_arcSelfMeet_eq_empty hs, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro κ μ hne
    exact absurd (Subsingleton.elim κ μ) hne
  · intro l u hu
    exact hoff l u (hu 0)
  · intro l u
    rw [hC]
    exact hD l u
  · intro l u
    rw [hC]
    exact hD' l u
  · intro κ μ hκμ
    exact absurd hκμ (by rw [Subsingleton.elim κ μ]; exact lt_irrefl _)
  · intro κ μ hκμ
    exact absurd hκμ (by rw [Subsingleton.elim κ μ]; exact lt_irrefl _)
  · intro κ u hu v hv huv heq
    exact absurd (eq_of_arcSelfMeet_eq_empty hs hu hv heq) huv.ne
  · intro κ u hu v hv huv heq
    have hmem : (u, v) ∈ D'.arcSelfMeet i a b := ⟨hu, hv, huv.ne, heq⟩
    rw [hs'] at hmem
    rcases hmem with h1 | h1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      rw [min_eq_left huv.le, max_eq_right huv.le]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton_iff.1 h1)
      rw [min_eq_right huv.le, max_eq_left huv.le]

/-! ### The second move -/

/-- **Pushing one strand over another changes two layered arcs.**  If the marked diagram `D'` is
the marked diagram `D` with one strand pushed over another in the disc of the chart `e`, then
the two diagrams differ on two layered arcs, the arc which is pushed over being the upper one. -/
theorem AddsBigon.isLayeredMove {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (h : D.AddsBigon D' e i j a b a' b' p q) :
    D.IsLayeredMove D' e ![i, j] ![a, a'] ![b, b'] (fun _ => True) := by
  obtain ⟨he, hoff, hD, hD', hs1, hs2, hm, hs1', hs2', hm', hpq, ho1, ho2⟩ := h
  have hp : p ∈ D'.arcMeet i a b j a' b' := by
    rw [hm']
    exact mem_insert _ _
  have hq : q ∈ D'.arcMeet i a b j a' b' := by
    rw [hm']
    exact mem_insert_of_mem _ rfl
  have hpq1 : p.1 ≠ q.1 := by
    intro h1
    have h2 : D' j p.2 = D' j q.2 := by rw [← hp.2.2, ← hq.2.2, h1]
    exact hpq (Prod.ext h1 (eq_of_arcSelfMeet_eq_empty hs2' hp.2.1 hq.2.1 h2))
  have hpq2 : p.2 ≠ q.2 := by
    intro h1
    have h2 : D' i p.1 = D' i q.1 := by rw [hp.2.2, hq.2.2, h1]
    exact hpq (Prod.ext (eq_of_arcSelfMeet_eq_empty hs1' hp.1 hq.1 h2) h1)
  have hab : a < b := by
    rcases lt_or_gt_of_ne hpq1 with h1 | h1
    · exact lt_of_le_of_lt hp.1.1 (lt_of_lt_of_le h1 hq.1.2)
    · exact lt_of_le_of_lt hq.1.1 (lt_of_lt_of_le h1 hp.1.2)
  have hab' : a' < b' := by
    rcases lt_or_gt_of_ne hpq2 with h1 | h1
    · exact lt_of_le_of_lt hp.2.1.1 (lt_of_lt_of_le h1 hq.2.1.2)
    · exact lt_of_le_of_lt hq.2.1.1 (lt_of_lt_of_le h1 hp.2.1.2)
  have hC : ∀ l u, (∃ κ : Fin 2, OnArc (![i, j] κ) (![a, a'] κ) (![b, b'] κ) l u) ↔
      (OnArc i a b l u ∨ OnArc j a' b' l u) := by
    intro l u
    rw [Fin.exists_fin_two]
    rfl
  have hdisj : ∀ l u, OnArc i a b l u → ¬ OnArc j a' b' l u := by
    rintro l u ⟨rfl, k, hk⟩ ⟨hlj, k', hk'⟩
    have hmem : (u + k * (2 * Real.pi), u + k' * (2 * Real.pi)) ∈ D.arcMeet l a b j a' b' :=
      ⟨hk, hk', by rw [(D.periodic l).int_mul k u, ← hlj, (D.periodic l).int_mul k' u]⟩
    rw [hm] at hmem
    exact hmem
  refine ⟨he, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]
    exact ⟨hab, hab'⟩
  · rw [Fin.forall_fin_two]
    exact ⟨lt_add_two_pi_of_arcSelfMeet_eq_empty hs1, lt_add_two_pi_of_arcSelfMeet_eq_empty hs2⟩
  · intro κ μ hne l u h1 h2
    fin_cases κ <;> fin_cases μ
    · exact hne rfl
    · exact hdisj l u h1 h2
    · exact hdisj l u h2 h1
    · exact hne rfl
  · intro l u hu
    exact hoff l u (hu 0) (hu 1)
  · intro l u
    rw [hC]
    exact hD l u
  · intro l u
    rw [hC]
    exact hD' l u
  · intro κ μ hκμ u hu v hv huv
    fin_cases κ <;> fin_cases μ
    · exact absurd hκμ (lt_irrefl _)
    · have hmem : (u, v) ∈ D.arcMeet i a b j a' b' := ⟨hu, hv, huv⟩
      rw [hm] at hmem
      exact absurd hmem (notMem_empty _)
    · exact absurd hκμ (by decide)
    · exact absurd hκμ (lt_irrefl _)
  · intro κ μ hκμ u hu v hv huv
    fin_cases κ <;> fin_cases μ
    · exact absurd hκμ (lt_irrefl _)
    · have hmem : (u, v) ∈ D'.arcMeet i a b j a' b' := ⟨hu, hv, huv⟩
      rw [hm'] at hmem
      rcases hmem with h1 | h1
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (u, v) = (p.1, p.2) from h1)
        exact ho1
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (u, v) = (q.1, q.2) from mem_singleton_iff.1 h1)
        exact ho2
    · exact absurd hκμ (by decide)
    · exact absurd hκμ (lt_irrefl _)
  · intro κ u hu v hv huv heq
    fin_cases κ
    · exact absurd (eq_of_arcSelfMeet_eq_empty hs1 hu hv heq) huv.ne
    · exact absurd (eq_of_arcSelfMeet_eq_empty hs2 hu hv heq) huv.ne
  · intro κ u hu v hv huv heq
    fin_cases κ
    · exact absurd (eq_of_arcSelfMeet_eq_empty hs1' hu hv heq) huv.ne
    · exact absurd (eq_of_arcSelfMeet_eq_empty hs2' hu hv heq) huv.ne

/-! ### The third move -/

/-- In a triangle no point of the circles lies on two of the three arcs. -/
theorem IsTriangle.not_onArc {i j k : Fin n} {a b a' b' a'' b'' : ℝ} {x y z : ℝ × ℝ}
    (h : D.IsTriangle e i j k a b a' b' a'' b'' x y z) (l : Fin n) (u : ℝ) :
    (OnArc i a b l u → ¬ OnArc j a' b' l u) ∧ (OnArc i a b l u → ¬ OnArc k a'' b'' l u) ∧
      (OnArc j a' b' l u → ¬ OnArc k a'' b'' l u) := by
  obtain ⟨-, -, -, -, hmx, hmy, hmz, hox, hoy, hoz⟩ := h
  exact ⟨fun h1 h2 => not_onArc_of_arcMeet_eq_singleton hmx hox h1 h2,
    fun h1 h2 => not_onArc_of_arcMeet_eq_singleton hmy hoy h1 h2,
    fun h1 h2 => not_onArc_of_arcMeet_eq_singleton hmz hoz h1 h2⟩

/-- **Moving a strand across a vertex changes three layered arcs.**  If two marked diagrams
differ by a third move, then they differ on three layered arcs in the disc of a chart: the top,
the middle and the bottom arc of the move, in this order. -/
theorem IsMove3.exists_isLayeredMove (h : D.IsMove3 D') :
    ∃ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (comp : Fin 3 → Fin n)
      (lo hi : Fin 3 → ℝ), D.IsLayeredMove D' e comp lo hi (fun _ => True) := by
  obtain ⟨e, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', he, hoff, hT, hT', hf1, hf2,
    hf3⟩ := h
  have hdisj := hT.not_onArc
  obtain ⟨hmeet, hs1, hs2, hs3, hmx, hmy, hmz, hox, hoy, hoz⟩ := hT
  obtain ⟨hmeet', hs1', hs2', hs3', hmx', hmy', hmz', hox', hoy', hoz'⟩ := hT'
  have hx : x ∈ D.arcMeet i a b j a' b' := by
    rw [hmx]
    exact mem_singleton _
  have hy : y ∈ D.arcMeet i a b k a'' b'' := by
    rw [hmy]
    exact mem_singleton _
  have hz : z ∈ D.arcMeet j a' b' k a'' b'' := by
    rw [hmz]
    exact mem_singleton _
  have hlt : ∀ {c d u v : ℝ}, u ∈ Icc c d → v ∈ Icc c d → u ≠ v → c < d := by
    intro c d u v hu hv huv
    rcases lt_or_gt_of_ne huv with h1 | h1
    · exact lt_of_le_of_lt hu.1 (lt_of_lt_of_le h1 hv.2)
    · exact lt_of_le_of_lt hv.1 (lt_of_lt_of_le h1 hu.2)
  have hne : ∀ {u v u' v' : ℝ}, OppositeOrder u v u' v' → u ≠ v := by
    rintro u v u' v' (h1 | h1)
    · exact h1.1.ne
    · exact h1.1.ne'
  have hC : ∀ l u, (∃ κ : Fin 3, OnArc (![i, j, k] κ) (![a, a', a''] κ) (![b, b', b''] κ) l u) ↔
      (OnArc i a b l u ∨ OnArc j a' b' l u ∨ OnArc k a'' b'' l u) := by
    intro l u
    rw [Fin.exists_fin_succ, Fin.exists_fin_two]
    rfl
  refine ⟨e, ![i, j, k], ![a, a', a''], ![b, b', b''], he, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro κ
    fin_cases κ
    · exact hlt hx.1 hy.1 (hne hf1)
    · exact hlt hx.2.1 hz.1 (hne hf2)
    · exact hlt hy.2.1 hz.2.1 (hne hf3)
  · intro κ
    fin_cases κ
    · exact lt_add_two_pi_of_arcSelfMeet_eq_empty hs1
    · exact lt_add_two_pi_of_arcSelfMeet_eq_empty hs2
    · exact lt_add_two_pi_of_arcSelfMeet_eq_empty hs3
  · intro κ μ hκμ l u h1 h2
    fin_cases κ <;> fin_cases μ
    · exact hκμ rfl
    · exact (hdisj l u).1 h1 h2
    · exact (hdisj l u).2.1 h1 h2
    · exact (hdisj l u).1 h2 h1
    · exact hκμ rfl
    · exact (hdisj l u).2.2 h1 h2
    · exact (hdisj l u).2.1 h2 h1
    · exact (hdisj l u).2.2 h2 h1
    · exact hκμ rfl
  · intro l u hu
    exact hoff l u (hu 0) (hu 1) (hu 2)
  · intro l u
    rw [hC]
    exact hmeet l u
  · intro l u
    rw [hC]
    exact hmeet' l u
  · intro κ μ hκμ u hu v hv huv
    fin_cases κ <;> fin_cases μ
    · exact absurd hκμ (lt_irrefl _)
    · have hmem : (u, v) ∈ D.arcMeet i a b j a' b' := ⟨hu, hv, huv⟩
      rw [hmx] at hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (u, v) = (x.1, x.2) from mem_singleton_iff.1 hmem)
      exact hox
    · have hmem : (u, v) ∈ D.arcMeet i a b k a'' b'' := ⟨hu, hv, huv⟩
      rw [hmy] at hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (u, v) = (y.1, y.2) from mem_singleton_iff.1 hmem)
      exact hoy
    · exact absurd hκμ (by decide)
    · exact absurd hκμ (lt_irrefl _)
    · have hmem : (u, v) ∈ D.arcMeet j a' b' k a'' b'' := ⟨hu, hv, huv⟩
      rw [hmz] at hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (u, v) = (z.1, z.2) from mem_singleton_iff.1 hmem)
      exact hoz
    · exact absurd hκμ (by decide)
    · exact absurd hκμ (by decide)
    · exact absurd hκμ (lt_irrefl _)
  · intro κ μ hκμ u hu v hv huv
    fin_cases κ <;> fin_cases μ
    · exact absurd hκμ (lt_irrefl _)
    · have hmem : (u, v) ∈ D'.arcMeet i a b j a' b' := ⟨hu, hv, huv⟩
      rw [hmx'] at hmem
      obtain ⟨rfl, rfl⟩ :=
        Prod.mk.inj (show (u, v) = (x'.1, x'.2) from mem_singleton_iff.1 hmem)
      exact hox'
    · have hmem : (u, v) ∈ D'.arcMeet i a b k a'' b'' := ⟨hu, hv, huv⟩
      rw [hmy'] at hmem
      obtain ⟨rfl, rfl⟩ :=
        Prod.mk.inj (show (u, v) = (y'.1, y'.2) from mem_singleton_iff.1 hmem)
      exact hoy'
    · exact absurd hκμ (by decide)
    · exact absurd hκμ (lt_irrefl _)
    · have hmem : (u, v) ∈ D'.arcMeet j a' b' k a'' b'' := ⟨hu, hv, huv⟩
      rw [hmz'] at hmem
      obtain ⟨rfl, rfl⟩ :=
        Prod.mk.inj (show (u, v) = (z'.1, z'.2) from mem_singleton_iff.1 hmem)
      exact hoz'
    · exact absurd hκμ (by decide)
    · exact absurd hκμ (by decide)
    · exact absurd hκμ (lt_irrefl _)
  · intro κ u hu v hv huv heq
    fin_cases κ
    · exact absurd (eq_of_arcSelfMeet_eq_empty hs1 hu hv heq) huv.ne
    · exact absurd (eq_of_arcSelfMeet_eq_empty hs2 hu hv heq) huv.ne
    · exact absurd (eq_of_arcSelfMeet_eq_empty hs3 hu hv heq) huv.ne
  · intro κ u hu v hv huv heq
    fin_cases κ
    · exact absurd (eq_of_arcSelfMeet_eq_empty hs1' hu hv heq) huv.ne
    · exact absurd (eq_of_arcSelfMeet_eq_empty hs2' hu hv heq) huv.ne
    · exact absurd (eq_of_arcSelfMeet_eq_empty hs3' hu hv heq) huv.ne

/-! ### All moves -/

/-- **Every move changes layered arcs in a disc.**  If two marked diagrams differ by a move
`R̄₁`, `R̄₂` or `R̄₃`, in either direction, then they differ on at most three layered arcs in the
disc of a chart. -/
theorem exists_isLayeredMove_of_isMove (h : D.IsMove1 D' ∨ D.IsMove2 D' ∨ D.IsMove3 D') :
    ∃ (q : ℕ) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (comp : Fin q → Fin n)
      (lo hi : Fin q → ℝ) (down : Fin q → Prop), D.IsLayeredMove D' e comp lo hi down := by
  rcases h with (⟨e, i, a, b, s, t, h⟩ | ⟨e, i, a, b, s, t, h⟩) |
    (⟨e, i, j, a, b, a', b', p, q, h⟩ | ⟨e, i, j, a, b, a', b', p, q, h⟩) | h
  · exact ⟨1, e, _, _, _, _, h.isLayeredMove⟩
  · exact ⟨1, e, _, _, _, _, h.isLayeredMove.symm⟩
  · exact ⟨2, e, _, _, _, _, h.isLayeredMove⟩
  · exact ⟨2, e, _, _, _, _, h.isLayeredMove.symm⟩
  · obtain ⟨e, comp, lo, hi, h⟩ := h.exists_isLayeredMove
    exact ⟨3, e, comp, lo, hi, _, h⟩

end MarkedDiagram

end Diagram
