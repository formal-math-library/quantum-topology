/-
The cycle of wedges around an edge.
-/
import Canon.Lemmas.SpineCalculus.StrictAngle
import Canon.Lemmas.ThreeDIndex.EdgeLift
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The wedges around an edge

The wedges met by winding around an edge in one of the two directions form a cycle of
`nextWedgePerm`, and this cycle meets each incidence of the edge with a tetrahedron once.

## Main results

* `SpineCalculus.image_incidence_wedgeCycle`: the cycle meets all incidences of the edge.
* `SpineCalculus.sum_cycle_eq`: the sum along a cycle of wedges is the sum over the edge.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (h : T.IsOrientedIdeal)

/-- The type of the edge of a wedge. -/
def wedgeType (w : T.Wedge) : Fin 3 :=
  (leadingEdge w.2.1).parameterIndex

/-- The edge of the triangulation at a wedge. -/
def edgeAtWedge (w : T.Wedge) : T.Edge :=
  T.edge w.1 (leadingEdge w.2.1)

/-- The edge at a wedge joins its first two vertices. -/
theorem edgeAtWedge_eq_joinEdge (w : T.Wedge) :
    edgeAtWedge w = T.joinEdge w.1 (w.2.1 0) (w.2.1 1) := by
  refine congrArg (T.edge w.1) ?_
  have h : ∀ π : Equiv.Perm (Fin 4), leadingEdge π = TetEdge.join (π 0) (π 1) := by decide +kernel
  exact h _

/-- The next wedge is at the same edge. -/
theorem edgeAtWedge_nextWedge (w : T.Wedge) : edgeAtWedge (nextWedge h w) = edgeAtWedge w := by
  rw [edgeAtWedge_eq_joinEdge, edgeAtWedge_eq_joinEdge]
  simp only [nextWedge, Equiv.Perm.mul_apply,
    show Equiv.swap (2 : Fin 4) 3 0 = 0 by decide, show Equiv.swap (2 : Fin 4) 3 1 = 1 by decide]
  exact T.joinEdge_neighbourSide (w.2.1.injective.ne (by decide)) (w.2.1.injective.ne (by decide))
    (w.2.1.injective.ne (by decide))

/-- All wedges of a cycle are at the same edge. -/
theorem edgeAtWedge_eq_of_sameCycle {w w' : T.Wedge} (hw : (nextWedgePerm h).SameCycle w w') :
    edgeAtWedge w' = edgeAtWedge w := by
  obtain ⟨n, rfl⟩ := hw.exists_nat_pow_eq
  clear hw
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
    exact edgeAtWedge_nextWedge h _

open Classical in
/-- The wedges of a cycle. -/
def wedgeCycle (w : T.Wedge) : Finset T.Wedge :=
  univ.filter fun w' => (nextWedgePerm h).SameCycle w w'

/-- The number of wedges in a cycle, the period of a wedge. -/
def wedgePeriod (w : T.Wedge) : ℕ :=
  Function.minimalPeriod (nextWedgePerm h) w

/-- The period of a wedge is positive. -/
theorem wedgePeriod_pos (w : T.Wedge) : 0 < wedgePeriod h w :=
  Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos (nextWedgePerm h))
    (by rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
        rfl)

/-- A wedge returns after its period. -/
theorem pow_wedgePeriod (w : T.Wedge) : (nextWedgePerm h ^ wedgePeriod h w) w = w := by
  rw [Equiv.Perm.coe_pow]
  exact Function.isPeriodicPt_minimalPeriod _ w

/-- The powers below the period are different. -/
theorem injOn_pow_wedgePeriod (w : T.Wedge) :
    Set.InjOn (fun i => (nextWedgePerm h ^ i) w) (Set.Iio (wedgePeriod h w)) := by
  simp only [Equiv.Perm.coe_pow]
  exact Function.iterate_injOn_Iio_minimalPeriod

/-- The wedges of a cycle are the powers below the period. -/
theorem wedgeCycle_eq_image [DecidableEq T.Wedge] (w : T.Wedge) :
    wedgeCycle h w = (range (wedgePeriod h w)).image fun i => (nextWedgePerm h ^ i) w := by
  ext w'
  simp only [wedgeCycle, mem_filter, mem_univ, true_and, mem_image, mem_range]
  constructor
  · intro hw
    obtain ⟨n, rfl⟩ := hw.exists_nat_pow_eq
    refine ⟨n % wedgePeriod h w, Nat.mod_lt _ (wedgePeriod_pos h w), ?_⟩
    simp only [Equiv.Perm.coe_pow, wedgePeriod]
    exact Function.iterate_mod_minimalPeriod_eq
  · rintro ⟨i, -, rfl⟩
    exact ⟨(i : ℤ), by rw [zpow_natCast]⟩

/-- A sum along a cycle is the sum along the powers below the period. -/
theorem sum_wedgeCycle {R : Type*} [AddCommMonoid R] (g : T.Wedge → R) (w : T.Wedge) :
    ∑ w' ∈ wedgeCycle h w, g w' = ∑ i ∈ range (wedgePeriod h w), g ((nextWedgePerm h ^ i) w) := by
  classical
  rw [wedgeCycle_eq_image, sum_image]
  intro i hi j hj hij
  exact injOn_pow_wedgePeriod h w (mem_range.1 hi) (mem_range.1 hj) hij

/-- The cycle of a wedge does not meet an incidence twice. -/
theorem incidence_injOn_wedgeCycle (w : T.Wedge) :
    Set.InjOn (fun w' : T.Wedge => (w'.1, leadingEdge w'.2.1)) (wedgeCycle h w) := by
  intro a ha b hb he
  simp only [Prod.mk.injEq] at he
  simp only [mem_coe, wedgeCycle, mem_filter, mem_univ, true_and] at ha hb
  have key : ∀ π π' : Equiv.Perm (Fin 4), Equiv.Perm.sign π = 1 → Equiv.Perm.sign π' = 1 →
      leadingEdge π = leadingEdge π' → π' = π ∨ π' = π * (Equiv.swap 0 1 * Equiv.swap 2 3) := by
    decide +kernel
  rcases key _ _ a.2.2 b.2.2 he.2 with hh | hh
  · exact Prod.ext he.1 (Subtype.ext hh.symm)
  · have hb' : b = Wedge.reverse T a := Prod.ext he.1.symm (Subtype.ext hh)
    exact absurd (ha.symm.trans hb)
      (hb' ▸ not_sameCycle_reverse h a)

open Classical in
/-- The incidences met along the cycle of a wedge are those of its edge. -/
theorem image_incidence_wedgeCycle (w : T.Wedge) :
    (wedgeCycle h w).image (fun w' => (w'.1, leadingEdge w'.2.1)) =
      univ.filter fun p : T.Tet × TetEdge => T.edge p.1 p.2 = edgeAtWedge w := by
  ext p
  rw [mem_image, mem_filter]
  refine ⟨?_, ?_⟩
  · rintro ⟨w', hw', rfl⟩
    exact ⟨mem_univ _, edgeAtWedge_eq_of_sameCycle h (mem_filter.1 hw').2⟩
  rintro ⟨-, hp⟩
  obtain ⟨a, c, hac, hs⟩ := card_eq_two.1 p.2.2
  obtain ⟨s, hs'⟩ := (Wedge.corner_bijective T).2 ⟨(p.1, a, c), hac⟩
  have h1 : s.1 = p.1 := congrArg (fun x : T.Corner => x.1.1) hs'
  have h2 : s.2.1 0 = a := congrArg (fun x : T.Corner => x.1.2.1) hs'
  have h3 : s.2.1 1 = c := congrArg (fun x : T.Corner => x.1.2.2) hs'
  have hlead : (s.1, leadingEdge s.2.1) = p :=
    Prod.ext h1 (Subtype.ext (by simp [leadingEdge, h2, h3, hs]))
  have hrev : leadingEdge (Wedge.reverse T s).2.1 = leadingEdge s.2.1 := by
    have : ∀ π : Equiv.Perm (Fin 4),
        leadingEdge (π * (Equiv.swap 0 1 * Equiv.swap 2 3)) = leadingEdge π := by decide +kernel
    exact this _
  have he : CuspVertex.edge T (T.vertexAt (Wedge.corner T w)) =
      CuspVertex.edge T (T.vertexAt (Wedge.corner T s)) := by
    show edgeAtWedge w = edgeAtWedge s
    rw [← hp]
    exact (congrArg (fun q : T.Tet × TetEdge => T.edge q.1 q.2) hlead).symm
  rcases CuspVertex.eq_or_opposite he with e | e
  · exact ⟨s, mem_filter.2 ⟨mem_univ _, sameCycle_of_vertexAt_eq h e.symm⟩, hlead⟩
  · refine ⟨Wedge.reverse T s, mem_filter.2 ⟨mem_univ _, sameCycle_of_vertexAt_eq h ?_⟩,
      Eq.trans (congrArg (Prod.mk s.1) hrev) hlead⟩
    have hopp : ∀ v : T.CuspVertex, CuspVertex.opposite T (CuspVertex.opposite T v) = v := by
      rintro ⟨x⟩
      rfl
    rw [← hopp (T.vertexAt (Wedge.corner T w)), ← e]
    refine congrArg T.vertexAt (Subtype.ext ?_)
    simp [Wedge.corner, Wedge.reverse, Equiv.Perm.mul_apply]
    decide

open Classical in
/-- Along the cycle of a wedge every edge of a tetrahedron in the edge class is met once. -/
theorem sum_cycle_eq {R : Type*} [CommSemiring R] (α : T.Tet → Fin 3 → R) (w : T.Wedge) :
    ∑ w' ∈ wedgeCycle h w, α w'.1 (wedgeType w') =
      ∑ t, ∑ j, (T.edgeCount (edgeAtWedge w) t j : R) * α t j := by
  rw [sum_edgeCount_mul, ← image_incidence_wedgeCycle h w,
    sum_image (incidence_injOn_wedgeCycle h w)]
  rfl

end SpineCalculus
