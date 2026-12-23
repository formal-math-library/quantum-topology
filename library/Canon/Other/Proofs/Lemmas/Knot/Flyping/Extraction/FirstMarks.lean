import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.CellsRefine
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.ChainTimes
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.GermTarget
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.MarkNodes
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.MovedGerms
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.ScheduleChanges
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.SourceEdges

/-!
# The marks of the carried strip in the cells of the target

A strip along the routes of a layout follows the carried angle of a schedule on each component:
its spokes point up or down with the sine of the angle and, next to a level time, to the left or
right of the route with the cosine. Moved a little it then meets the cells at the level times in
rays and elsewhere only in the link: on the first edge of a component in as many endpoints as the
degree of its schedule, letters between, and on each other edge in one letter.

## Main definitions

* `Canon.UnorientedDiagram.Layout.IsValid.IsScheduled`: nodes and spokes that follow schedules.
* `Canon.UnorientedDiagram.Layout.IsValid.firstEnds`: the numbers of endpoints on the edges.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.sum_firstEnds`
* `Canon.UnorientedDiagram.Layout.IsValid.IsScheduled.eventually_nonempty_trace`
-/

noncomputable section

namespace Canon.Flyping.GermSchedule

open Real Set Filter
open scoped Topology

variable (S : GermSchedule)

/-- Without a level time between, the heights of the carried strip have one sign. -/
theorem sin_carried_mul_pos {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, sin (S.carried t) ≠ 0) :
    0 < sin (S.carried a) * sin (S.carried b) :=
  mul_pos_of_forall_ne (f := fun t => sin (S.carried t))
    (continuous_sin.comp S.continuous_carried) hab h

/-- **Across one level time the height changes its sign.** -/
theorem sin_carried_mul_neg {a b s : ℝ} (h0 : sin (S.carried s) = 0)
    (hsab : s ∈ Ioo a b) (h : ∀ t ∈ Icc a b, sin (S.carried t) = 0 → t = s) :
    sin (S.carried a) * sin (S.carried b) < 0 := by
  obtain ⟨d, hd, hd0, hdlt⟩ := ((S.eventually_height_changes true h0).and
    (Ioo_mem_nhdsGT (lt_min (sub_pos.2 hsab.1) (sub_pos.2 hsab.2)))).exists
  rw [lt_min_iff] at hdlt
  have hmid : sin (S.carried (s - d)) * sin (S.carried (s + d)) < 0 :=
    hd (s - d) ⟨le_rfl, by linarith⟩ (s + d) ⟨by linarith, le_rfl⟩
  have hA := S.sin_carried_mul_pos (a := a) (b := s - d) (by linarith) fun t ht g => by
    linarith [h t ⟨ht.1, by linarith [ht.2, hsab.2]⟩ g, ht.2]
  have hB := S.sin_carried_mul_pos (a := s + d) (b := b) (by linarith) fun t ht g => by
    linarith [h t ⟨by linarith [ht.1, hsab.1], ht.2⟩ g, ht.1]
  nlinarith [mul_pos hA hB]

end Canon.Flyping.GermSchedule

namespace Canon.UnorientedDiagram.Layout.IsValid

open Set Filter Real Canon.Flyping Canon.PLDisc Canon.TriangleSurface
open scoped Topology

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {D : UnorientedDiagram} {P : D.Layout} (hP : P.IsValid)
  {E : LinkDiagram} (e : Fin E.numCrossings ≃ Fin D.numCrossings) (r : Fin E.numCrossings → Bool)
  (hedge : ∀ x, slotEquiv e r (E.edge x) = D.edge (slotEquiv (D := E.toUnorientedDiagram) e r x))

variable {ι : Type*}

/-- Nodes `p` and spokes `spoke` on the components of the routes that follow schedules: node `k`
is at time `τ k`, the corners are nodes, the heights of the spokes have the signs of the sines of
the carried angle, and near a level time, which is apart from the others and from the corners,
the spokes lean to the left of the route with the sign of the cosine. -/
structure IsScheduled (N : ℕ) (σ : ι ≃ Fin (hP.routeDrawing e r hedge).numPolygons)
    (start : ι → ℕ) (G : ι → GermSchedule) (vt : ι → ℕ → ℕ) (τ : ι → ℤ → ℝ)
    (p spoke : ι → ℤ → Space) : Prop where
  targetTimes : ∀ i, hP.IsTargetTimes e r hedge (σ i) (start i) (G i) (vt i)
  strictMono : ∀ i, StrictMono (τ i)
  add_period : ∀ i k, τ i (k + N) = τ i k + 1
  corner : ∀ i (a : ℕ), ∃ k, τ i k = a / (hP.routeDrawing e r hedge).size (σ i)
  node : ∀ i k, p i k = Polygon.curve ((hP.routeDrawing e r hedge).size (σ i))
    ((hP.routeDrawing e r hedge).polygon (σ i))
    (Polygon.uniformTime ((hP.routeDrawing e r hedge).size (σ i))) (max · 0)
    (τ i k + (start i : ℝ) / (hP.routeDrawing e r hedge).size (σ i))
  height : ∀ i k, 0 < sin ((G i).carried (τ i k)) * spoke i k 2
  alone : ∀ i k, ∀ s ∈ Ioo (τ i k) (τ i (k + 1)), s ∈ Ioo (0 : ℝ) 1 →
    sin ((G i).carried s) = 0 → ∀ t ∈ Icc (τ i (k - 1)) (τ i (k + 2)),
      (sin ((G i).carried t) = 0 → t = s) ∧
        ∀ a : ℕ, t ≠ a / (hP.routeDrawing e r hedge).size (σ i)
  side : ∀ i k, ∀ s ∈ Ioo (τ i k) (τ i (k + 1)), sin ((G i).carried s) = 0 →
    ∀ j ∈ Icc (k - 1) (k + 2), ∀ a : ℕ,
    s ∈ Ioo ((a : ℝ) / (hP.routeDrawing e r hedge).size (σ i))
        ((a + 1 : ℝ) / (hP.routeDrawing e r hedge).size (σ i)) →
    let u := (hP.routeDrawing e r hedge).polygon (σ i) (start i + (a + 1)) -
      (hP.routeDrawing e r hedge).polygon (σ i) (start i + a)
    0 < cos ((G i).carried s) * (u 0 * spoke i j 1 - u 1 * spoke i j 0)

open scoped Classical in
/-- The numbers of endpoints of the carried strips on the edges of the link: the degree on the
first edge of a component, none on the others. -/
def firstEnds [Fintype ι] (σ : ι ≃ Fin (hP.routeDrawing e r hedge).numPolygons) (start : ι → ℕ)
    (G : ι → GermSchedule) (k : Fin D.numCrossings × Bool) : ℕ :=
  ∑ i, if ∃ w, (hP.routeDrawing e r hedge).place (σ i) (start i) =
      (hP.routeDrawing e r hedge).atVisit w ∧ linkEdge e r w = k then (G i).degree else 0

variable {hP e r hedge} {N : ℕ} {σ : ι ≃ Fin (hP.routeDrawing e r hedge).numPolygons}
  {start : ι → ℕ} {G : ι → GermSchedule} {vt : ι → ℕ → ℕ} {τ : ι → ℤ → ℝ}
  {p spoke : ι → ℤ → Space}

/-- The endpoints are as many as the degrees together. -/
theorem sum_firstEnds [Fintype ι]
    (hT : ∀ i, hP.IsTargetTimes e r hedge (σ i) (start i) (G i) (vt i)) :
    ∑ k, hP.firstEnds e r hedge σ start G k = ∑ i, (G i).degree := by
  classical
  unfold firstEnds
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨w, hw, -⟩ := (hT i).visit 0 (Nat.zero_le _)
  rw [(hT i).vt_zero, add_zero] at hw
  rw [Finset.sum_eq_single (linkEdge e r w)]
  · rw [if_pos ⟨w, hw, rfl⟩]
  · rintro k - hk
    rw [if_neg]
    rintro ⟨w', hw', rfl⟩
    rw [hw] at hw'
    exact hk (congrArg (linkEdge e r) (congrArg Sigma.fst hw').symm)
  · exact fun g => absurd (Finset.mem_univ _) g

/-- Each real number is between two neighbouring times. -/
private theorem exists_gap {f : ℤ → ℝ} (hf : StrictMono f)
    (hper : ∀ k, f (k + N) = f k + 1) (s : ℝ) : ∃ k, f k ≤ s ∧ s < f (k + 1) := by
  have hm : ∀ m : ℤ, f (m * N) = f 0 + m := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih => rw [add_mul, one_mul, hper, ih]; push_cast; ring
    | pred n ih =>
      have := hper ((-(n : ℤ) - 1) * N)
      rw [sub_mul, one_mul, sub_add_cancel, ih] at this
      push_cast at this ⊢
      rw [sub_mul, one_mul]
      linarith
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd (P := fun k => f k ≤ s)
    ⟨(⌊s - f 0⌋ + 1) * N, fun z hz => le_of_not_gt fun g => by
      have := hf g
      rw [hm] at this
      push_cast at this
      linarith [Int.lt_floor_add_one (s - f 0)]⟩
    ⟨⌊s - f 0⌋ * N, by rw [hm]; linarith [Int.floor_le (s - f 0)]⟩
  exact ⟨k, hk, not_le.1 fun g => by linarith [hmax (k + 1) g]⟩

variable [NeZero N]

namespace IsScheduled

variable (hF : hP.IsScheduled e r hedge N σ start G vt τ p spoke)
include hF

omit [NeZero N] in
/-- No node is level. -/
theorem sin_ne_zero (i : ι) (k : ℤ) :
    sin ((G i).carried (τ i k)) ≠ 0 := fun g => by simpa [g] using hF.height i k

omit [NeZero N] in
/-- A level time is inside one gap. -/
theorem exists_gap_of_zero {i : ι} {s : ℝ}
    (h : sin ((G i).carried s) = 0) : ∃ k, s ∈ Ioo (τ i k) (τ i (k + 1)) := by
  obtain ⟨k, hk, hk'⟩ := exists_gap (hF.strictMono i) (hF.add_period i) s
  exact ⟨k, hk.lt_of_ne fun g => hF.sin_ne_zero i k (g ▸ h), hk'⟩

omit [NeZero N] in
/-- The gaps of two level times of one period have different nodes at their even ends, in the
order of the times. -/
theorem evenNode_lt {i : ι} {s s' : ℝ} {k k' : ℤ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (h : sin ((G i).carried s) = 0)
    (hk : s ∈ Ioo (τ i k) (τ i (k + 1))) (h' : sin ((G i).carried s') = 0)
    (hk' : s' ∈ Ioo (τ i k') (τ i (k' + 1))) (hlt : s < s') :
    τ i (evenNode k) < τ i (evenNode k') := by
  refine hF.strictMono i ?_
  have hmono := (hF.strictMono i).monotone
  have hout : τ i (k + 2) < s' := not_le.1 fun g => hlt.ne' ((hF.alone i k s hk hs h s'
    ⟨((hmono (show k - 1 ≤ k by omega)).trans hk.1.le).trans hlt.le, g⟩).1 h')
  have : k + 2 < k' + 1 := (hF.strictMono i).lt_iff_lt.1 (hout.trans hk'.2)
  rcases oddNode_evenNode k with ⟨-, e₁⟩ | ⟨-, e₁⟩ <;>
    rcases oddNode_evenNode k' with ⟨-, e₂⟩ | ⟨-, e₂⟩ <;> omega

omit [NeZero N] in
/-- At the even end of the gap of a level time the heights change their sign, and the step of
the time holds the node. -/
theorem change_of_zero {i : ι} {s : ℝ} {k : ℤ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (h : sin ((G i).carried s) = 0)
    (hk : s ∈ Ioo (τ i k) (τ i (k + 1))) {a : ℕ}
    (ha : s ∈ Ioo ((a : ℝ) / (hP.routeDrawing e r hedge).size (σ i))
      ((a + 1 : ℝ) / (hP.routeDrawing e r hedge).size (σ i))) :
    spoke i (evenNode k - 1) 2 * spoke i (evenNode k + 1) 2 < 0 ∧
      τ i (evenNode k) ∈ Ioo ((a : ℝ) / (hP.routeDrawing e r hedge).size (σ i))
        ((a + 1 : ℝ) / (hP.routeDrawing e r hedge).size (σ i)) := by
  have hmono := (hF.strictMono i).monotone
  have hall := hF.alone i k s hk hs h
  have hK : k ≤ evenNode k ∧ evenNode k ≤ k + 1 := by
    rcases oddNode_evenNode k with ⟨-, e₁⟩ | ⟨-, e₁⟩ <;> omega
  refine ⟨?_, ?_, ?_⟩
  · have hneg := (G i).sin_carried_mul_neg h
      (a := τ i (evenNode k - 1)) (b := τ i (evenNode k + 1))
      ⟨(hmono (show evenNode k - 1 ≤ k by omega)).trans_lt hk.1,
        hk.2.trans_le (hmono (by omega))⟩
      fun t ht g => (hall t ⟨(hmono (show k - 1 ≤ evenNode k - 1 by omega)).trans ht.1,
        ht.2.trans (hmono (by omega))⟩).1 g
    have := mul_pos (hF.height i (evenNode k - 1)) (hF.height i (evenNode k + 1))
    by_contra g
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg.le (not_lt.1 g)]
  · refine lt_of_lt_of_le (not_le.1 fun g => (hall _
      ⟨(hmono (show k - 1 ≤ k by omega)).trans g, ?_⟩).2
      a rfl) (hmono hK.1)
    exact (ha.1.trans hk.2).le.trans (hmono (by omega))
  · refine (hmono hK.2).trans_lt (not_le.1 fun g => (hall _ ⟨?_, g.trans (hmono (by omega))⟩).2
      (a + 1) (by push_cast; rfl))
    exact (hmono (show k - 1 ≤ k by omega)).trans (hk.1.trans ha.2).le

omit [NeZero N] in
/-- Each change of sign of the heights is at the even end of the gap of a level time. -/
theorem exists_zero_of_change {i : ι} {k : ℤ}
    (hk : Even k) (hN : Even N) (hneg : spoke i (k - 1) 2 * spoke i (k + 1) 2 < 0) :
    ∃ s ∈ Ioo (0 : ℝ) 1, sin ((G i).carried s) = 0 ∧ ∃ k' m : ℤ,
      s ∈ Ioo (τ i k') (τ i (k' + 1)) ∧ evenNode k' + m * N = k := by
  obtain ⟨t, ht, h0⟩ : ∃ t ∈ Icc (τ i (k - 1)) (τ i (k + 1)), sin ((G i).carried t) = 0 := by
    by_contra hno
    push Not at hno
    have hpos := (G i).sin_carried_mul_pos
      ((hF.strictMono i).monotone (show k - 1 ≤ k + 1 by omega)) hno
    have := mul_pos (hF.height i (k - 1)) (hF.height i (k + 1))
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hpos.le hneg.le]
  obtain ⟨l, hl⟩ := hF.exists_gap_of_zero h0
  have h1 : k - 1 < l + 1 := (hF.strictMono i).lt_iff_lt.1 (ht.1.trans_lt hl.2)
  have h2 : l < k + 1 := (hF.strictMono i).lt_iff_lt.1 (hl.1.trans_le ht.2)
  have hel : evenNode l = k := by
    rcases (show l = k ∨ l = k - 1 by omega) with rfl | rfl
    · simp [evenNode, hk]
    · simp [evenNode, hk]
  -- carry it to the first period
  set m := ⌊t⌋ with hm
  have hsin : sin ((G i).carried (Int.fract t)) = 0 := by
    have := ((G i).sin_cos_add_intCast true (Int.fract t) m).1
    rw [cond_true, hm, Int.fract_add_floor, h0] at this
    exact this.symm
  have hne : Int.fract t ≠ 0 := fun g => by
    rw [g, (G i).sin_carried_start le_rfl (G i).twistStart_pos.le] at hsin
    exact one_ne_zero hsin
  have hshift : ∀ z, τ i (z - m * N) = τ i z - m := fun z => by
    have : ∀ n : ℤ, ∀ z, τ i (z + n * N) = τ i z + n := fun n => by
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih => intro z; rw [add_mul, one_mul, ← add_assoc, hF.add_period, ih]; push_cast; ring
      | pred n ih =>
        intro z
        have := hF.add_period i (z + (-(n : ℤ) - 1) * N)
        rw [show z + (-(n : ℤ) - 1) * N + N = z + -(n : ℤ) * N by ring, ih] at this
        push_cast at this ⊢
        linarith
    rw [sub_eq_add_neg, ← neg_mul, this]
    push_cast
    ring
  refine ⟨Int.fract t, ⟨(Int.fract_nonneg t).lt_of_ne' hne, Int.fract_lt_one t⟩, hsin,
    l - m * N, m, ⟨?_, ?_⟩, ?_⟩
  · rw [hshift, Int.fract]; linarith [hl.1]
  · rw [show l - m * N + 1 = l + 1 - m * N by ring, hshift, Int.fract]; linarith [hl.2]
  · have he : Even (m * (N : ℤ)) := (Int.even_coe_nat N |>.2 hN).mul_left m
    rw [← hel]
    simp only [evenNode, Int.even_sub, he, iff_true]
    split_ifs <;> ring

end IsScheduled

/-- Interval `l` of component `i` runs over the edge `k`: it starts at a visit whose route has
this edge, an upper visit just at even `l`. -/
private def IsEdgeInterval (σ : ι ≃ Fin (hP.routeDrawing e r hedge).numPolygons) (start : ι → ℕ)
    (vt : ι → ℕ → ℕ) (k : Fin D.numCrossings × Bool)
    (i : ι) (l : ℕ) : Prop :=
  l < (hP.routeDrawing e r hedge).visitCount (σ i) ∧ ∃ w,
    (hP.routeDrawing e r hedge).place (σ i) (start i + vt i l) =
        (hP.routeDrawing e r hedge).atVisit w ∧
      vt i (l + 1) = vt i l + (hP.routeDrawing e r hedge).length w ∧
      startsOver e r w = decide (Even l) ∧ linkEdge e r w = k

/-- The place on its edge at a time of interval `l`. -/
private def edgePlace (m : ℕ) (a b : ℕ) (l : ℕ) (t : ℝ) : ℝ :=
  if Even l then t * m - a else b - t * m

/-- The level times inside interval `l`. -/
private def levelTime (S : GermSchedule) (l n : ℕ) : ℝ :=
  if l = 0 then S.twistCrossing n else (S.edgeStart (l - 1) + S.edgeEnd (l - 1)) / 2

variable (h : D.IsAlternating)

omit [NeZero N] in
include h in
/-- The intervals run over each edge once. -/
private theorem exists_edgeIntervals
    (hT : ∀ i, hP.IsTargetTimes e r hedge (σ i) (start i) (G i) (vt i)) :
    ∃ (comp : Fin D.numCrossings × Bool → ι) (num : Fin D.numCrossings × Bool → ℕ),
      (∀ k, IsEdgeInterval (hP := hP) σ start vt k (comp k) (num k)) ∧
      ∀ i l, l < (hP.routeDrawing e r hedge).visitCount (σ i) → ∃ k, comp k = i ∧ num k = l := by
  have hT' : ∀ j, hP.IsTargetTimes e r hedge j (start (σ.symm j)) (G (σ.symm j)) (vt (σ.symm j)) :=
    fun j => by simpa using hT (σ.symm j)
  have hex : ∀ j l, ∃ w, l < (hP.routeDrawing e r hedge).visitCount j →
      (hP.routeDrawing e r hedge).place j (start (σ.symm j) + vt (σ.symm j) l) =
          (hP.routeDrawing e r hedge).atVisit w ∧
        vt (σ.symm j) (l + 1) = vt (σ.symm j) l + (hP.routeDrawing e r hedge).length w ∧
        startsOver e r w = decide (Even l) := fun j l => by
    by_cases hl : l < (hP.routeDrawing e r hedge).visitCount j
    · exact ((hT' j).exists_visit hl).imp fun w hw _ => hw
    · exact ⟨((hT' j).visit 0 (Nat.zero_le _)).choose, fun g => absurd g hl⟩
  choose W hW using hex
  have huniq := hP.existsUnique_linkEdge e r hedge h (start := fun j => start (σ.symm j))
    (vt := fun j => vt (σ.symm j)) (W := W) (fun j => (hT' j).vt_zero)
    (fun j => by rw [← (hT' j).visitCount]; exact (hT' j).vt_last)
    fun j l hl => ⟨(hW j l hl).1, (hW j l hl).2.1⟩
  choose ξ hξ hξu using huniq
  refine ⟨fun k => σ.symm (ξ k).1, fun k => (ξ k).2,
    fun k => ?_, fun i l hl => ?_⟩
  · unfold IsEdgeInterval
    rw [Equiv.apply_symm_apply]
    exact ⟨(ξ k).2.2, _, (hW _ _ (ξ k).2.2).1, (hW _ _ (ξ k).2.2).2.1, (hW _ _ (ξ k).2.2).2.2,
      hξ k⟩
  refine ⟨linkEdge e r (W (σ i) l), ?_⟩
  have := hξu (linkEdge e r (W (σ i) l)) ⟨σ i, ⟨l, hl⟩⟩ rfl
  exact ⟨σ.symm_apply_eq.2 (congrArg Sigma.fst this.symm),
    congrArg (fun y : (j : _) × Fin ((hP.routeDrawing e r hedge).visitCount j) => (y.2 : ℕ))
      this.symm⟩

omit [NeZero N] in
/-- The first edge of a component is the one with the endpoints. -/
private theorem firstEnds_eq [Fintype ι]
    (hT : ∀ i, hP.IsTargetTimes e r hedge (σ i) (start i) (G i) (vt i))
    {comp : Fin D.numCrossings × Bool → ι}
    {num : Fin D.numCrossings × Bool → ℕ}
    (hI : ∀ k, IsEdgeInterval (hP := hP) σ start vt k (comp k) (num k))
    (hcover : ∀ i l, l < (hP.routeDrawing e r hedge).visitCount (σ i) → ∃ k, comp k = i ∧ num k = l)
    (k : Fin D.numCrossings × Bool) :
    hP.firstEnds e r hedge σ start G k = if num k = 0 then (G (comp k)).degree else 0 := by
  classical
  have key : ∀ i, (∃ w, (hP.routeDrawing e r hedge).place (σ i) (start i) =
      (hP.routeDrawing e r hedge).atVisit w ∧ linkEdge e r w = k) ↔
        num k = 0 ∧ comp k = i := fun i => by
    constructor
    · rintro ⟨w, hw, hwk⟩
      have h0 : 0 < (hP.routeDrawing e r hedge).visitCount (σ i) := by
        rw [← (hT i).visitCount]; omega
      obtain ⟨k', rfl, h1⟩ := hcover i 0 h0
      obtain ⟨-, w', hw', -, -, hk'⟩ := hI k'
      rw [h1, (hT _).vt_zero, add_zero, hw] at hw'
      obtain rfl : w = w' := congrArg Sigma.fst hw'
      obtain rfl : k' = k := hk'.symm.trans hwk
      exact ⟨h1, rfl⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨-, w, hw, -, -, hk⟩ := hI k
      rw [g, (hT _).vt_zero, add_zero] at hw
      exact ⟨w, hw, hk⟩
  simp only [firstEnds, key]
  by_cases g : num k = 0 <;> simp [g]

omit [NeZero N] in
/-- A level time of an interval is level, lies in the second step of the interval and leans as
its number says; in the first interval the level times follow each other in order. -/
private theorem levelTime_spec {i : ι}
    (hT : hP.IsTargetTimes e r hedge (σ i) (start i) (G i) (vt i)) {l n : ℕ}
    (hl : l < (hP.routeDrawing e r hedge).visitCount (σ i))
    (hn : l = 0 → n < (G i).twistSteps) :
    sin ((G i).carried (levelTime (G i) l n)) = 0 ∧ levelTime (G i) l n ∈ Ioo (0 : ℝ) 1 ∧
      levelTime (G i) l n ∈
        Ioo (((vt i l + 1 : ℕ) : ℝ) / (hP.routeDrawing e r hedge).size (σ i))
          (((vt i l + 1 : ℕ) + 1 : ℝ) / (hP.routeDrawing e r hedge).size (σ i)) ∧
      cos ((G i).carried (levelTime (G i) l n)) =
        if l = 0 then (if (G i).degree = 0 then -1 else (-1) ^ n) else (-1) ^ (l - 1) := by
  rw [← hT.visitCount] at hl
  have hm : (0 : ℝ) < (hP.routeDrawing e r hedge).size (σ i) :=
    Nat.cast_pos.2 ((hP.routeDrawing e r hedge).size_pos (σ i))
  have h0 := (G i).twistStart_pos
  have h1 := (G i).twistStart_lt
  have h2 := (G i).twistEnd_lt
  have h3 := (G i).close_lt_one
  obtain rfl | hne := eq_or_ne l 0
  · obtain ⟨a, b⟩ := (G i).twistCrossing_mem (hn rfl)
    obtain ⟨f1, f2⟩ := hT.first_edge
    have hz := ((G i).z_le (Nat.zero_le _) le_rfl).trans_lt (G i).z_lt_twistStart
    simp only [levelTime, if_true, hT.vt_zero]
    refine ⟨((G i).sin_carried_eq_zero_iff ⟨by linarith, by linarith⟩).2 (.inl ⟨n, hn rfl, rfl⟩),
      ⟨by linarith, by linarith⟩, ?_, (G i).cos_carried_twistCrossing (hn rfl)⟩
    norm_num
    exact ⟨by rw [← one_div]; linarith, by linarith⟩
  · have hj : l - 1 ≤ 2 * (G i).halfEdges := by omega
    obtain ⟨f1, f2⟩ := hT.later_edge _ hj
    rw [show l - 1 + 1 = l by omega] at f1 f2
    have hlt := (G i).edgeStart_lt _ hj
    obtain ⟨h4, h5⟩ := (G i).edge_mem hj
    simp only [levelTime, if_neg hne]
    refine ⟨((G i).sin_carried_eq_zero_iff ⟨by linarith, by linarith⟩).2 (.inr ⟨_, hj, rfl⟩),
      ⟨by linarith, by linarith⟩, ?_, (G i).cos_carried_edge hj⟩
    push_cast at f1 f2 ⊢
    rw [show (vt i l : ℝ) + 1 + 1 = vt i l + 2 by ring]
    exact ⟨by linarith, by linarith⟩

variable (hsph : (Frame.ofDiagram h).IsSpherical) (hred : (Frame.ofDiagram h).IsReduced)

omit [NeZero N] in
/-- The component runs along the edge of an interval. -/
private theorem curve_place {k : Fin D.numCrossings × Bool}
    {i : ι} {l : ℕ}
    (hI : IsEdgeInterval (hP := hP) σ start vt k i l) :
    let S₀ := hP.layoutCells h hsph hred
    let m := (hP.routeDrawing e r hedge).size (σ i)
    let γ : ℝ → Space := fun t => Polygon.curve m ((hP.routeDrawing e r hedge).polygon (σ i))
      (Polygon.uniformTime m) (max · 0) (t + (start i : ℝ) / m)
    (vt i (l + 1) : ℝ) = vt i l + S₀.linkLength k ∧ (0 : ℝ) < S₀.linkLength k ∧
    ∀ t ∈ Icc ((vt i l : ℝ) / m) ((vt i (l + 1) : ℝ) / m),
      γ t = chainPoint (S₀.link k) (S₀.linkLength k)
          (edgePlace m (vt i l) (vt i (l + 1)) l t) ∧
        edgePlace m (vt i l) (vt i (l + 1)) l t ∈ Icc (0 : ℝ) (S₀.linkLength k) := by
  intro S₀ m γ
  obtain ⟨hl, w, hw, hv, ho, rfl⟩ := hI
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 ((hP.routeDrawing e r hedge).size_pos (σ i))
  have hlen : S₀.linkLength (linkEdge e r w) = (hP.routeDrawing e r hedge).length w :=
    hP.linkLength_linkEdge e r hedge h hsph hred w
  have hL : (vt i (l + 1) : ℝ) = vt i l + S₀.linkLength (linkEdge e r w) := by
    rw [hv, hlen]; push_cast; ring
  have hpos : (0 : ℝ) < S₀.linkLength (linkEdge e r w) := Nat.cast_pos.2 (S₀.linkLength_pos _)
  refine ⟨hL, hpos, fun t ht => ?_⟩
  have ha := (div_le_iff₀ hm).1 ht.1
  have hb := (le_div_iff₀ hm).1 ht.2
  have hcurve := hP.curve_eq_link e r hedge h hsph hred hw (s := t * m - vt i l)
    ⟨by linarith, by show t * m - vt i l ≤ S₀.linkLength (linkEdge e r w); linarith⟩
  rw [ho] at hcurve
  refine ⟨?_, ?_⟩
  · refine Eq.trans ?_ (hcurve.trans (congrArg _ ?_))
    · simp only [γ]
      congr 1
      rw [eq_div_iff hm.ne', add_mul, div_mul_cancel₀ _ hm.ne']
      push_cast
      ring
    · by_cases hev : Even l
      · simp [edgePlace, hev]
      · simp only [edgePlace, hev, decide_false, if_false, Bool.false_eq_true]
        show (S₀.linkLength (linkEdge e r w) : ℝ) - _ = _
        linarith
  · simp only [edgePlace]
    split_ifs <;> exact ⟨by linarith, by linarith⟩

omit [NeZero N] in
/-- The component sweeps the edge of an interval once. -/
private theorem sweep {k : Fin D.numCrossings × Bool}
    {i : ι} {l : ℕ}
    (hI : IsEdgeInterval (hP := hP) σ start vt k i l) :
    let S₀ := hP.layoutCells h hsph hred
    let m := (hP.routeDrawing e r hedge).size (σ i)
    let γ : ℝ → Space := fun t => Polygon.curve m ((hP.routeDrawing e r hedge).polygon (σ i))
      (Polygon.uniformTime m) (max · 0) (t + (start i : ℝ) / m)
    (vt i l : ℝ) / m < (vt i (l + 1) : ℝ) / m ∧
      (∀ t ∈ Icc ((vt i l : ℝ) / m) ((vt i (l + 1) : ℝ) / m),
        γ t = chainPoint (S₀.link k) (S₀.linkLength k)
          (edgePlace m (vt i l) (vt i (l + 1)) l t)) ∧
      ContinuousOn γ (Icc ((vt i l : ℝ) / m) ((vt i (l + 1) : ℝ) / m)) ∧
      InjOn γ (Icc ((vt i l : ℝ) / m) ((vt i (l + 1) : ℝ) / m)) ∧
      γ '' Icc ((vt i l : ℝ) / m) ((vt i (l + 1) : ℝ) / m) =
        ⋃ e ∈ chainEdges (S₀.link k) (S₀.linkLength k), convexHull ℝ (e : Set Space) := by
  intro S₀ m γ
  obtain ⟨hL, hpos, hmem⟩ := curve_place h hsph hred hI
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 ((hP.routeDrawing e r hedge).size_pos (σ i))
  refine ⟨div_lt_div_of_pos_right (by linarith) hm, fun t ht => (hmem t ht).1, ?_,
    fun t ht t' ht' g => ?_, ?_⟩
  · have hc : Continuous fun t : ℝ => edgePlace m (vt i l) (vt i (l + 1)) l t := by
      unfold edgePlace
      by_cases hev : Even l <;> simp only [hev, if_true, if_false] <;> fun_prop
    have hcc := ((continuous_chainPoint (S₀.link k) (S₀.linkLength k)).comp hc).continuousOn
      (s := Icc ((vt i l : ℝ) / m) ((vt i (l + 1) : ℝ) / m))
    exact hcc.congr fun t ht => (hmem t ht).1
  · have := S₀.chainPoint_link_injOn _ (hmem t ht).2 (hmem t' ht').2
      ((hmem t ht).1.symm.trans (g.trans (hmem t' ht').1))
    simp only [edgePlace] at this
    split_ifs at this <;> exact mul_right_cancel₀ hm.ne' (by linarith)
  · simp only [chainEdges, Finset.set_biUnion_finset_image, Finset.coe_pair, convexHull_pair]
    rw [← chainPoint_image (S₀.linkLength_pos _)]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨_, (hmem t ht).2, (hmem t ht).1.symm⟩
    · rintro _ ⟨s, hs, rfl⟩
      set t := (if Even l then (vt i l : ℝ) + s else vt i (l + 1) - s) / m with htdef
      have ht : t ∈ Icc ((vt i l : ℝ) / m) ((vt i (l + 1) : ℝ) / m) := by
        refine ⟨div_le_div_of_nonneg_right ?_ hm.le, div_le_div_of_nonneg_right ?_ hm.le⟩ <;>
          split_ifs <;> linarith [hs.1, hs.2]
      refine ⟨t, ht, (hmem t ht).1.trans (congrArg _ ?_)⟩
      simp only [edgePlace, htdef]
      split_ifs <;> rw [div_mul_cancel₀ _ hm.ne'] <;> ring

omit [NeZero N] in
include h hsph hred in
/-- The ends of an edge are nodes. -/
private theorem exists_end_node (hF : hP.IsScheduled e r hedge N σ start G vt τ p spoke)
    {k : Fin D.numCrossings × Bool}
    {i : ι} {l : ℕ}
    (hI : IsEdgeInterval (hP := hP) σ start vt k i l) :
    ∃ m m', (hP.layoutCells h hsph hred).link k 0 = p i m ∧
      (hP.layoutCells h hsph hred).link k ((hP.layoutCells h hsph hred).linkLength k) = p i m' := by
  obtain ⟨hlt, hγ, -⟩ := sweep h hsph hred hI
  obtain ⟨-, w, -, hv, -, hk⟩ := hI
  obtain ⟨m, hm⟩ := hF.corner i (vt i l)
  obtain ⟨m', hm'⟩ := hF.corner i (vt i (l + 1))
  have h0 := hγ _ (left_mem_Icc.2 hlt.le)
  have h1 := hγ _ (right_mem_Icc.2 hlt.le)
  simp only [] at h0 h1
  rw [← hm, ← hF.node, hm] at h0
  rw [← hm', ← hF.node, hm'] at h1
  have hs : (0 : ℝ) < (hP.routeDrawing e r hedge).size (σ i) :=
    Nat.cast_pos.2 ((hP.routeDrawing e r hedge).size_pos (σ i))
  have hL : ((hP.layoutCells h hsph hred).linkLength k : ℝ) = vt i (l + 1) - vt i l := by
    rw [← hk, hP.linkLength_linkEdge e r hedge h hsph hred w, hv]
    push_cast
    ring
  simp only [edgePlace, div_mul_cancel₀ _ hs.ne', sub_self, ← hL] at h0 h1
  by_cases hev : Even l
  · rw [if_pos hev, chainPoint_zero] at h0
    rw [if_pos hev, chainPoint_natCast le_rfl] at h1
    exact ⟨m, m', h0.symm, h1.symm⟩
  · rw [if_neg hev, chainPoint_natCast le_rfl] at h0
    rw [if_neg hev, chainPoint_zero] at h1
    exact ⟨m', m, h1.symm, h0.symm⟩

omit [NeZero N] in
/-- The places of an edge of the cells are those of its route. -/
private theorem link_layoutCells (k : Fin D.numCrossings × Bool) :
    (∀ b, (hP.layoutCells h hsph hred).link k b = P.spotPoint (P.routeSpot (Frame.overSlot k) b)) ∧
      (hP.layoutCells h hsph hred).linkLength k = P.routeLength (Frame.overSlot k) :=
  ⟨fun _ => rfl, rfl⟩

omit [NeZero N] in
include h hsph hred in
/-- A time in the second step of an interval is at an inner point of a level step of its edge. -/
private theorem curve_mem_step {k : Fin D.numCrossings × Bool}
    {i : ι} {l : ℕ}
    (hI : IsEdgeInterval (hP := hP) σ start vt k i l) {t : ℝ}
    (hK1 : (vt i l : ℝ) + 1 < t * (hP.routeDrawing e r hedge).size (σ i))
    (hK2 : t * (hP.routeDrawing e r hedge).size (σ i) < (vt i l : ℝ) + 2) :
    t ∈ Ioo ((vt i l : ℝ) / (hP.routeDrawing e r hedge).size (σ i))
        ((vt i (l + 1) : ℝ) / (hP.routeDrawing e r hedge).size (σ i)) ∧
      Polygon.curve ((hP.routeDrawing e r hedge).size (σ i))
          ((hP.routeDrawing e r hedge).polygon (σ i))
          (Polygon.uniformTime ((hP.routeDrawing e r hedge).size (σ i))) (max · 0)
          (t + (start i : ℝ) / (hP.routeDrawing e r hedge).size (σ i)) ∈
        openSegment ℝ
          (P.spotPoint (P.routeSpot (Frame.overSlot k)
            (if Even l then 1 else P.routeLength (Frame.overSlot k) - 2)))
          (P.spotPoint (P.routeSpot (Frame.overSlot k)
            ((if Even l then 1 else P.routeLength (Frame.overSlot k) - 2) + 1))) := by
  have hplace := curve_place h hsph hred hI
  obtain ⟨hlk, hll⟩ := link_layoutCells (hP := hP) h hsph hred k
  simp only [hll] at hplace
  obtain ⟨hL, -, hmem⟩ := hplace
  have hL2 := hP.two_lt_routeLength (Frame.overSlot k)
  have hLR : (2 : ℝ) < P.routeLength (Frame.overSlot k) := by exact_mod_cast hL2
  have hm : (0 : ℝ) < (hP.routeDrawing e r hedge).size (σ i) :=
    Nat.cast_pos.2 ((hP.routeDrawing e r hedge).size_pos (σ i))
  have htI : t ∈ Ioo ((vt i l : ℝ) / (hP.routeDrawing e r hedge).size (σ i))
      ((vt i (l + 1) : ℝ) / (hP.routeDrawing e r hedge).size (σ i)) :=
    ⟨(div_lt_iff₀ hm).2 (by linarith), (lt_div_iff₀ hm).2 (by linarith)⟩
  refine ⟨htI, ?_⟩
  rw [(hmem t (Ioo_subset_Icc_self htI)).1]
  obtain ⟨a, hadef⟩ : ∃ a, a = if Even l then 1 else P.routeLength (Frame.overSlot k) - 2 :=
    ⟨_, rfl⟩
  rw [← hadef]
  have hpI : edgePlace ((hP.routeDrawing e r hedge).size (σ i)) (vt i l) (vt i (l + 1)) l t ∈
      Ioo (a : ℝ) (a + 1) := by
    simp only [edgePlace, hadef]
    split_ifs
    · push_cast; exact ⟨by linarith, by linarith⟩
    · rw [Nat.cast_sub hL2.le]; push_cast; exact ⟨by linarith, by linarith⟩
  have ha : a < P.routeLength (Frame.overSlot k) := by rw [hadef]; split_ifs <;> omega
  rw [chainPoint_eq_lineMap (i := a) ha hpI.1.le hpI.2.le, hlk, hlk]
  exact lineMap_mem_openSegment ℝ _ _ ⟨by linarith [hpI.1], by linarith [hpI.2]⟩

omit [NeZero N] in
include h hsph hred in
/-- The left of the second step of an interval is that of its edge on even intervals and the
right on the others. -/
private theorem cross_eq_latticeCoord {k : Fin D.numCrossings × Bool}
    {i : ι} {l : ℕ}
    (hI : IsEdgeInterval (hP := hP) σ start vt k i l) (X : Space) :
    let u := (hP.routeDrawing e r hedge).polygon (σ i) (start i + (vt i l + 1 + 1)) -
      (hP.routeDrawing e r hedge).polygon (σ i) (start i + (vt i l + 1))
    u 0 * X 1 - u 1 * X 0 = (if Even l then 1 else -1) * latticeCoord 0
      (P.routeStep (Frame.overSlot k)
        (if Even l then 1 else P.routeLength (Frame.overSlot k) - 2) + 1) X := by
  intro u
  obtain ⟨hl, w, hw, hv, ho, rfl⟩ := hI
  obtain ⟨hlk, hll⟩ := link_layoutCells (hP := hP) h hsph hred (linkEdge e r w)
  have hL2 := hP.two_lt_routeLength (Frame.overSlot (linkEdge e r w))
  generalize hadef : (if Even l then 1 else P.routeLength (Frame.overSlot (linkEdge e r w)) - 2) = a
  have ha0 : 0 < a := by rw [← hadef]; split_ifs <;> omega
  have ha1 : a + 1 < P.routeLength (Frame.overSlot (linkEdge e r w)) := by
    rw [← hadef]; split_ifs <;> omega
  have hpoly : ∀ b ≤ 2, (hP.routeDrawing e r hedge).polygon (σ i) (start i + (vt i l + b)) =
      P.spotPoint (P.routeSpot (Frame.overSlot (linkEdge e r w))
        (if Even l then b else P.routeLength (Frame.overSlot (linkEdge e r w)) - b)) :=
    fun b hb => by
    have := hP.polygon_eq_link e r hedge h hsph hred hw (a := b) (by rw [hll]; omega)
    rw [ho, add_assoc, hlk, hll] at this
    simpa using this
  simp only [u, show vt i l + 1 + 1 = vt i l + 2 from rfl, hpoly 1 one_le_two, hpoly 2 le_rfl]
  obtain ⟨a0, a1, -⟩ := coord_routeSpot (P := P) ha0
    (show a < P.routeLength (Frame.overSlot (linkEdge e r w)) by omega)
  obtain ⟨b0, b1, -⟩ := coord_routeSpot (P := P) (show 0 < a + 1 by omega) ha1
  rw [routePoint_succ (show a < P.routeLength (Frame.overSlot (linkEdge e r w)) by omega)]
    at b0 b1
  generalize P.routeStep (Frame.overSlot (linkEdge e r w)) a = d at b0 b1 ⊢
  by_cases hev : Even l
  · simp only [hev, if_true] at hadef ⊢
    subst hadef
    simp only [PiLp.sub_apply, a0, a1, b0, b1]
    fin_cases d <;> simp [latticeCoord, axisVector]
  · simp only [hev, if_false] at hadef ⊢
    rw [hadef, show P.routeLength (Frame.overSlot (linkEdge e r w)) - 1 = a + 1 by omega]
    simp only [PiLp.sub_apply, a0, a1, b0, b1]
    fin_cases d <;> simp [latticeCoord, axisVector]

omit [NeZero N] in
include h hsph hred in
/-- **At a level time** in the second step of an interval the node where the heights change is
inside a level step of the edge, and the spokes there lean to the left of the edge with the sign
of the cosine on intervals with even numbers and against it on the others. -/
private theorem exists_step_of_level (hF : hP.IsScheduled e r hedge N σ start G vt τ p spoke)
    {k : Fin D.numCrossings × Bool}
    {i : ι} {l : ℕ}
    (hI : IsEdgeInterval (hP := hP) σ start vt k i l) {s : ℝ}
    (hsin : sin ((G i).carried s) = 0) (hs01 : s ∈ Ioo (0 : ℝ) 1)
    (hsI : s ∈ Ioo (((vt i l + 1 : ℕ) : ℝ) / (hP.routeDrawing e r hedge).size (σ i))
      (((vt i l + 1 : ℕ) + 1 : ℝ) / (hP.routeDrawing e r hedge).size (σ i)))
    {n : ℤ} (hn : s ∈ Ioo (τ i n) (τ i (n + 1))) :
    τ i (evenNode n) ∈ Ioo ((vt i l : ℝ) / (hP.routeDrawing e r hedge).size (σ i))
        ((vt i (l + 1) : ℝ) / (hP.routeDrawing e r hedge).size (σ i)) ∧
      spoke i (evenNode n - 1) 2 * spoke i (evenNode n + 1) 2 < 0 ∧
      ∃ a, 0 < a ∧ a + 1 < P.routeLength (Frame.overSlot k) ∧
        p i (evenNode n) ∈ openSegment ℝ (P.spotPoint (P.routeSpot (Frame.overSlot k) a))
          (P.spotPoint (P.routeSpot (Frame.overSlot k) (a + 1))) ∧
        ∀ j ∈ Icc (evenNode n - 1) (evenNode n + 1),
          0 < cos ((G i).carried s) * (if Even l then 1 else -1) *
            latticeCoord 0 (P.routeStep (Frame.overSlot k) a + 1) (spoke i j) := by
  obtain ⟨hneg, hK⟩ := hF.change_of_zero hs01 hsin hn hsI
  have hm : (0 : ℝ) < (hP.routeDrawing e r hedge).size (σ i) :=
    Nat.cast_pos.2 ((hP.routeDrawing e r hedge).size_pos (σ i))
  have hK1 : (vt i l : ℝ) + 1 < τ i (evenNode n) * (hP.routeDrawing e r hedge).size (σ i) := by
    have := (div_lt_iff₀ hm).1 hK.1
    push_cast at this
    exact this
  have hK2 : τ i (evenNode n) * (hP.routeDrawing e r hedge).size (σ i) < (vt i l : ℝ) + 2 := by
    have := (lt_div_iff₀ hm).1 hK.2
    push_cast at this
    linarith
  obtain ⟨htI, hmem⟩ := curve_mem_step h hsph hred hI hK1 hK2
  rw [← hF.node] at hmem
  have hL2 := hP.two_lt_routeLength (Frame.overSlot k)
  refine ⟨htI, hneg, _, ?_, ?_, hmem, fun j hj => ?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  have hj' : j ∈ Icc (n - 1) (n + 2) := by
    simp only [mem_Icc] at hj ⊢
    rcases oddNode_evenNode n with ⟨-, g⟩ | ⟨-, g⟩ <;> rw [g] at hj <;> omega
  have hu := hF.side i n s hn hsin j hj' (vt i l + 1) hsI
  have hcr := cross_eq_latticeCoord h hsph hred hI (spoke i j)
  simp only at hu hcr
  rw [hcr] at hu
  rwa [mul_assoc]

namespace IsScheduled

variable [Fintype ι] [DecidableEq ι] {hsph hred}
  (hF : hP.IsScheduled e r hedge N σ start G vt τ p spoke)
  {Z : Finset (ι × Fin N)}
  {S : Bool → ι → ℤ → Space} {c : Bool}
  {T : Finset (Finset Space)}
include hF

omit hF in
/-- The boundary stays, and has the nodes as vertices. -/
private theorem boundary_moved (hS : hP.StripAlong h hsph hred Z p S c T) {q : Space → Space}
    (hfix : ∀ v ∈ (hP.layoutCells h hsph hred).linkSet, q v = v)
    (hinj : Set.InjOn q (vertices T : Set Space)) :
    boundary (T.image (Finset.image q)) = boundary T ∧
      ∀ i n, p i n ∈ vertices (boundary T) := by
  refine ⟨?_, fun i n => ?_⟩
  · rw [boundary_image hinj]
    refine (Finset.image_congr fun b hb => ?_).trans Finset.image_id'
    have hv : ∀ w ∈ b, q w = w := fun w hw => hfix w (hS.boundary_space.subset
      (mem_biUnion hb (subset_convexHull ℝ _ hw)))
    refine Finset.ext fun v => ?_
    simp only [Finset.mem_image]
    exact ⟨fun ⟨w, hw, g⟩ => by rwa [← g, hv w hw], fun g => ⟨v, g, hv v g⟩⟩
  · obtain ⟨b, hb, hpb⟩ := mem_iUnion₂.1 (hS.boundary_space.symm.subset
      ((hS.core _).2 ⟨i, n, left_mem_segment ℝ _ _⟩))
    refine mem_vertices.2 ⟨b, hb, ?_⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 (mem_edges.1 (mem_boundary.1 hb).1).1
    rw [Finset.coe_pair, convexHull_pair, ← insert_endpoints_openSegment,
      ← openFace_pair_eq huv] at hpb
    rcases hpb with g | g | g
    · simp [g]
    · simp [g]
    · exact absurd g (notMem_openFace_of_mem_vertices hS.embedded (mem_boundary.1 hb).1
        (hS.mem_vertices i n))

/-- **The trace of the carried strips in the cells of the target.** For every small motion that
fixes the link, each set of marks without bands with the numbers `firstEnds` of endpoints has a
trace of the moved surface, in all cells on those of the layout. -/
theorem eventually_nonempty_trace (hS : hP.StripAlong h hsph hred Z p S c T)
    (hc : S c = spoke) :
    ∀ᶠ q : Space → Space in 𝓝 id, (∀ v ∈ (hP.layoutCells h hsph hred).linkSet, q v = v) →
      Set.InjOn q (vertices T : Set Space) → IsEmbedded (T.image (Finset.image q)) id →
      (∀ v ∈ vertices T, v ∉ (hP.layoutCells h hsph hred).linkSet → q v 2 ≠ 0) →
      ∀ S₁ : FrameCells (Frame.ofDiagram h) Space,
        FrameCells.IsImage id (hP.layoutCells h hsph hred) S₁ →
        ∀ M : Marks (Frame.ofDiagram h), (∀ x, M.band x = false) →
          M.numEnds = hP.firstEnds e r hedge σ start G →
          Nonempty (S₁.Trace (T.image (Finset.image q)) M) := by
  classical
  subst hc
  filter_upwards [hS.eventually_germs] with q hq hfix hinj hemb hz S₁ hS₁ M hband hnum
  obtain ⟨hplain, hray, hpar⟩ := hq hfix hinj hemb hz
  obtain ⟨hbq, hbv⟩ := boundary_moved h hS hfix hinj
  have hlink : S₁.linkSet = (hP.layoutCells h hsph hred).linkSet := by
    rw [hS₁.linkSet_eq, image_id]
  have hspace : S₁.space = (hP.layoutCells h hsph hred).space := by
    rw [hS₁.space_eq, image_id]
  obtain ⟨comp, num, hI, hcover⟩ := exists_edgeIntervals h hF.targetTimes
  have hends : ∀ k, M.numEnds k = if num k = 0 then (G (comp k)).degree else 0 := fun k => by
    rw [hnum]; exact firstEnds_eq hF.targetTimes hI hcover k
  have hletters : ∀ k, M.numLetters k =
      if num k = 0 ∧ (G (comp k)).degree ≠ 0 then (G (comp k)).degree - 1 else 1 := fun k => by
    rw [Marks.numLetters, Marks.listLength, hband, hends]
    by_cases g : num k = 0 <;> by_cases g' : (G (comp k)).degree = 0 <;> simp [g, g']
  have hsteps : ∀ i, (G i).twistSteps =
      if (G i).degree = 0 then 1 else 2 * (G i).degree - 1 := fun i => by
    rcases (G i).twistSteps_cast with ⟨a, b⟩ | ⟨a, b⟩
    · rw [if_pos a, b]
    · rw [if_neg a.ne']
      exact_mod_cast (show ((G i).twistSteps : ℝ) = ((2 * (G i).degree - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega), b]; push_cast; ring)
  have hgap : ∀ i (s : ℝ), ∃ k : ℤ, sin ((G i).carried s) = 0 → s ∈ Ioo (τ i k) (τ i (k + 1)) :=
    fun i s => by
    by_cases g : sin ((G i).carried s) = 0
    · exact (hF.exists_gap_of_zero g).imp fun _ hk _ => hk
    · exact ⟨0, fun g' => absurd g' g⟩
  choose gap hgap using hgap
  -- the marks in the order of time
  let endIdx : M.Endpoint → ℕ := fun x => 2 * x.2
  let letterIdx : M.Letter → ℕ := fun x => if (G (comp x.1)).degree = 0 then 0 else 2 * x.2 + 1
  let at' : (k : Fin D.numCrossings × Bool) → ℕ → ℝ := fun k n =>
    τ (comp k) (evenNode (gap (comp k) (levelTime (G (comp k)) (num k) n)))
  let γ : Fin D.numCrossings × Bool → ℝ → Space := fun k t =>
    Polygon.curve ((hP.routeDrawing e r hedge).size (σ (comp k)))
      ((hP.routeDrawing e r hedge).polygon (σ (comp k)))
      (Polygon.uniformTime ((hP.routeDrawing e r hedge).size (σ (comp k)))) (max · 0)
      (t + (start (comp k) : ℝ) / (hP.routeDrawing e r hedge).size (σ (comp k)))
  have hendI : ∀ x : M.Endpoint, num x.1 = 0 ∧ (G (comp x.1)).degree ≠ 0 ∧
      endIdx x < (G (comp x.1)).twistSteps := fun x => by
    have hx := x.2.2.trans_eq (hends x.1)
    by_cases g : num x.1 = 0
    · rw [if_pos g] at hx
      refine ⟨g, by omega, ?_⟩
      rw [hsteps, if_neg (by omega)]
      simp only [endIdx]
      omega
    · rw [if_neg g] at hx
      omega
  have hletterI : ∀ x : M.Letter, num x.1 = 0 →
      letterIdx x < (G (comp x.1)).twistSteps := fun x g => by
    have hx := x.2.2.trans_eq (hletters x.1)
    rw [hsteps]
    simp only [letterIdx]
    by_cases g' : (G (comp x.1)).degree = 0
    · simp [g']
    · rw [if_pos ⟨g, g'⟩] at hx
      rw [if_neg g', if_neg g']
      omega
  -- each valid mark is a ray
  have hmark : ∀ k n, (num k = 0 → n < (G (comp k)).twistSteps) →
      at' k n ∈ Ioo ((vt (comp k) (num k) : ℝ) / (hP.routeDrawing e r hedge).size (σ (comp k)))
          ((vt (comp k) (num k + 1) : ℝ) / (hP.routeDrawing e r hedge).size (σ (comp k))) ∧
        γ k (at' k n) ∈ vertices (boundary (T.image (Finset.image q))) ∧
        ((0 < cos ((G (comp k)).carried (levelTime (G (comp k)) (num k) n)) ↔ Even (num k)) →
          MeetsInRay (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space)) S₁.space
            (⋃ t ∈ S₁.white ((Frame.ofDiagram h).under k), convexHull ℝ (t : Set Space))
            S₁.linkSet (γ k (at' k n))) ∧
        (¬(0 < cos ((G (comp k)).carried (levelTime (G (comp k)) (num k) n)) ↔ Even (num k)) →
          MeetsInRay (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space)) S₁.space
            (⋃ t ∈ S₁.black k, convexHull ℝ (t : Set Space))
            S₁.linkSet (γ k (at' k n))) := fun k n hn => by
    obtain ⟨hsin, hs01, hsI, -⟩ := levelTime_spec (hF.targetTimes (comp k)) (hI k).1 hn
    obtain ⟨hin, hneg, a, ha0, ha1, hmem, hside⟩ := exists_step_of_level h hsph
      hred hF (hI k) hsin hs01 hsI (hgap _ _ hsin)
    have hnode : γ k (at' k n) =
        p (comp k) (evenNode (gap (comp k) (levelTime (G (comp k)) (num k) n))) :=
      (hF.node _ _).symm
    have heven : ∀ z, Even (evenNode z) := fun z => by
      unfold evenNode
      split_ifs with g
      exacts [g, Int.even_add_one.2 g]
    obtain ⟨hW1, hB1⟩ := hray (comp k) _ k a (heven _) hneg ha0 ha1 hmem
    refine ⟨hin, by rw [hnode, hbq]; exact hbv _ _, ?_⟩
    rw [hnode, hspace, hlink, hS₁.white_space, hS₁.black_space, image_id, image_id]
    refine ⟨fun g => hW1 fun j hj => ?_, fun g => (hB1 fun j hj => ?_).1⟩ <;>
      have hj := hside j hj <;>
      (by_cases hev : Even (num k) <;> simp only [hev, if_true, if_false, iff_true, iff_false,
        mul_one, mul_neg, neg_mul, not_lt] at g hj) <;> nlinarith
  have hlt : ∀ k n n', n < n' → num k = 0 → n' < (G (comp k)).twistSteps →
      at' k n < at' k n' := fun k n n' hnn g hn' => by
    obtain ⟨a, b, -⟩ := levelTime_spec (hF.targetTimes (comp k)) (hI k).1 (n := n)
      fun _ => hnn.trans hn'
    obtain ⟨a', -⟩ := levelTime_spec (hF.targetTimes (comp k)) (hI k).1 (n := n') fun _ => hn'
    refine hF.evenNode_lt b a (hgap _ _ a) a' (hgap _ _ a') ?_
    have := (G (comp k)).twistSteps_pos
    have := sub_pos.2 (G (comp k)).twistStart_lt
    simp only [levelTime, g, if_true, GermSchedule.twistCrossing]
    gcongr
  have hsweep := fun k => sweep h hsph hred (hI k)
  have hzero : ∀ k, S₁.link k 0 = (hP.layoutCells h hsph hred).link k 0 := fun k => by
    rw [S₁.link_zero, hS₁.axis_zero, id, (hP.layoutCells h hsph hred).link_zero]
  refine S₁.nonempty_trace_of_times hred hemb (by rw [hbq, hlink]; exact hS.boundary_space)
    (fun k => ?_) M hband γ
    (fun k => (vt (comp k) (num k) : ℝ) / (hP.routeDrawing e r hedge).size (σ (comp k)))
    (fun k => (vt (comp k) (num k + 1) : ℝ) / (hP.routeDrawing e r hedge).size (σ (comp k)))
    (fun k => ⟨(hsweep k).1, (hsweep k).2.2.1, (hsweep k).2.2.2.1, by
      rw [hS₁.link_space, image_id]; exact (hsweep k).2.2.2.2⟩)
    (fun x => at' x.1 (endIdx x)) (fun x => at' x.1 (letterIdx x))
    (fun k i j hij => ?_) (fun k i j hji => ?_)
    (fun x => ?_) (fun x => ?_) (fun x hx hp hl => ?_) (fun k => ?_)
  · obtain ⟨m, m', g₀, g₁⟩ := exists_end_node h hsph hred hF (hI k)
    rw [hzero, S₁.link_last, hS₁.axis_last, id, ← (hP.layoutCells h hsph hred).link_last, g₀, g₁,
      hbq]
    exact ⟨hbv _ _, hbv _ _⟩
  · obtain ⟨g, g', -⟩ := hendI ⟨k, i⟩
    exact hlt k _ _ (by simp only [endIdx, letterIdx, g', if_false]; omega) g
      (hletterI ⟨k, j⟩ g)
  · obtain ⟨g, g', hi⟩ := hendI ⟨k, i⟩
    exact hlt k _ _ (by simp only [endIdx, letterIdx, g', if_false]; omega) g hi
  · obtain ⟨g, g', hi⟩ := hendI x
    obtain ⟨hin, hv, hW, -⟩ := hmark x.1 (endIdx x) fun _ => hi
    refine ⟨hin, hv, hW ?_⟩
    rw [(levelTime_spec (hF.targetTimes _) (hI x.1).1 fun _ => hi).2.2.2]
    simp [g, g', endIdx, pow_mul]
  · obtain ⟨hin, hv, -, hB⟩ := hmark x.1 (letterIdx x) (hletterI x)
    refine ⟨hin, hv, hB ?_⟩
    rw [(levelTime_spec (hF.targetTimes _) (hI x.1).1 (hletterI x)).2.2.2]
    by_cases g : num x.1 = 0
    · by_cases g' : (G (comp x.1)).degree = 0 <;> simp [g, g', letterIdx, pow_succ, pow_mul]
    · obtain ⟨j, hje⟩ : ∃ j, num x.1 = j + 1 := ⟨num x.1 - 1, by omega⟩
      simp only [g, if_false]
      rw [hje, Nat.add_sub_cancel, Nat.even_add_one]
      rcases Nat.even_or_odd j with hev | hev
      · simp [hev.neg_one_pow, hev]
      · simp [hev.neg_one_pow, Nat.not_even_iff_odd.2 hev]
  · rw [hlink] at hx
    rw [hlink, hspace]
    refine hplain x hx fun i n hn hneg hxe => ?_
    obtain ⟨s, hs01, hsin, k', m, hk', hkm⟩ := hF.exists_zero_of_change hn hS.even hneg
    have hper : p i (evenNode k') = x := by
      rw [← hxe, ← hkm]
      exact ((hS.periodic i).1.int_mul m _).symm
    have heg : gap i s = k' := by
      have g := hgap i s hsin
      have := (hF.strictMono i).lt_iff_lt.1 (g.1.trans hk'.2)
      have := (hF.strictMono i).lt_iff_lt.1 (hk'.1.trans g.2)
      omega
    obtain ⟨l, v, hl', hv, rfl⟩ : ∃ l v, l < (hP.routeDrawing e r hedge).visitCount (σ i) ∧
        (l = 0 → v < (G i).twistSteps) ∧ s = levelTime (G i) l v := by
      rw [← (hF.targetTimes i).visitCount]
      rcases ((G i).sin_carried_eq_zero_iff (Ioo_subset_Icc_self hs01)).1 hsin with
        ⟨v, hv, rfl⟩ | ⟨j, hj, rfl⟩
      · exact ⟨0, v, by omega, fun _ => hv, rfl⟩
      · exact ⟨j + 1, 0, by omega, fun g => absurd g (Nat.succ_ne_zero j),
          by simp [levelTime]⟩
    obtain ⟨k, rfl, rfl⟩ := hcover i l hl'
    have hat : γ k (at' k v) = x := by
      refine (hF.node _ _).symm.trans ?_
      simp only [heg, hper]
    by_cases g : num k = 0
    · have hv' := hv g
      rw [hsteps] at hv'
      by_cases hd : (G (comp k)).degree = 0
      · rw [if_pos hd] at hv'
        refine hl ⟨k, ⟨0, by rw [hletters]; simp [g, hd]⟩⟩ ?_
        simpa [letterIdx, hd, show (0 : ℕ) = v by omega] using hat
      · rw [if_neg hd] at hv'
        rcases Nat.even_or_odd' v with ⟨u, rfl | rfl⟩
        · refine hp ⟨k, ⟨u, by rw [hends, if_pos g]; omega⟩⟩ ?_
          simpa [endIdx] using hat
        · refine hl ⟨k, ⟨u, by rw [hletters, if_pos ⟨g, hd⟩]; omega⟩⟩ ?_
          simpa [letterIdx, hd] using hat
    · have hlv : ∀ v', at' k v' = at' k v := fun v' => by
        simp only [at', levelTime, g, if_false]
      refine hl ⟨k, ⟨0, by rw [hletters]; simp [g]⟩⟩ ?_
      exact (congrArg (γ k) (hlv _)).trans hat
  · rw [hzero, hspace]
    have h0 : (hP.layoutCells h hsph hred).link k 0 = P.spotPoint (.over k.1) := by
      show P.spotPoint (P.routeSpot (Frame.overSlot k) 0) = _
      obtain ⟨x, b⟩ := k
      cases b <;> simp [routeSpot, endSpot, Frame.overSlot]
    rw [h0]
    exact (hpar k.1).mono fun y hy hyM hyS => by
      simpa [← hS₁.parity_apply y] using hy hyM hyS

/-- **The first reading.** Cells of a germ, the white surface of the second ones being the
scheduled strip: some numbers of endpoints, together the degrees, have traces in the first cells
of every small motion of the second cells in general position. -/
theorem exists_firstTraces {C' : Type*} {F' : Frame C'} {B : FrameCells F' Space}
    {A : FrameCells (Frame.ofDiagram h) Space}
    (hS : hP.StripAlong h hsph hred Z p S c B.whiteTriangles) (hc : S c = spoke)
    (hA : FrameCells.IsImage id (hP.layoutCells h hsph hred) A) :
    ∃ n : Fin D.numCrossings × Bool → ℕ, ∑ k, n k = ∑ i, (G i).degree ∧
      ∀ᶠ q : Space → Space in 𝓝 id, (∀ v ∈ A.linkSet, q v = v) →
        Set.InjOn q (vertices B.triangles : Set Space) →
        (∀ v ∈ vertices B.triangles, v ∉ A.linkSet → q v 2 ≠ 0) →
        ∀ B' : FrameCells F' Space,
          B'.whiteTriangles = B.whiteTriangles.image (Finset.image q) →
          A.IsTransverse B'.whiteTriangles →
          ∀ M : Marks (Frame.ofDiagram h), (∀ x, M.band x = false) → M.numEnds = n →
            Nonempty (A.Trace B'.whiteTriangles M) := by
  refine ⟨hP.firstEnds e r hedge σ start G, sum_firstEnds hF.targetTimes, ?_⟩
  have hlink : A.linkSet = (hP.layoutCells h hsph hred).linkSet := by
    rw [hA.linkSet_eq, image_id]
  have hsub : (vertices B.whiteTriangles : Set Space) ⊆ (vertices B.triangles : Set Space) :=
    fun v hv => by
      obtain ⟨t, ht, hvt⟩ := mem_vertices.1 hv
      exact mem_vertices.2
        ⟨t, (B.mem_triangles t).2 (.inl (FrameCells.mem_whiteTriangles.1 ht)), hvt⟩
  filter_upwards [hF.eventually_nonempty_trace h hS hc] with q hq hfix hinj hav B' hB' htr M hM hn
  rw [hlink] at hfix hav
  rw [hB'] at htr ⊢
  exact hq hfix (hinj.mono hsub) htr.isEmbedded (fun v hv hvl => hav v (hsub hv) hvl) A hA M hM hn

end IsScheduled

end Canon.UnorientedDiagram.Layout.IsValid
