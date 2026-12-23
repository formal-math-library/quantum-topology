import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.EdgeSweep
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Germ
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.GermLayout
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.GermSpokes
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.MarkWindows
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.SecondGerms

/-!
# The trace of the fixed surface in the moved cells

A germ carries the edges of the link of the source onto the intervals between the times of its
visits. The nodes next to the level times at which a strip leans to white are the marks on these
intervals: there the white surface of the target meets the moved cells in a ray, and elsewhere in
the link only. So it has a trace with as many endpoints on each edge as the schedules say.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.IsTargetTimes.leansTo_of_level`
* `Canon.UnorientedDiagram.Layout.IsValid.Germ.exists_sweeps`
* `Canon.UnorientedDiagram.Layout.IsValid.Germ.eventually_secondTraces`
-/

noncomputable section

open Set Real Filter Function
open scoped Topology

namespace Canon.UnorientedDiagram.Layout.IsValid

open Canon Canon.Flyping

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {D : UnorientedDiagram} {P : D.Layout} {hP : P.IsValid} {E : LinkDiagram}
  {e : Fin E.numCrossings ≃ Fin D.numCrossings} {r : Fin E.numCrossings → Bool}
  {hedge : ∀ x, slotEquiv e r (E.edge x) =
    D.edge (slotEquiv (D := E.toUnorientedDiagram) e r x)}

open Classical in
/-- **The side of the spokes at a level time**: white for the times of `LeansWhite`, black for all
others. -/
theorem IsTargetTimes.leansTo_of_level {i : Fin (hP.routeDrawing e r hedge).numPolygons}
    {start : ℕ} {σ : GermSchedule} {vt : ℕ → ℕ}
    (hT : hP.IsTargetTimes e r hedge i start σ vt) {p S : ℤ → Space} {k : ℤ} {c : Bool} {x : ℝ}
    (h0 : sin ((bif c then σ.carried else σ.companion) x) = 0) {n : ℤ} {l : ℕ}
    {w : Fin E.numCrossings × Bool} {a : ℕ} (hl : l ≤ 2 * σ.halfEdges + 1)
    (hw : (hP.routeDrawing e r hedge).place i (start + vt l) =
      (hP.routeDrawing e r hedge).atVisit w)
    (hx : x ∈ Ioo ((n : ℝ) + (vt l : ℝ) / (hP.routeDrawing e r hedge).size i)
      ((n : ℝ) + (vt (l + 1) : ℝ) / (hP.routeDrawing e r hedge).size i))
    (ha : 0 < a) (ha' : a + 1 < P.routeLength (Frame.overSlot (linkEdge e r w)))
    (hp : p k ∈ openSegment ℝ (P.spotPoint (P.routeSpot (Frame.overSlot (linkEdge e r w)) a))
      (P.spotPoint (P.routeSpot (Frame.overSlot (linkEdge e r w)) (a + 1))))
    (hlat : ∀ j ∈ Icc (k - 1) (k + 1),
      0 < cos ((bif c then σ.carried else σ.companion) x) *
        (if startsOver e r w then 1 else -1) *
        latticeCoord 0 (P.routeStep (Frame.overSlot (linkEdge e r w)) a + 1) (S j)) :
    P.LeansTo (if σ.LeansWhite c (Int.fract x) then 1 else -1) p S k := by
  set m : ℝ := (((hP.routeDrawing e r hedge).size i : ℕ) : ℝ)
  have hm : 0 < m := Nat.cast_pos.2 ((hP.routeDrawing e r hedge).size_pos i)
  have hmono := hT.strictMono_vt
  have hv0 : (0 : ℝ) ≤ (vt l : ℝ) / m := by positivity
  have hv1 : (vt (l + 1) : ℝ) / m ≤ 1 := by
    rw [div_le_one hm]
    have h2 : vt (l + 1) ≤ (hP.routeDrawing e r hedge).size i :=
      (hmono.monotone (by omega)).trans hT.vt_last.le
    exact Nat.cast_le.2 h2
  have hfl : ⌊x⌋ = n := Int.floor_eq_iff.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hfr : Int.fract x = x - n := by rw [Int.fract, hfl]
  set y := Int.fract x with hy
  obtain ⟨es, ec⟩ := σ.sin_cos_add_intCast c y n
  have hxy : y + n = x := by linarith
  rw [hxy] at es ec
  obtain ⟨w', hw', hs'⟩ := hT.visit l (by omega)
  obtain rfl : w = w' := congrArg Sigma.fst (hw.symm.trans hw')
  refine leansTo_of_lean ha ha' hp hlat ?_
  rw [ec, hs']
  have hcase := σ.level_cases c ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ (es.symm.trans h0)
  have hc0 : cos ((bif c then σ.carried else σ.companion) y) ≠ 0 := fun g => by
    have := sin_sq_add_cos_sq ((bif c then σ.carried else σ.companion) y)
    rw [es.symm.trans h0, g] at this
    norm_num at this
  have hlo : (vt l : ℝ) / m < y := by linarith [hx.1]
  have hhi : y < (vt (l + 1) : ℝ) / m := by linarith [hx.2]
  rcases hcase with ⟨-, hyc, hiff⟩ | ⟨j, hj, hyj, hW, hpos⟩
  · -- on the first edge
    obtain rfl : l = 0 := by
      by_contra hl0
      have h1 : vt 0 + 2 < vt l := (hT.vt_lt 0).trans_le (hmono.monotone (by omega))
      rw [hT.vt_zero, zero_add] at h1
      have h2 : (2 : ℝ) / m ≤ (vt l : ℝ) / m :=
        div_le_div_of_nonneg_right (by exact_mod_cast h1.le) hm.le
      linarith [hT.first_edge.2]
    simp only [Even.zero, decide_true, if_true, mul_one]
    split_ifs with hW
    · rw [one_mul]
      exact hiff.1 hW
    · rw [neg_one_mul, neg_pos]
      exact (not_lt.1 fun g => hW (hiff.2 g)).lt_of_ne hc0
  · -- on a later edge
    have h1 := (hT.later_edge j hj).1.trans hyj.1
    have h2 := hyj.2.trans (hT.later_edge j hj).2
    have h3 : vt (j + 1) + 2 < vt (j + 2) := hT.vt_lt (j + 1)
    obtain rfl : l = j + 1 := by
      rcases lt_trichotomy l (j + 1) with g | g | g
      · have h4 : (vt (l + 1) : ℝ) / m ≤ ((vt (j + 1) + 1 : ℕ) : ℝ) / m :=
          div_le_div_of_nonneg_right
            (Nat.cast_le.2 ((hmono.monotone g).trans (Nat.le_succ _))) hm.le
        linarith
      · exact g
      · have h4 : ((vt (j + 1) + 2 : ℕ) : ℝ) / m ≤ (vt l : ℝ) / m :=
          div_le_div_of_nonneg_right
            (Nat.cast_le.2 (h3.le.trans (hmono.monotone g))) hm.le
        linarith
    rw [if_neg hW, neg_one_mul, neg_pos]
    rcases Nat.even_or_odd j with he | ho
    · rw [he.neg_one_pow, one_mul] at hpos
      simpa [Nat.even_add_one, he, hy] using hpos
    · rw [ho.neg_one_pow, neg_one_mul, neg_pos] at hpos
      simpa [Nat.even_add_one, Nat.not_even_iff_odd.2 ho, hy] using hpos

variable {D' : UnorientedDiagram} {P' : D'.Layout} {hP' : P'.IsValid} {E' : LinkDiagram}
  {e' : Fin E'.numCrossings ≃ Fin D'.numCrossings} {r' : Fin E'.numCrossings → Bool}
  {hedge' : ∀ x, slotEquiv e' r' (E'.edge x) =
    D'.edge (slotEquiv (D := E'.toUnorientedDiagram) e' r' x)}

namespace Germ

/-- The curve of the target, read from the start of a component, is continuous. -/
theorem continuous_curve (G : Germ hP hP' e r hedge e' r' hedge') (i) :
    Continuous fun τ : ℝ => Polygon.curve ((hP.routeDrawing e r hedge).size (G.component i))
      ((hP.routeDrawing e r hedge).polygon (G.component i))
      (Polygon.uniformTime ((hP.routeDrawing e r hedge).size (G.component i))) (max · 0)
      (τ + (G.targetStart i : ℝ) / (hP.routeDrawing e r hedge).size (G.component i)) :=
  (Polygon.isTimed_uniformTime ((hP.routeDrawing e r hedge).size_pos _)
    ((hP.routeDrawing e r hedge).polygon_size _)).continuous_curve.comp (by fun_prop)

/-- The curve of the target is periodic. -/
theorem curve_add_intCast (G : Germ hP hP' e r hedge e' r' hedge') (i) (τ : ℝ) (m : ℤ) :
    Polygon.curve ((hP.routeDrawing e r hedge).size (G.component i))
      ((hP.routeDrawing e r hedge).polygon (G.component i))
      (Polygon.uniformTime ((hP.routeDrawing e r hedge).size (G.component i))) (max · 0)
      (τ + m + (G.targetStart i : ℝ) / (hP.routeDrawing e r hedge).size (G.component i)) =
    Polygon.curve ((hP.routeDrawing e r hedge).size (G.component i))
      ((hP.routeDrawing e r hedge).polygon (G.component i))
      (Polygon.uniformTime ((hP.routeDrawing e r hedge).size (G.component i))) (max · 0)
      (τ + (G.targetStart i : ℝ) / (hP.routeDrawing e r hedge).size (G.component i)) := by
  rw [add_right_comm, ← mul_one (m : ℝ), ((Polygon.curve_periodic (max · 0)).int_mul m) _]

/-- The curves of the target meet only in whole periods. -/
theorem curve_inj (G : Germ hP hP' e r hedge e' r' hedge') (i j) (s u : ℝ)
    (h : Polygon.curve ((hP.routeDrawing e r hedge).size (G.component i))
        ((hP.routeDrawing e r hedge).polygon (G.component i))
        (Polygon.uniformTime ((hP.routeDrawing e r hedge).size (G.component i))) (max · 0)
        (s + (G.targetStart i : ℝ) / (hP.routeDrawing e r hedge).size (G.component i)) =
      Polygon.curve ((hP.routeDrawing e r hedge).size (G.component j))
        ((hP.routeDrawing e r hedge).polygon (G.component j))
        (Polygon.uniformTime ((hP.routeDrawing e r hedge).size (G.component j))) (max · 0)
        (u + (G.targetStart j : ℝ) / (hP.routeDrawing e r hedge).size (G.component j))) :
    i = j ∧ ∃ m : ℤ, u = s + m := by
  obtain ⟨hij, m, hm⟩ := (hP.routeDrawing e r hedge).curve_inj h
  obtain rfl := G.component.injective hij
  exact ⟨rfl, m, by linarith⟩

/-- The times of the nodes a period apart differ by one. -/
theorem time_node_add (G : Germ hP hP' e r hedge e' r' hedge') {N : ℕ} (hN : (N : ℝ) ≠ 0) (i)
    (k m : ℤ) :
    G.time i (((k + m * N : ℤ) : ℝ) / N) = G.time i ((k : ℝ) / N) + m := by
  rw [show ((k + m * N : ℤ) : ℝ) / N = (k : ℝ) / N + m by push_cast; field_simp,
    add_intCast_of_add_one (G.time_add_one i), mul_one]

open TriangleSurface PLDisc in
/-- **The sweeps of the edges.** Each edge of the moved cells is swept once by the curve of the
target between two visits of the source, and ends at nodes of these visits. -/
theorem exists_sweeps (G : Germ hP hP' e r hedge e' r' hedge')
    (h' : D'.IsAlternating) (hsph' : (Frame.ofDiagram h').IsSpherical)
    (hred' : (Frame.ofDiagram h').IsReduced) {N : ℕ} [NeZero N] (hN2 : 2 < N) (hNeven : Even N)
    (hsource : ∀ i, ∀ j : ℤ, ∃ k : ℤ,
      (2 * k : ℝ) / N = j / (hP'.routeDrawing e' r' hedge').size i) :
    let Q := hP.routeDrawing e r hedge
    let Q' := hP'.routeDrawing e' r' hedge'
    let σ := G.schedule
    let t := fun i (k : ℤ) => G.time i (k / N)
    let γ : Fin Q'.numPolygons → ℝ → Space := fun i τ =>
      Polygon.curve (Q.size (G.component i)) (Q.polygon (G.component i))
        (Polygon.uniformTime (Q.size (G.component i))) (max · 0)
        (τ + (G.targetStart i : ℝ) / Q.size (G.component i))
    let p := sampled N fun i t => γ i (G.time i t)
    ∀ (H : Space ≃ₜ Space),
    H '' (⋃ i, Polygon.pointSet (Q'.size i) (Q'.polygon i)) =
      ⋃ i, Polygon.pointSet (Q.size i) (Q.polygon i) →
    (∀ i, ∀ k : ℤ, H (Polygon.curve (Q'.size i) (Q'.polygon i) (Polygon.uniformTime (Q'.size i))
      (max · 0) ((k : ℝ) / N + (G.sourceStart i : ℝ) / Q'.size i)) = p i k) →
    ∀ (B : FrameCells (Frame.ofDiagram h').mirror Space),
    (hP'.layoutCells h' hsph' hred').mirror.IsImage H B →
    ∃ place : Fin D'.numCrossings × Bool → Σ i, Fin ((σ i).lastVisit + 1),
      Surjective place ∧
      (∀ k, InjOn (γ (place k).1)
        (Icc ((σ (place k).1).z ((place k).2 : ℕ))
          ((σ (place k).1).visitEnd ((place k).2 : ℕ))) ∧
        γ (place k).1 '' Icc ((σ (place k).1).z ((place k).2 : ℕ))
            ((σ (place k).1).visitEnd ((place k).2 : ℕ)) =
          ⋃ ε ∈ chainEdges (B.link k) (B.linkLength k), convexHull ℝ (ε : Set Space)) ∧
      ∀ k j, (j = 0 ∨ j = B.linkLength k) → ∃ i, ∃ l ≤ (σ i).lastVisit,
        ∃ q : ℤ, Even q ∧ t i q = (σ i).z l ∧ B.link k j = p i q := by
  intro Q Q' σ t γ p H himage hnode B hB
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  let γ' : Fin Q'.numPolygons → ℝ → Space := fun i τ =>
    Polygon.curve (Q'.size i) (Q'.polygon i) (Polygon.uniformTime (Q'.size i)) (max · 0)
      (τ + (G.sourceStart i : ℝ) / Q'.size i)
  have hγc : ∀ i, Continuous (γ i) := G.continuous_curve
  have hγp : ∀ i (τ : ℝ) (m : ℤ), γ i (τ + m) = γ i τ := G.curve_add_intCast
  have hγinj : ∀ i j s u, γ i s = γ j u → i = j ∧ ∃ m : ℤ, u = s + m := G.curve_inj
  have htN : ∀ i (k m : ℤ), t i (k + m * N) = t i k + m := G.time_node_add hN0
  have hp : ∀ i k, p i k = γ i (t i k) := fun i k => rfl
  have hvisit' : ∀ i, ∀ k < Q'.size i, ((Q'.place i (G.sourceStart i + k)).2 : ℕ) = 0 ↔
      ∃ l ≤ (σ i).lastVisit, ((G.sourceTime i l : ℚ) : ℝ) = (k : ℝ) / Q'.size i := by
    intro i k hk
    refine (G.sourceTime_visit i k hk).trans (exists_congr fun l => and_congr_right fun _ => ?_)
    rw [← Rat.cast_natCast (α := ℝ) k, ← Rat.cast_natCast (α := ℝ) (Q'.size i), ← Rat.cast_div,
      Rat.cast_inj]
  obtain ⟨place, hplace, hsweep⟩ := hP'.exists_edgeSweep e' r' hedge' h' hsph' hred'
    (last := fun i => (σ i).lastVisit) (tm := fun i l => (G.sourceTime i l : ℝ))
    G.visitCount_source (fun i l hl => Rat.cast_lt.2 (G.sourceTime_lt i l hl)) hvisit'
  have hks : ∀ i l, ∃ k : ℤ, l ≤ (σ i).lastVisit →
      ((2 * k : ℤ) : ℝ) / N = G.sourceTime i l := fun i l => by
    by_cases hl : l ≤ (σ i).lastVisit
    · obtain ⟨j, -, -, -, hj⟩ := Q'.exists_visit_of_time (start := G.sourceStart)
        (tm := fun i l => (G.sourceTime i l : ℝ)) G.visitCount_source hvisit' i hl
      obtain ⟨k, hk⟩ := hsource i j
      exact ⟨k, fun _ => by push_cast at hk ⊢; exact hk.trans hj.symm⟩
    · exact ⟨0, fun g => absurd g hl⟩
  choose ks hks using hks
  have hvnode : ∀ i, ∀ l ≤ (σ i).lastVisit, t i (2 * ks i l) = (σ i).z l := fun i l hl => by
    show G.time i _ = _
    rw [hks i l hl]
    exact G.time_sourceTime i l hl
  have hends : ∀ i, ∀ l ≤ (σ i).lastVisit, ∃ k' : ℤ, Even k' ∧
      ((k' : ℝ) / N = if l < (σ i).lastVisit then (G.sourceTime i (l + 1) : ℝ)
        else G.sourceTime i 0 + 1) ∧
      t i k' = (σ i).visitEnd l ∧
      ∃ l' ≤ (σ i).lastVisit, p i k' = p i (2 * ks i l') := fun i l hl => by
    by_cases hll : l < (σ i).lastVisit
    · exact ⟨2 * ks i (l + 1), even_two_mul _, by rw [if_pos hll, hks i _ hll],
        by rw [hvnode i _ hll, GermSchedule.visitEnd, if_pos hll], l + 1, hll, rfl⟩
    · refine ⟨2 * ks i 0 + 1 * N,
        (even_two_mul _).add (((Int.even_coe_nat N).2 hNeven).mul_left _), ?_, ?_, 0,
        Nat.zero_le _, by rw [hp, hp, htN, hγp]⟩
      · rw [if_neg hll, ← hks i 0 (Nat.zero_le _)]
        push_cast
        field_simp
      · rw [htN, hvnode i 0 (Nat.zero_le _), GermSchedule.visitEnd, if_neg hll, Int.cast_one]
  let placeB : Fin D'.numCrossings × Bool → Σ i, Fin ((σ i).lastVisit + 1) :=
    fun k => place ((Frame.ofDiagram h').mirror.under k)
  have hsweepB : ∀ k, InjOn (γ (placeB k).1)
      (Icc ((σ (placeB k).1).z ((placeB k).2 : ℕ))
        ((σ (placeB k).1).visitEnd ((placeB k).2 : ℕ))) ∧
      γ (placeB k).1 '' Icc ((σ (placeB k).1).z ((placeB k).2 : ℕ))
          ((σ (placeB k).1).visitEnd ((placeB k).2 : ℕ)) =
        ⋃ ε ∈ chainEdges (B.link k) (B.linkLength k), convexHull ℝ (ε : Set Space) := by
    intro k
    obtain ⟨hinj', himg'⟩ := hsweep ((Frame.ofDiagram h').mirror.under k)
    set i := (placeB k).1
    set l := ((placeB k).2 : ℕ)
    have hl : l ≤ (σ i).lastVisit := Nat.lt_succ_iff.1 (placeB k).2.isLt
    obtain ⟨k', -, hk'1, hk'2, -⟩ := hends i l hl
    change InjOn (γ' i) (Icc (G.sourceTime i l : ℝ) (if l < (σ i).lastVisit then
      (G.sourceTime i (l + 1) : ℝ) else G.sourceTime i 0 + 1)) at hinj'
    change γ' i '' Icc (G.sourceTime i l : ℝ) (if l < (σ i).lastVisit then
      (G.sourceTime i (l + 1) : ℝ) else G.sourceTime i 0 + 1) = _ at himg'
    rw [← hk'1, ← hks i l hl] at hinj' himg'
    have hzv := (σ i).z_lt_visitEnd hl
    have hle : 2 * ks i l ≤ k' := by
      rw [← hvnode i l hl, ← hk'2] at hzv
      have := (G.strictMono_time i).lt_iff_lt.1 hzv
      rw [div_lt_div_iff_of_pos_right (lt_of_le_of_ne (Nat.cast_nonneg N) hN0.symm)] at this
      exact (Int.cast_lt.1 this).le
    have hwidth := (σ i).visitEnd_le hl
    have harc : H '' (γ' i '' Icc (((2 * ks i l : ℤ) : ℝ) / N) ((k' : ℝ) / N)) =
        γ i '' Icc ((σ i).z l) ((σ i).visitEnd l) := by
      have key := Q.image_curve_Icc Q' G.component G.sourceStart G.targetStart G.continuous_time
        G.strictMono_time G.time_add_one H hN2 himage hnode i hle
      simp only [← image_add_const_Icc, image_image] at key
      simp only [← hvnode i l hl, ← hk'2, image_image]
      exact key
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      obtain ⟨-, m, hm⟩ := hγinj _ _ _ _ huv
      have hm1 : |(m : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
      have hm2 : m = 0 ∨ m = 1 ∨ m = -1 := by
        obtain ⟨a, b⟩ := abs_le.1 hm1
        have : -1 ≤ m := by exact_mod_cast a
        have : m ≤ 1 := by exact_mod_cast b
        omega
      rcases hm2 with rfl | hm2
      · simpa using hm.symm
      -- otherwise the edge would be a whole period
      exfalso
      have hfull : (σ i).visitEnd l = (σ i).z l + 1 := by
        rcases hm2 with rfl | rfl <;> push_cast at hm <;>
          linarith [hu.1, hu.2, hv.1, hv.2]
      have heq : H (γ' i (((2 * ks i l : ℤ) : ℝ) / N)) = H (γ' i ((k' : ℝ) / N)) := by
        rw [hnode, hnode, hp, hp, hvnode i l hl, hk'2, hfull]
        simpa using (hγp i ((σ i).z l) 1).symm
      have hlek : ((2 * ks i l : ℤ) : ℝ) / N ≤ (k' : ℝ) / N :=
        div_le_div_of_nonneg_right (Int.cast_le.2 hle) (Nat.cast_nonneg N)
      have h2 := hinj' (left_mem_Icc.2 hlek) (right_mem_Icc.2 hlek) (H.injective heq)
      rw [← hvnode i l hl, ← hk'2] at hzv
      exact hzv.ne (congrArg (G.time i) h2)
    · rw [← harc, himg', hB.link_space]
      simp only [FrameCells.mirror, chainEdges_rev]
  refine ⟨placeB, hplace.surjective.comp (Frame.ofDiagram h').mirror.under.surjective, hsweepB,
    fun k j hj => ?_⟩
  -- the ends of the edges
  obtain ⟨hinjk, himgk⟩ := hsweepB k
  set i := (placeB k).1
  set l := ((placeB k).2 : ℕ)
  have hl : l ≤ (σ i).lastVisit := Nat.lt_succ_iff.1 (placeB k).2.isLt
  have hzv := (σ i).z_lt_visitEnd hl
  obtain ⟨φ, hφmono, hφ, hφin⟩ := B.exists_chainTime k hzv (hγc i).continuousOn hinjk himgk
  have hjn : j ≤ B.linkLength k := by rcases hj with rfl | rfl <;> omega
  obtain ⟨τ, hτ, hτj⟩ : B.link k j ∈ γ i '' Icc ((σ i).z l) ((σ i).visitEnd l) := by
    rw [himgk]
    obtain ⟨ε, hε, hjε⟩ := exists_mem_chainEdges (p := B.link k) (B.linkLength_pos k) hjn
    exact mem_biUnion hε (subset_convexHull ℝ _ (Finset.mem_coe.2 hjε))
  rcases hτ.1.eq_or_lt with rfl | h1
  · exact ⟨i, l, hl, _, even_two_mul _, hvnode i l hl, by rw [← hτj, hp, hvnode i l hl]⟩
  rcases hτ.2.eq_or_lt with rfl | h2
  · obtain ⟨k', -, -, hk'2, l', hl', hpk⟩ := hends i l hl
    exact ⟨i, l', hl', _, even_two_mul _, hvnode i l' hl',
      by rw [← hτj, ← hpk, hp, hk'2]⟩
  exfalso
  obtain ⟨g0, g1⟩ := hφin τ ⟨h1, h2⟩
  have e1 : chainPoint (B.link k) (B.linkLength k) (φ τ) =
      chainPoint (B.link k) (B.linkLength k) (j : ℝ) := by
    rw [hφ τ hτ, hτj, chainPoint_natCast hjn]
  have e2 := B.chainPoint_link_injOn k ⟨g0.le, g1.le⟩
    ⟨Nat.cast_nonneg j, Nat.cast_le.2 hjn⟩ e1
  rcases hj with rfl | rfl
  · rw [Nat.cast_zero] at e2; linarith
  · linarith

open TriangleSurface PLDisc in
/-- **The trace of the fixed surface in the moved cells.** On a fine mesh, for cells of a germ
whose strips change sides at the level times with the lean of the cosine, and stand at the
visits, the white surface of the target has a trace in the cells moved a little, with as many
endpoints as the degree on the last interval of each component. -/
theorem eventually_secondTraces (G : Germ hP hP' e r hedge e' r' hedge') (h : D.IsAlternating)
    (hsph : (Frame.ofDiagram h).IsSpherical) (hred : (Frame.ofDiagram h).IsReduced)
    (h' : D'.IsAlternating) (hsph' : (Frame.ofDiagram h').IsSpherical)
    (hred' : (Frame.ofDiagram h').IsReduced) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N →
      (∀ i, ∀ j : ℤ, ∃ k : ℤ,
        (2 * k : ℝ) / N = j / (hP'.routeDrawing e' r' hedge').size i) →
      let Q := hP.routeDrawing e r hedge
      let Q' := hP'.routeDrawing e' r' hedge'
      let p := sampled N fun i t => Polygon.curve (Q.size (G.component i))
        (Q.polygon (G.component i)) (Polygon.uniformTime (Q.size (G.component i))) (max · 0)
        (G.time i t + (G.targetStart i : ℝ) / Q.size (G.component i))
      let α := fun (c : Bool) i => bif c then (G.schedule i).carried else (G.schedule i).companion
      let t := fun i (k : ℤ) => G.time i (k / N)
      ∀ (H : Space ≃ₜ Space),
      H '' (⋃ i, Polygon.pointSet (Q'.size i) (Q'.polygon i)) =
        ⋃ i, Polygon.pointSet (Q.size i) (Q.polygon i) →
      (∀ i, ∀ k : ℤ, H (Polygon.curve (Q'.size i) (Q'.polygon i) (Polygon.uniformTime (Q'.size i))
        (max · 0) ((k : ℝ) / N + (G.sourceStart i : ℝ) / Q'.size i)) = p i k) →
      ∀ {Z : Finset (Fin Q'.numPolygons × Fin N)} {S : Bool → Fin Q'.numPolygons → ℤ → Space}
        (A : FrameCells (Frame.ofDiagram h) Space)
        (B : FrameCells (Frame.ofDiagram h').mirror Space),
      (hP.layoutCells h hsph hred).IsImage id A →
      (hP'.layoutCells h' hsph' hred').mirror.IsImage H B →
      IsGermCells Z p S A B →
      hP.StripAlong h hsph hred Z p S true B.whiteTriangles →
      hP.StripAlong h hsph hred Z p S false B.mirror.whiteTriangles →
      (∀ c i k, S c i (k - 1) 2 * S c i (k + 1) 2 < 0 ↔
        ∃ x ∈ Ioo (t i (k - 1)) (t i (k + 1)), sin (α c i x) = 0) →
      (∀ c i k, Even k → ∀ x ∈ Ioo (t i (k - 1)) (t i (k + 1)), sin (α c i x) = 0 →
        ∃ (n : ℤ) (l : ℕ) (w : Fin E.numCrossings × Bool) (a : ℕ),
          l ≤ 2 * (G.schedule i).halfEdges + 1 ∧
          Q.place (G.component i) (G.targetStart i + G.visit i l) = Q.atVisit w ∧
          x ∈ Ioo ((n : ℝ) + (G.visit i l : ℝ) / Q.size (G.component i))
            ((n : ℝ) + (G.visit i (l + 1) : ℝ) / Q.size (G.component i)) ∧
          0 < a ∧ a + 1 < P.routeLength (Frame.overSlot (linkEdge e r w)) ∧
          p i k ∈ openSegment ℝ (P.spotPoint (P.routeSpot (Frame.overSlot (linkEdge e r w)) a))
            (P.spotPoint (P.routeSpot (Frame.overSlot (linkEdge e r w)) (a + 1))) ∧
          ∀ j ∈ Icc (k - 1) (k + 1),
            0 < cos (α c i x) * (if startsOver e r w then 1 else -1) * latticeCoord 0
              (P.routeStep (Frame.overSlot (linkEdge e r w)) a + 1) (S c i j)) →
      (∀ i k, Even k → (∃ l ≤ (G.schedule i).lastVisit, t i k = (G.schedule i).z l) →
        ∃ (K : Fin D.numCrossings × Bool) (a : ℕ), 0 < a ∧
          a + 1 < P.routeLength (Frame.overSlot K) ∧
          p i k ∈ openSegment ℝ (P.spotPoint (P.routeSpot (Frame.overSlot K) a))
            (P.spotPoint (P.routeSpot (Frame.overSlot K) (a + 1))) ∧
          (∀ c, ∀ j ∈ Icc (k - 1) (k + 1), 0 < S c i j 2) ∧ S false i k = S true i k ∧
          (∀ d, ∀ j ∈ Icc (k - 1) (k + 1), latticeCoord 0 d (S true i j) = 0) ∧
          latticeCoord 0 (P.routeStep (Frame.overSlot K) a + 1) (S false i (k - 1)) *
            latticeCoord 0 (P.routeStep (Frame.overSlot K) a + 1) (S false i (k + 1)) < 0) →
      ∃ n' : Fin D'.numCrossings × Bool → ℕ,
        ∀ᶠ q : Space → Space in 𝓝 id, (∀ v ∈ A.linkSet, q v = v) →
          Set.InjOn q (vertices B.triangles : Set Space) →
          (∀ v ∈ vertices B.triangles, v ∉ A.linkSet → q v 2 ≠ 0) →
          ∀ B' : FrameCells (Frame.ofDiagram h').mirror Space, B'.linkSet = A.linkSet →
            (∀ k, B'.white k = (B.white k).image (Finset.image q)) →
            (∀ k, B'.black k = (B.black k).image (Finset.image q)) →
            (∃ Φ : Space ≃ₜ Space, B.IsImage Φ B' ∧
              LipschitzWith (4⁻¹ : NNReal) (fun x => Φ x - x) ∧ Set.EqOn Φ id A.linkSet) →
            ∀ M : Marks (Frame.ofDiagram h').mirror, (∀ c, M.band c = false) → M.numEnds = n' →
              Nonempty (B'.Trace A.whiteTriangles M) := by
  classical
  filter_upwards [eventually_gt_atTop 2, eventually_all.2 fun i =>
    (G.schedule i).eventually_windows (G.strictMono_time i) (G.time_add_one i)
      (G.continuous_time i)] with N hN2 hwin
  intro _ hNeven hsource Q Q' p α t H himage hnode Z S A B hA hB hAB hw hb hchange hlean hstart
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  let σ := G.schedule
  let γ : Fin Q'.numPolygons → ℝ → Space := fun i τ =>
    Polygon.curve (Q.size (G.component i)) (Q.polygon (G.component i))
      (Polygon.uniformTime (Q.size (G.component i))) (max · 0)
      (τ + (G.targetStart i : ℝ) / Q.size (G.component i))
  have hγc : ∀ i, Continuous (γ i) := G.continuous_curve
  have hγp : ∀ i (τ : ℝ) (m : ℤ), γ i (τ + m) = γ i τ := G.curve_add_intCast
  have hγinj : ∀ i j s u, γ i s = γ j u → i = j ∧ ∃ m : ℤ, u = s + m := G.curve_inj
  have htN : ∀ i (k m : ℤ), t i (k + m * N) = t i k + m := G.time_node_add hN0
  have hp : ∀ i k, p i k = γ i (t i k) := fun i k => rfl
  have hrat : ∀ i c (q : ℚ), sin (α c i (G.time i q)) ≠ 0 := fun i c q => by
    cases c
    exacts [(G.sin_ne_zero i q).2, (G.sin_ne_zero i q).1]
  -- equal nodes
  have hsame : ∀ i i' k k', p i' k' = p i k → i' = i ∧ ∃ m : ℤ, k' = k + m * N := by
    intro i i' k k' hkk
    obtain ⟨rfl, m, hm⟩ := hγinj _ _ _ _ hkk
    refine ⟨rfl, -m, ?_⟩
    have h1 : t i' k' = t i' (k + -m * N) := by rw [htN]; push_cast; linarith
    have h2 := (G.strictMono_time i').injective h1
    rw [div_left_inj' hN0] at h2
    exact_mod_cast h2
  -- the node next to a time
  have hex : ∀ i x, ∃ k : ℤ, (∀ q : ℚ, G.time i q ≠ x) →
      Even k ∧ x ∈ nodeWindow (G.time i) N k := fun i x => by
    by_cases hx : ∀ q : ℚ, G.time i q ≠ x
    · obtain ⟨k, hk, -⟩ := exists_window (G.continuous_time i) (G.strictMono_time i)
        (G.time_add_one i) (NeZero.ne N) hx
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun g => absurd g hx⟩
  choose nd hnd using hex
  have hwhite : ∀ i c x, (σ i).LeansWhite c x → x ∈ Icc (0 : ℝ) 1 ∧ sin (α c i x) = 0 ∧
      (σ i).IsSpecial x ∧ Even (nd i x) ∧ x ∈ nodeWindow (G.time i) N (nd i x) := by
    intro i c x hx
    obtain ⟨h1, h2⟩ := GermSchedule.LeansWhite.sin_eq_zero (σ i) hx
    exact ⟨h1, h2, .inl ⟨c, h2⟩, hnd i x fun q g => hrat i c q (g ▸ h2)⟩
  have hvspec : ∀ i, ∀ l ≤ (σ i).lastVisit, ∀ m : ℤ, (σ i).IsSpecial ((σ i).z l + m) :=
    fun i l hl m => .inr ⟨l, hl, m, rfl⟩
  have hvspec₀ : ∀ i, ∀ l ≤ (σ i).lastVisit, (σ i).IsSpecial ((σ i).z l) := fun i l hl => by
    simpa using hvspec i l hl 0
  have hspec₁ : ∀ i, (σ i).IsSpecial ((σ i).z 0 + 1) := fun i => by
    simpa using hvspec i 0 (Nat.zero_le _) 1
  -- the marks
  let mark : Fin Q'.numPolygons → ℝ → ℝ := fun i x => t i (nd i x)
  have hvz : ∀ i, ∀ l < (σ i).lastVisit, (σ i).LeansWhite false ((σ i).visitZero l) :=
    fun i l hl => .inl ⟨rfl, l, hl, rfl⟩
  let side : Fin Q'.numPolygons → ℕ → Bool := fun i m => !decide (Odd m ∨ (σ i).degree = 0)
  have htw : ∀ i, ∀ m < (σ i).twistSteps,
      (σ i).LeansWhite (side i m) ((σ i).twistCrossing m) :=
    fun i m hm => .inr ⟨m, hm, rfl, by simp [side]⟩
  -- where a strip leans at a change
  have hside : ∀ c i k, Even k ∧ S c i (k - 1) 2 * S c i (k + 1) 2 < 0 →
      ∃ x ∈ nodeWindow (G.time i) N k, sin (α c i x) = 0 ∧
        P.LeansTo (if (σ i).LeansWhite c (Int.fract x) then 1 else -1) (p i) (S c i) k := by
    rintro c i k ⟨hk, hch⟩
    obtain ⟨x, hx, h0⟩ := (hchange c i k).1 hch
    obtain ⟨n, l, w, a, hl, hw', hxl, ha, ha', hpk, hlat⟩ := hlean c i k hk x hx h0
    exact ⟨x, hx, h0, (G.targetTimes i).leansTo_of_level h0 hl hw' hxl ha ha' hpk hlat⟩
  -- a white change is at a mark
  have hmark : ∀ c i k, Even k → ∀ x ∈ nodeWindow (G.time i) N k,
      (σ i).LeansWhite c (Int.fract x) → p i k = γ i (mark i (Int.fract x)) := by
    intro c i k hk x hx hW
    obtain ⟨hI, -, -, hev, hmem⟩ := hwhite i c _ hW
    obtain ⟨k₀, -, huniq⟩ := exists_window (G.continuous_time i) (G.strictMono_time i)
      (G.time_add_one i) (NeZero.ne N) (x := x) fun q g => by
        obtain ⟨h1, h2⟩ := GermSchedule.LeansWhite.sin_eq_zero (σ i) hW
        refine hrat i c q ?_
        rw [g, ← Int.fract_add_floor x]
        exact ((σ i).sin_cos_add_intCast c _ _).1.trans h2
    have hk' : k = nd i (Int.fract x) + ⌊x⌋ * N := by
      rw [huniq k ⟨hk, hx⟩]
      refine (huniq _ ⟨hev.add (((Int.even_coe_nat N).2 hNeven).mul_left _), ?_⟩).symm
      show x ∈ Ioo (t i _) (t i _)
      rw [show nd i (Int.fract x) + ⌊x⌋ * (N : ℤ) - 1 = nd i (Int.fract x) - 1 + ⌊x⌋ * N by ring,
        show nd i (Int.fract x) + ⌊x⌋ * (N : ℤ) + 1 = nd i (Int.fract x) + 1 + ⌊x⌋ * N by ring,
        htN, htN]
      constructor
      · have : t i (nd i (Int.fract x) - 1) < Int.fract x := hmem.1
        linarith [Int.fract_add_floor x]
      · have : Int.fract x < t i (nd i (Int.fract x) + 1) := hmem.2
        linarith [Int.fract_add_floor x]
    rw [hk', hp, htN, hγp]
  obtain ⟨placeB, hplaceB, hsweepB, hedgeEnd⟩ := G.exists_sweeps h' hsph' hred' hN2 hNeven
    hsource H himage hnode B hB
  have hAlink : A.linkSet = (hP.layoutCells h hsph hred).linkSet := by rw [hA.linkSet_eq, image_id]
  have hBlink : B.linkSet = (hP.layoutCells h hsph hred).linkSet := hAB.linkSet_eq.trans hAlink
  -- nodes are vertices of the rim
  have hvertex : ∀ i k, p i k ∈ vertices (boundary A.whiteTriangles) := fun i k => by
    have hmem : p i k ∈ A.linkSet := (hAB.core_iff _).2 ⟨i, k, left_mem_segment ℝ _ _⟩
    obtain ⟨K, hK⟩ := mem_iUnion.1 hmem
    obtain ⟨j, hj, hjk⟩ := hAB.node_link i k K hK
    obtain ⟨ε, hε, hjε⟩ := exists_mem_chainEdges (p := A.link K) (A.linkLength_pos K) hj
    exact mem_vertices.2 ⟨ε, (FrameCells.mem_boundary_whiteTriangles hred).2 ⟨K, hε⟩, hjk ▸ hjε⟩
  refine ⟨fun k => if ((placeB k).2 : ℕ) = (σ (placeB k).1).lastVisit
    then (σ (placeB k).1).degree else 0, ?_⟩
  have hstarts : ∀ k : Fin D'.numCrossings × Bool,
      ∀ᶠ q : Space → Space in 𝓝 id, (∀ v ∈ A.linkSet, q v = v) →
        Set.InjOn q (vertices B.triangles : Set Space) →
        ∀ B' : FrameCells (Frame.ofDiagram h').mirror Space,
          (∀ l, B'.white l = (B.white l).image (Finset.image q)) →
          (∀ l, B'.black l = (B.black l).image (Finset.image q)) →
          ∀ (Φ : Space ≃ₜ Space) (ε : NNReal), B.IsImage Φ B' → Set.EqOn Φ id B.linkSet →
            LipschitzWith ε (fun X => Φ X - X) → (ε : ℝ) < 1 / 2 →
            ∀ᶠ z in 𝓝 (B'.link k 0),
              z ∈ (⋃ s ∈ A.whiteTriangles, convexHull ℝ (s : Set Space)) →
                z ∉ B'.space → B'.parity z = 0 := by
    intro k
    obtain ⟨i, l, hl, q, hqe, hql, hkl⟩ := hedgeEnd k 0 (.inl rfl)
    obtain ⟨K, a, h1, h2, hy, hup, hsh, hvert, hcross⟩ :=
      hstart i q hqe ⟨l, hl, hql⟩
    exact StripAlong.eventually_secondStart hw hb hred'.mirror hBlink hA k i hqe
      (by rw [← B.link_zero, hkl]) K h1 h2 hy hup hsh hvert hcross
  filter_upwards [StripAlong.eventually_secondGerms hw hb hA, eventually_all.2 hstarts]
    with q hgerms hstartq hfix hinj hav B' hlink' hwhite' hblack'
  rintro ⟨Φ, himgΦ, hLip, hfixΦ⟩ M hband hn
  obtain ⟨hplain, hray⟩ := hgerms hfix hinj hav B' hwhite' hblack'
  have hchain : ∀ k, ⋃ ε ∈ chainEdges (B'.link k) (B'.linkLength k), convexHull ℝ (ε : Set Space) =
      ⋃ ε ∈ chainEdges (B.link k) (B.linkLength k), convexHull ℝ (ε : Set Space) := fun k => by
    rw [himgΦ.link_space k, Set.image_congr fun y hy => hfixΦ (hAB.linkSet_eq.subset
      (mem_iUnion.2 ⟨k, hy⟩)), image_id]
  have hlink0 : ∀ k j, (j = 0 ∨ j = B.linkLength k) → Φ (B.link k j) = B.link k j := by
    intro k j hj
    obtain ⟨i, l, -, q, -, -, e1⟩ := hedgeEnd k j hj
    rw [e1]
    exact hfixΦ ((hAB.core_iff _).2 ⟨i, q, left_mem_segment ℝ _ _⟩)
  have hvert' : ∀ k, B'.link k 0 ∈ vertices (boundary A.whiteTriangles) ∧
      B'.link k (B'.linkLength k) ∈ vertices (boundary A.whiteTriangles) := by
    intro k
    obtain ⟨i, l, -, q, -, -, e1⟩ := hedgeEnd k 0 (.inl rfl)
    obtain ⟨i', l', -, q', -, -, e2⟩ := hedgeEnd k _ (.inr rfl)
    rw [himgΦ.link_zero_eq, himgΦ.link_last_eq, hlink0 k 0 (.inl rfl), hlink0 k _ (.inr rfl),
      e1, e2]
    exact ⟨hvertex _ _, hvertex _ _⟩
  -- a mark is a ray into the side of its strip
  have hrayAt : ∀ c i x, (σ i).LeansWhite c x → x < 1 →
      MeetsInRay (⋃ s ∈ A.whiteTriangles, convexHull ℝ (s : Set Space)) B'.space
        (if c then ⋃ s ∈ B'.whiteTriangles, convexHull ℝ (s : Set Space)
          else {y | ∃ l, ∃ s ∈ B'.black l, y ∈ convexHull ℝ (s : Set Space)})
        A.linkSet (γ i (mark i x)) := by
    intro c i x hW hx1
    obtain ⟨hI, hsin, hsp, hev, hmem⟩ := hwhite i c x hW
    have hch : Even (nd i x) ∧ S c i (nd i x - 1) 2 * S c i (nd i x + 1) 2 < 0 :=
      ⟨hev, (hchange c i _).2 ⟨x, hmem, hsin⟩⟩
    have hfr : Int.fract x = x := Int.fract_eq_self.2 ⟨hI.1, hx1⟩
    refine hray c i (nd i x) hch ?_ fun i' k' hch' hpk => ?_
    · obtain ⟨y, hy, hy0, hyl⟩ := hside c i _ hch
      obtain rfl : y = x := (hwin i (nd i x) 0 x hmem hsp y (.inl ⟨c, hy0⟩)).1 hy
      rwa [hfr, if_pos hW] at hyl
    · obtain ⟨rfl, m, rfl⟩ := hsame _ _ _ _ hpk
      obtain ⟨y, hy, hy0, hyl⟩ := hside (!c) i' _ hch'
      have hy' : y = x + m := by
        have h1 : x + (m : ℝ) ∈ nodeWindow (G.time i') N (nd i' x + m * N) := by
          show x + (m : ℝ) ∈ Ioo (t i' _) (t i' _)
          rw [show nd i' x + m * (N : ℤ) - 1 = nd i' x - 1 + m * N by ring,
            show nd i' x + m * (N : ℤ) + 1 = nd i' x + 1 + m * N by ring, htN, htN]
          exact ⟨by linarith [show t i' (nd i' x - 1) < x from hmem.1],
            by linarith [show x < t i' (nd i' x + 1) from hmem.2]⟩
        exact (hwin i' _ 0 (x + m) h1 ((σ i').isSpecial_add_intCast hsp m) y
          (.inl ⟨!c, hy0⟩)).1 hy
      rw [hy', Int.fract_add_intCast, hfr, if_neg] at hyl
      · exact hyl
      exact hW.not_leansWhite _
  refine B'.nonempty_trace_of_schedules hred'.mirror FrameCells.isEmbedded_whiteTriangles
    (((FrameCells.boundary_space_whiteTriangles hred)).trans hlink'.symm) hvert' σ γ hγc placeB
    hplaceB
    (fun k => by rw [hchain]; exact hsweepB k)
    (fun i l => mark i ((σ i).visitZero l)) (fun i m => mark i ((σ i).twistCrossing m))
    (fun i l hl => ?_) (fun i m hm => ?_) (fun i m hm m' hm' hmm => ?_)
    (fun i l hl => ⟨hvertex i _, ?_⟩) (fun i m hm => ⟨hvertex i _, ?_⟩) (fun x hx hvm htm => ?_)
    (fun k => hstartq k hfix hinj B' hwhite' hblack' Φ _ himgΦ
      (fun y hy => hfixΦ (hAB.linkSet_eq.subset hy)) hLip (by norm_num)) M hband hn
  · obtain ⟨-, -, hsp, -, hmem⟩ := hwhite i _ _ (hvz i l hl)
    have hmemz := (σ i).visitZero_mem hl
    exact ⟨(hwin i _ 0 _ hmem hsp _ (hvspec₀ i l hl.le)).2.2.1 hmemz.1,
      (hwin i _ 0 _ hmem hsp _ (hvspec₀ i (l + 1) hl)).2.1 hmemz.2⟩
  · obtain ⟨-, -, hsp, -, hmem⟩ := hwhite i _ _ (htw i m hm)
    have h1 := (htw i m hm).lt_one _
    have hm' := (σ i).twistCrossing_mem hm
    refine ⟨(hwin i _ 0 _ hmem hsp _ (hvspec₀ i _ le_rfl)).2.2.1
      (by linarith [hm'.1, (σ i).z_lt_twistStart]),
      (hwin i _ 0 _ hmem hsp _ (hspec₁ i)).2.1 ?_⟩
    linarith [((σ i).z_mem (Nat.zero_le (σ i).lastVisit)).1]
  · obtain ⟨-, -, hsp, -, hmem⟩ := hwhite i _ _ (htw i m hm)
    obtain ⟨-, -, hsp', -, hmem'⟩ := hwhite i _ _ (htw i m' hm')
    refine (hwin i _ _ _ hmem hsp _ hsp').2.2.2 ?_ hmem'
    have h1 : (0 : ℝ) < (σ i).twistSteps := Nat.cast_pos.2 (σ i).twistSteps_pos
    have h2 : (m : ℝ) < m' := Nat.cast_lt.2 hmm
    unfold GermSchedule.twistCrossing
    gcongr
    exact sub_pos.2 (σ i).twistStart_lt
  · have := hrayAt false i _ (hvz i l hl) ((hvz i l hl).lt_one _)
    simpa [hlink'] using this
  · have := hrayAt (side i m) i _ (htw i m hm) ((htw i m hm).lt_one _)
    rw [hlink']
    by_cases hd : Odd m ∨ (σ i).degree = 0
    · have hd' : ¬(Even m ∧ ¬(σ i).degree = 0) := fun g =>
        hd.elim (Nat.not_odd_iff_even.2 g.1) g.2
      simpa [side, hd, hd'] using this
    · obtain ⟨hd1, hd2⟩ := not_or.1 hd
      simpa [side, hd1, hd2, Nat.not_odd_iff_even.1 hd1] using this
  · rw [hlink'] at hx ⊢
    refine hplain x hx fun c i k hch hpk => ?_
    obtain ⟨y, hy, -, hyl⟩ := hside c i k hch
    by_cases hW : (σ i).LeansWhite c (Int.fract y)
    · exfalso
      have hm := hmark c i k hch.1 y hy hW
      rcases hW with ⟨-, l, hl, e1⟩ | ⟨m, hm', e1, -⟩ <;> rw [e1, hpk] at hm
      exacts [hvm i l hl hm.symm, htm i m hm' hm.symm]
    · rwa [if_neg hW] at hyl

end Germ

end Canon.UnorientedDiagram.Layout.IsValid
