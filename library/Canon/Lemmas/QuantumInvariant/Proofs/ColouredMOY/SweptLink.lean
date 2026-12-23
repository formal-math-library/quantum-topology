/-
The word of a sweep of a drawn diagram is a numbered diagram of the link.
-/
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Lemmas.FloerLinks.Picture.CrossingSign
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.Code
import Canon.Lemmas.QuantumInvariant.Proofs.ColouredMOY.NumberedSweep
import Canon.Lemmas.QuantumInvariant.Proofs.ContourSweep.SweepColouring

/-!
# The link of a swept diagram

A diagram made of segments is drawn on a link and swept from the bottom.  The word of the sweep is a
diagram of the link with the framing of the plane, and its strands are labelled by the numbers of
the components.

## Main results

* `GlFoam.HalfTimes.isDoublePoint_iff`: the double points are the crossings of the drawn diagram.
* `GlFoam.DrawnSweep.isNumberedDiagram`: the word is a numbered diagram of the link.
-/

open FoamCat Set Function
open Canon.BeadCalculus.Sweep Canon.SlicedTangle
open scoped Manifold

noncomputable section

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Double points of a link, with its period changed to one. -/
theorem FoamCat.DrawingCode.isDoublePoint_toPeriodOne_iff {i : Fin n} {t : ℝ} :
    L.toPeriodOne.IsDoublePoint (i, t) ↔ IsDouble L (L i (2 * Real.pi * t)) := by
  constructor
  · rintro ⟨q, -, hne, hq⟩
    exact ⟨mem_iUnion.2 ⟨i, _, rfl⟩, L q.1 (2 * Real.pi * q.2), mem_iUnion.2 ⟨_, _, rfl⟩,
      fun e => hne (L.toPeriodOne.eq_imp _ _ _ _ e), hq⟩
  · rintro ⟨-, y, hy, hne, e⟩
    obtain ⟨j, θ, rfl⟩ := mem_iUnion.1 hy
    have hθ : L j (2 * Real.pi * Int.fract (θ / (2 * Real.pi))) = L j θ := by
      refine Eq.trans (congrArg (L j) ?_) ((L.periodic j).sub_int_mul_eq ⌊θ / (2 * Real.pi)⌋)
      rw [Int.fract, mul_sub, mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_comm (2 * Real.pi)]
    refine ⟨(j, Int.fract (θ / (2 * Real.pi))), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩
    · rintro ⟨hi, l, hl⟩
      obtain rfl : j = i := hi
      simp only at hl
      refine hne ?_
      rw [← hθ, hl, mul_add, mul_comm _ (l : ℝ)]
      exact ((L.periodic j).int_mul l _).symm
    · show planeProj (L j (2 * Real.pi * Int.fract (θ / (2 * Real.pi)))) = _
      rw [hθ, e]
      rfl

variable {D : GlFoam.DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- At a crossing the strand from the lower left and the other one form a positive basis. -/
theorem FoamCat.DrawingCode.IsTracing.turnsLeft_strandPoint {comp : Fin D.numEdges → Fin n}
    {u : Fin D.numEdges → ℝ → ℝ} (H : IsTracing D L h comp u) (c : Fin D.numCrossings)
    {l d e : Bool} (hde : d = e ↔ l = true) :
    L.toPeriodOne.TurnsLeft d e (H.strandPoint (c, l)) (H.strandPoint (c, !l)) := by
  obtain ⟨Q, hQ⟩ := H.draws.2.1
  intro (i : Fin n) s (j : Fin n) t hs ht
  have hs' : L i (2 * Real.pi * s) =
    L (comp (D.strand (c, l))) (u (D.strand (c, l)) (H.crossParam (c, l))) := hs
  have ht' : L j (2 * Real.pi * t) =
    L (comp (D.strand (c, !l))) (u (D.strand (c, !l)) (H.crossParam (c, !l))) := ht
  rw [Diagram.planeCross_deriv_shadow hQ, Q.deriv_eq_of_sameParam (L.injective hs'),
    Q.deriv_eq_of_sameParam (L.injective ht')]
  have key := FloerLinks.Picture.det2_pos_iff_planeDet H hQ c l
  have key' := FloerLinks.Picture.det2_pos_iff_planeDet H hQ c (!l)
  have hpos := Supplements.DrawingCode.det2_strand_pos (D := D) c
  have hpi := Real.pi_pos
  cases l
  · rw [if_neg (by simp [hde])]
    simp only [Bool.not_false, Bool.not_true] at key key' ⊢
    have := key'.1 hpos
    simp only [Diagram.planeDet] at this ⊢
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  · rw [if_pos (by simp [hde])]
    exact mul_pos (by positivity) (key.1 hpos)

namespace GlFoam

/-- A crossing lies on its own two segments only. -/
theorem DrawnDiagram.eq_or_eq_of_isCrossPoint {c : Fin D.numCrossings} {e : Fin D.numEdges}
    {p : ℝ × ℝ} (hc : Placement.IsCrossPoint D c p) (he : p ∈ segment ℝ (D.tail e) (D.head e)) :
    D.overEdge c = e ∨ D.underEdge c = e := by
  obtain ⟨q, hq, hq1, hq2, hq3, hq4⟩ := Placement.exists_crossPoint c
  obtain rfl := Placement.crossPoint_unique hc hq
  by_contra hno
  obtain ⟨hno1, hno2⟩ := not_or.1 hno
  rcases (D.quad_edge c e (Ne.symm hno1) (Ne.symm hno2)
    ⟨(convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_insert _ _))
      (subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_insert _ _))) hc.1, he⟩).1 with
    h' | h' | h' | h'
  exacts [hq1 h', hq2 h', hq3 h', hq4 h']

/-- The point at which the segments of a crossing are cut into halves. -/
theorem DrawnDiagram.isCrossPoint_crossingPoint (c : Fin D.numCrossings) :
    Placement.IsCrossPoint D c (D.crossingPoint c) :=
  ⟨openSegment_subset_segment ℝ _ _ (D.crossingPoint_mem c).1,
    openSegment_subset_segment ℝ _ _ (D.crossingPoint_mem c).2⟩

/-- A half of a segment is not a point. -/
theorem DrawnDiagram.halfTail_ne_halfHead (x : Fin D.numEdges × Bool) :
    D.halfTail x ≠ D.halfHead x := by
  obtain ⟨e, b⟩ := x
  obtain ⟨s, hs, he⟩ := D.exists_cut_eq e
  have inj := AffineMap.lineMap_injective ℝ (D.tail_ne_head e)
  cases b
  · intro h'
    exact hs.1.ne (inj ((AffineMap.lineMap_apply_zero _ _).trans (Eq.trans h' he)))
  · intro h'
    exact hs.2.ne (inj (he.symm.trans (Eq.trans h' (AffineMap.lineMap_apply_one _ _).symm)))

/-- A half of a segment is a part of it. -/
theorem DrawnDiagram.segment_half_subset (x : Fin D.numEdges × Bool) :
    segment ℝ (D.halfTail x) (D.halfHead x) ⊆ segment ℝ (D.tail x.1) (D.head x.1) := by
  obtain ⟨e, b⟩ := x
  obtain ⟨s, hs, he⟩ := D.exists_cut_eq e
  have hcut : D.cut e ∈ segment ℝ (D.tail e) (D.head e) := by
    rw [segment_eq_image_lineMap]
    exact ⟨s, Ioo_subset_Icc_self hs, he.symm⟩
  cases b
  · exact (convex_segment _ _).segment_subset (left_mem_segment _ _ _) hcut
  · exact (convex_segment _ _).segment_subset hcut (right_mem_segment _ _ _)

namespace HalfTimes

variable (S : HalfTimes D L h)

/-- The start of a half on the link. -/
theorem planeProj_start (x : Fin D.numEdges × Bool) :
    planeProj (L (S.comp x.1) (2 * Real.pi * S.start x)) = h (D.halfTail x) := by
  rw [S.planeProj_eq x _ (left_mem_Icc.2 (S.start_lt_stop x).le), S.part_start,
    AffineMap.lineMap_apply_zero]

/-- The strands of a crossing lie over it. -/
theorem planeProj_crossing (c : Fin D.numCrossings) (o : Bool) :
    planeProj (L (S.comp (if o then D.overEdge c else D.underEdge c))
      (2 * Real.pi * S.start (if o then D.overEdge c else D.underEdge c, true))) =
        h (D.crossingPoint c) := by
  cases o
  · exact (S.planeProj_start (D.underEdge c, true)).trans (congrArg h (D.cut_eq c).2)
  · exact (S.planeProj_start (D.overEdge c, true)).trans (congrArg h (D.cut_eq c).1)

/-- **The double points of the projection** are the crossings of the drawn diagram. -/
theorem isDoublePoint_iff (hD : Draws D L h) {i : Fin n} {t : ℝ} :
    L.toPeriodOne.IsDoublePoint (i, t) ↔
      ∃ e, ¬ D.IsPlain e ∧ S.comp e = i ∧ ∃ z : ℤ, t = S.start (e, true) + z := by
  rw [DrawingCode.isDoublePoint_toPeriodOne_iff]
  have hper : ∀ i t (z : ℤ), L i (2 * Real.pi * (t + z)) = L i (2 * Real.pi * t) := by
    intro i t z
    rw [mul_add, mul_comm _ (z : ℝ)]
    exact (L.periodic i).int_mul z _
  constructor
  · rintro ⟨hx, y, hy, hne, hxy⟩
    obtain ⟨x, ⟨hxi, z, hz⟩, -⟩ := S.existsUnique_half i t
    obtain ⟨c, hc⟩ := Placement.exists_crossPoint_of_double hD hx hy hne.symm hxy.symm
    have hproj := S.planeProj_eq x (t + z) (Ico_subset_Icc_self hz)
    rw [hxi, hper] at hproj
    rw [hproj, Homeomorph.symm_apply_apply] at hc
    have hmono := S.strictMonoOn_part x
    have h0 : 0 ≤ S.part x (t + z) := by
      rw [← S.part_start x]
      exact hmono.monotoneOn (left_mem_Icc.2 (S.start_lt_stop x).le) (Ico_subset_Icc_self hz) hz.1
    have h1 : S.part x (t + z) < 1 := by
      rw [← S.part_stop x]
      exact hmono (Ico_subset_Icc_self hz) (right_mem_Icc.2 (S.start_lt_stop x).le) hz.2
    have hedge := D.eq_or_eq_of_isCrossPoint hc (D.segment_half_subset x (by
      rw [segment_eq_image_lineMap]
      exact ⟨_, ⟨h0, h1.le⟩, rfl⟩))
    have hcut : AffineMap.lineMap (D.halfTail x) (D.halfHead x) (S.part x (t + z)) = D.cut x.1 := by
      refine (Placement.crossPoint_unique hc (D.isCrossPoint_crossingPoint c)).trans ?_
      rcases hedge with he | he
      · rw [← he, (D.cut_eq c).1]
      · rw [← he, (D.cut_eq c).2]
    have inj := AffineMap.lineMap_injective ℝ (D.halfTail_ne_halfHead x)
    obtain ⟨e, _ | _⟩ := x
    · exact absurd (inj (hcut.trans (AffineMap.lineMap_apply_one _ _).symm)) h1.ne
    · refine ⟨e, fun hp => hedge.elim (hp c).1 (hp c).2, hxi, -z, ?_⟩
      have h2 : S.part (e, true) (t + z) = S.part (e, true) (S.start (e, true)) :=
        (inj (hcut.trans (AffineMap.lineMap_apply_zero _ _).symm)).trans (S.part_start _).symm
      have := hmono.injOn (Ico_subset_Icc_self hz) (left_mem_Icc.2 (S.start_lt_stop _).le) h2
      push_cast
      linarith
  · rintro ⟨e, he, rfl, z, rfl⟩
    rw [hper]
    obtain ⟨c, o, rfl⟩ : ∃ c, ∃ o : Bool, (if o then D.overEdge c else D.underEdge c) = e := by
      by_contra hno
      push Not at hno
      exact he fun c => ⟨hno c true, hno c false⟩
    refine ⟨mem_iUnion.2 ⟨_, _, rfl⟩, _, mem_iUnion.2 ⟨_, _, rfl⟩, fun heq => ?_,
      (S.planeProj_crossing c (!o)).trans (S.planeProj_crossing c o).symm⟩
    have hlt := S.under_lt_over c
    cases o
    · exact hlt.ne (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq).symm
    · exact hlt.ne (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq)

/-- The strands of a crossing, the one from the lower left first, turn to the left. -/
theorem turnsLeft (hD : Draws D L h) {c : Fin D.numCrossings} {o d e : Bool}
    (hde : d = e ↔ (o = true ↔ D.IsPositive c)) :
    L.toPeriodOne.TurnsLeft d e
      (L (S.comp (if o then D.overEdge c else D.underEdge c))
        (2 * Real.pi * S.start (if o then D.overEdge c else D.underEdge c, true)))
      (L (S.comp (if !o then D.overEdge c else D.underEdge c))
        (2 * Real.pi * S.start (if !o then D.overEdge c else D.underEdge c, true))) := by
  classical
  obtain ⟨comp, u, H⟩ := DrawingCode.exists_isTracing hD
  -- the points of the strands
  have hpt : ∀ o : Bool, L (S.comp (if o then D.overEdge c else D.underEdge c))
      (2 * Real.pi * S.start (if o then D.overEdge c else D.underEdge c, true)) =
        H.strandPoint (c, o == decide (D.IsPositive c)) := by
    have hlt := S.under_lt_over c
    have hmem : ∀ o : Bool, _ := fun o => DrawingCode.eq_or_eq_of_double hD.2.1
      (H.isDouble_strandPoint (c, true)).1 (H.isDouble_strandPoint (c, false)).1
      (mem_iUnion.2 ⟨S.comp (if o then D.overEdge c else D.underEdge c), mem_range_self
        (2 * Real.pi * S.start (if o then D.overEdge c else D.underEdge c, true))⟩)
      (H.strandPoint_ne_flip c)
      ((H.planeProj_strandPoint (c, true) (D.isCrossPoint_crossingPoint c)).trans
        (H.planeProj_strandPoint (c, false) (D.isCrossPoint_crossingPoint c)).symm)
      ((H.planeProj_strandPoint (c, true) (D.isCrossPoint_crossingPoint c)).trans
        (S.planeProj_crossing c o).symm)
    have ht := hmem true
    have hf := hmem false
    simp only [if_true, Bool.false_eq_true, if_false] at ht hf
    rcases D.strands c with ⟨hp, hl, hr⟩ | ⟨hp, hl, hr⟩
    · have hlt' := H.strandPoint_lt c (l := true) (l' := false) hl hr
      rintro (_ | _) <;> simp only [hp, decide_true, if_true, Bool.false_eq_true, if_false]
      · refine hf.resolve_left fun h0 => ?_
        rw [h0] at hlt
        rcases ht with h1 | h1 <;> rw [h1] at hlt <;> linarith
      · refine ht.resolve_right fun h0 => ?_
        rw [h0] at hlt
        rcases hf with h1 | h1 <;> rw [h1] at hlt <;> linarith
    · have hlt' := H.strandPoint_lt c (l := false) (l' := true) hr hl
      rintro (_ | _) <;> simp only [hp, decide_false, if_true, Bool.false_eq_true, if_false]
      · refine hf.resolve_right fun h0 => ?_
        rw [h0] at hlt
        rcases ht with h1 | h1 <;> rw [h1] at hlt <;> linarith
      · refine ht.resolve_left fun h0 => ?_
        rw [h0] at hlt
        rcases hf with h1 | h1 <;> rw [h1] at hlt <;> linarith
  have hnot : ((!o) == decide (D.IsPositive c)) = !(o == decide (D.IsPositive c)) := by
    cases o <;> cases decide (D.IsPositive c) <;> rfl
  rw [hpt, hpt, hnot]
  refine H.turnsLeft_strandPoint c (hde.trans ?_)
  rw [beq_iff_eq]
  cases o <;> simp

end HalfTimes

namespace DrawnSweep

variable {S : HalfTimes D L h} (X : DrawnSweep S)

/-- The passages of crossings are the double points. -/
theorem isDoublePoint_time_iff (hD : Draws D L h) (e : Ev X.N) :
    L.toPeriodOne.IsDoublePoint (e.1, X.time e) ↔ X.picture.kind e ≠ none := by
  obtain ⟨a, ha⟩ := X.time_eq e
  rw [S.isDoublePoint_iff hD]
  constructor
  · rintro ⟨x, hx, hxe, z, hz⟩ hk
    have hhalf : X.half e = (x, true) := S.eq_of_start_eq ((X.comp_half e).trans hxe.symm)
      (z := z - a) (by push_cast; linarith)
    obtain ⟨c, o, rfl⟩ : ∃ c, ∃ o : Bool, (if o then D.overEdge c else D.underEdge c) = x := by
      by_contra hno
      push Not at hno
      exact hx fun c => ⟨hno c true, hno c false⟩
    rw [(X.kind_eq e c o).2 hhalf] at hk
    cases hk
  · intro hk
    obtain ⟨⟨c, o⟩, hco⟩ := Option.ne_none_iff_exists'.1 hk
    have hhalf := (X.kind_eq e c o).1 hco
    refine ⟨_, fun hp => ?_, by rw [← X.comp_half e, hhalf], a, by rw [ha, hhalf]⟩
    cases o
    · exact (hp c).2 rfl
    · exact (hp c).1 rfl

/-- Between events there are no double points. -/
theorem not_isDoublePoint_of_mem (hD : Draws D L h) {e : Ev X.N} {t : ℝ}
    (ht : t ∈ Ioo (X.time e) (X.next e)) : ¬ L.toPeriodOne.IsDoublePoint (e.1, t) := by
  intro hd
  obtain ⟨x, hx, hxe, z, rfl⟩ := (S.isDoublePoint_iff hD).1 hd
  obtain ⟨e', he'⟩ := (X.mem_range_half_true x).2 hx
  obtain ⟨a, ha⟩ := X.time_eq e'
  have h1 : e'.1 = e.1 := by rw [← X.comp_half, he', hxe]
  refine X.notMem_Ioo e e' h1 (z - a) ?_
  rw [ha, he']
  convert ht using 1
  push_cast
  ring

/-- **The word of a sweep of a drawn diagram is a numbered diagram of the link**, with the framing
of the plane. -/
theorem isNumberedDiagram (hD : Draws D L h) (himm : ∀ i t, deriv (L.toPeriodOne.shadow i) t ≠ 0) :
    IsNumberedDiagram (F := L.toPeriodOne.blackboard himm) ⟨X.word, X.steps.isPath⟩ := by
  have hmid : ∀ e : Ev X.N, (X.time e + X.next e) / 2 ∈ Ioo (X.time e) (X.next e) := fun e => by
    have := X.lt_next e
    constructor <;> linarith
  have hper : ∀ (i : Fin n) t (z : ℤ), L.toPeriodOne.curve i (t + z) = L.toPeriodOne.curve i t :=
    fun i t z => by simpa using (L.toPeriodOne.periodic i).int_mul z t
  have hsimple : ∀ {i : Fin n} {t}, ¬ L.toPeriodOne.IsDoublePoint (i, t) →
      L.toPeriodOne.IsSimplePoint (L.toPeriodOne.curve i t) :=
    fun ht _ _ hu hd => ht (DrawingCode.isDoublePoint_toPeriodOne_iff.2
      ((congrArg (DrawingCode.IsDouble L) hu).mp (DrawingCode.isDoublePoint_toPeriodOne_iff.1 hd)))
  have hto : ∀ e : Ev X.N, L.toPeriodOne.Leads (L.toPeriodOne.curve e.1 ((X.time e + X.next e) / 2))
      (L.toPeriodOne.curve (succEv e).1 (X.time (succEv e))) := fun e => by
    obtain ⟨z, hz⟩ := X.next_eq e
    refine ⟨e.1, _, X.next e, (hmid e).2, rfl, ?_, fun t ht =>
      X.not_isDoublePoint_of_mem hD ⟨(hmid e).1.trans ht.1, ht.2⟩⟩
    rw [hz]
    exact hper _ _ z
  have hfrom : ∀ e : Ev X.N, L.toPeriodOne.Leads (L.toPeriodOne.curve e.1 (X.time e))
      (L.toPeriodOne.curve e.1 ((X.time e + X.next e) / 2)) := fun e =>
    ⟨e.1, _, _, (hmid e).1, rfl, rfl, fun t ht =>
      X.not_isDoublePoint_of_mem hD ⟨ht.1, ht.2.trans (hmid e).2⟩⟩
  -- the point of a passage
  have hpass : ∀ e c o, X.picture.kind e = some (c, o) → L.toPeriodOne.curve e.1 (X.time e) =
      L (S.comp (if o then D.overEdge c else D.underEdge c))
        (2 * Real.pi * S.start (if o then D.overEdge c else D.underEdge c, true)) := by
    intro e c o he
    obtain ⟨a, ha⟩ := X.time_eq e
    have hhalf := (X.kind_eq e c o).1 he
    rw [ha, hhalf]
    refine (hper _ _ a).trans ?_
    rw [← X.comp_half e, hhalf]
    rfl
  refine X.steps.isNumberedDiagram (M := L.toPeriodOne)
    (mid := fun e => L.toPeriodOne.curve e.1 ((X.time e + X.next e) / 2))
    (pt := fun e => L.toPeriodOne.curve e.1 (X.time e)) himm X.N_pos
    (fun e => hsimple (X.not_isDoublePoint_of_mem hD (hmid e))) ?_
    (fun e he => (hto e).trans (hfrom _) (hsimple fun hd =>
      (X.isDoublePoint_time_iff hD _).1 hd he))
    (fun e _ => ⟨hto e, hfrom _⟩) (fun e => ⟨_, rfl⟩) (fun p q c hp hq => ?_)
    (fun p q c c' o o' hp hq hpq => ?_) fun i t hd => ?_
  · intro e e' he
    obtain ⟨h1, z, hz⟩ := L.toPeriodOne.eq_imp _ _ _ _ he
    refine X.eq_of_mem_Ico h1 (t := (X.time e + X.next e) / 2) (z := 0) (z' := z) ?_ ?_
    · simpa using Ioo_subset_Ico_self (hmid e)
    · exact hz ▸ Ioo_subset_Ico_self (hmid e')
  · simp only [hpass p c _ hp, hpass q c _ hq]
    refine ⟨(S.planeProj_crossing c _).trans (S.planeProj_crossing c _).symm, ?_,
      S.turnsLeft hD ?_⟩
    · have hlt := S.under_lt_over c
      cases X.picture.leftOver c <;> exact hlt
    · have h1 := X.up_eq p
      have h2 := X.up_eq q
      have h3 := X.leftOver_eq c
      rw [(X.kind_eq p c _).1 hp] at h1
      rw [(X.kind_eq q c _).1 hq] at h2
      rw [Bool.eq_iff_iff, h1, h2]
      cases ho : X.picture.leftOver c <;> simp only [ho] at h3 ⊢ <;>
        simp only [Bool.not_true, Bool.not_false, if_true, if_false, Bool.false_eq_true] at h3 ⊢ <;>
        tauto
  · simp only [hpass p c _ hp, hpass q c' _ hq] at hpq
    have := h.injective ((S.planeProj_crossing c o).symm.trans
      (hpq.trans (S.planeProj_crossing c' o')))
    exact Placement.crossPoint_injective (D.isCrossPoint_crossingPoint c)
      (this ▸ D.isCrossPoint_crossingPoint c')
  · obtain ⟨x, hx, rfl, z, rfl⟩ := (S.isDoublePoint_iff hD).1 hd
    obtain ⟨e, he⟩ := (X.mem_range_half_true x).2 hx
    obtain ⟨a, ha⟩ := X.time_eq e
    have h1 : S.comp x = e.1 := by rw [← X.comp_half, he]
    refine ⟨e, (X.isDoublePoint_time_iff hD e).1 ?_, ?_⟩
    · exact (S.isDoublePoint_iff hD).2 ⟨x, hx, h1, a, by rw [ha, he]⟩
    · rw [ha, he]
      exact (hper _ _ z).trans ((congrArg (fun i => L.toPeriodOne.curve i _) h1).trans
        (hper _ _ a).symm)

end DrawnSweep

end GlFoam
