/-
A drawing with one side of a cut in a box gives the code with this side turned over.
-/
import Canon.Lemmas.Diagram.Realization.FromDrawing
import Canon.Lemmas.StandardForms.TuraevGenusZero.AxisDrawing
import Canon.Lemmas.StandardForms.TuraevGenusZero.Position.Listing
import Canon.Lemmas.StandardForms.TuraevGenusZero.Position.Rounded

/-!
# Axis drawings give position for the half turn

The polygons of an axis drawing, with the ends of the over strands lifted to height `1` and a
triangle far to the right for each component without crossings, lie in the box, beyond the
support of the half turn, or on the axis.

* `StandardForms.TuraevGenusZero.IsAxisDrawing.cyclePoint_mem`: where the polygons lie.
* `StandardForms.TuraevGenusZero.IsAxisDrawing.reidemeisterEquivalent`: a code with an axis
  drawing is Reidemeister equivalent to the code with the side in the box turned over.
-/

open Set Diagram Diagram.PD

namespace StandardForms.TuraevGenusZero

variable {D : PD} {S : D.Crossing → Bool} {path : D.Dart → List (ℝ × ℝ)} {out : D.Dart → Bool}
  {K R : ℝ}

/-- A number between two numbers below a bound is below it. -/
theorem add_mul_sub_lt {B p q t : ℝ} (hp : p < B) (hq : q < B) (ht : t ∈ Icc (0 : ℝ) 1) :
    p + t * (q - p) < B := by
  rcases le_total p q with hpq | hpq
  · linarith [mul_nonneg (sub_nonneg.2 hpq) (sub_nonneg.2 ht.2)]
  · linarith [mul_nonneg (sub_nonneg.2 hpq) ht.1]

/-- A segment between two points of the rectangle stays in it. -/
theorem InRect.segPoint {P Q : ℝ × ℝ} (hP : InRect K R P) (hQ : InRect K R Q) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : InRect K R (segPoint P Q t) := by
  have key : ∀ B p q : ℝ, |p| < B → |q| < B → |p + t * (q - p)| < B := by
    intro B p q hp hq
    rw [abs_lt] at hp hq ⊢
    have := add_mul_sub_lt (p := -p) (q := -q) (neg_lt.1 hp.1) (neg_lt.1 hq.1) ht
    exact ⟨by linarith, add_mul_sub_lt hp.2 hq.2 ht⟩
  exact ⟨key _ _ _ hP.1 hQ.1, key _ _ _ hP.2 hQ.2⟩

/-- A low point over the rectangle lies in the box. -/
theorem InRect.inBox {x : EuclideanSpace ℝ (Fin 3)} (h : InRect K R (polygonShadow x))
    (hz : |x 2| < R) : InBox K R x :=
  ⟨h.1, h.2, hz⟩

/-- A point over the region far from the rectangle lies beyond the support of the half turn. -/
theorem OutRect.outBox {x : EuclideanSpace ℝ (Fin 3)} (h : OutRect K R (polygonShadow x)) :
    OutBox K R x :=
  h

/-- The vertices of the polygons of a drawing lie at heights between `0` and `1`. -/
theorem vertexHeight_mem (D : PD) (path : D.Dart → List (ℝ × ℝ)) (x : D.Dart × ℕ) :
    vertexHeight D path x ∈ Icc (0 : ℝ) 1 := by
  unfold vertexHeight
  split_ifs <;> norm_num

namespace IsAxisDrawing

variable (h : IsAxisDrawing D S path K R) (hoe : ∀ d, out (D.edge d) = !out d)
  (hoo : ∀ d, out (D.opp d) = !out d)

include h

/-- The vertices lie in the box or beyond the support of the half turn. -/
theorem vertexPosition_mem (w : DrawingVertex path out) :
    InBox K R (vertexPosition w) ∨ OutBox K R (vertexPosition w) := by
  have hz := vertexHeight_mem D path (vertexCode w)
  rcases h.point w.1.1 w.2.1 w.2.2 with hw | hw
  · refine Or.inl (InRect.inBox hw ?_)
    show |vertexHeight D path (vertexCode w)| < R
    rw [abs_of_nonneg hz.1]
    exact hz.2.trans_lt h.one_lt
  · exact Or.inr (OutRect.outBox hw)

/-- The height of a point of the polygons. -/
theorem abs_cyclePoint_two_lt (w : DrawingVertex path out) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |cyclePoint (vertexPerm h.isDrawing hoe hoo) vertexPosition (w, s) 2| < R := by
  rw [cyclePoint_apply]
  show |(1 - s) * vertexHeight D path (vertexCode w) +
    s * vertexHeight D path (vertexCode (vertexPerm h.isDrawing hoe hoo w))| < R
  have h1 := vertexHeight_mem D path (vertexCode w)
  have h2 := vertexHeight_mem D path (vertexCode (vertexPerm h.isDrawing hoe hoo w))
  refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) h.one_lt <;>
    nlinarith [h1.1, h1.2, h2.1, h2.2, hs.1, hs.2]

/-- A low point over a diagonal lies in the box when the crossing is in `S`, and beyond the
support of the half turn otherwise. -/
theorem diagonal_mem (e : D.Dart) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : polygonShadow x = segPoint (path e).headI (path (D.opp e)).headI t) (hz : |x 2| < R) :
    (S e.1 = true → InBox K R x) ∧ (S e.1 = false → OutBox K R x) := by
  refine ⟨fun hS => InRect.inBox ?_ hz, fun hS => OutRect.outBox ?_⟩
  · rw [hx]
    exact (h.inside e hS).segPoint (h.inside (D.opp e) hS) ht
  · rw [hx]
    have h1 := h.outside e hS
    have h2 := h.outside (D.opp e) hS
    have h3 : 2 * R < (segPoint (path e).headI (path (D.opp e)).headI t).2 := by
      show 2 * R < (path e).headI.2 + t * ((path (D.opp e)).headI.2 - (path e).headI.2)
      have := add_mul_sub_lt (p := -(path e).headI.2) (q := -(path (D.opp e)).headI.2)
        (neg_lt_neg h1) (neg_lt_neg h2) ht
      linarith
    exact Or.inr (h3.trans_le (le_abs_self _))

/-- The polygons lie in the box, beyond the support of the half turn, or on the axis. -/
theorem cyclePoint_mem (w : DrawingVertex path out) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    InBox K R (cyclePoint (vertexPerm h.isDrawing hoe hoo) vertexPosition (w, s)) ∨
      OutBox K R (cyclePoint (vertexPerm h.isDrawing hoe hoo) vertexPosition (w, s)) ∨
      (cyclePoint (vertexPerm h.isDrawing hoe hoo) vertexPosition (w, s) 1 = 0 ∧
        cyclePoint (vertexPerm h.isDrawing hoe hoo) vertexPosition (w, s) 2 = 0) := by
  have hsh := polygonShadow_cyclePoint h.isDrawing hoe hoo w s
  have hz := h.abs_cyclePoint_two_lt hoe hoo w hs
  by_cases hi : (vertexCode w).2 + 1 < (path (vertexCode w).1).length
  · have hw : vertexPoint w = (path (vertexCode w).1)[(vertexCode w).2]'(vertexCode_lt w) :=
      vertexPoint_eq w rfl (vertexCode_lt w)
    rw [hw, vertexPoint_vertexNext_of_lt h.isDrawing hoe hoo w hi] at hsh
    rcases h.segment _ _ hi with ⟨h1, h2⟩ | h1 | ⟨h0, hlen, h1, h2⟩
    · refine Or.inl (InRect.inBox ?_ hz)
      rw [hsh]
      exact h1.segPoint h2 hs
    · refine Or.inr (Or.inl (OutRect.outBox ?_))
      rw [hsh]
      exact h1 s hs
    · refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · show (polygonShadow (cyclePoint (vertexPerm h.isDrawing hoe hoo) vertexPosition (w, s))).2
          = 0
        simp [hsh, Diagram.PD.segPoint, h1, h2]
      · have hn : vertexCode (vertexPerm h.isDrawing hoe hoo w) =
            ((vertexCode w).1, (vertexCode w).2 + 1) :=
          vertexCode_vertexNext_of_lt h.isDrawing hoe hoo w hi
        have e1 : vertexHeight D path (vertexCode w) = 0 := by
          unfold vertexHeight
          rw [if_neg (by omega), if_neg (by omega)]
        have e2 : vertexHeight D path (vertexCode (vertexPerm h.isDrawing hoe hoo w)) = 0 := by
          rw [hn]
          unfold vertexHeight
          rw [if_neg (by simp), if_neg (by simp only; omega)]
        rw [cyclePoint_apply]
        show (1 - s) * vertexHeight D path (vertexCode w) +
          s * vertexHeight D path (vertexCode (vertexPerm h.isDrawing hoe hoo w)) = 0
        rw [e1, e2]
        simp
  · rw [vertexPoint_of_not_lt h.isDrawing w hi,
      vertexPoint_vertexNext_of_not_lt h.isDrawing hoe hoo w hi] at hsh
    obtain ⟨hin, hout⟩ := h.diagonal_mem _ hs hsh hz
    cases hS : S (D.edge (vertexCode w).1).1
    · exact Or.inr (Or.inl (hout hS))
    · exact Or.inl (hin hS)

/-- The passages of the crossings in `S` lie in the box, the others beyond the support of the
half turn. -/
theorem passage_mem (d : D.Dart) :
    (S d.1 = true → InBox K R (cyclePoint (vertexPerm h.isDrawing hoe hoo) vertexPosition
      (passageVertex h.isDrawing hoe hoo d, 1 / 2))) ∧
    (S d.1 = false → OutBox K R (cyclePoint (vertexPerm h.isDrawing hoe hoo) vertexPosition
      (passageVertex h.isDrawing hoe hoo d, 1 / 2))) := by
  have hs : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsh := polygonShadow_cyclePoint h.isDrawing hoe hoo
    (passageVertex h.isDrawing hoe hoo d) (1 / 2)
  rw [vertexPoint_passageVertex, vertexPoint_vertexNext_passageVertex] at hsh
  have := h.diagonal_mem _ hs hsh (h.abs_cyclePoint_two_lt hoe hoo _ hs)
  rwa [inDart_fst] at this

/-- **A code with an axis drawing** is Reidemeister equivalent to the code with the crossings in
the box turned over. -/
theorem reidemeisterEquivalent (hS : IsPlanarPairing (flipEdge D S)) :
    D.ReidemeisterEquivalent (flipped D S hS) := by
  obtain ⟨o⟩ := D.nonempty_orientation
  have hoe' := o.out_edge
  have hoo' := o.out_opp
  have hd := h.isDrawing
  obtain ⟨R₁, hKR₁, hR₁⟩ : ∃ R₁, K + 2 ≤ R₁ ∧
      ∀ w : DrawingVertex path o.out, vertexPosition w 0 < R₁ := by
    obtain ⟨M, hM⟩ := Finite.bddAbove_range fun w : DrawingVertex path o.out => vertexPosition w 0
    exact ⟨max (K + 2) (M + 1), le_max_left _ _,
      fun w => ((hM ⟨w, rfl⟩).trans_lt (lt_add_one M)).trans_le (le_max_right _ _)⟩
  have hg : ∀ x : DrawingVertex path o.out ⊕ Fin D.loops × Fin 3,
      Sum.elim (fun _ => (none : Option (Fin D.loops))) (fun y => some y.1)
          (loopPerm (vertexPerm hd hoe' hoo') D.loops x) =
        Sum.elim (fun _ => (none : Option (Fin D.loops))) (fun y => some y.1) x := by
    rintro (w | ⟨j, r⟩) <;> rfl
  have hinl : ∀ x w, (vertexPerm hd hoe' hoo').SameCycle x w →
      (loopPerm (vertexPerm hd hoe' hoo') D.loops).SameCycle (Sum.inl x) (Sum.inl w) := by
    intro x w hc
    obtain ⟨q, hq⟩ := hc.exists_nat_pow_eq
    exact ⟨(q : ℤ), by rw [zpow_natCast, loopPerm_pow_inl, hq]⟩
  obtain ⟨k, m, v, a, b, ε, hv, hinj, hc, hsh, hedge, hloops, hpt, hvert, hab⟩ :=
    exists_listing ((hd.isDiagramOfCycles hoe' hoo').sum_loops D.loops hR₁)
      (fun i => Sum.inr (i, 0)) (fun i i' hs => by simpa using eq_of_sameCycle hg hs)
      (fun i c => ⟨fun hs => by simpa using eq_of_sameCycle hg hs,
        fun hs => by simpa using eq_of_sameCycle hg hs⟩) (by
      rintro (w | ⟨i, r⟩)
      · obtain ⟨c, hc | hc⟩ := exists_sameCycle_passageVertex hd hoe' hoo' w
        · exact Or.inr ⟨c, Or.inl (hinl _ _ hc)⟩
        · exact Or.inr ⟨c, Or.inr (hinl _ _ hc)⟩
      · refine Or.inl ⟨i, ?_⟩
        fin_cases r
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩)
  -- the triangles lie beyond the support
  have htri : ∀ (x : Fin D.loops × Fin 3) (s : ℝ), s ∈ Ico (0 : ℝ) 1 →
      OutBox K R (cyclePoint (loopPerm (vertexPerm hd hoe' hoo') D.loops)
        (loopPosition vertexPosition D.loops R₁) (Sum.inr x, s)) := by
    intro x s hs
    have h1 := (loop_fst_mem (vertexPerm hd hoe' hoo') vertexPosition D.loops R₁ x.1 x.2 hs).1
    have h3 : (0 : ℝ) ≤ ((x.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact OutRect.outBox (Or.inl (lt_of_lt_of_le (by linarith) (le_abs_self _)))
  refine reidemeisterEquivalent_flipped_of_polygons hv hinj hc hsh hedge hloops hS h.pos.le
    (zero_lt_one.trans h.one_lt) (fun p hp => ?_) (fun j i => ?_) (fun c hSc => ?_)
    (fun c hSc => ?_)
  · obtain ⟨⟨w | x, s⟩, hq, heq⟩ := hpt p hp
    · rw [heq, cyclePoint_loop_inl]
      exact h.cyclePoint_mem hoe' hoo' w ⟨hq.2.1, hq.2.2.le⟩
    · rw [heq]
      exact Or.inr (Or.inl (htri x s hq.2))
  · obtain ⟨w | x, heq⟩ := hvert j i
    · rw [heq]
      exact h.vertexPosition_mem w
    · rw [heq]
      exact Or.inr (by simpa [cyclePoint] using htri x 0 ⟨le_rfl, one_pos⟩)
  · rw [(hab c).1, (hab c).2, cyclePoint_loop_inl, cyclePoint_loop_inl]
    exact ⟨(h.passage_mem hoe' hoo' (c, 0)).1 hSc, (h.passage_mem hoe' hoo' (c, 1)).1 hSc⟩
  · rw [(hab c).1, (hab c).2, cyclePoint_loop_inl, cyclePoint_loop_inl]
    exact ⟨(h.passage_mem hoe' hoo' (c, 0)).2 hSc, (h.passage_mem hoe' hoo' (c, 1)).2 hSc⟩

end IsAxisDrawing

end StandardForms.TuraevGenusZero
