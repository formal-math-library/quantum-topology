import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Basic
import Canon.Topology.Knot.Khovanov.Diagram

/-!
# Plane diagrams drawn by space curves

A plane diagram of a link can be kept as smooth curves in space whose vertical projection is
generic, or as plane curves with a choice of the upper branch at each crossing.  Forgetting the
heights leads from the first to the second, and keeps the picture and its crossings.

## Main results

* `SharedLemmasB.PlaneDiagram.ofSpaceCurves`: the diagram of period one drawn by space curves.
* `SharedLemmasB.PlaneDiagram.image_ofSpaceCurves`, `crossings_ofSpaceCurves`.
-/

noncomputable section

open Set

namespace SharedLemmasB.PlaneDiagram

variable (K : Khovanov.PlaneDiagram)

/-- Two points of the circles lie at the same place in space exactly when they are equal. -/
theorem toFun_eq_iff {p q : Fin K.n × ℝ} :
    K.toFun p.1 p.2 = K.toFun q.1 q.2 ↔ Canon.SameParam p q := by
  refine ⟨K.eq _ _ _ _, ?_⟩
  rintro ⟨h, k, hk⟩
  rw [hk, ← h]
  simpa using ((K.periodic p.1).int_mul k p.2).symm

variable {K}

/-- At a crossing the upper branch is the higher one. -/
theorem isOver_iff_lt {p q : Fin K.n × ℝ} (h : (K.toFun p.1 p.2).1 = (K.toFun q.1 q.2).1)
    (hpq : ¬ Canon.SameParam p q) :
    (∃ j t, K.IsCrossing (K.toFun p.1 p.2).1 p.1 p.2 j t) ↔
      (K.toFun q.1 q.2).2 < (K.toFun p.1 p.2).2 := by
  refine ⟨?_, fun hlt => ⟨q.1, q.2, rfl, h.symm, hlt⟩⟩
  rintro ⟨j, t, -, hj, hlt⟩
  rcases K.no_triple _ _ _ _ _ _ h hj.symm with h1 | h1 | h1
  · exact (hpq ((toFun_eq_iff K).1 h1)).elim
  · exact (hlt.ne (congrArg Prod.snd h1.symm)).elim
  · rwa [h1]

variable (K)

/-- The diagram of period one drawn by space curves: the heights are forgotten, and a branch is
over when a point of the link lies below it. -/
def ofSpaceCurves : Canon.PlaneDiagram where
  numComponents := K.n
  curve i t := (K.toFun i t).1
  IsOver i s := ∃ j t, K.IsCrossing (K.toFun i s).1 i s j t
  smooth i := (K.smooth i).fst
  periodic i t := congrArg Prod.fst (K.periodic i t)
  deriv_ne_zero := K.deriv_ne_zero
  no_triple p q r h h' := by
    simpa only [toFun_eq_iff] using K.no_triple p.1 q.1 r.1 p.2 q.2 r.2 h h'
  transverse p q h hpq := K.transverse p.1 q.1 p.2 q.2 h fun h' => hpq ((toFun_eq_iff K).1 h')
  over_iff p q h hpq := by
    rw [isOver_iff_lt h hpq, isOver_iff_lt h.symm fun h' => hpq h'.symm, not_lt]
    exact ⟨le_of_lt, fun h' => lt_of_le_of_ne h' fun e =>
      hpq ((toFun_eq_iff K).1 (Prod.ext h e.symm))⟩
  over_double := by
    rintro p ⟨j, t, -, hj, hlt⟩
    exact ⟨(j, t), hj.symm, fun h => hlt.ne (congrArg Prod.snd ((toFun_eq_iff K).2 h).symm)⟩

/-- **The pictures agree.** -/
theorem image_ofSpaceCurves : (ofSpaceCurves K).image = K.image := rfl

/-- The crossings agree. -/
theorem crossings_ofSpaceCurves : (ofSpaceCurves K).crossings = K.crossings := by
  ext x
  constructor
  · rintro ⟨p, q, hp, hq, hpq⟩
    exact ⟨p.1, q.1, p.2, q.2, hp, hq, fun h => hpq ((toFun_eq_iff K).1 h)⟩
  · rintro ⟨i, j, s, t, hs, ht, hst⟩
    exact ⟨(i, s), (j, t), hs, ht, fun h => hst ((toFun_eq_iff K).2 h)⟩

end SharedLemmasB.PlaneDiagram
