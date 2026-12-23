/-
Layers as band discs with sheets above their frontiers.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.Parallel
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Quads
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimLeaf

/-!
# Layers and their rims

When outside a band disc every point of a normal surface has a sheet of its type and sign above
it, the sheets above the frontier turn their lower sides to the disc, and the gaps above the
surface outside the disc are parallel. A parallel gap above a point runs along its whole curve.

## Main results

* `Pattern.IsBandDisc.isBallRim_of_outside`: the sheets above the frontier.
* `Pattern.IsBandDisc.isParallelGap_upperGap`: the gaps outside.
* `Pattern.isParallelGap_upperGap_of_sameCurve`: whole curves.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

/-- A band disc holds whole curves. -/
theorem IsBandDisc.sameCurve_iff (h : P.IsBandDisc s A) {p q : Point P.count}
    (hpq : P.SameCurve p q) : A p ↔ A q :=
  iff_of_eq (circleSetoid_le (r := Setoid.ker A) (fun x => propext (h.arc x).symm)
    (fun x => propext (h.flip x).symm) hpq)

/-- The lower side of the sheet of the same sign above is the upper side. -/
theorem HasParallelAbove.lowerGap_upperMate {p : Point P.count} (h : P.HasParallelAbove s p)
    (he : s (P.upperMate s p) = s p) : P.lowerGap s (P.upperMate s p) = P.upperGap s p :=
  (h.upperGap_upperMate (s' := s) he).1

/-- **The sheets above the frontier turn their lower sides to the disc**, when outside it every
point has a parallel above with its sign. -/
theorem IsBandDisc.isBallRim_of_outside (h : P.IsBandDisc s A) (hs : P.IsCoorientation s)
    (hout : ∀ p, ¬ A p → P.HasParallelAbove s p ∧ s (P.upperMate s p) = s p) :
    P.IsBallRim s A where
  disc := h
  coorient := hs
  sheet p hp := by
    obtain ⟨hpar, he⟩ := hout _ hp.2
    set m := P.upperMate s (P.gluePoint p)
    have hkg : C.kind (P.gluePoint p).1 = .glued := by
      rw [fst_gluePoint, C.kind_glue, hp.kind_eq]
    have hkm : C.kind m.1 = .glued := by rw [hpar.upperMate.1, hkg]
    refine ⟨P.gluePoint m, ?_⟩
    rw [lowerGap, upperGap_gluePoint hs.not hkm,
      show P.upperGap (fun q => !s q) m = P.lowerGap s m from rfl, hpar.lowerGap_upperMate he,
      upperGap_gluePoint hs hp.kind_eq, P.glueGap_glueGap]

/-- **Outside the disc the gaps above are parallel**, as whole curves are outside it. -/
theorem IsBandDisc.isParallelGap_upperGap (h : P.IsBandDisc s A) (hN : P.IsNormal)
    (hs : P.IsCoorientation s) (hout : ∀ p, ¬ A p → P.HasParallelAbove s p) {p : Point P.count}
    (hp : ¬ A p) : P.IsParallelGap (P.upperGap s p) :=
  hN.isParallelGap_upperGap hs fun q hq => hout q fun hA => hp ((h.sameCurve_iff hq).2 hA)

/-- A parallel gap above one point of a curve is one above each. -/
theorem isParallelGap_upperGap_of_sameCurve (hs : P.IsCoorientation s) {p q : Point P.count}
    (hpq : P.SameCurve p q) (h : P.IsParallelGap (P.upperGap s p)) :
    P.IsParallelGap (P.upperGap s q) := by
  let T : Point P.count → Prop := fun x => P.IsParallelGap (P.upperGap s x)
  have harc : ∀ x, T x → T (P.arc x) := fun x hx => by
    show P.IsParallelGap _
    rw [upperGap_arc hs hx.isStrip]
    exact hx.stripMate
  have hflip : ∀ x, T x → T (P.flipPoint x) := fun x hx => by
    show P.IsParallelGap _
    rw [upperGap_flipPoint hs]
    exact hx.flipGap
  exact (iff_of_eq (circleSetoid_le (r := Setoid.ker T)
    (fun x => propext ⟨harc x, fun hx => P.arc_arc x ▸ harc _ hx⟩)
    (fun x => propext ⟨hflip x, fun hx => P.flipPoint_flipPoint x ▸ hflip _ hx⟩) hpq)).1 h

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
