/-
Curves represent one arc exactly when they are isotopic.
-/
import Canon.Lemmas.MarkedSurface.Isotopy
import Canon.MarkedSurface.TaggedArc.Arc

/-!
# The curves of one arc

Ambient isotopy is an equivalence relation, so two curves represent one arc exactly when they are
isotopic.

## Main results

* `MarkedSurface.Arc.mk_eq_mk_iff`: equality of arcs.
* `MarkedSurface.Arc.IsRepresentative.ambientIsotopic`: representatives of one arc are isotopic.
-/

namespace MarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {M : Finset S}

/-- Two curves represent one arc exactly when they are ambient isotopic. -/
theorem Arc.mk_eq_mk_iff {C C' : Set S} {hC : IsSimpleArcCurve I M C}
    {hC' : IsSimpleArcCurve I M C'} :
    Arc.mk C hC = Arc.mk C' hC' ↔ AmbientIsotopic (↑M) C C' :=
  Quot.eq.trans ((equivalence_ambientIsotopic (M : Set S)).comap Subtype.val).eqvGen_iff

/-- Two representatives of one arc are ambient isotopic. -/
theorem Arc.IsRepresentative.ambientIsotopic {a : Arc I M} {C C' : Set S}
    (h : a.IsRepresentative C) (h' : a.IsRepresentative C') : AmbientIsotopic (↑M) C C' :=
  h.elim fun _ e => h'.elim fun _ e' => Arc.mk_eq_mk_iff.1 (e.trans e'.symm)

end MarkedSurface
