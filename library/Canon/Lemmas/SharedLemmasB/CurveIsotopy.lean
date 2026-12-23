/-
Isotopies of marked surfaces and of surfaces with base points, and the curves that they identify.
-/
import Canon.Lemmas.MarkedSurface.Isotopy
import Canon.Skein.MultiCurve.DehnThurston

/-!
# Curves on a surface up to isotopy: the two relations agree

Isotopy of subsets of a surface relative to finitely many points is defined twice: as
`MarkedSurface.AmbientIsotopic` for curve diagrams on marked surfaces, and as
`SimpleCurveSystem.IsotopicRel` for multicurves.  The two relations are the same.  It is an
equivalence relation, so two reduced multicurves are equal exactly when their curves are isotopic on
the surface marked in the base points.

## Main results

* `SharedLemmasB.CurveIsotopy.ambientIsotopic_eq`: the two relations are equal.
* `SharedLemmasB.CurveIsotopy.mk_eq_mk_iff`: equality of reduced multicurves.
-/

open Set

namespace SharedLemmasB.CurveIsotopy

variable {S : Type*} [TopologicalSpace S]

/-- The two relations of isotopy relative to a set of points are equal. -/
theorem ambientIsotopic_eq :
    @MarkedSurface.AmbientIsotopic S _ = SimpleCurveSystem.IsotopicRel := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H S] {B : Finset S}

open CurveDiagram in
/-- Two reduced multicurves are equal exactly when their curves are isotopic on the surface which is
marked in the base points. -/
theorem mk_eq_mk_iff (D D' : SimpleCurveSystem I S B) (hD : ∀ c, ¬ D.IsTrivial c)
    (hD' : ∀ c, ¬ D'.IsTrivial c) :
    ReducedMultiCurve.mk D hD = ReducedMultiCurve.mk D' hD' ↔
      MarkedSurface.AmbientIsotopic (B : Set S) (⋃ c, D.path c '' dom c)
        (⋃ c, D'.path c '' dom c) :=
  Quot.eq.trans ((MarkedSurface.equivalence_ambientIsotopic (B : Set S)).comap
    fun X : {D : SimpleCurveSystem I S B // ∀ c, ¬ D.IsTrivial c} =>
      ⋃ c, X.1.path c '' dom c).eqvGen_iff

end SharedLemmasB.CurveIsotopy
