import Canon.Lemmas.MainEquivalence.Contraction.ChartVariables
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.Charts
import Canon.Lemmas.MainEquivalence.TStructure.TruncationSteps

/-!
# What a truncation splits off on smooth charts

Let the half-twisted crystals that vanish on an open part be the upper half of a t-structure.  A
half-twisted crystal then has a reflection that vanishes there.  On the charts of a larger open part
its homology is that of the step between the two truncations.

## Main definitions and results

* `SatakeTheory.MainEquivalence.contractingChart`: a contracting chart as a smooth chart.
* `SatakeTheory.MainEquivalence.stepHomology`: the homology of the reflection on a chart.
* `SatakeTheory.MainEquivalence.isHomological_stepHomology`: it is a homological functor.
-/

noncomputable section

universe u

open CategoryTheory Triangulated DerivedGeometry LanglandsStatement

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- A contracting chart as a smooth chart. -/
def contractingChart (c : X.ContractingChart) : Chart X :=
  ⟨c.point, c.smooth_point, c.hasInfinitesimalLifting⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {L : StackLine X}

/-- **The homology on a chart** of what the truncation of a half-twisted crystal splits off. -/
abbrev stepHomology (τ : TStructure (StableHomotopy (isStableCategory_halfTwisted L)))
    (w : Chart (squareRootGerbe L)) :
    StableHomotopy (isStableCategory_halfTwisted L) ⥤ AddCommGrpCat.{u} :=
  τ.truncGE 1 ⋙ ofHalfTwisted L ⋙ chartHomology w

/-- Triangles of half-twisted crystals give long exact sequences. -/
theorem isHomological_stepHomology
    {τ : TStructure (StableHomotopy (isStableCategory_halfTwisted L))}
    (hτ : ∀ n, τ.ge n = τ.ge 0) (w : Chart (squareRootGerbe L)) :
    (stepHomology τ w).IsHomological :=
  isHomological_truncGE_comp hτ _

end SatakeTheory.MainEquivalence

end
