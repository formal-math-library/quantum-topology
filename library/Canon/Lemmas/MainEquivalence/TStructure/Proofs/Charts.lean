import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwisted
import Canon.Lemmas.MainEquivalence.TStructure.ReadDegrees

/-!
# Degrees of crystals on smooth charts

On a prestack in groupoids the degrees of a crystal are read on all smooth charts: these are the
degrees of the cohomology of its complexes of modules over the differential operators.

## Main definitions and results

* `SatakeTheory.MainEquivalence.Chart`: the smooth charts of a prestack in groupoids.
* `SatakeTheory.MainEquivalence.chartHomology`: the cohomology of a crystal on a chart.
* `SatakeTheory.MainEquivalence.exists_isReadOn_halfTwisted`: the degrees of half-twisted crystals.
-/

noncomputable section

universe u

open CategoryTheory Limits Triangulated DerivedGeometry LanglandsStatement
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint (chartModule)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- **The smooth charts** of a prestack in groupoids: the points over smooth algebras that lift
along square-zero thickenings. -/
def Chart (X : ClassicalPrestack k) : Type (u + 1) :=
  {w : X.obj // Algebra.Smooth k (X.p.obj w) ∧ X.HasInfinitesimalLifting w}

variable [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k}

/-- **The cohomology of a crystal on a smooth chart** in degree zero. -/
def chartHomology (w : Chart X) :
    StableHomotopy (isStableCategory_qcoh X.deRham) ⥤ AddCommGrpCat.{u} :=
  have := w.2.1
  chartModule w.1 ⋙ forget₂ _ AddCommGrpCat

/-- It is the group under the module over the operators. -/
theorem isZero_chartHomology_iff (w : X.obj) [h : Algebra.Smooth k (X.p.obj w)]
    (hw : X.HasInfinitesimalLifting w) (F : StableHomotopy (isStableCategory_qcoh X.deRham)) :
    IsZero ((chartHomology ⟨w, h, hw⟩).obj F) ↔ IsZero ((chartModule w).obj F) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  exact ⟨AddCommGrpCat.subsingleton_of_isZero, fun h' =>
    @AddCommGrpCat.isZero_of_subsingleton ((chartHomology ⟨w, h, hw⟩).obj F) h'⟩

instance (w : Chart X) : (chartHomology w).IsHomological :=
  have := w.2.1
  let U := forget₂ (ModuleCat (differentialOperators k (X.p.obj w.1))) AddCommGrpCat.{u}
  have : (chartModule w.1 ⋙ U).IsHomological :=
    ⟨fun T hT => ((chartModule w.1).map_distinguished_exact T hT).map U⟩
  this

instance (w : Chart X) (J : Type u) : PreservesColimitsOfShape (Discrete J) (chartHomology w) :=
  have := w.2.1
  let U := forget₂ (ModuleCat (differentialOperators k (X.p.obj w.1))) AddCommGrpCat.{u}
  inferInstanceAs (PreservesColimitsOfShape (Discrete J) (chartModule w.1 ⋙ U))

/-- **The degrees of half-twisted crystals** are read on smooth charts if those of all crystals on
the gerbe are. -/
theorem exists_isReadOn_halfTwisted {L : StackLine X}
    {t : TStructure (StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham))}
    (h : IsReadOn t chartHomology) :
    ∃ s : TStructure (StableHomotopy (isStableCategory_halfTwisted L)),
      IsReadOn s fun w => ofHalfTwisted L ⋙ chartHomology w := by
  obtain ⟨s, hs⟩ := exists_tStructure_halfTwisted L t
  exact ⟨s, h.comp (ofHalfTwisted L) hs⟩

end SatakeTheory.MainEquivalence
