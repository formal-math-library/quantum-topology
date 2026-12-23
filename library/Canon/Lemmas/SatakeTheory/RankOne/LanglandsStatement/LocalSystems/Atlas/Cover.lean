import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Cover
import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.Charts
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChart.Coordinates

/-!
# The cover of the atlas of local systems

A smooth projective connected curve has a two-chart cover by coordinate charts whose intersection
is a coordinate chart too. With `TwoChartCover.isPullback_ι` and the covering of the ranges these
are the hypotheses of the gluing of local systems along two charts.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.range_ι_union`: the charts cover.
* `LanglandsStatement.exists_coordinateChartCover`: the cover.
-/

universe u

open CategoryTheory AlgebraicGeometry Polynomial DeRhamCrystal
open ClassicalLanglands.Picard SatakeTheory.RankOne.ClassicalLanglands.Picard
  ClassicalLanglands.CurveBridge SatakeTheory.RankOne.ClassicalLanglands.CurveBridge

noncomputable section

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

namespace SatakeTheory.RankOne

/-- The ranges of the two charts cover the curve. -/
theorem ClassicalLanglands.Picard.TwoChartCover.range_ι_union (C : TwoChartCover X.hom) :
    Set.range C.ι₀.left ∪ Set.range C.ι₁.left = Set.univ :=
  Set.eq_univ_of_forall fun x => C.isOpenPair_ι.covers x

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.LanglandsStatement

/-- **A curve has a two-chart cover by coordinate charts meeting in a coordinate chart.** -/
theorem exists_coordinateChartCover :
    ∃ C : TwoChartCover X.hom, IsCoordinateChart C.ι₀ ∧ IsCoordinateChart C.ι₁ ∧
      IsCoordinateChart (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ C.ι₀) := by
  obtain ⟨C, y₀, y₁, h₀, h₁⟩ := exists_twoChartCover_etale X.hom
  have hW : IsAffineOpen (C.U₀ ⊓ C.U₁) := C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t
  have h := etale_eval₂_map X.hom C.isAffineOpen₀ hW inf_le_left h₀
  refine ⟨C, ⟨C.isAffineOpen₀.isOpenImmersion_fromSpec,
      aeval (R := k) (A := C.toTwoChartCurve.A₀) y₀, ?_⟩,
    ⟨C.isAffineOpen₁.isOpenImmersion_fromSpec,
      aeval (R := k) (A := C.toTwoChartCurve.A₁) y₁, ?_⟩,
    ⟨?_, C.toTwoChartCurve.i₀.comp (aeval (R := k) (A := C.toTwoChartCurve.A₀) y₀), ?_⟩⟩
  · exact h₀
  · exact h₁
  · change IsOpenImmersion (Spec.map (X.left.presheaf.map (homOfLE inf_le_left).op) ≫
      C.isAffineOpen₀.fromSpec)
    rw [C.isAffineOpen₀.map_fromSpec hW]
    exact hW.isOpenImmersion_fromSpec
  · have e : (C.toTwoChartCurve.i₀.comp
        (aeval (R := k) (A := C.toTwoChartCurve.A₀) y₀)).toRingHom =
        (eval₂RingHom (constants X.hom (C.U₀ ⊓ C.U₁))
          (X.left.presheaf.map (homOfLE inf_le_left).op y₀) : k[X] →+* C.toTwoChartCurve.A) := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · exact (congrArg C.toTwoChartCurve.i₀ (aeval_C _ c)).trans
          ((C.toTwoChartCurve.i₀.commutes c).trans (eval₂_C _ _).symm)
      · exact (congrArg C.toTwoChartCurve.i₀ (aeval_X _)).trans (eval₂_X _ _).symm
    rw [e]
    exact h

end SatakeTheory.RankOne.LanglandsStatement

end
