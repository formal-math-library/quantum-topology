import Canon.Other.Proofs.Lemmas.Manifold.ProductFactorOrientation
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Skein.Thickening

/-!
# Orientations of a thickening

Every orientation of a thickening `F × (0, 1)` is that of exactly one orientation of `F`.
-/

noncomputable section

open Module Set Filter
open scoped Manifold Topology ContDiff

namespace Canon.Skein

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I 1 F]

/-- The coordinate changes of the interval of heights are identities. -/
theorem tangentCoordChange_openUnitInterval (s t u : openUnitInterval) :
    tangentCoordChange 𝓘(ℝ) s t u = ContinuousLinearMap.id ℝ ℝ := by
  have h : chartAt ℝ s = chartAt ℝ t := rfl
  have hs : extChartAt 𝓘(ℝ) s = extChartAt 𝓘(ℝ) t := by simp [extChartAt, h]
  have e : tangentCoordChange 𝓘(ℝ) s t u = tangentCoordChange 𝓘(ℝ) s s u := by
    simp only [tangentCoordChange_def, hs]
  rw [e]
  exact ContinuousLinearMap.ext fun v => tangentCoordChange_self (by
    simp [extChartAt, TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq])

/-- The orientation of the interval of heights is that of the line at every height. -/
theorem heightOrientation_orient (t : openUnitInterval) :
    heightOrientation.orient t = ManifoldOrientation.real.orient (t : ℝ) :=
  ManifoldOrientation.restrict_ofVectorSpace_orient realOrientation openUnitInterval t

/-- An orientation of the thickening of `F` is the thickening of an orientation of `F`. -/
theorem exists_thickeningOrientation_eq
    (oc : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    ∃ o : ManifoldOrientation I F, thickeningOrientation o = oc := by
  have : PreconnectedSpace openUnitInterval := Subtype.preconnectedSpace isPreconnected_Ioo
  exact ManifoldOrientation.exists_prod_eq heightOrientation ⟨1 / 2, by constructor <;> norm_num⟩
    tangentCoordChange_openUnitInterval
    (fun t => by rw [heightOrientation_orient, heightOrientation_orient]; rfl) oc

end Canon.Skein

end
