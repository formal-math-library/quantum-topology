import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.ClassicalLanglands.WeilPairing
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Perfect
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DetCohomology.Multiplicative.Line
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DetCohomology.Sheaf.BaseChangeMap

/-!
# The determinant of cohomology of vector bundles on a curve

For a smooth projective connected curve `X` over an algebraically closed field and vector bundles
on `X × S`, the determinant of cohomology is a line bundle on `S`, has a unique base change
isomorphism along each map `S' → S`, and has natural multiplicativity isomorphisms.

## Main statements

* `AlgebraicGeometry.DetCohomology.nonempty_twoChartCover`.
* `AlgebraicGeometry.DetCohomology.isInvertible_detCohomology_curve`.
* `AlgebraicGeometry.DetCohomology.existsUnique_isDetBaseChange_curve`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace ClassicalLanglands ClassicalLanglands.Picard

namespace SatakeTheory.RankOne.AlgebraicGeometry.DetCohomology

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.DetCohomology
open _root_.DetCohomology _root_.AlgebraicGeometry.Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsAlgClosed k]
  [IsSmoothProjectiveCurve f]

/-- A smooth projective connected curve has a cover by two charts with inverse coordinates. -/
theorem nonempty_twoChartCover : Nonempty (TwoChartCover f) := by
  have := CurveBridge.isIntegral f
  let _ := AlgebraicSet.functionFieldAlgebra f
  have := CurveBridge.isCurveField f
  obtain ⟨t, ht⟩ := CurveField.exists_transcendental (k := k) (K := X.functionField)
  obtain ⟨C, -⟩ := exists_twoChartCover f ht
  exact ⟨C⟩

variable {f} {S S' : Over (Spec (.of k))} {E : (DetCohomology.Total f S).Modules}

/-- Near every point of the base the direct image of a vector bundle on the curve has a
resolution. -/
theorem exists_resolution_curve (hE : E.IsVectorBundle) (x : S.left) :
    ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E V) := by
  have := CurveBridge.isIntegral f
  obtain ⟨C⟩ := nonempty_twoChartCover f
  exact exists_resolution_nhds C hE x

/-- Pullbacks of resolutions of vector bundles on the curve are resolutions. -/
theorem isQuasiIso_pullback_curve (hE : E.IsVectorBundle) (φ : S' ⟶ S) (V : S.left.affineOpens)
    (a : Resolution E V) (V' : S'.left.affineOpens) (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) :
    (a.toFrame.pullback φ h).IsQuasiIso := by
  obtain ⟨C⟩ := nonempty_twoChartCover f
  exact isQuasiIso_pullback_resolution C hE φ V a V' h

/-- The determinant of cohomology of a vector bundle on the curve is a line bundle. -/
theorem isInvertible_detCohomology_curve (hE : E.IsVectorBundle) :
    (detCohomology f S E).IsInvertible :=
  isInvertible_detCohomology (exists_resolution_curve hE)

/-- Along each map of bases there is exactly one base change isomorphism of determinants of
cohomology. -/
theorem existsUnique_isDetBaseChange_curve (hE : E.IsVectorBundle) (φ : S' ⟶ S) :
    ∃! β : (pullback φ.left).obj (detCohomology f S E) ≅
      detCohomology f S' ((pullback (totalMap f φ)).obj E), IsDetBaseChange φ E β.hom := by
  obtain ⟨β, hβ, huniq⟩ := existsUnique_isDetBaseChange (exists_resolution_curve hE) φ
    (isQuasiIso_pullback_curve hE φ)
  have := isIso_of_isDetBaseChange (exists_resolution_curve hE) φ
    (isQuasiIso_pullback_curve hE φ) hβ
  exact ⟨asIso β, hβ, fun γ hγ => Iso.ext (huniq _ hγ)⟩

end SatakeTheory.RankOne.AlgebraicGeometry.DetCohomology
