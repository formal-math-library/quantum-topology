/-
The counted classes with discs have non-negative domains.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Sutured.Floer

/-!
# Positivity for the data of a balanced diagram

Near the divisor of a marked point the structures of the data are the complex structure of the
symmetric product, and every region has a marked point.  So a class with a disc for a path of the
data has a non-negative domain.

## Main results

* `Sutured.SurfaceFloerData.domain_nonneg`
* `Sutured.BalancedDiagram.domain_nonneg`
-/

noncomputable section

open Set HeegaardFloer
open Manifold3 (circleSet)
open scoped Manifold ContDiff

namespace Sutured.SurfaceFloerData

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} (T : SurfaceFloerData a b)

/-- **Positivity.**  The domain of a class with an unparametrised disc is non-negative off the
curves. -/
theorem domain_nonneg (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k)) (J : T.Path)
    {x y : SymmetricProductSpace S d} {φ : WhitneyClass (torus a) (torus b) x y}
    (hne : (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J.1 (torus a) (torus b) x y φ).Nonempty)
    {f : S → ℤ} (hf : FloerAnalysis.IsDomain a b φ f) {p : S}
    (hp : p ∈ FloerAnalysis.offCurves a b) : 0 ≤ f p := by
  obtain ⟨-, u, hu, -⟩ := hne
  obtain ⟨F, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := T.exists_isNearlySymmetric
  exact FloerAnalysis.hasClassMultiplicity_nonneg ha hb T.meetsEveryRegion hV hBV J.2.1.1.2.1 hu
    (by simpa [FloerAnalysis.offCurves, FloerAnalysis.curveUnion, forall_and] using hp)
    ((hf p hp _).2 rfl)

end Sutured.SurfaceFloerData

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]

/-- The same for a balanced diagram: off the circles the domain of a class with a disc is
non-negative. -/
theorem domain_nonneg {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (J : T.Path)
    {x y : D.SymProduct} {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y}
    (hne : (unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x y φ).Nonempty)
    {f : D.Surface → ℤ} (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    {p : D.Surface} (hp : p ∉ circleSet D.lower ∪ circleSet D.upper) : 0 ≤ f p :=
  T.domain_nonneg (fun k => (isCompact_range (D.isCurveFamily_lower.continuous k)).isClosed)
    (fun k => (isCompact_range (D.isCurveFamily_upper.continuous k)).isClosed) J hne hf hp

end Sutured.BalancedDiagram

end
