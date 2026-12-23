import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PuncturedChart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.RegularSections

/-!
# Taylor coefficients over two charts of a curve

Let a curve have two affine charts that contain a point.  The bundle of a representation has
sections over each chart, and these are given by their Taylor coefficients at the point.

## Main definitions

* `SatakeTheory.CoarseFunctor.chartRows`: the Taylor coefficients.
-/

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands
open ClassicalLanglands.Picard (TwoChartCover)
open DerivedGeometry HopfAlgebra LaurentSeries
open TensorProduct

noncomputable section

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

variable {k H R : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [CommRing R]
  [Algebra k R] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [AlgebraicGeometry.IsIntegral X.left] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))]
  {s : X.left.presheaf.stalk (ratPointImage x)} (hs : IsUniformizerAt x s) (C : TwoChartCover X.hom)

/-- **The Taylor coefficients of the sections** of the bundle of a representation over one of two
charts; `c` are the coefficients of the representation and `T` is a torsor on the curve without the
point. -/
def chartRows {d : ℕ} (c : Fin d → Fin d → H)
    (T : Subalgebra (functionsOver R (regularExpansions hs {ratPointImage x}ᶜ)) (R⸨X⸩ ⊗[k] H))
    (j : Fin 2) : Submodule R (Fin d × ℕ → R) :=
  (regularSections (regularExpansions hs ((![C.U₀, C.U₁] j : Set X.left) \ {ratPointImage x}))
    c T).map (taylorCoeff R d)

end SatakeTheory.CoarseFunctor

end
