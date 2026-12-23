/-
A manifold cut along a submanifold of codimension one.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Cutting along a hypersurface

Cutting a manifold `X` along a closed two-sided submanifold `Y` of codimension one in its interior
gives a manifold `X'` with a gluing map onto `X` that is one to one away from `Y` and folds two
new pieces of boundary of `X'`, each a copy of `Y`, onto `Y`. Gluing those two pieces back gives
`X`.

## Main definition

* `Manifold.IsCutAlong`: a gluing map exhibits a manifold as the cut of another along a
  submanifold.
-/

open Set Function Topology Module
open scoped Manifold ContDiff

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {EY HY : Type*} [NormedAddCommGroup EY]
  [NormedSpace ℝ EY] [TopologicalSpace HY] (J : ModelWithCorners ℝ EY HY)
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {X' : Type*} [TopologicalSpace X'] [ChartedSpace H' X']

/-- The manifold `X'` with the map `π : X' → X` is `X` cut along the submanifold `e : Y → X`,
with the two copies `jp, jm : Y → X'` of `Y`:

* `e` is a smooth embedding of codimension one into the interior of `X`, with injective
  differentials, and so are `jp` and `jm` as maps into `X'`, with disjoint images;
* `π` is smooth, proper and onto with bijective differentials, it restricts to `e` on both
  copies, over `e(Y)` there is nothing but the two copies, and `π` is injective elsewhere;
* the boundary of `X'` consists of the points over the boundary of `X` and of the two copies.

See more: freed-classical-chern-simons p.10
See more: freed-quinn-finite-gauge-group p.7
Convention: the models of `X` and `X'` may differ, as `X` may be without boundary; `Y` is an abstract manifold placed in `X` by `e`, and only the gluing map back to `X` is given; which copy is which is fixed by orientations, where they matter. -/
def IsCutAlong (e : Y → X) (π : X' → X) (jp jm : Y → X') : Prop :=
  finrank ℝ EY + 1 = finrank ℝ E ∧
    (ContMDiff J I ∞ e ∧ IsEmbedding e ∧ (∀ y, Injective (mfderiv J I e y)) ∧
      range e ⊆ I.interior X) ∧
    (ContMDiff J I' ∞ jp ∧ IsEmbedding jp ∧ ∀ y, Injective (mfderiv J I' jp y)) ∧
    (ContMDiff J I' ∞ jm ∧ IsEmbedding jm ∧ ∀ y, Injective (mfderiv J I' jm y)) ∧
    Disjoint (range jp) (range jm) ∧
    (ContMDiff I' I ∞ π ∧ IsProperMap π ∧ Surjective π ∧ ∀ x, Bijective (mfderiv I' I π x)) ∧
    (π ∘ jp = e ∧ π ∘ jm = e ∧ π ⁻¹' range e = range jp ∪ range jm ∧
      InjOn π (π ⁻¹' range e)ᶜ) ∧
    I'.boundary X' = π ⁻¹' I.boundary X ∪ (range jp ∪ range jm)

end Manifold
