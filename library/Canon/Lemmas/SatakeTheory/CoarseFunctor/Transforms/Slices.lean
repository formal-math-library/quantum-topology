import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.VectorBundles
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.UniversalPoints
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# Slices of a map of prestacks

Let `q : P ⟶ X` be a map of prestacks in groupoids, such as the bases of vector bundles on `X` with
the projection.  Over a family of points of `X` it may have slices: finitely many points of `P` with
smooth coproducts with all points, one of which is polynomial near each prime of a point over the
family.

## Main definitions

* `SatakeTheory.Transforms.HasCoproductAt`: coproducts of two points, with a condition on the algebra.
* `SatakeTheory.Transforms.HasSlices`: slices over a family of points.
* `SatakeTheory.Transforms.framePairs`: the bases of two vector bundles on a prestack.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.Transforms

variable {k : Type u} [CommRing k] {P X : ClassicalPrestack k}

/-- The points `z` and `s` have a coproduct, whose algebra is one over that of `z` by a map in
`Q`. -/
def HasCoproductAt (Q : MorphismProperty (CommAlgCat.{u} k)) (z s : P.obj) : Prop :=
  ∃ (c : P.obj) (m : z ⟶ c) (n : s ⟶ c), Q (P.p.map m) ∧
    ∀ {y : P.obj} (f : z ⟶ y) (g : s ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g

variable {ι : Type*} (q : P.toBasedCategory ⥤ᵇ X.toBasedCategory) (a : ι → X.obj)

/-- A *slice* in reach of a family of points of the target: a point of the source with a smooth
algebra, infinitesimal lifting and smooth coproducts with all points, which the family reaches
smooth locally. -/
structure IsSlice (s : P.obj) : Prop where
  smooth : Algebra.Smooth k (P.p.obj s)
  hasInfinitesimalLifting : P.HasInfinitesimalLifting s
  hasCoproductAt (z : P.obj) : HasCoproductAt (smoothMaps k) z s
  isLocallyReached : X.IsLocallyReached RingHom.Smooth a (q.obj s)

/-- A map of prestacks *has slices* over a family of points of the target if there are finitely many
slices in reach of the family such that near each prime of each point over the family the coproduct
with one of them is polynomial. -/
def HasSlices : Prop :=
  ∃ (n : ℕ) (S : Fin n → P.obj), (∀ i, IsSlice q a (S i)) ∧
    ∀ (j : ι) (z : P.obj), Nonempty (a j ⟶ q.obj z) → ∀ p : PrimeSpectrum (P.p.obj z),
      ∃ (i : Fin n) (z' : P.obj) (t : z ⟶ z'), smoothMaps k (P.p.map t) ∧
        p ∈ Set.range (PrimeSpectrum.comap (P.p.map t).hom.toRingHom) ∧
        HasCoproductAt (polynomialMaps k) z' (S i)

/-- The bases of two vector bundles on a prestack. -/
abbrev framePairs {r₁ r₂ : ℕ} (θ₁ : X.toBasedCategory ⥤ᵇ (vectorBundles k r₁).toBasedCategory)
    (θ₂ : X.toBasedCategory ⥤ᵇ (vectorBundles k r₂).toBasedCategory) : X.obj ⥤ Type u :=
  FunctorToTypes.prod (θ₁.toFunctor ⋙ bundleFrames k r₁) (θ₂.toFunctor ⋙ bundleFrames k r₂)

end SatakeTheory.Transforms
