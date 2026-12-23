/-
Transverse maps into a manifold and the oriented intersection number of two maps.
-/
import Canon.Manifold.Orientation
import Canon.LinearAlgebra.Orientation.Prod
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Transversality and oriented intersection numbers

Let `f : A → N` and `g : B → N` be maps between manifolds.  They are *transverse* when, at every
pair of points `a`, `b` with `f a = g b`, the images of the two differentials span the tangent
space of `N`.  When `A`, `B` and `N` are oriented and `dim A + dim B = dim N`, each such pair gets
a sign, and the *intersection number* of `f` and `g` is the sum of these signs.

## Main definitions

* `Manifold.Transverse IA IB IN f g`: the maps `f` and `g` are transverse.
* `Manifold.intersectionSign oA oB oN f g a b`: the sign `1`, `-1` or `0` of the pair `(a, b)`.
* `Manifold.intersectionNumber oA oB oN f g`: the sum of the signs over all pairs.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]

variable (IA IB IN) in
/-- The sum of the differentials of `f` at `a` and of `g` at `b`, read in the model vector
spaces (every tangent space of a manifold is its model vector space): the linear map
`(u, v) ↦ df_a(u) + dg_b(v)` from `EA × EB` to `EN`. -/
def sumDeriv (f : A → N) (g : B → N) (a : A) (b : B) : (EA × EB) →ₗ[ℝ] EN :=
  LinearMap.coprod (show EA →ₗ[ℝ] EN from (mfderiv IA IN f a).toLinearMap)
    (show EB →ₗ[ℝ] EN from (mfderiv IB IN g b).toLinearMap)

variable (IA IB IN) in
/-- Two maps `f : A → N` and `g : B → N` into a manifold are transverse: at every pair of points
`a`, `b` with the same image `f a = g b`, the images of the differentials of `f` at `a` and of
`g` at `b` together span the tangent space of `N`, that is `(u, v) ↦ df_a(u) + dg_b(v)` is
surjective.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.315.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Definition 11.1, Lemma 11.2;
Cohen, Bundles, Homotopy, and Manifolds; Cohen, Bundles, Manifolds, and Homotopy
Convention: stated for two maps in place of two submanifolds, which enter through their inclusions; differentiability of the maps is not part of the predicate; Mathlib's differential of a map at a point where it is not differentiable is zero. -/
def Transverse (f : A → N) (g : B → N) : Prop :=
  ∀ a b, f a = g b → Function.Surjective (sumDeriv IA IB IN f g a b)

open scoped Classical in
/-- The sign of a pair of points `a`, `b` for two maps `f : A → N`, `g : B → N` between oriented
manifolds.  If `f a = g b` and `(u, v) ↦ df_a(u) + dg_b(v)` is a linear isomorphism from the
product of the tangent spaces of `A` at `a` and of `B` at `b` onto the tangent space of `N`, the
sign is `1` when this isomorphism carries the product orientation (first factor first) to the
orientation of `N`, and `-1` when it does not.  For every other pair the sign is `0`. -/
def intersectionSign (oA : Orientation IA A) (oB : Orientation IB B) (oN : Orientation IN N)
    (f : A → N) (g : B → N) (a : A) (b : B) : ℤ :=
  if h : f a = g b ∧ Function.Bijective (sumDeriv IA IB IN f g a b) then
    if _root_.Orientation.reindex ℝ EN (finCongr (LinearEquiv.ofBijective _ h.2).finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ (EA × EB))) (LinearEquiv.ofBijective _ h.2)
          (_root_.Orientation.prod
            (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a)
            (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b))) =
        (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f a)) then 1 else -1
  else 0

/-- The **intersection number** of two oriented manifolds `A` and `B` in an oriented manifold `N`
with `dim A + dim B = dim N`: the sum of the signs of their intersection points.  Each of the two
is given by a map to `N`, which for a submanifold is its inclusion, and an intersection point is a
pair `(a, b)` with `f a = g b`.  Its sign is `1` if a positive basis of the tangent space of `A`,
followed by a positive basis of the tangent space of `B`, is a positive basis of the tangent space
of `N`, and `-1` if it is a negative basis.  The two are meant to be transverse and to have finitely
many intersection points, as compact transverse submanifolds do.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.315; Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.314.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §94.1, Definition p.2271; Benedetti, Lectures
on Differential Topology, arXiv:1907.10297, 12.3; Cohen, Bundles, Homotopy, and Manifolds
Convention: for transverse compact submanifolds `A`, `B` (Def. 10.31; no moving to transverse position), which enter by their inclusions, `f` first; wider: any maps, all pairs of points with one image summed. Defaults: 0 for a pair that gives no basis, 0 if infinitely many signs are nonzero, differential 0 where none exists. -/
def intersectionNumber (oA : Orientation IA A) (oB : Orientation IB B) (oN : Orientation IN N)
    (f : A → N) (g : B → N) : ℤ :=
  ∑ᶠ p : A × B, intersectionSign oA oB oN f g p.1 p.2

end Manifold
