/-
Orientations of manifolds with corners, in the sense of Mathlib's `IsManifold`.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.Orientation
import Canon.Lemmas.Manifold.ModelSpace

/-!
# Orientations of manifolds

An orientation of a `C¹` manifold `M` modelled on `I : ModelWithCorners ℝ E H` is a choice of
orientation of every tangent space that is locally constant when read in charts.  The manifold
may have boundary or corners and any finite dimension, including zero, where an orientation is a
sign at each point.  The type of orientations is written down for every model vector space `E`:
when `E` has infinite dimension, `finrank ℝ E = 0` and, as in dimension zero, an orientation is a
locally constant sign.  Orientability is a notion of manifolds of finite dimension, and
`Manifold.IsOrientableB` is stated for these alone.

## Main definitions

* `Manifold.Orientation I M`: the type of orientations of `M`.
* `Manifold.Orientation.neg`: the reversed orientation, also written `-o`.
* `Manifold.Orientation.ofModel I o`: the constant orientation of the model space `H`.
* `Manifold.IsOrientableB I M`: the manifold `M`, of finite dimension, has an orientation.
* `Manifold.Orientation.PreservesAt o o' f x`: the differential of `f` at `x` is invertible and
  carries `o` at `x` to `o'` at `f x`.
* `Manifold.Orientation.Preserves o o' f`: `f` preserves orientation at every point.
* `Manifold.Orientation.Reverses o o' f`: the same with `-o'`.
-/

open scoped Manifold Topology ContDiff
open Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- An orientation of the manifold `M`: an orientation `toFun x` of each tangent space
`TangentSpace I x`, varying continuously with `x`.  Continuity is expressed in charts: for every
point `x₀` and all `x` near `x₀`, the derivative at `x` of the change of coordinates from the
preferred chart at `x` to the preferred chart at `x₀` (Mathlib's `tangentCoordChange I x x₀ x`,
a linear automorphism of `E`) carries the orientation at `x` to the orientation at `x₀`.

See more: standard textbooks
Convention: orientations of a tangent space are Mathlib's `Orientation ℝ (TangentSpace I x) (Fin n)`, `n = finrank ℝ E`, so a manifold of dimension zero carries a sign at each point; `E` may have infinite dimension, and then `n = 0` and an orientation is likewise a locally constant sign. -/
structure Orientation where
  /-- The orientation of the tangent space at each point. -/
  toFun : ∀ x : M, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))
  /-- Read in the preferred chart at `x₀`, the orientation is constant near `x₀`. -/
  locally_const : ∀ x₀ : M, ∀ᶠ x in 𝓝 x₀, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀,
    (∀ v, A v = tangentCoordChange I x x₀ x v) ∧
      _root_.Orientation.map (Fin (finrank ℝ E)) A (toFun x) = toFun x₀

variable {I M}

/-- The reversed orientation: the opposite orientation on every tangent space. -/
def Orientation.neg (o : Orientation I M) : Orientation I M where
  toFun x := -o.toFun x
  locally_const x₀ := by
    filter_upwards [o.locally_const x₀] with x hx
    obtain ⟨A, hA, h⟩ := hx
    exact ⟨A, hA, by rw [_root_.Orientation.map_neg, h]⟩

instance : Neg (Orientation I M) := ⟨Orientation.neg⟩

variable (I) in
/-- The constant orientation of the model space `H`, viewed as a manifold over itself: every
tangent space of `H` is the model vector space `E`, and each gets the given orientation of `E`.
This covers `E` itself with the trivial model, and half-spaces and quadrants.

See more: standard textbooks -/
def Orientation.ofModel (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) : Orientation I H where
  toFun _ := o
  locally_const x₀ := Filter.Eventually.of_forall fun x =>
    ⟨LinearEquiv.refl ℝ E, fun v => (tangentCoordChange_modelSpace I x x₀ v).symm,
      DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) (M := E) (Fin (finrank ℝ E))) o⟩

variable (I M)

/-- A differentiable manifold of finite dimension is orientable when its tangent bundle is: the
tangent spaces can be oriented so that the orientations are locally constant when read in
charts.  This is the reduction of the structure group of the tangent bundle to the linear maps
of positive determinant, written as a class of bases of every tangent space that the local
trivialisations of the bundle, the charts, carry to one class of bases of the model vector
space.  The manifold may have boundary or corners, and the tangent spaces at the boundary points
are oriented as well.  The model vector space is assumed finite-dimensional.  In dimension zero
every manifold is orientable.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.313.
See more: Friedl, Algebraic topology I-VI, §6.11, Definition p.297–298; Cohen, Bundles, Homotopy, and
Manifolds, Definition 2.10
Convention: the reduction of the structure group of the tangent bundle is given in the form of orientations of all tangent spaces that are constant in charts; `M` is a `C¹` manifold of finite dimension and may have boundary or corners, where tangent spaces are oriented too.
-/
def IsOrientableB [FiniteDimensional ℝ E] : Prop := Nonempty (Orientation I M)

variable {I M}

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The map `f : M → M'` between oriented manifolds preserves orientation at the point `x`: its
differential `mfderiv I I' f x` is a linear isomorphism of tangent spaces which carries the
orientation of `M` at `x` to the orientation of `M'` at `f x`.  This is the form to use for maps
that are local diffeomorphisms only on part of their domain.

See more: standard textbooks
Convention: the predicate includes invertibility of the differential at `x`; in particular `M` and `M'` have the same dimension. -/
def Orientation.PreservesAt (o : Orientation I M) (o' : Orientation I' M') (f : M → M')
    (x : M) : Prop :=
  ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I' (f x),
    (∀ v, A v = mfderiv I I' f x v) ∧
      _root_.Orientation.reindex ℝ (TangentSpace I' (f x)) (finCongr A.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun x)) = o'.toFun (f x)

/-- The map `f : M → M'` between oriented manifolds preserves orientation: it preserves
orientation at every point, so everywhere its differential is a linear isomorphism of tangent
spaces carrying the orientation of `M` to that of `M'`.

See more: standard textbooks
Convention: the predicate includes invertibility of the differential at every point, so it is meant for local diffeomorphisms. -/
def Orientation.Preserves (o : Orientation I M) (o' : Orientation I' M') (f : M → M') : Prop :=
  ∀ x : M, o.PreservesAt o' f x

/-- The map `f : M → M'` between oriented manifolds reverses orientation: it preserves
orientation when `M'` is given the reversed orientation.

See more: standard textbooks -/
def Orientation.Reverses (o : Orientation I M) (o' : Orientation I' M') (f : M → M') : Prop :=
  o.Preserves (-o') f

end Manifold
