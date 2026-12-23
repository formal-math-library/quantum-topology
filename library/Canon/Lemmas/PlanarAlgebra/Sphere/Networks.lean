import Canon.Published2.AmbientIsotopy.Basic
import Canon.Skein.Planar.Tangle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Labelled networks on the sphere

The sphere is the plane with a point at infinity. A labelled network in the open unit disc, that is,
a labelled tangle whose outer disc has no marked point, is also a network on the sphere. There its
outer region contains the point at infinity. An isotopy of the sphere may carry it to a network in
which another region contains this point.

## Main definitions

* `PlanarAlgebra.toSphere`: the plane in the sphere.
* `PlanarAlgebra.PlanarTangle.sphereBlack`: the black part of the sphere.
* `PlanarAlgebra.LabelledPlanarTangle.IsCarried`: a map of the sphere carries a labelled network to
  another one.
-/

open Metric

universe u

noncomputable section

namespace PlanarAlgebra

/-- The two-sphere. -/
abbrev TwoSphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The point at infinity. -/
def infinity : TwoSphere :=
  ⟨!₂[0, 0, 1], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩

/-- The plane in the sphere: the point `z = x + y i` of the plane is the point
`(2 x, 2 y, |z|² - 1) / (|z|² + 1)` of the sphere. This is the inverse of the stereographic
projection from the point at infinity. -/
def toSphere (z : ℂ) : TwoSphere :=
  ⟨(‖z‖ ^ 2 + 1)⁻¹ • !₂[2 * z.re, 2 * z.im, ‖z‖ ^ 2 - 1], by
    have h : 0 < ‖z‖ ^ 2 + 1 := by positivity
    have h' : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
      inv_mul_eq_one₀ h.ne', EuclideanSpace.norm_eq, Fin.sum_univ_three, eq_comm,
      Real.sqrt_eq_iff_mul_self_eq_of_pos h]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [Matrix.cons_val]
    rw [h']
    ring⟩

/-- The black part of the sphere for a tangle whose outer disc has no marked point. The region next
to the unit circle contains all points outside the unit disc, with the point at infinity. -/
def PlanarTangle.sphereBlack (R : PlanarTangle) : Set TwoSphere :=
  toSphere '' R.black ∪ {x | R.IsOuterBlack ∧ x ∉ toSphere '' ball 0 1}

/-- The map `f` of the sphere carries the labelled network `N` to `N'`: it carries the strings to
the strings, the black part of the sphere to the black part, and the disc number `i` with its star
to the disc number `σ i` with its star, which has the same label. The outer discs of `N` and `N'`
have no marked point. -/
def LabelledPlanarTangle.IsCarried {L : ℕ → Type u} (N N' : LabelledPlanarTangle L)
    (f : TwoSphere → TwoSphere) (σ : Fin N.diagram.n ≃ Fin N'.diagram.n) : Prop :=
  f '' (toSphere '' N.diagram.curves.support) = toSphere '' N'.diagram.curves.support ∧
    f '' N.sphereBlack = N'.sphereBlack ∧
    ∀ i, f '' (toSphere '' N.diagram.disc i.succ) = toSphere '' N'.diagram.disc (σ i).succ ∧
      f '' (toSphere '' N.star i.succ) = toSphere '' N'.star (σ i).succ ∧
      (⟨_, N.label i⟩ : LabelSet L) = ⟨_, N'.label (σ i)⟩

end PlanarAlgebra
