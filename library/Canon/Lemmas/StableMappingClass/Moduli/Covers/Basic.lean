/-
Branched covers of the sphere by nodal curves, used as coordinates on the moduli space.
-/
import Canon.Geometry.Manifold.RiemannSurface.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Basic.NodalCurve

/-!
# Generic covers of the sphere

A generic cover of the sphere by a nodal marked curve is a function on its normalisation with
simple poles at a finite set of points and otherwise holomorphic, equal at the two branches of
each node, with simple critical points only and none of them, and no pole, at a branch or at a
marked point.

## Main definitions

* `StableMappingClass.Moduli.IsGenericCover C f P`: `f` is such a function with poles `P`.
-/

open scoped Manifold ContDiff

namespace StableMappingClass.Moduli

variable {n : ℕ}

/-- The function `f` on the normalisation of `C` is a generic cover of the sphere with poles `P`:
simple poles at `P` and holomorphic elsewhere, equal at the two branches of every node, of local
degree at most two, and of local degree one and finite at branches and marked points. -/
structure IsGenericCover (C : NodalCurve n) (f : C.carrier → ℂ) (P : Finset C.carrier) : Prop where
  /-- The function is holomorphic off its poles. -/
  mdifferentiableAt : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x
  /-- The poles are simple. -/
  order_pole : ∀ p ∈ P, RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ)
  /-- The value at a pole carries no information and is fixed to be `0`. -/
  apply_pole : ∀ p ∈ P, f p = 0
  /-- The function descends to the nodal curve. -/
  node_eq : ∀ k, f (C.node k).1 = f (C.node k).2
  /-- The critical points are simple. -/
  order_le : ∀ x ∉ P, RiemannSurface.order (fun y => f y - f x) x ≤ ((2 : ℤ) : WithTop ℤ)
  /-- No branch or marked point is a pole or critical. -/
  special : ∀ x ∈ C.specialSet, x ∉ P ∧
    RiemannSurface.order (fun y => f y - f x) x = ((1 : ℤ) : WithTop ℤ)

end StableMappingClass.Moduli
