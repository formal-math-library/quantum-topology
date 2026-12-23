import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.Manifold.Tube
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Smooth tubes in the three-sphere

A smooth tube is a closed tubular neighbourhood of a smooth knot, given as a smoothly embedded
solid torus.
-/

noncomputable section

open Topology
open scoped Manifold ContDiff

namespace Port

/-- A smoothly embedded closed solid torus in the three-sphere: a map of `S¹ × D²` which is the
restriction of a smooth open embedding of `S¹ × ℂ` whose differential is injective everywhere. It is
a closed tubular neighbourhood of the knot `tubeCore τ`, and of no other; to ask for a tube about
`K` is to ask in addition that `tubeCore τ` be `K`.

-/
def IsSmoothTube (τ : SolidTorus → SphereThree) : Prop :=
  ∃ f : Circle × ℂ → SphereThree, IsOpenEmbedding f ∧
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f ∧
    (∀ p, Function.Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p)) ∧
    ∀ p : SolidTorus, τ p = f (p.1, p.2)

end Port

end
