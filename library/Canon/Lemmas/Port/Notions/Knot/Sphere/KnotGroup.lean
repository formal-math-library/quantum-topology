import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The group of a knot or link in the three-sphere
-/

noncomputable section

namespace Port

/-- The group of a knot or link `K ⊆ S³` at a base point of its complement: the fundamental
group of the complement.

-/
abbrev knotGroup (K : Set SphereThree) (x : ↥Kᶜ) : Type := FundamentalGroup ↥Kᶜ x

/-- The complement of a link in `ℝ³`, inside the complement of its image in the sphere; only the
north pole is missed. -/
def Link.complementMap (L : Link) : C(↥L.complement, ↥(L.sphereImage)ᶜ) where
  toFun p := ⟨toSphereThree p.1, fun ⟨_, hp, e⟩ => p.2 (toSphereThree_injective e ▸ hp)⟩
  continuous_toFun := (continuous_toSphereThree.comp continuous_subtype_val).subtype_mk _

end Port
