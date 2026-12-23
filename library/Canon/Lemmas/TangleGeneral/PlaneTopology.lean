import Canon.Topology.Grassmannian

/-!
# The topology of the planes of a coordinate space

The planes of `ℝ^r × ℝ^(e+n)` have the topology of the operators on this space.  Written out, as
Lean finds it, this topology is a term of several thousand symbols, and every type that speaks of
continuous families of planes repeats it.  Here it gets a name; files on such families make it a
local instance, so that their types stay short.

## Main definition

* `RealGrassmannian.topology r e n`: the topology of the planes, by name.
-/

namespace RealGrassmannian

/-- **The topology of the planes** of `ℝ^r × ℝ^(e+n)`, by name. -/
noncomputable abbrev topology (r e n : ℕ) :
    TopologicalSpace (RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))) :=
  instTopologicalSpaceSubtype

end RealGrassmannian
