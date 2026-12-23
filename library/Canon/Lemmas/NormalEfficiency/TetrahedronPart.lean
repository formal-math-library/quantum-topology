/-
The trace of a subset of a triangulated 3-manifold in one tetrahedron.
-/
import Canon.TuraevViro.GluedTetrahedra

/-!
# The parts of a subset in the tetrahedra

A subset of a space `M` that is glued from truncated tetrahedra, such as a normal surface, is read
through its preimages in the tetrahedra.

* `ComparisonTheorems.NormalEfficiency.tetrahedronPart T t S`: the preimage of `S` in the tetrahedron `t`.
-/

namespace ComparisonTheorems.NormalEfficiency

open TuraevViro

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The part of the subset `S` of `M` in the tetrahedron `t`: the points of the tetrahedron,
truncated at its ideal vertices, whose images in `M` lie in `S`. -/
def tetrahedronPart (t : T.Tet) (S : Set M) : Set (stdSimplex ℝ (Fin 4)) :=
  {x | ∃ hx : (x : Fin 4 → ℝ) ∈ truncatedTetrahedron (T.ideal t),
    T.homeo (Quot.mk _ ⟨t, x, hx⟩) ∈ S}

end ComparisonTheorems.NormalEfficiency
