import Canon.Lemmas.Skein.Kauffman.StandardCrossing.Basic

/-!
# The box of the standard pictures is compact

* `Skein.Bridge.ext3`: two points of Euclidean three-space with the same coordinates are equal.
* `Skein.Bridge.isCompact_crossBox`: the box of the standard pictures is compact.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein

open KauffmanSphere

namespace Bridge

/-- Two points of Euclidean three-space with the same coordinates are equal. -/
theorem ext3 {p q : EuclideanSpace ℝ (Fin 3)} (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (h2 : p 2 = q 2) : p = q := by
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

/-- The box of the standard pictures is compact. -/
theorem isCompact_crossBox : IsCompact crossBox := by
  have h : crossBox = (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹'
      (Set.pi univ fun _ => Icc (-(5 / 2)) (5 / 2)) := by
    ext p
    constructor
    · intro h k _
      exact abs_le.mp (h k)
    · intro h k
      exact abs_le.mpr (h k (mem_univ k))
  rw [h]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

end Bridge

end Skein
