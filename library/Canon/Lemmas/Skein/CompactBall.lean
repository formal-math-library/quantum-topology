import Canon.Skein.Module

/-!
# The standard ball is compact

* `Skein.isCompact_standardBall`: the standard ball is compact.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

section Pieces

/-- The standard ball is compact. -/
theorem isCompact_standardBall : IsCompact standardBall := by
  have h : standardBall =
      (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹' (Set.pi univ fun _ => Icc (-3) 3) := by
    ext p
    constructor
    · intro h k _
      exact abs_le.mp (h k)
    · intro h k
      exact abs_le.mpr (h k (mem_univ k))
  rw [h]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

end Pieces

end Skein
