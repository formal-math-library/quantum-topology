import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Orientation

/-!
# Orientations of a subspace and matrices of positive determinant

Two bases of a linear subspace induce the same orientation exactly when the second is obtained
from the first by a matrix of positive determinant, the vectors being read in the ambient space.
-/

namespace Module.Basis

/-- Two bases `b`, `b'` of a subspace `W` of a real vector space induce the same orientation of
`W` exactly when `b'ⱼ = ∑ᵢ gᵢⱼ bᵢ` for a matrix `g` of positive determinant. -/
theorem orientation_eq_iff_exists_matrix {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {W : Submodule ℝ E} (b b' : Module.Basis (Fin n) ℝ W) :
    b.orientation = b'.orientation ↔ ∃ g : Matrix (Fin n) (Fin n) ℝ, 0 < g.det ∧
      ∀ j, (b' j : E) = ∑ i, g i j • (b i : E) := by
  rw [orientation_eq_iff_det_pos]
  constructor
  · intro h
    refine ⟨b.toMatrix b', by rwa [← Module.Basis.det_apply], fun j => ?_⟩
    have h1 := congrArg Subtype.val (b.sum_toMatrix_smul_self b' j)
    rw [← h1, Submodule.coe_sum]
    rfl
  · rintro ⟨g, hg, h⟩
    have h2 : b.toMatrix b' = g := by
      ext i j
      have h3 : b' j = ∑ i, g i j • b i := by
        apply Subtype.ext
        rw [h j, Submodule.coe_sum]
        rfl
      rw [Module.Basis.toMatrix_apply, h3, Module.Basis.repr_sum_self]
    rw [Module.Basis.det_apply, h2]
    exact hg

end Module.Basis
