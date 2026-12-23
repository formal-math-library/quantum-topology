import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Completeness of a von Neumann algebra inside another one

A von Neumann algebra on a Hilbert space is closed in the norm topology of the bounded
operators, being the commutant of its commutant. Hence, for von Neumann algebras `N` and `M` on
one Hilbert space, the algebra of the elements of `M` that lie in `N` is complete in the operator
norm.

## Main results

* `Subfactor.isClosed_vonNeumannAlgebra`: a von Neumann algebra is closed in the norm topology.
* `Subfactor.completeSpace_comap`: the algebra `N` inside `M` is complete.
-/

universe u

namespace Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A von Neumann algebra is closed in the norm topology of the bounded operators: it is the
commutant of its commutant, and a commutant is closed. -/
theorem isClosed_vonNeumannAlgebra (N : VonNeumannAlgebra H) :
    IsClosed (N : Set (H →L[ℂ] H)) := by
  rw [← N.centralizer_centralizer]
  exact Set.isClosed_centralizer _

/-- For von Neumann algebras `N` and `M` on one Hilbert space, the algebra of the elements of
`M` that lie in `N` is complete in the operator norm: it is isometric to the closed set
`N ∩ M` of bounded operators. -/
theorem completeSpace_comap (N M : VonNeumannAlgebra H) :
    CompleteSpace (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) := by
  have hf : Isometry fun a : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra =>
      ((a : M.toSubalgebra) : H →L[ℂ] H) := fun _ _ => rfl
  rw [completeSpace_iff_isComplete_range hf.isUniformInducing]
  have hr : Set.range (fun a : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra =>
      ((a : M.toSubalgebra) : H →L[ℂ] H)) = (N : Set (H →L[ℂ] H)) ∩ (M : Set (H →L[ℂ] H)) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.2, (a : M.toSubalgebra).2⟩
    · rintro ⟨hN, hM⟩
      exact ⟨⟨⟨x, hM⟩, hN⟩, rfl⟩
  rw [hr]
  exact ((isClosed_vonNeumannAlgebra N).inter (isClosed_vonNeumannAlgebra M)).isComplete

end Subfactor
