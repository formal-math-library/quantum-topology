/-
The alternatization of a continuous bilinear map with values in a topological algebra.
-/
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
# The alternatization of a continuous bilinear map

On a pair of vectors, the alternatization of a continuous multilinear map in two variables is the
difference of its values on the pair and on the exchanged pair.
-/

namespace Manifold

namespace AlgebraValuedConnection

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {A : Type*}
  [AddCommGroup A] [Module ℝ A] [TopologicalSpace A] [IsTopologicalAddGroup A]

/-- The alternatization of a continuous bilinear map, on a pair of vectors. -/
theorem alternatization_apply_pair (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) A)
    (u v : E) : ContinuousMultilinearMap.alternatization B ![u, v] = B ![u, v] - B ![v, u] := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [ContinuousMultilinearMap.alternatization_apply_apply, huniv, Finset.sum_pair hne]
  simp [sub_eq_add_neg]

end AlgebraValuedConnection

end Manifold
