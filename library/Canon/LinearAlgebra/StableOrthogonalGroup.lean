/-
The stable orthogonal group.
-/
import Canon.Lemmas.Matrix.BlockOne
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The stable orthogonal group

The orthogonal groups `O(d)` of the Euclidean spaces `ℝ^d` form a directed system along the
inclusions `O(m) → O(n)`, `m ≤ n`, induced by the standard inclusions of Euclidean spaces. This
file defines its colimit, a group with the colimit topology.

## Main definitions

* `Matrix.orthogonalGroup.stabilization h`: the inclusion `O(m) → O(n)` for `h : m ≤ n`.
* `Matrix.StableOrthogonalGroup`: the stable orthogonal group `O`, the colimit of the `O(d)`,
  with its group structure and its topology.
* `Matrix.StableOrthogonalGroup.of d`: the canonical homomorphism `O(d) → O`.
-/

noncomputable section

namespace Matrix

namespace orthogonalGroup

/-- The inclusion `O(m) → O(n)`, for `m ≤ n`, induced by the standard inclusion of `ℝ^m` into
`ℝ^n` as the first `m` coordinates: an orthogonal matrix `A` goes to the block matrix
`diag(A, 1)`, which is `A` on the first `m` coordinates and fixes the others. -/
def stabilization {m n : ℕ} (h : m ≤ n) :
    orthogonalGroup (Fin m) ℝ →* orthogonalGroup (Fin n) ℝ :=
  ((blockOne h).comp (orthogonalGroup (Fin m) ℝ).subtype).codRestrict _
    fun A => blockOne_mem_orthogonalGroup h A.2

instance directedSystem :
    DirectedSystem (fun d : ℕ => orthogonalGroup (Fin d) ℝ) fun _ _ h => stabilization h where
  map_self _ _ := Subtype.ext (blockOne_self _)
  map_map _ _ _ h₁ h₂ _ := Subtype.ext (blockOne_blockOne h₁ h₂ _)

end orthogonalGroup

/-- The stable orthogonal group `O`: the colimit (direct limit) of the orthogonal groups `O(d)`
of the Euclidean spaces `ℝ^d`, `d ≥ 0`, along the maps `O(m) → O(n)`, `m ≤ n`, induced by the
standard inclusions `ℝ^m → ℝ^n`.  It is a group, and it carries the colimit topology: it is the
quotient of the disjoint union of the spaces `O(d)`, so a subset of `O` is open exactly when its
preimage in every `O(d)` is open.  Here `ℝ^m` sits on the first `m` coordinates of `ℝ^n`, so that
`A` goes to `diag(A, 1)`.

This is the auxiliary model of `O` with which the symmetry types compare their own colimit, along
`A ↦ diag(1, A)`; the stable orthogonal group of the library is `StableOrthogonalGroup`. -/
def StableOrthogonalGroup : Type :=
  DirectLimit (fun d : ℕ => orthogonalGroup (Fin d) ℝ) fun _ _ h => orthogonalGroup.stabilization h
deriving Group, TopologicalSpace

namespace StableOrthogonalGroup

/-- The canonical homomorphism from `O(d)` to the stable orthogonal group. -/
def of (d : ℕ) : orthogonalGroup (Fin d) ℝ →* StableOrthogonalGroup where
  toFun A := (⟦⟨d, A⟩⟧ : DirectLimit (fun d : ℕ => orthogonalGroup (Fin d) ℝ)
    fun _ _ h => orthogonalGroup.stabilization h)
  map_one' :=
    (DirectLimit.one_def (f := fun _ _ h => orthogonalGroup.stabilization h) d).symm
  map_mul' A B :=
    (DirectLimit.mul_def (f := fun _ _ h => orthogonalGroup.stabilization h) d A B).symm

end StableOrthogonalGroup

end Matrix
