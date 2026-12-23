import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.TensorProduct

/-!
# The quadratic equation of a highest weight vector

Let `B` be a nondegenerate invariant form on a Lie algebra `L` and `c` a linear form on a
representation `V`.  A vector `v` gives the linear form `x ↦ c (x v)` on `L`, which is `B ζ` for a
vector `ζ` of `L`.  The bilinear map `(v, w) ↦ ζ w - m c (v) w` commutes with the vectors of `L`
whose values `c` kills.  So it is zero on the subspace of `V ⊗ V` that they generate from
`v₀ ⊗ v₀`, if it is zero there: for the highest weight vector `v₀` of an irreducible
representation of a reductive Lie algebra these are Kostant's equations for the orbit of `v₀`.

## Main definitions and results

* `MainEquivalence.momentVector`: the vector `ζ`.
* `MainEquivalence.momentQuadric`: the bilinear map.
* `MainEquivalence.momentQuadric_lie`: it commutes with the vectors whose values `c` kills.
-/

noncomputable section

namespace MainEquivalence

open Module

variable {k L V : Type*} [Field k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
  {B : LinearMap.BilinForm k L} (hB : B.Nondegenerate) (c : Dual k V)

/-- The vector `ζ` of the Lie algebra with `B ζ x = c (x v)` for all `x`. -/
def momentVector : V →ₗ[k] L :=
  (B.toDual hB).symm.toLinearMap ∘ₗ
    ((LieModule.toEnd k L V : L →ₗ[k] V →ₗ[k] V).flip).compr₂ c

/-- The form of the vector `ζ`. -/
theorem apply_momentVector (v : V) (x : L) : B (momentVector hB c v) x = c ⁅x, v⁆ :=
  LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) _ _

/-- The vector `ζ` commutes with the vectors of the Lie algebra whose values `c` kills. -/
theorem momentVector_lie (hinv : B.lieInvariant L) {f : L} (hf : ∀ v : V, c ⁅f, v⁆ = 0) (v : V) :
    momentVector hB c ⁅f, v⁆ = ⁅f, momentVector hB c v⁆ := by
  refine (B.toDual hB).injective (LinearMap.ext fun x => ?_)
  rw [LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.toDual_def, apply_momentVector, hinv,
    apply_momentVector, lie_lie, map_sub, hf]
  abel

/-- The bilinear map `(v, w) ↦ ζ w - m c (v) w`. -/
def momentQuadric (m : k) : V →ₗ[k] V →ₗ[k] V :=
  (LieModule.toEnd k L V : L →ₗ[k] V →ₗ[k] V) ∘ₗ momentVector hB c -
    m • (LinearMap.lsmul k V ∘ₗ c)

/-- The values of the bilinear map. -/
theorem momentQuadric_apply (m : k) (v w : V) :
    momentQuadric hB c m v w = ⁅momentVector hB c v, w⁆ - m • c v • w :=
  rfl

/-- **The bilinear map commutes with the vectors of the Lie algebra whose values `c` kills.** -/
theorem momentQuadric_lie (hinv : B.lieInvariant L) {f : L} (hf : ∀ v : V, c ⁅f, v⁆ = 0) (m : k)
    (v w : V) : momentQuadric hB c m ⁅f, v⁆ w + momentQuadric hB c m v ⁅f, w⁆ =
      ⁅f, momentQuadric hB c m v w⁆ := by
  rw [momentQuadric_apply, momentQuadric_apply, momentQuadric_apply, momentVector_lie hB c hinv hf,
    hf, lie_lie, lie_sub, lie_smul, lie_smul]
  simp

end MainEquivalence

end
