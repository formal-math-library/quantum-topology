import Canon.Lemmas.MainEquivalence.Higgs.FrameResidues
import Canon.Lemmas.MainEquivalence.Higgs.Frames

/-!
# The adjoint bundle in a frame

A section of the adjoint bundle of a torsor over a field acts on the associated bundles.  In a frame
over a larger field the action is the matrix of a tangent vector of the group, with the same
invariants.

## Main results

* `HopfAlgebra.AffineTorsor.algebraMap_trace_adjointAction_mul`: the trace form.
* `HopfAlgebra.AffineTorsor.map_charpoly_adjointAction`: the characteristic polynomial.
-/

noncomputable section

universe u

open Module

namespace HopfAlgebra.AffineTorsor

variable {k H F R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Field F] [Algebra k F] [Field R] [Algebra k R] [Algebra F R] {d n : ℕ}
  (e : Basis (Fin d) k (adjointComodule k H)) {X : Type*} [AddCommGroup X]
  {T : H →ₐc[k] AddMonoidAlgebra k X} {V : WeightRep T n} {Q : AffineTorsor k H F} {ρ : Q →ₐ[k] R}
  (hρ : ∀ a, ρ (algebraMap F Q a) = algebraMap F R a)

include hρ

/-- **The action of the adjoint bundle in a frame** is that of matrices. -/
theorem exists_rowsMap : ∃ f : Q.rows V.c →ₗ[F] Fin n → R,
    Submodule.span R (Set.range f) = ⊤ ∧ ∀ (a : Q.rows (adjointCoeff e)) v,
      f (Q.adjointAction e V.isComatrix a v) =
        (V.tangentMat (adjointValue e ρ a)).transpose.mulVec (f v) := by
  refine ⟨{ toFun := fun v ↦ ρ ∘ (v : Fin n → Q)
            map_add' := fun v w ↦ funext fun i ↦ map_add ρ _ _
            map_smul' := fun r v ↦ funext fun i ↦ by
              refine (congrArg ρ (Algebra.smul_def r _)).trans ?_
              rw [map_mul, hρ]
              exact (Algebra.smul_def r _).symm },
    Q.span_range_comp V.isComatrix ρ.toRingHom, fun a v ↦ ?_⟩
  rw [adjointValue_eq_rowTangent]
  exact comp_adjointAction e ρ a v

/-- **The trace form in a frame.** -/
theorem algebraMap_trace_adjointAction_mul (a b : Q.rows (adjointCoeff e)) :
    algebraMap F R (LinearMap.trace F _
      (Q.adjointAction e V.isComatrix a * Q.adjointAction e V.isComatrix b)) =
      (V.tangentMat (adjointValue e ρ a) * V.tangentMat (adjointValue e ρ b)).trace := by
  have : FiniteDimensional F (Q.rows V.c) := Q.isTorsor.finite_equivariantRows V.isComatrix
  obtain ⟨f, hf, h⟩ := exists_rowsMap (V := V) e hρ
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.trace_mul_comm]
  refine LinearMap.algebraMap_trace_eq hf (Q.finrank_rows V.isComatrix) fun u ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← h, ← h]
  rfl

/-- **The characteristic polynomial in a frame.** -/
theorem map_charpoly_adjointAction [FiniteDimensional F (Q.rows V.c)]
    (a : Q.rows (adjointCoeff e)) :
    (Q.adjointAction e V.isComatrix a).charpoly.map (algebraMap F R) =
      (V.tangentMat (adjointValue e ρ a)).charpoly := by
  obtain ⟨f, hf, h⟩ := exists_rowsMap (V := V) e hρ
  rw [← Matrix.charpoly_transpose]
  exact LinearMap.map_charpoly_eq hf (Q.finrank_rows V.isComatrix) (h a)

end HopfAlgebra.AffineTorsor
