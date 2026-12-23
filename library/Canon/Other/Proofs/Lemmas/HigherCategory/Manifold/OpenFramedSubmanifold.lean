import Canon.Other.Proofs.HigherCategory.FactorizationHomology.FramedSubmanifold
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Open subsets of Euclidean space as framed manifolds
-/

open Set
open scoped ContDiff

namespace Canon.FramedSubmanifold

/-- An open subset of `ℝⁿ` with the standard framing. -/
noncomputable def ofIsOpen {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) :
    FramedSubmanifold n (EuclideanSpace ℝ (Fin n)) where
  carrier := U
  isSubmanifold _ hp :=
    ⟨(OpenPartialHomeomorph.refl _).restrOpen (U ×ˢ univ) (hU.prod isOpen_univ), ⊤,
      ⟨mem_univ _, hp⟩, (finrank_top ℝ _).trans (by simp), fun _ _ ↦ rfl,
      Bordism.IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id,
      Bordism.IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id,
      fun _ hq ↦ iff_of_true hq.2 Submodule.mem_top⟩
  vec _ a := EuclideanSpace.single a 1
  continuous_vec := continuous_const
  linearIndependent _ := by
    have h := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.linearIndependent
    rwa [funext (EuclideanSpace.basisFun_apply (Fin n) ℝ)] at h
  span_eq p := by
    rw [tangentConeAt_of_mem_nhds (hU.mem_nhds p.2), Submodule.span_univ]
    have h := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq
    rwa [OrthonormalBasis.coe_toBasis, funext (EuclideanSpace.basisFun_apply (Fin n) ℝ)] at h

end Canon.FramedSubmanifold
