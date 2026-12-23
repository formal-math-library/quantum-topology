import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ChartOrder
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Dual sections from determinants

For a representation of determinant one the cofactors of sections are dual sections.  So if the
determinants of sections generate the unit ideal, sections and dual sections resolve the identity.

## Main results

* `SatakeTheory.CoarseFunctor.exists_sum_vecMulVec_eq_det`: cofactors are dual sections.
* `SatakeTheory.CoarseFunctor.exists_resolution_of_span_det`: resolutions of the identity.
-/

universe u

open HopfAlgebra Matrix TensorProduct

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} {K S : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing K]
  [Algebra k K] [CommRing S] [Algebra k S] [Algebra S K] [IsScalarTower k S K] {n : ℕ}
  {c : Fin n → Fin n → H} {T : Subalgebra S (K ⊗[k] H)}

/-- **Cofactors are dual sections**: for a representation of determinant one the cofactors of
sections are dual sections, and their products sum up to the determinant of the sections. -/
theorem exists_sum_vecMulVec_eq_det (hc : FDComod.IsComatrix (k := k) c)
    (hdet : (Matrix.of c).det = 1) {v : Fin n → Fin n → K} (hv : ∀ a, v a ∈ latticeOf k c T) :
    (Matrix.of v).det ⊗ₜ (1 : H) ∈ T ∧ ∃ φ : Fin n → Fin n → K, (∀ a j, rowCoord k c (φ a) j ∈ T) ∧
      ∑ a, vecMulVec (v a) (φ a) = (Matrix.of v).det • (1 : Matrix (Fin n) (Fin n) K) := by
  let ι : K →ₐ[k] K ⊗[k] H := Algebra.TensorProduct.includeLeft
  let V : Matrix (Fin n) (Fin n) K := (Matrix.of v)ᵀ
  let C' := groupMatrixInv k K c
  have hCC : C' * groupMatrix k K c = 1 := groupMatrixInv_mul hc
  have hC' : C'.det = 1 := by
    have h : (groupMatrix k K c).det = 1 := by
      rw [← map_one (Algebra.TensorProduct.includeRight : H →ₐ[k] K ⊗[k] H), ← hdet,
        AlgHom.map_det]
      rfl
    simpa only [Matrix.det_mul, h, mul_one, Matrix.det_one] using congrArg Matrix.det hCC
  -- the coordinates of the sections
  let P : Matrix (Fin n) (Fin n) T := Matrix.of fun i a => ⟨colCoord k c (v a) i, hv a i⟩
  have hP : T.val.mapMatrix P = C' * ι.mapMatrix V := rfl
  refine ⟨?_, V.adjugate, fun a j => ?_, ?_⟩
  · have : T.val P.det = (Matrix.of v).det ⊗ₜ (1 : H) := by
      rw [AlgHom.map_det, hP, Matrix.det_mul, hC', one_mul, ← AlgHom.map_det, Matrix.det_transpose]
      rfl
    exact this ▸ P.det.2
  · have : T.val.mapMatrix P.adjugate = ι.mapMatrix V.adjugate * groupMatrix k K c := by
      rw [AlgHom.map_adjugate, hP, Matrix.adjugate_mul_distrib, ← AlgHom.map_adjugate]
      refine congrArg _ ?_
      rw [← mul_one C'.adjugate, ← hCC, ← mul_assoc, Matrix.adjugate_mul, hC', one_smul, one_mul]
    rw [show rowCoord k c (V.adjugate a) j = T.val (P.adjugate a j) from
      (congrFun (congrFun this a) j).symm]
    exact (P.adjugate a j).2
  · ext i j
    rw [← Matrix.det_transpose, ← Matrix.mul_adjugate V, Matrix.sum_apply, Matrix.mul_apply]
    rfl

/-- **Resolutions of the identity from determinants**: sections and dual sections resolve the
identity if the determinants of sections generate the unit ideal. -/
theorem exists_resolution_of_span_det (hc : FDComod.IsComatrix (k := k) c)
    (hdet : (Matrix.of c).det = 1)
    (h : Ideal.span {s : S | ∃ v : Fin n → Fin n → K, (∀ a, v a ∈ latticeOf k c T) ∧
      algebraMap S K s = (Matrix.of v).det} = ⊤) :
    ∃ (m : ℕ) (v φ : Fin m → Fin n → K), (∀ a, v a ∈ latticeOf k c T) ∧
      (∀ a j, rowCoord k c (φ a) j ∈ T) ∧ ∑ a, vecMulVec (v a) (φ a) = 1 := by
  let P := products (latticeOf k c T) (rowLatticeOf c T)
  have hP : (1 : S) ∈ P.comap (LinearMap.toSpanSingleton S _ (1 : Matrix (Fin n) (Fin n) K)) := by
    have hle : Ideal.span {s : S | ∃ v : Fin n → Fin n → K, (∀ a, v a ∈ latticeOf k c T) ∧
        algebraMap S K s = (Matrix.of v).det} ≤
          P.comap (LinearMap.toSpanSingleton S _ (1 : Matrix (Fin n) (Fin n) K)) := by
      refine Submodule.span_le.2 ?_
      rintro s ⟨v, hv, hs⟩
      obtain ⟨-, φ, hφ, h⟩ := exists_sum_vecMulVec_eq_det hc hdet hv
      show s • (1 : Matrix (Fin n) (Fin n) K) ∈ P
      rw [← algebraMap_smul K, hs, ← h]
      exact sum_mem fun a _ => Submodule.subset_span ⟨_, hv a, _, hφ a, rfl⟩
    exact hle (h ▸ Submodule.mem_top)
  rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, one_smul] at hP
  obtain ⟨m, v, φ, hv, hφ, h⟩ := exists_sum_vecMulVec_eq hP
  exact ⟨m, v, φ, hv, hφ, h⟩

end SatakeTheory.CoarseFunctor
