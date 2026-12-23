import Canon.Lemmas.LinearAlgebra.TensorGrading
import Mathlib.Algebra.DirectSum.Module

/-!
# The grading of a tensor product of `p`-complexes

The sum `dM ⊗ 1 + 1 ⊗ dV` raises the total degree of a tensor product of graded modules by the
degree of the differentials, and the total degrees decompose the tensor product.
-/

open TensorProduct

namespace PComplex

variable {k M V : Type*} [CommRing k] [AddCommGroup M] [Module k M] [AddCommGroup V] [Module k V]
  {Λ : Type*} [AddCommGroup Λ] (𝒜 : Λ → Submodule k M) {𝒱 : Λ → Submodule k V}

/-- If `dM` and `dV` raise degrees by `δ`, so does `dM ⊗ 1 + 1 ⊗ dV`. -/
theorem tensorDifferential_mem {δ : Λ} {dM : Module.End k M} {dV : Module.End k V}
    (hM : ∀ n, ∀ m ∈ 𝒜 n, dM m ∈ 𝒜 (n + δ)) (hV : ∀ n, ∀ v ∈ 𝒱 n, dV v ∈ 𝒱 (n + δ)) {n : Λ}
    {t : M ⊗[k] V} (ht : t ∈ Submodule.tensorGrading 𝒜 𝒱 n) :
    (TensorProduct.map dM LinearMap.id + TensorProduct.map LinearMap.id dV :
      Module.End k (M ⊗[k] V)) t ∈ Submodule.tensorGrading 𝒜 𝒱 (n + δ) := by
  refine Submodule.tensorGrading_induction (p := fun t =>
    (TensorProduct.map dM LinearMap.id + TensorProduct.map LinearMap.id dV :
      Module.End k (M ⊗[k] V)) t ∈ Submodule.tensorGrading 𝒜 𝒱 (n + δ))
    (by simp) (fun x y hxy v hv w hw => ?_) (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
    (fun c t ht => by simpa using Submodule.smul_mem _ c ht) ht
  subst hxy
  rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.id_apply]
  refine add_mem ?_ ?_
  · rw [add_right_comm]
    exact Submodule.tmul_mem_tensorGrading (hM x v hv) hw
  · rw [add_assoc]
    exact Submodule.tmul_mem_tensorGrading hv (hV y w hw)

variable [DecidableEq Λ]

/-- When the two gradings are internal, so is the total grading. -/
theorem isInternal_tensorGrading (hA : DirectSum.IsInternal 𝒜) (hV : DirectSum.IsInternal 𝒱) :
    DirectSum.IsInternal (Submodule.tensorGrading 𝒜 𝒱) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (Submodule.iSupIndep_tensorGrading hA hV)
    (Submodule.iSup_tensorGrading hA.submodule_iSup_eq_top hV.submodule_iSup_eq_top)

end PComplex
