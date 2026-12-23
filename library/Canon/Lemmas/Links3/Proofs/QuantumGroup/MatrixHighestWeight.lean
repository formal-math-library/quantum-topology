/-
Highest weight vectors of a representation of quantum `sl₂` by matrices.
-/
import Canon.Lemmas.Checks.QuantumGroup.SlTwoPresentation
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.Sl2Weight.Basic
import Canon.Lemmas.QuantumGroup.WeightModule
import Canon.Published3.QuantumGroup.HighestWeightSpace

/-!
# Highest weight vectors of a representation by matrices

A weight representation of quantum `sl₂` by matrices `E`, `F` and a diagonal matrix `K` makes the
space of columns a module over `U_q(𝔰𝔩₂)`.  The highest weight vectors
`QuantumGroup.Sl2Weight.hwSpace` of the matrices are the highest weight space of this module.

## Main statements

* `Published3.Links.MatrixHighestWeight.map_highestWeightSpace`: the two agree in every module over
  `U_q(𝔰𝔩₂)` with coordinates in which the generators act by the matrices.
* `Published3.Links.exists_module_hwSpace_eq`: the module of a representation by matrices.
-/

open QuantumGroup QuantumGroup.Sl2Weight Published3.QuantumGroup
open RootDatum (rootLattice)
open CartanDatum (slTwo)

namespace Published3.Links

namespace MatrixHighestWeight

variable {𝕜 : Type*} [Field 𝕜] {I : Type*} [Fintype I] [DecidableEq I] {v : 𝕜ˣ} {wt : I → ℤ}
  {E : Matrix I I 𝕜}

/-- Let `v` be no root of unity, and let `E` and `K` act on a module over `U_v(𝔰𝔩₂)`, in the
coordinates of a basis, by the matrix `E` and by the diagonal matrix with the entries `v ^ wt a`.
Then the vectors of the highest weight space of weight `μ` are those with coordinates in
`QuantumGroup.Sl2Weight.hwSpace wt E μ`. -/
theorem map_highestWeightSpace (hv : ∀ a : ℤ, v ^ a = 1 → a = 0) {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] [Module (Uq 𝕜 v (rootLattice slTwo)) V]
    [IsScalarTower 𝕜 (Uq 𝕜 v (rootLattice slTwo)) V]
    (φ : V ≃ₗ[𝕜] (I → 𝕜)) (hE : ∀ x, φ (Uq.E 𝕜 v (rootLattice slTwo) 0 • x) = E.mulVec (φ x))
    (hK : ∀ x, φ (Uq.K 𝕜 v (rootLattice slTwo) (Finsupp.single 0 1) • x) =
      (kMat v wt).mulVec (φ x)) (μ : ℤ) :
    (highestWeightSpace v (rootLattice slTwo) V (slTwo.weight fun _ => μ)).map φ.toLinearMap =
      hwSpace wt E μ := by
  ext y
  obtain ⟨x, rfl⟩ := φ.surjective y
  have hwt : slTwo.weight (fun _ => μ) (Finsupp.single 0 1) = μ := by
    rw [CartanDatum.weight_single]
    exact (one_mul _).trans (one_mul μ)
  have h1 : x ∈ QuantumGroup.weightSpace v (rootLattice slTwo) V
      (slTwo.weight fun _ => μ) ↔ φ x ∈ Sl2Weight.weightSpace 𝕜 wt μ := by
    rw [mem_weightSpace_rootLattice_iff, Unique.forall_iff, show (default : Fin 1) = 0 from rfl,
      hwt, ← φ.injective.eq_iff, hK, map_smul, funext_iff]
    refine forall_congr' fun a => ?_
    have hinj : v ^ wt a = v ^ μ ↔ wt a = μ :=
      ⟨fun h => sub_eq_zero.1 (hv _ (by rw [zpow_sub, h, mul_inv_cancel])), fun h => by rw [h]⟩
    rw [kMat, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, mul_eq_mul_right_iff,
      Units.val_inj, hinj, or_iff_not_imp_left]
  have h2 : (∀ i, Uq.E 𝕜 v (rootLattice slTwo) i • x = 0) ↔
      E.mulVec (φ x) = 0 := by
    rw [Unique.forall_iff, show (default : Fin 1) = 0 from rfl, ← φ.map_eq_zero_iff, hE]
  simp only [Submodule.mem_map_equiv, φ.symm_apply_apply, highestWeightSpace, hwSpace,
    Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Algebra.lsmul_coe, h1, h2,
    Matrix.mulVecLin_apply]

end MatrixHighestWeight

variable {𝕜 : Type*} [Field 𝕜] {I : Type*} [Fintype I] [DecidableEq I] {v : 𝕜ˣ} {d : 𝕜}
  {wt : I → ℤ} {E F : Matrix I I 𝕜}

/-- **Highest weight vectors of a representation by matrices.**  The matrices of a weight
representation of quantum `sl₂` make the space of columns a module over `U_v(𝔰𝔩₂)`, and the highest
weight vectors of the matrices are the highest weight spaces of this module. -/
theorem exists_module_hwSpace_eq (h : IsRep v d wt E F) :
    ∃ (_ : Module (Uq 𝕜 v (rootLattice slTwo)) (I → 𝕜))
      (_ : IsScalarTower 𝕜 (Uq 𝕜 v (rootLattice slTwo)) (I → 𝕜)),
      (∀ x : I → 𝕜, Uq.E 𝕜 v (rootLattice slTwo) 0 • x = E.mulVec x ∧
        Uq.F 𝕜 v (rootLattice slTwo) 0 • x = F.mulVec x ∧
        Uq.K 𝕜 v (rootLattice slTwo) (Finsupp.single 0 1) • x = (kMat v wt).mulVec x) ∧
      ∀ μ : ℤ, hwSpace wt E μ =
        highestWeightSpace v (rootLattice slTwo) (I → 𝕜) (slTwo.weight fun _ => μ) := by
  have hrel := h.rel
  have hinv : d = ((v : 𝕜) - (v⁻¹ : 𝕜ˣ))⁻¹ := eq_inv_of_mul_eq_one_left h.inv
  obtain ⟨ρ, ⟨hE, hF, hK⟩, -⟩ := (Checks.SlTwoPresentation.existsUnique_algHom_iff v E F
    ⟨kMat v wt, kMat v⁻¹ wt, hrel.K_mul_Kinv, hrel.Kinv_mul_K⟩).2 ⟨by
      rw [Units.val_mk, Units.inv_mk, hrel.K_mul_E, smul_mul_assoc, mul_assoc, hrel.K_mul_Kinv,
        mul_one, Units.val_pow_eq_pow_val], by
      rw [Units.val_mk, Units.inv_mk, hrel.K_mul_F, smul_mul_assoc, mul_assoc, hrel.K_mul_Kinv,
        mul_one, ← inv_pow, Units.val_pow_eq_pow_val], by rw [hrel.comm, ← hinv]; rfl⟩
  let σ : Uq 𝕜 v (rootLattice slTwo) →ₐ[𝕜] Module.End 𝕜 (I → 𝕜) :=
    (Matrix.toLinAlgEquiv' : Matrix I I 𝕜 ≃ₐ[𝕜] _).toAlgHom.comp ρ
  let _ : Module (Uq 𝕜 v (rootLattice slTwo)) (I → 𝕜) :=
    Module.compHom (I → 𝕜) σ.toRingHom
  have hσ : ∀ (u : Uq 𝕜 v (rootLattice slTwo)) (x : I → 𝕜),
      u • x = (ρ u).mulVec x := fun u x => rfl
  have hst : IsScalarTower 𝕜 (Uq 𝕜 v (rootLattice slTwo)) (I → 𝕜) :=
    ⟨fun c u x => by rw [hσ, hσ, map_smul, Matrix.smul_mulVec]⟩
  refine ⟨inferInstance, hst, fun x => ⟨?_, ?_, ?_⟩, fun μ => ?_⟩
  · rw [hσ, hE]
  · rw [hσ, hF]
  · rw [hσ, hK]
  · rw [← MatrixHighestWeight.map_highestWeightSpace h.generic (LinearEquiv.refl 𝕜 (I → 𝕜))
      (fun x => by simp [hσ, hE]) (fun x => by simp [hσ, hK])]
    exact Submodule.map_id _

end Published3.Links
