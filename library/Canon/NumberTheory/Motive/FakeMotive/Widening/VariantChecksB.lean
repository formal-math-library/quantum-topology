import Canon.NumberTheory.Motive.GaloisGerbe
import Canon.NumberTheory.Motive.FakeMotive
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.WittVector.Isocrystal
import Mathlib.LinearAlgebra.Complex.Determinant

universe u

noncomputable section

namespace FakeMotive

open TensorProduct AlgebraicGroup

section OldBody

variable {F : Type u} [Field F] (V : Type u) [AddCommGroup V] [Module F V]

/-- `V_ℓ(ρ) = V(L')^{Γ'}`: for `s = ρ(ℓ) ∘ σ_ℓ`, `s τ = (e_τ, τ)`, the
`F'`-space of `v ∈ L' ⊗_F V` with `e_τ (τ v) = v` for every `τ ∈ Γ' = Aut_{F'}(L')`.
It is defined as the intersection over `τ` of the equalizers of the twisted action and the
identity. -/
def ladicSpaceOld (F' L' : Type u) [Field F'] [Field L'] [Algebra F F'] [Algebra F' L']
    [Algebra F L'] [IsScalarTower F F' L'] (s : (L' ≃ₐ[F'] L') →* localSplitGL (F := F) V F' L') :
    Submodule F' (L' ⊗[F] V) :=
  ⨅ τ : L' ≃ₐ[F'] L', LinearMap.eqLocus
    (((glAction V L' (s τ).left).toLinearMap.restrictScalars F').comp
      (AlgebraTensorModule.rTensor F V τ.toLinearMap)) LinearMap.id

end OldBody

namespace VariantChecks

section Ladic

variable {F : Type u} [Field F] (V : Type u) [AddCommGroup V] [Module F V]
  {F' L' : Type u} [Field F'] [Field L'] [Algebra F F'] [Algebra F' L'] [Algebra F L']
  [IsScalarTower F F' L']

/-- As it stood:
`Γ` fixes the scalars `F ⊆ GL(V)(L')`. -/
lemma galoisAut_scalar (σ : L' ≃ₐ[F] L') (c : Fˣ) :
    galoisAut L' (generalLinear (F := F) V) σ
      (Units.map (algebraMap F (Module.End F V ⊗[F] L')).toMonoidHom c) =
      Units.map (algebraMap F (Module.End F V ⊗[F] L')).toMonoidHom c := by
  apply Units.ext
  change Algebra.TensorProduct.map (AlgHom.id F (Module.End F V)) σ.toAlgHom
    (algebraMap F _ (c : F)) = algebraMap F _ (c : F)
  exact AlgHom.commutes _ _

/-- As it stood:
The section `τ ↦ (χ(τ), τ)` of `E_V(ℓ)` by scalars, for a character `χ : Γ' → Fˣ`. -/
def scalarSection (χ : (L' ≃ₐ[F'] L') →* Fˣ) :
    (L' ≃ₐ[F'] L') →* localSplitGL (F := F) V F' L' where
  toFun τ := ⟨Units.map (algebraMap F (Module.End F V ⊗[F] L')).toMonoidHom (χ τ), τ⟩
  map_one' := SemidirectProduct.ext ((congrArg (Units.map _) (map_one χ)).trans (map_one _)) rfl
  map_mul' σ τ := SemidirectProduct.ext
    (((congrArg (Units.map (algebraMap F (Module.End F V ⊗[F] L')).toMonoidHom)
      (map_mul χ σ τ)).trans (map_mul _ _ _)).trans (congrArg
        (Units.map (algebraMap F (Module.End F V ⊗[F] L')).toMonoidHom (χ σ) * ·)
        (galoisAut_scalar V (AlgEquiv.restrictScalarsHom F σ) (χ τ)).symm)) rfl

/-- As it stood:
The character `det : Aut_ℝ(ℂ) → ℝˣ`, `det c = -1`. -/
def detChar : (ℂ ≃ₐ[ℝ] ℂ) →* ℝˣ :=
  (LinearMap.det.comp (AlgEquiv.toLinearMapHom ℝ ℂ)).toHomUnits

/-- As it stood:
`det c = -1` for complex conjugation `c`. -/
theorem detChar_conjAe : detChar Complex.conjAe = -1 := by
  ext
  simp only [detChar, MonoidHom.coe_toHomUnits, MonoidHom.coe_comp, Function.comp_apply,
    Units.val_neg, Units.val_one]
  exact Complex.det_conjAe

end Ladic

end VariantChecks

open VariantChecks

section Ladic

variable {F : Type u} [Field F] (V : Type u) [AddCommGroup V] [Module F V]
  {F' L' : Type u} [Field F'] [Field L'] [Algebra F F'] [Algebra F' L'] [Algebra F L']
  [IsScalarTower F F' L']

/-- As it stood:
For the trivial section `τ ↦ (1, τ)`, every `F`-rational vector `1 ⊗ v` lies in `V_ℓ`. -/
theorem one_tmul_mem_ladicSpace_inr_old (v : V) :
    (1 : L') ⊗ₜ[F] v ∈ ladicSpaceOld (F := F) V F' L' SemidirectProduct.inr := by
  simp only [ladicSpaceOld, Submodule.mem_iInf, LinearMap.mem_eqLocus]
  intro τ
  simp only [SemidirectProduct.left_inr, map_one, LinearEquiv.coe_toLinearMap_one,
    LinearMap.restrictScalars_id, LinearMap.id_comp, AlgebraTensorModule.rTensor_tmul,
    AlgEquiv.toLinearMap_apply, LinearMap.id_coe, id_eq]

/-- As it stood:
For the trivial section on `ℂ/ℝ`, `i ⊗ 1 ∉ V_ℓ`: `V_ℓ` is cut out by the Galois twist
(`c(i) = -i`), not only by the cocycle. -/
theorem I_tmul_not_mem_ladicSpace_inr_old :
    Complex.I ⊗ₜ[ℝ] (1 : ℝ) ∉ ladicSpaceOld (F := ℝ) ℝ ℝ ℂ SemidirectProduct.inr := by
  simp only [ladicSpaceOld, Submodule.mem_iInf, LinearMap.mem_eqLocus, not_forall]
  refine ⟨Complex.conjAe, fun h => ?_⟩
  simp only [SemidirectProduct.left_inr, map_one, LinearEquiv.coe_toLinearMap_one,
    LinearMap.restrictScalars_id, LinearMap.id_comp, AlgebraTensorModule.rTensor_tmul,
    AlgEquiv.toLinearMap_apply, Complex.conjAe_coe, Complex.conj_I, LinearMap.id_coe,
    id_eq] at h
  have := congrArg (TensorProduct.rid ℝ ℂ) h
  simp only [rid_tmul, one_smul, Complex.ext_iff, Complex.neg_re, Complex.I_re, Complex.neg_im,
    Complex.I_im, neg_zero, true_and] at this
  norm_num1 at this

/-- As it stood:
For the section `τ ↦ (det τ, τ)` on `ℂ/ℝ` (`e_c = -1`), `1 ⊗ 1 ∉ V_ℓ`: the cocycle `e_τ`
twists the Galois invariants (`c(1) ⊗ 1 = 1 ⊗ 1`, but `e_c (c(1) ⊗ 1) = -1 ⊗ 1`). -/
theorem one_tmul_not_mem_ladicSpace_det_old :
    (1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ) ∉ ladicSpaceOld (F := ℝ) ℝ ℝ ℂ (scalarSection ℝ detChar) := by
  simp only [ladicSpaceOld, Submodule.mem_iInf, LinearMap.mem_eqLocus, not_forall]
  refine ⟨Complex.conjAe, fun h => ?_⟩
  change LinearMap.tensorProductEnd ℝ ℂ ℝ (Algebra.TensorProduct.comm ℝ (Module.End ℝ ℝ) ℂ
      (algebraMap ℝ _ ((detChar Complex.conjAe : ℝˣ) : ℝ)))
    (Complex.conjAe (1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ)) = (1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ) at h
  rw [AlgEquiv.commutes, detChar_conjAe, Units.val_neg, Units.val_one, map_one] at h
  have h2 := congrArg (TensorProduct.rid ℝ ℂ) h
  rw [map_neg, map_one, map_neg] at h2
  rw [Algebra.TensorProduct.one_def] at h2
  simp only [LinearMap.tensorProductEnd_apply, liftAux_tmul, LinearMap.coe_restrictScalars,
    LinearMap.coe_mk, AddHom.coe_mk, one_smul, LinearMap.baseChangeHom_apply,
    LinearMap.baseChange_one, LinearMap.neg_apply, Module.End.one_apply, map_neg, rid_tmul,
    Complex.ext_iff, Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero,
    and_true] at h2
  norm_num1 at h2

end Ladic

end FakeMotive
