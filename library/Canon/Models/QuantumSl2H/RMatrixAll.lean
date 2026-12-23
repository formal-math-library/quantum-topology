import Canon.Models.QuantumSl2H.QF
import Canon.Models.QuantumSl2H.Completed
import Canon.Models.QuantumSl2H.Deform

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

namespace RMatAll

/-- `E`, `F`, `H` generate `𝕌` topologically, for any `F ≡ f` mod `h`. -/
theorem algHom_ext_of {A : Type} [Ring A] [Algebra ℚ⟦X⟧ A] [IsHausdorff 𝔥 A] {F : UU}
    (hF0 : F - Fc ∈ (𝔥 • ⊤ : Submodule ℚ⟦X⟧ UU)) (φ ψ : UU →ₐ[ℚ⟦X⟧] A)
    (hE : φ E = ψ E) (hF : φ F = ψ F) (hH : φ H = ψ H) : φ = ψ := by
  have key : ∀ (N : ℕ) (y : UU), φ y - ψ y ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ A) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      intro y
      refine Deform.sub_mem_of_gen φ ψ (N + 1) (by rw [hE, sub_self]; exact zero_mem _)
        (by rw [hH, sub_self]; exact zero_mem _) ?_ y
      obtain ⟨w, hw⟩ := (Deform.mem_pow_smul_top (N := 1)).mp (by simpa using hF0)
      obtain ⟨z, hz⟩ := Deform.mem_pow_smul_top.mp (ih w)
      have hFc : Fc = F - (X : ℚ⟦X⟧) ^ 1 • w := by rw [hw]; abel
      refine Deform.mem_pow_smul_top.mpr ⟨-z, ?_⟩
      rw [hFc, map_sub, map_sub, map_smul, map_smul, hF, sub_sub_sub_cancel_left, ← smul_sub,
        ← neg_sub, ← hz, smul_neg, smul_neg, smul_smul, ← pow_add, add_comm]
  ext y
  exact sub_eq_zero.mp (IsHausdorff.haus' (I := 𝔥) _ fun n => SModEq.zero.mpr (key n y))

/-- `x ↦ v x u` for `u v = v u = 1`, an algebra map. -/
def conjAlg {A : Type*} [Ring A] [Algebra ℚ⟦X⟧ A] (u v : A) (huv : u * v = 1)
    (hvu : v * u = 1) : A →ₐ[ℚ⟦X⟧] A where
  toFun x := v * x * u
  map_one' := by rw [mul_one, hvu]
  map_mul' x y := by
    rw [show v * x * u * (v * y * u) = v * x * (u * v) * y * u by simp only [mul_assoc], huv,
      mul_one]
    simp only [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp only [mul_add, add_mul]
  commutes' r := by rw [← Algebra.commutes, mul_assoc, hvu, mul_one]

/-- The flip of `(U ⊗ U)⟦h⟧`, coefficientwise. -/
def flipAlg : UU2 →ₐ[ℚ⟦X⟧] UU2 :=
  { PowerSeries.map (Algebra.TensorProduct.comm ℚ U U).toRingHom with
    commutes' := fun r => by
      change PowerSeries.map _ (PowerSeries.map (algebraMap ℚ (U ⊗[ℚ] U)) r) =
        PowerSeries.map (algebraMap ℚ (U ⊗[ℚ] U)) r
      ext n
      simp only [coeff_map]
      exact (Algebra.TensorProduct.comm ℚ U U).commutes _ }

theorem flipAlg_apply (x : UU2) :
    flipAlg x = PowerSeries.map (Algebra.TensorProduct.comm ℚ U U).toRingHom x := rfl

theorem tensorEquiv_one : tensorEquiv (ιc (UU ⊗[ℚ⟦X⟧] UU) 1) = 1 := by
  have h := tensorEquiv_of_C (1 : U) 1
  rw [show (C (1 : U) : UU) = 1 from map_one _] at h
  rw [show (1 : UU ⊗[ℚ⟦X⟧] UU) = 1 ⊗ₜ 1 from rfl, h]
  exact map_one _

/-- `Δ`, carried to `(U ⊗ U)⟦h⟧`, as an algebra map. -/
def comulAlg (P : DJComul) : UU →ₐ[ℚ⟦X⟧] UU2 :=
  AlgHom.ofLinearMap (tensorEquiv.toLinearMap ∘ₗ P.comul)
    (by
      change tensorEquiv (P.comul 1) = 1
      rw [P.comul_one, ← Algebra.TensorProduct.one_def, tensorEquiv_one])
    (fun x y => by
      change tensorEquiv (P.comul (x * y)) = tensorEquiv (P.comul x) * tensorEquiv (P.comul y)
      rw [P.comul_mul]
      exact tensorEquiv_completedMul _ _)

theorem comulAlg_apply (P : DJComul) (x : UU) : comulAlg P x = tensorEquiv (P.comul x) := rfl

/-- `R` in `(U ⊗ U)⟦h⟧`. -/
abbrev rB (P : DJComul) : UU2 := tensorEquiv (rMatOf P.Fq)

/-- `R⁻¹` in `(U ⊗ U)⟦h⟧`. -/
abbrev rBinv (P : DJComul) : UU2 := tensorEquiv (rMatInv P.Fq)

theorem rB_mul_rBinv (P : DJComul) : rB P * rBinv P = 1 := by
  rw [← tensorEquiv_completedMul, rMatOf_mul_rMatInv, tensorEquiv_one]

theorem rBinv_mul_rB (P : DJComul) : rBinv P * rB P = 1 := by
  rw [← tensorEquiv_completedMul, rMatInv_mul_rMatOf, tensorEquiv_one]

/-- `x ↦ R⁻¹ Δ^op(x) R` in `(U ⊗ U)⟦h⟧`. -/
def opAlg (P : DJComul) : UU →ₐ[ℚ⟦X⟧] UU2 :=
  (conjAlg (rB P) (rBinv P) (rB_mul_rBinv P) (rBinv_mul_rB P)).comp (flipAlg.comp (comulAlg P))

theorem opAlg_apply (P : DJComul) (x : UU) :
    opAlg P x = rBinv P * flipAlg (tensorEquiv (P.comul x)) * rB P := rfl

/-- The intertwining in `𝕌 ⊗̂ 𝕌`, carried to `(U ⊗ U)⟦h⟧`. -/
theorem comul_op_iff (P : DJComul) (x : UU) :
    completedMul _ (map (TensorProduct.comm _ UU UU).toLinearMap (P.comul x)) (rMatOf P.Fq) =
      completedMul _ (rMatOf P.Fq) (P.comul x) ↔
    flipAlg (tensorEquiv (P.comul x)) * rB P = rB P * tensorEquiv (P.comul x) := by
  rw [← tensorEquiv.injective.eq_iff, tensorEquiv_completedMul, tensorEquiv_completedMul,
    tensorEquiv_map_comm, flipAlg_apply]

theorem opAlg_eq_of (P : DJComul) (x : UU)
    (h : flipAlg (tensorEquiv (P.comul x)) * rB P = rB P * tensorEquiv (P.comul x)) :
    opAlg P x = comulAlg P x := by
  rw [opAlg_apply, mul_assoc, h, ← mul_assoc, rBinv_mul_rB, one_mul, comulAlg_apply]

theorem opAlg_eq_comulAlg (P : DJComul) : opAlg P = comulAlg P :=
  algHom_ext_of P.Fq_sub_mem _ _
    (opAlg_eq_of P E ((comul_op_iff P E).mp (comul_op_E P)))
    (opAlg_eq_of P P.Fq ((comul_op_iff P P.Fq).mp (comul_op_Fq P)))
    (opAlg_eq_of P H ((comul_op_iff P H).mp (comul_op_H P)))

end RMatAll

open RMatAll in
/-- The `comul_op` field of `IsQuasitriangularElement` for `R = rMatOf Fq`. -/
theorem comul_op (P : DJComul) (x : UU) :
    completedMul _ (map (TensorProduct.comm _ UU UU).toLinearMap (P.comul x)) (rMatOf P.Fq) =
      completedMul _ (rMatOf P.Fq) (P.comul x) := by
  rw [comul_op_iff]
  have h := congrArg (rB P * ·) (DFunLike.congr_fun (opAlg_eq_comulAlg P) x)
  simp only [opAlg_apply, comulAlg_apply, ← mul_assoc, rB_mul_rBinv, one_mul] at h
  exact h

/-- The first two clauses of `IsQuasitriangularElement` (`isUnit`, `comul_op`) for `R = rMatOf Fq`. -/
theorem isUniversalRMatrix_isUnit_comul_op (P : DJComul) :
    (∃ R' : UU ⊗̂[ℚ] UU, completedMul _ (rMatOf P.Fq) R' = ιc _ 1 ∧
      completedMul _ R' (rMatOf P.Fq) = ιc _ 1) ∧
    ∀ x : UU,
      completedMul _ (map (TensorProduct.comm _ UU UU).toLinearMap (P.comul x)) (rMatOf P.Fq) =
        completedMul _ (rMatOf P.Fq) (P.comul x) :=
  ⟨rMatOf_isUnit P.Fq, comul_op P⟩

/-- `R = rMatOf Fq` is a universal R-matrix of a Hopf structure with `Δ = P.comul`, given the two
hexagon identities. -/
theorem isUniversalRMatrix_of (P : DJComul) (𝓗 : TopologicalHopfAlgebra ℚ UU)
    (hΔ : 𝓗.comul = P.comul)
    (hl : tensorMap 𝓗.comul (ιc UU) (rMatOf P.Fq) =
      completedMul ((UU ⊗[ℚ⟦X⟧] UU) ⊗[ℚ⟦X⟧] UU)
        (CompletedTensorProduct.map
          (TensorProduct.map ((TensorProduct.mk _ UU UU).flip 1) LinearMap.id) (rMatOf P.Fq))
        (CompletedTensorProduct.map
          (TensorProduct.map (TensorProduct.mk _ UU UU 1) LinearMap.id) (rMatOf P.Fq)))
    (hr : CompletedTensorProduct.map (TensorProduct.assoc _ UU UU UU).symm.toLinearMap
        (tensorMap (ιc UU) 𝓗.comul (rMatOf P.Fq)) =
      completedMul ((UU ⊗[ℚ⟦X⟧] UU) ⊗[ℚ⟦X⟧] UU)
        (CompletedTensorProduct.map
          (TensorProduct.map ((TensorProduct.mk _ UU UU).flip 1) LinearMap.id) (rMatOf P.Fq))
        (CompletedTensorProduct.map
          ((TensorProduct.mk _ (UU ⊗[ℚ⟦X⟧] UU) UU).flip 1) (rMatOf P.Fq))) :
    𝓗.IsQuasitriangularElement (rMatOf P.Fq) where
  isUnit := rMatOf_isUnit P.Fq
  comul_op x := by rw [hΔ]; exact comul_op P x
  comul_left := hl
  comul_right := hr

end UhSl2
