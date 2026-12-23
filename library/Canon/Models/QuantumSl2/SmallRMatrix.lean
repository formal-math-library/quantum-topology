import Canon.Models.QuantumSl2.SmallTheta

noncomputable section

open TensorProduct

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

namespace SmallR

/-- Conjugation `x ↦ u x u⁻¹` by a unit, as an algebra map. -/
def conjAlgHom {A : Type*} [Semiring A] [Algebra k A] (v : Aˣ) : A →ₐ[k] A where
  toFun x := v * x * ↑v⁻¹
  map_one' := by simp
  map_mul' x y := by simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_zero' := by simp
  map_add' x y := by simp only [mul_add, add_mul]
  commutes' c := by rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

/-- `E` in `u_q(sl₂)`. -/
local notation "𝐞" => toSmall q ℓ (gen Gen.E)
/-- `F` in `u_q(sl₂)`. -/
local notation "𝐟" => toSmall q ℓ (gen Gen.F)
/-- `K` in `u_q(sl₂)`. -/
local notation "𝐤" => toSmall q ℓ (gen Gen.K)
/-- `K⁻¹` in `u_q(sl₂)`. -/
local notation "𝐤ᵢ" => toSmall q ℓ (gen Gen.Kinv)

variable [IsSmallRoot q ℓ]

/-- `Δ E = E ⊗ K + 1 ⊗ E` in `u_q(sl₂)`. -/
theorem comul_E : Coalgebra.comul (R := k) 𝐞 = 𝐞 ⊗ₜ[k] 𝐤 + (1 : SmallU q ℓ) ⊗ₜ[k] 𝐞 := by
  rw [Small.comul_toSmall_gen]; simp [comulGen]

/-- `Δ F = F ⊗ 1 + K⁻¹ ⊗ F` in `u_q(sl₂)`. -/
theorem comul_F : Coalgebra.comul (R := k) 𝐟 = 𝐟 ⊗ₜ[k] (1 : SmallU q ℓ) + 𝐤ᵢ ⊗ₜ[k] 𝐟 := by
  rw [Small.comul_toSmall_gen]; simp [comulGen]

/-- `Δ K = K ⊗ K` in `u_q(sl₂)`. -/
theorem comul_K : Coalgebra.comul (R := k) 𝐤 = 𝐤 ⊗ₜ[k] 𝐤 := by
  rw [Small.comul_toSmall_gen]; simp [comulGen]

/-- The field `comul_op` at `E`: `Δᵒᵖ(E) R = R Δ(E)`. -/
theorem comm_comul_E_mul :
    TensorProduct.comm k _ _ (Coalgebra.comul (R := k) 𝐞) * rMatrix q ℓ =
      rMatrix q ℓ * Coalgebra.comul (R := k) 𝐞 := by
  have h1 : (𝐤 ⊗ₜ[k] 𝐞) * cartanR q ℓ = cartanR q ℓ * ((1 : SmallU q ℓ) ⊗ₜ[k] 𝐞) := by
    calc (𝐤 ⊗ₜ[k] 𝐞) * cartanR q ℓ
        = (𝐤 ⊗ₜ[k] (1 : SmallU q ℓ)) * (((1 : SmallU q ℓ) ⊗ₜ[k] 𝐞) * cartanR q ℓ) := by
          rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      _ = cartanR q ℓ * ((𝐤 ⊗ₜ[k] (1 : SmallU q ℓ)) * (𝐤ᵢ ⊗ₜ[k] 𝐞)) := by
          rw [one_tmul_E_mul_cartanR, ← mul_assoc, ← mul_assoc,
            (commute_tmul_cartanR (Commute.refl _) (Commute.one_right _)).eq]
      _ = cartanR q ℓ * ((1 : SmallU q ℓ) ⊗ₜ[k] 𝐞) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, K_mul_Kinv', one_mul]
  rw [comul_E, map_add, comm_tmul, comm_tmul, rMatrix, ← mul_assoc, add_mul, h1,
    E_tmul_one_mul_cartanR, ← mul_add, mul_assoc, thetaR_E, mul_assoc]

/-- The field `comul_op` at `F`: `Δᵒᵖ(F) R = R Δ(F)`. -/
theorem comm_comul_F_mul :
    TensorProduct.comm k _ _ (Coalgebra.comul (R := k) 𝐟) * rMatrix q ℓ =
      rMatrix q ℓ * Coalgebra.comul (R := k) 𝐟 := by
  have hKK : Commute 𝐤 𝐤ᵢ := by show _ = _; rw [K_mul_Kinv', Kinv_mul_K']
  have h1 : (𝐟 ⊗ₜ[k] 𝐤ᵢ) * cartanR q ℓ = cartanR q ℓ * (𝐟 ⊗ₜ[k] (1 : SmallU q ℓ)) := by
    calc (𝐟 ⊗ₜ[k] 𝐤ᵢ) * cartanR q ℓ
        = (𝐟 ⊗ₜ[k] (1 : SmallU q ℓ)) * (((1 : SmallU q ℓ) ⊗ₜ[k] 𝐤ᵢ) * cartanR q ℓ) := by
          rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      _ = cartanR q ℓ * ((𝐟 ⊗ₜ[k] 𝐤) * ((1 : SmallU q ℓ) ⊗ₜ[k] 𝐤ᵢ)) := by
          rw [(commute_tmul_cartanR (Commute.one_right _) hKK).eq, ← mul_assoc,
            F_tmul_one_mul_cartanR, mul_assoc]
      _ = cartanR q ℓ * (𝐟 ⊗ₜ[k] (1 : SmallU q ℓ)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, K_mul_Kinv', mul_one]
  rw [comul_F, map_add, comm_tmul, comm_tmul, rMatrix, ← mul_assoc, add_mul, h1,
    one_tmul_F_mul_cartanR, ← mul_add, mul_assoc, thetaR_F, mul_assoc]

/-- The field `comul_op` at `K`: `Δᵒᵖ(K) R = R Δ(K)`. -/
theorem comm_comul_K_mul :
    TensorProduct.comm k _ _ (Coalgebra.comul (R := k) 𝐤) * rMatrix q ℓ =
      rMatrix q ℓ * Coalgebra.comul (R := k) 𝐤 := by
  rw [comul_K, comm_tmul, rMatrix, ← mul_assoc,
    (commute_tmul_cartanR (Commute.refl _) (Commute.refl _)).eq, mul_assoc,
    commute_K_tmul_K_thetaR.eq, mul_assoc]

end SmallR

open SmallR in
/-- The R-matrix of `u_q(sl₂)` is invertible: the field `IsQuasitriangular.isUnit`. -/
theorem rMatrix_isUnit [IsSmallRoot q ℓ] : IsUnit (rMatrix q ℓ) :=
  isUnit_cartanR.mul isUnit_thetaR

open SmallR in
/-- `Δᵒᵖ(h) R = R Δ(h)` for every `h ∈ u_q(sl₂)`, in the form of the field
`IsQuasitriangular.comul_op` of the library. -/
theorem rMatrix_comul_op [IsSmallRoot q ℓ] (h : SmallU q ℓ) :
    TensorProduct.comm k (SmallU q ℓ) (SmallU q ℓ) (Coalgebra.comul (R := k) h) * rMatrix q ℓ =
      rMatrix q ℓ * Coalgebra.comul (R := k) h := by
  obtain ⟨v, hv⟩ := rMatrix_isUnit (q := q) (ℓ := ℓ)
  let φ : SmallU q ℓ →ₐ[k] SmallU q ℓ ⊗[k] SmallU q ℓ :=
    (Algebra.TensorProduct.comm k _ _).toAlgHom.comp (Bialgebra.comulAlgHom k _)
  let ψ : SmallU q ℓ →ₐ[k] SmallU q ℓ ⊗[k] SmallU q ℓ :=
    (conjAlgHom v).comp (Bialgebra.comulAlgHom k _)
  have hφ : ∀ x, φ x = TensorProduct.comm k _ _ (Coalgebra.comul (R := k) x) := fun _ => rfl
  have hψ : ∀ x, ψ x = v * Coalgebra.comul (R := k) x * ↑v⁻¹ := fun _ => rfl
  have key : ∀ x, φ x * v = v * Coalgebra.comul (R := k) x ↔ φ x = ψ x := fun x => by
    rw [hψ, Units.eq_mul_inv_iff_mul_eq]
  have hK : φ (toSmall q ℓ (gen .K)) = ψ (toSmall q ℓ (gen .K)) :=
    (key _).mp (by rw [hφ, hv]; exact comm_comul_K_mul)
  have hφψ : φ = ψ := by
    refine Small.smallAlgHom_ext fun g => ?_
    cases g with
    | E => exact (key _).mp (by rw [hφ, hv]; exact comm_comul_E_mul)
    | F => exact (key _).mp (by rw [hφ, hv]; exact comm_comul_F_mul)
    | K => exact hK
    | Kinv =>
      have h1 : φ (toSmall q ℓ (gen .Kinv)) * φ (toSmall q ℓ (gen .K)) = 1 := by
        rw [← map_mul, Kinv_mul_K', map_one]
      have h2 : ψ (toSmall q ℓ (gen .K)) * ψ (toSmall q ℓ (gen .Kinv)) = 1 := by
        rw [← map_mul, K_mul_Kinv', map_one]
      calc φ (toSmall q ℓ (gen .Kinv))
          = φ (toSmall q ℓ (gen .Kinv)) * (ψ (toSmall q ℓ (gen .K)) *
              ψ (toSmall q ℓ (gen .Kinv))) := by rw [h2, mul_one]
        _ = ψ (toSmall q ℓ (gen .Kinv)) := by rw [← hK, ← mul_assoc, h1, one_mul]
  rw [← hv, ← hφ, (key h).mpr (by rw [hφψ])]

end UqSl2
