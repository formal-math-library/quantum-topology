/-
The integral of a fused element of a quasitriangular Hopf algebra.
-/
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.RMatrix

/-!
# Integrals absorb fused elements

Over a quasitriangular Hopf algebra with R-matrix `R`, let the first leg of `m` satisfy the fusion
`m₁ R m₂ = R Δ(m)`.  Then the integral of `m` absorbs `m`.

## Main results

* `StatementNotions.SmallHopf.mul_tmul_apply_eq`: `m l(m) = l(m)`.
-/

open TensorProduct Hopf

noncomputable section

namespace StatementNotions.SmallHopf

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {B : Type*} [Ring B] [Algebra k B]

variable (k H) in
/-- The linear map `(a ⊗ b) ⊗ c ↦ a ⊗ S(b) c`. -/
def antipodeMulSnd : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
  (LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H).lTensor H ∘ₗ
    (TensorProduct.assoc k H H H).toLinearMap

/-- `∑ a a' ⊗ S(b') b = 1` for a universal R-matrix `R = ∑ a ⊗ b`. -/
theorem antipodeMulSnd_leg13_mul_leg12 {R : H ⊗[k] H} (hR : IsUniversalRMatrix k R) :
    antipodeMulSnd k H (leg13 k R * leg12 k R) = 1 := by
  have h1 : ∀ X : H ⊗[k] H, antipodeMulSnd k H ((TensorProduct.assoc k H H H).symm
      ((Coalgebra.comul (R := k) (A := H)).lTensor H X)) = counitRight k H X ⊗ₜ[k] (1 : H) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy, add_tmul]
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, antipodeMulSnd, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, HopfAlgebra.mul_antipode_rTensor_comul_apply,
        counitRight_tmul]
      rw [Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul']
  rw [← hR.comul_snd, h1, hR.counitRight_eq_one, Algebra.TensorProduct.one_def]

/-- The integral of the second leg of a product with the inverse of an R-matrix. -/
theorem rid_lTensor_mul_eq {l : H →ₗ[k] k}
    (hl' : ∀ x y, l (x * y) = l (HopfAlgebra.antipode k (HopfAlgebra.antipode k y) * x))
    {R : H ⊗[k] H} (hR : IsUniversalRMatrix k R) (h h' : H) :
    TensorProduct.rid k H (l.lTensor H ((h ⊗ₜ[k] 1) * R * (1 ⊗ₜ[k] h') *
      (HopfAlgebra.antipode k).rTensor H R)) = l h' • h := by
  have h1 : ∀ X Y : H ⊗[k] H,
      TensorProduct.rid k H (l.lTensor H ((h ⊗ₜ[k] 1) * X * (1 ⊗ₜ[k] h') *
        (HopfAlgebra.antipode k).rTensor H Y)) =
      TensorProduct.rid k H (TensorProduct.map (LinearMap.mulLeft k h)
        (l ∘ₗ LinearMap.mulRight k h') (antipodeMulSnd k H (leg13 k X * leg12 k
          (TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) Y)))) := by
    intro X Y
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
    | tmul a b =>
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, hx, hy]
      | tmul c d =>
        simp only [leg13_tmul, leg12_tmul, antipodeMulSnd, Algebra.TensorProduct.tmul_mul_tmul,
          map_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
          LinearEquiv.coe_coe, assoc_tmul, LinearMap.mul'_apply, rid_tmul, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply, mul_one, one_mul]
        rw [hl', ← mul_assoc, ← mul_assoc]
  rw [h1, hR.map_antipode, antipodeMulSnd_leg13_mul_leg12 hR, Algebra.TensorProduct.one_def]
  simp

/-- The integral of the first leg of a coproduct turned round by an R-matrix. -/
theorem rid_lTensor_mul_comul_mul {l : H →ₗ[k] k} (hl : IsRightIntegralOn k l) {R : H ⊗[k] H}
    (hR : IsUniversalRMatrix k R) (h : H) :
    TensorProduct.rid k H (l.lTensor H (R * Coalgebra.comul (R := k) h *
      (HopfAlgebra.antipode k).rTensor H R)) = l h • (1 : H) := by
  have h1 : ∀ X : H ⊗[k] H, TensorProduct.rid k H (l.lTensor H (TensorProduct.comm k H H X)) =
      TensorProduct.lid k H (l.rTensor H X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  rw [hR.mul_comul, mul_assoc, hR.mul_antipode_rTensor, mul_one, h1, hl]

/-- **The integral absorbs**: for an element `m` with the fusion `m₁ R m₂ = R Δ(m)` and a right
integral `l` with `l (x y) = l (S² y x)` one has `m l(m) = l(m)`. -/
theorem mul_tmul_apply_eq {R : H ⊗[k] H} (hR : Hopf.IsUniversalRMatrix k R) {l : H →ₗ[k] k}
    (hl : Hopf.IsRightIntegralOn k l)
    (hl' : ∀ x y, l (x * y) = l (HopfAlgebra.antipode k (HopfAlgebra.antipode k y) * x))
    {m : H ⊗[k] B}
    (hm : Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k B) m * (R ⊗ₜ[k] 1) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k B) m =
      (R ⊗ₜ[k] 1) * Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k B) m) :
    m * (1 ⊗ₜ[k] TensorProduct.lid k B (l.rTensor B m)) =
      1 ⊗ₜ[k] TensorProduct.lid k B (l.rTensor B m) := by
  let Ψ : H ⊗[k] H →ₗ[k] H := (TensorProduct.rid k H).toLinearMap ∘ₗ l.lTensor H ∘ₗ
    LinearMap.mulRight k ((HopfAlgebra.antipode k).rTensor H R)
  have h1 : ∀ m n : H ⊗[k] B, Ψ.rTensor B (Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k B) m * (R ⊗ₜ[k] 1) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k B) n) = m * (1 ⊗ₜ[k] TensorProduct.lid k B (l.rTensor B n)) := by
    intro m n
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | tmul a b =>
      induction n using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, tmul_add, hx, hy]
      | tmul c d =>
        have h2 : Ψ ((a ⊗ₜ[k] 1) * R * (1 ⊗ₜ[k] c)) = l c • a := rid_lTensor_mul_eq hl' hR a c
        simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.includeRight_apply, AlgHom.coe_id, id_eq, mul_one,
          Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, lid_tmul, h2,
          mul_smul_comm, smul_tmul]
  have h2 : ∀ m : H ⊗[k] B, Ψ.rTensor B ((R ⊗ₜ[k] 1) *
      Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k B) m) =
        1 ⊗ₜ[k] TensorProduct.lid k B (l.rTensor B m) := by
    intro m
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, tmul_add, hx, hy]
    | tmul a b =>
      have h3 : Ψ (R * Coalgebra.comul (R := k) a) = l a • 1 := rid_lTensor_mul_comul_mul hl hR a
      simp only [Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, AlgHom.coe_id, id_eq,
        one_mul, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, lid_tmul, h3,
        smul_tmul]
  rw [← h1, hm, h2]

end StatementNotions.SmallHopf
