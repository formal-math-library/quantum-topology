/-
The integral of an element that is a quotient of two fused elements.
-/
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.RMatrix

/-!
# Integrals of quotients of fused elements

Over a quasitriangular Hopf algebra with R-matrix `R`, let `R x Δ(n) = n R x'`, where `x` and `x'`
take values in a representation.  Then the integral `l(n)` carries `x` to `x'`.

## Main results

* `StatementNotions.TwistedTrace.mul_tmul_apply_eq`: `x l(n) = l(n) x'`.
-/

open TensorProduct

noncomputable section

namespace StatementNotions.TwistedTrace

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- The integral of the first leg of a conjugate by an R-matrix. -/
theorem lid_rTensor_conj {R : H ⊗[k] H} (hR : Hopf.IsUniversalRMatrix k R) {l : H →ₗ[k] k}
    (hl' : ∀ x y, l (x * y) = l (HopfAlgebra.antipode k (HopfAlgebra.antipode k y) * x)) (h : H) :
    TensorProduct.lid k H (l.rTensor H ((HopfAlgebra.antipode k).rTensor H R * (h ⊗ₜ[k] 1) * R)) =
      l h • 1 := by
  have h1 : ∀ X Y : H ⊗[k] H, TensorProduct.lid k H (l.rTensor H
      ((HopfAlgebra.antipode k).rTensor H X * (h ⊗ₜ[k] 1) * Y)) =
      TensorProduct.lid k H ((l ∘ₗ LinearMap.mulRight k h ∘ₗ HopfAlgebra.antipode k).rTensor H
        (X * (HopfAlgebra.antipode k).rTensor H Y)) := by
    intro X Y
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | tmul a b =>
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, hx, hy]
      | tmul c d =>
        simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, lid_tmul, mul_one,
          LinearMap.comp_apply, LinearMap.mulRight_apply, HopfAlgebra.antipode_mul_antidistrib]
        rw [hl', mul_assoc]
  rw [h1, hR.mul_antipode_rTensor, Algebra.TensorProduct.one_def]
  simp

/-- The integral of a quotient of two fused elements balances them. -/
theorem mul_tmul_apply_eq {E B : Type*} [Ring E] [Algebra k E] [Ring B] [Algebra k B]
    {R : H ⊗[k] H} (hR : Hopf.IsUniversalRMatrix k R) {l : H →ₗ[k] k}
    (hl : Hopf.IsRightIntegralOn k l)
    (hl' : ∀ x y, l (x * y) = l (HopfAlgebra.antipode k (HopfAlgebra.antipode k y) * x))
    (ρ : H →ₐ[k] E) {n : H ⊗[k] B} {x x' : E ⊗[k] B}
    (hn : Algebra.TensorProduct.map (AlgHom.id k H)
          (Algebra.TensorProduct.includeLeft.comp ρ : H →ₐ[k] E ⊗[k] B) R * ((1 : H) ⊗ₜ[k] x) *
        Algebra.TensorProduct.map (AlgHom.id k H) (Algebra.TensorProduct.map ρ (AlgHom.id k B))
          (Algebra.TensorProduct.assoc k k k H H B
            (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k B) n)) =
      Algebra.TensorProduct.map (AlgHom.id k H)
          (Algebra.TensorProduct.includeRight : B →ₐ[k] E ⊗[k] B) n *
        Algebra.TensorProduct.map (AlgHom.id k H)
          (Algebra.TensorProduct.includeLeft.comp ρ : H →ₐ[k] E ⊗[k] B) R * ((1 : H) ⊗ₜ[k] x')) :
    x * ((1 : E) ⊗ₜ[k] TensorProduct.lid k B (l.rTensor B n)) =
      ((1 : E) ⊗ₜ[k] TensorProduct.lid k B (l.rTensor B n)) * x' := by
  let f : H →ₐ[k] E ⊗[k] B := Algebra.TensorProduct.includeLeft.comp ρ
  let Λ : H ⊗[k] (E ⊗[k] B) →ₗ[k] E ⊗[k] B :=
    (TensorProduct.lid k (E ⊗[k] B)).toLinearMap ∘ₗ l.rTensor (E ⊗[k] B)
  have h1 (y : E ⊗[k] B) (Y) : Λ ((1 : H) ⊗ₜ[k] y * Y) = y * Λ Y := by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add Y Z hY hZ => simp only [mul_add, map_add, hY, hZ]
    | tmul a b => simp [Λ]
  have h2 (y : E ⊗[k] B) (Y) : Λ (Y * (1 : H) ⊗ₜ[k] y) = Λ Y * y := by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add Y Z hY hZ => simp only [add_mul, map_add, hY, hZ]
    | tmul a b => simp [Λ]
  have h3 (n : H ⊗[k] B) : Λ (Algebra.TensorProduct.map (AlgHom.id k H)
      (Algebra.TensorProduct.map ρ (AlgHom.id k B)) (Algebra.TensorProduct.assoc k k k H H B
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k B) n))) =
      (1 : E) ⊗ₜ[k] TensorProduct.lid k B (l.rTensor B n) := by
    have h (Z : H ⊗[k] H) (β : B) : Λ (Algebra.TensorProduct.map (AlgHom.id k H)
        (Algebra.TensorProduct.map ρ (AlgHom.id k B))
          (Algebra.TensorProduct.assoc k k k H H B (Z ⊗ₜ[k] β))) =
        ρ (TensorProduct.lid k H (l.rTensor H Z)) ⊗ₜ[k] β := by
      induction Z using TensorProduct.induction_on with
      | zero => simp
      | add Y Z hY hZ => simp only [map_add, add_tmul, hY, hZ]
      | tmul p q => simp [Λ, smul_tmul']
    induction n using TensorProduct.induction_on with
    | zero => simp
    | add Y Z hY hZ => simp only [map_add, tmul_add, hY, hZ]
    | tmul p β =>
      rw [Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, AlgHom.id_apply, h, hl]
      simp [smul_tmul]
  have h4 (n : H ⊗[k] B) : Λ (Algebra.TensorProduct.map (AlgHom.id k H) f
      ((HopfAlgebra.antipode k).rTensor H R) * Algebra.TensorProduct.map (AlgHom.id k H)
        (Algebra.TensorProduct.includeRight : B →ₐ[k] E ⊗[k] B) n *
          Algebra.TensorProduct.map (AlgHom.id k H) f R) =
      (1 : E) ⊗ₜ[k] TensorProduct.lid k B (l.rTensor B n) := by
    have h (X Y : H ⊗[k] H) (p : H) (β : B) : Λ (Algebra.TensorProduct.map (AlgHom.id k H) f X *
        p ⊗ₜ[k] (1 ⊗ₜ[k] β) * Algebra.TensorProduct.map (AlgHom.id k H) f Y) =
        ρ (TensorProduct.lid k H (l.rTensor H (X * (p ⊗ₜ[k] 1) * Y))) ⊗ₜ[k] β := by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | add X Z hX hZ => simp only [map_add, add_mul, add_tmul, hX, hZ]
      | tmul a b =>
        induction Y using TensorProduct.induction_on with
        | zero => simp
        | add Y Z hY hZ => simp only [map_add, mul_add, add_tmul, hY, hZ]
        | tmul c d => simp [Λ, f, smul_tmul']
    induction n using TensorProduct.induction_on with
    | zero => simp
    | add Y Z hY hZ => simp only [map_add, mul_add, add_mul, tmul_add, hY, hZ]
    | tmul p β =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.includeRight_apply,
        h, lid_rTensor_conj hR hl']
      simp [smul_tmul]
  have h5 : Algebra.TensorProduct.map (AlgHom.id k H) f ((HopfAlgebra.antipode k).rTensor H R) *
      Algebra.TensorProduct.map (AlgHom.id k H) f R = 1 := by
    rw [← map_mul, hR.antipode_rTensor_mul, map_one]
  have h6 := congrArg (fun Y => Λ (Algebra.TensorProduct.map (AlgHom.id k H) f
    ((HopfAlgebra.antipode k).rTensor H R) * Y)) hn
  simp only [← mul_assoc] at h6
  rw [h5, one_mul, h1, h3, h2, h4] at h6
  exact h6

end StatementNotions.TwistedTrace

end
