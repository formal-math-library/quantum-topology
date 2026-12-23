import Canon.Other.Proofs.HopfAlgebra.Factorizable
import Canon.Other.Proofs.Lemmas.HopfAlgebra.ReverseRMatrix
import Canon.Other.Proofs.Lemmas.HopfAlgebra.RMatrixSlide

/-!
# Coproducts of the monodromy and the image of the Drinfeld map

The two partial coproducts of `Q = R₂₁ R` are `R₃₂ Q₁₃ R₂₃` and `R₂₁ Q₁₃ R₁₂`, the antipode on
both factors flips `Q`, and the image of the Drinfeld map is closed under multiplication.

## Main results

* `Canon.IsUniversalRMatrix.comul_rTensor_monodromy`,
  `Canon.IsUniversalRMatrix.comul_lTensor_monodromy`: the partial coproducts of `Q`.
* `Canon.IsUniversalRMatrix.map_antipode_monodromy`: `(S ⊗ S) Q = Q₂₁`.
* `Canon.IsUniversalRMatrix.mul_mem_range_drinfeldMap`: the image is closed under products.
-/

noncomputable section

open scoped TensorProduct
open Coalgebra HopfAlgebra

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The antipode on both factors of `H ⊗ H` reverses products. -/
lemma map_antipode_mul (x y : H ⊗[k] H) :
    TensorProduct.map (antipode k) (antipode k) (x * y) =
      TensorProduct.map (antipode k) (antipode k) y *
        TensorProduct.map (antipode k) (antipode k) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [antipode_mul_antidistrib]
    | add p q hp hq => simp only [mul_add, add_mul, map_add, hp, hq]
  | add p q hp hq => simp only [mul_add, add_mul, map_add, hp, hq]

namespace IsUniversalRMatrix

variable {R : H ⊗[k] H} (hR : IsUniversalRMatrix R)

lemma rotateLeft_tensorLeg23 (z : H ⊗[k] H) :
    rotateLeft (tensorLeg23 k z) = tensorLeg12 k z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [rotateLeft, tensorLeg12, tensorLeg23]
  | add x y hx hy => simp [map_add, hx, hy]

include hR

/-- `(Δ ⊗ id) R₂₁ = R₃₂ R₃₁`. -/
lemma comul_rTensor_flip :
    TensorProduct.assoc k H H H ((comul (R := k) (A := H)).rTensor H (tensorFlip k R)) =
      tensorLeg23 k (tensorFlip k R) * tensorLeg13 k (tensorFlip k R) := by
  have h : ∀ z : H ⊗[k] H,
      TensorProduct.assoc k H H H ((comul (R := k) (A := H)).rTensor H (tensorFlip k z)) =
        rotateLeft ((comul (R := k) (A := H)).lTensor H z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [rotateLeft, tensorFlip]
      rfl
    | add x y hx hy => simp [map_add, hx, hy]
  rw [h, hR.comul_lTensor, map_mul, (rotateLeft_leg _).1, (rotateLeft_leg _).2]

/-- `(id ⊗ Δ) R₂₁ = R₂₁ R₃₁`. -/
lemma comul_lTensor_flip :
    (comul (R := k) (A := H)).lTensor H (tensorFlip k R) =
      tensorLeg12 k (tensorFlip k R) * tensorLeg13 k (tensorFlip k R) := by
  have h : ∀ z : H ⊗[k] H, (comul (R := k) (A := H)).lTensor H (tensorFlip k z) =
      rotateRight (TensorProduct.assoc k H H H ((comul (R := k) (A := H)).rTensor H z)) :=
    fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [tensorFlip, Algebra.TensorProduct.comm_tmul, LinearMap.lTensor_tmul,
        LinearMap.rTensor_tmul]
      generalize comul (R := k) a = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul c d => simp [rotateRight]
      | add x y hx hy => simp [TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [h, hR.comul_rTensor, map_mul, (rotateRight_leg _).1, (rotateRight_leg _).2]

/-- `(Δ ⊗ id) Q = R₃₂ Q₁₃ R₂₃`. -/
theorem comul_rTensor_monodromy :
    TensorProduct.assoc k H H H ((comul (R := k) (A := H)).rTensor H (monodromy R)) =
      tensorLeg23 k (tensorFlip k R) * tensorLeg13 k (monodromy R) * tensorLeg23 k R := by
  let F : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
    (Algebra.TensorProduct.assoc k k k H H H).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H))
  have hF : ∀ z, TensorProduct.assoc k H H H ((comul (R := k) (A := H)).rTensor H z) = F z :=
    fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => simp [hx, hy]
  rw [hF, monodromy, map_mul, map_mul, ← hF, ← hF, hR.comul_rTensor_flip, hR.comul_rTensor]
  simp only [mul_assoc]

/-- `(id ⊗ Δ) Q = R₂₁ Q₁₃ R₁₂`. -/
theorem comul_lTensor_monodromy :
    (comul (R := k) (A := H)).lTensor H (monodromy R) =
      tensorLeg12 k (tensorFlip k R) * tensorLeg13 k (monodromy R) * tensorLeg12 k R := by
  let F : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
    Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)
  have hF : ∀ z, (comul (R := k) (A := H)).lTensor H z = F z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => simp [hx, hy]
  rw [hF, monodromy, map_mul, map_mul, ← hF, ← hF, hR.comul_lTensor_flip, hR.comul_lTensor]
  simp only [mul_assoc]

/-- `Q₁₃ R₁₂ Q₂₃ = R₁₂ (Δ ⊗ id) Q`. -/
theorem tensorLeg13_monodromy_mul :
    tensorLeg13 k (monodromy R) * tensorLeg12 k R * tensorLeg23 k (monodromy R) =
      tensorLeg12 k R *
        TensorProduct.assoc k H H H ((comul (R := k) (A := H)).rTensor H (monodromy R)) := by
  let T : H ⊗[k] (H ⊗[k] H) →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
    Algebra.TensorProduct.map (AlgHom.id k H) (tensorFlip (H := H) k).toAlgHom
  have hT : ∀ z : H ⊗[k] H, T (tensorLeg12 k z) = tensorLeg13 k z ∧
      T (tensorLeg13 k z) = tensorLeg12 k z ∧
      T (tensorLeg23 k z) = tensorLeg23 k (tensorFlip k z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [T, tensorLeg12, tensorLeg13, tensorLeg23, tensorFlip]
    | add x y hx hy => simp [map_add, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
  have h1 := congrArg T hR.yangBaxter
  simp only [map_mul, (hT R).1, (hT R).2.1, (hT R).2.2] at h1
  have h2 := congrArg (rotateLeft (k := k) (H := H)) hR.yangBaxter
  simp only [map_mul, (rotateLeft_leg _).1, (rotateLeft_leg _).2, rotateLeft_tensorLeg23] at h2
  rw [hR.comul_rTensor_monodromy, monodromy]
  simp only [map_mul]
  calc tensorLeg13 k (tensorFlip k R) * tensorLeg13 k R * tensorLeg12 k R *
        (tensorLeg23 k (tensorFlip k R) * tensorLeg23 k R)
      = tensorLeg13 k (tensorFlip k R) *
          (tensorLeg13 k R * tensorLeg12 k R * tensorLeg23 k (tensorFlip k R)) *
            tensorLeg23 k R := by simp only [mul_assoc]
    _ = tensorLeg13 k (tensorFlip k R) * tensorLeg23 k (tensorFlip k R) * tensorLeg12 k R *
          (tensorLeg13 k R * tensorLeg23 k R) := by rw [h1]; simp only [mul_assoc]
    _ = _ := by rw [h2]; simp only [mul_assoc]

/-- The antipode on both factors flips the monodromy: `(S ⊗ S) Q = Q₂₁`. -/
theorem map_antipode_monodromy :
    TensorProduct.map (antipode k) (antipode k) (monodromy R) = tensorFlip k (monodromy R) := by
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  have hflip : TensorProduct.map (antipode k) (antipode k) (tensorFlip k R) = tensorFlip k R := by
    conv_rhs => rw [← hR.map_antipode_antipode, hs]
    rw [hs]
    simp [tensorFlip, map_sum]
  rw [monodromy, map_antipode_mul, hflip, hR.map_antipode_antipode, map_mul,
    show tensorFlip k (tensorFlip k R) = R from TensorProduct.comm_comm _ _ _ _]

/-- The monodromy commutes with coproducts. -/
theorem monodromy_mul_comul_comm (x : H) :
    monodromy R * comul (R := k) x = comul x * monodromy R := by
  have h := congrArg (tensorFlip k) (hR.flip_comul_mul x)
  rw [map_mul, map_mul, show tensorFlip k (tensorFlip k (comul x)) = comul x from
    TensorProduct.comm_comm _ _ _ _] at h
  rw [monodromy, mul_assoc, ← hR.flip_comul_mul, ← mul_assoc, ← h, mul_assoc]

/-- The image of the Drinfeld map is closed under multiplication. -/
theorem mul_mem_range_drinfeldMap {x y : H} (hx : x ∈ LinearMap.range (drinfeldMap R))
    (hy : y ∈ LinearMap.range (drinfeldMap R)) : x * y ∈ LinearMap.range (drinfeldMap R) := by
  obtain ⟨φ, rfl⟩ := hx
  obtain ⟨ψ, rfl⟩ := hy
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  let c : H ⊗[k] H →ₗ[k] k := LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ
  let ev : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
    (TensorProduct.lid k H).toLinearMap ∘ₗ c.rTensor H ∘ₗ
      (TensorProduct.assoc k H H H).symm.toLinearMap
  let ξ : H →ₗ[k] k := ∑ j ∈ s, c ∘ₗ LinearMap.mulRight k (j.1 ⊗ₜ[k] 1) ∘ₗ
    LinearMap.mulLeft k (((1 : H) ⊗ₜ[k] antipode k j.2) * R) ∘ₗ comul
  refine ⟨ξ, ?_⟩
  have hcomm : ∀ (a : H) (z : H ⊗[k] H),
      tensorLeg12 k ((1 : H) ⊗ₜ[k] a) * tensorLeg13 k z =
        tensorLeg13 k z * tensorLeg12 k (1 ⊗ₜ a) ∧
      tensorLeg12 k (a ⊗ₜ[k] (1 : H)) * tensorLeg23 k z =
        tensorLeg23 k z * tensorLeg12 k (a ⊗ₜ 1) := fun a z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [tensorLeg12, tensorLeg13, tensorLeg23]
    | add p q hp hq => simp [mul_add, add_mul, hp.1, hp.2, hq.1, hq.2]
  have hev : ev (tensorLeg13 k (monodromy R) * tensorLeg23 k (monodromy R)) =
      drinfeldMap R φ * drinfeldMap R ψ := by
    show _ = TensorProduct.lid k H (φ.rTensor H (monodromy R)) *
      TensorProduct.lid k H (ψ.rTensor H (monodromy R))
    generalize monodromy R = z
    suffices h : ∀ z' : H ⊗[k] H, ev (tensorLeg13 k z * tensorLeg23 k z') =
        TensorProduct.lid k H (φ.rTensor H z) * TensorProduct.lid k H (ψ.rTensor H z') from h z
    intro z'
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction z' using TensorProduct.induction_on with
      | zero => simp
      | tmul a' b' => simp [ev, c, tensorLeg13, tensorLeg23, smul_smul, mul_comm]
      | add p q hp hq => simp only [mul_add, map_add, hp, hq]
    | add p q hp hq => simp only [add_mul, map_add, hp, hq]
  have hΔ : ∀ A B z : H ⊗[k] H,
      ev (tensorLeg12 k A * TensorProduct.assoc k H H H
          ((comul (R := k) (A := H)).rTensor H z) * tensorLeg12 k B) =
        TensorProduct.lid k H
          ((c ∘ₗ LinearMap.mulRight k B ∘ₗ LinearMap.mulLeft k A ∘ₗ comul).rTensor H z) :=
    fun A B z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, TensorProduct.lid_tmul,
        LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
      generalize comul (R := k) a = D
      have hleg : ∀ E : H ⊗[k] H, tensorLeg12 k E * TensorProduct.assoc k H H H (D ⊗ₜ[k] b) =
          TensorProduct.assoc k H H H ((E * D) ⊗ₜ[k] b) := fun E => by
        induction E using TensorProduct.induction_on with
        | zero => simp
        | tmul p q =>
          induction D using TensorProduct.induction_on with
          | zero => simp
          | tmul p' q' => simp [tensorLeg12]
          | add u u' hu hu' => simp only [mul_add, map_add, TensorProduct.add_tmul, hu, hu']
        | add u u' hu hu' => simp only [add_mul, map_add, TensorProduct.add_tmul, hu, hu']
      rw [hleg]
      generalize A * D = G
      have hr : TensorProduct.assoc k H H H (G ⊗ₜ[k] b) * tensorLeg12 k B =
          TensorProduct.assoc k H H H ((G * B) ⊗ₜ[k] b) := by
        induction B using TensorProduct.induction_on with
        | zero => simp
        | tmul p q =>
          induction G using TensorProduct.induction_on with
          | zero => simp
          | tmul p' q' => simp [tensorLeg12]
          | add u u' hu hu' => simp only [add_mul, map_add, TensorProduct.add_tmul, hu, hu']
        | add u u' hu hu' => simp only [mul_add, map_add, TensorProduct.add_tmul, hu, hu']
      rw [hr]
      simp [ev]
    | add p q hp hq => simp only [mul_add, add_mul, map_add, hp, hq]
  calc drinfeldMap R ξ
      = ∑ j ∈ s, TensorProduct.lid k H ((c ∘ₗ LinearMap.mulRight k (j.1 ⊗ₜ[k] 1) ∘ₗ
          LinearMap.mulLeft k (((1 : H) ⊗ₜ[k] antipode k j.2) * R) ∘ₗ comul).rTensor H
            (monodromy R)) := by
        simp only [ξ, map_sum]
        rfl
    _ = ev (∑ j ∈ s, tensorLeg12 k ((1 : H) ⊗ₜ[k] antipode k j.2) *
          (tensorLeg13 k (monodromy R) * tensorLeg12 k R * tensorLeg23 k (monodromy R)) *
            tensorLeg12 k (j.1 ⊗ₜ[k] 1)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hΔ, map_mul (tensorLeg12 k), hR.tensorLeg13_monodromy_mul]
        simp only [mul_assoc]
    _ = ev (tensorLeg13 k (monodromy R) * (∑ j ∈ s, tensorLeg12 k
          (((1 : H) ⊗ₜ[k] antipode k j.2) * R * (j.1 ⊗ₜ[k] 1))) *
            tensorLeg23 k (monodromy R)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine congrArg ev (Finset.sum_congr rfl fun j _ => ?_)
        simp only [map_mul, mul_assoc]
        rw [← (hcomm j.1 (monodromy R)).2, ← mul_assoc,
          (hcomm (antipode k j.2) (monodromy R)).1]
        simp only [mul_assoc]
    _ = drinfeldMap R φ * drinfeldMap R ψ := by
        rw [← map_sum, show ∑ j ∈ s, ((1 : H) ⊗ₜ[k] antipode k j.2) * R * (j.1 ⊗ₜ[k] 1) = 1 from ?_,
          map_one, mul_one, hev]
        conv_rhs => rw [← hR.sum_mul_tmul_antipode_mul hs, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hs]
        simp [Finset.mul_sum, Finset.sum_mul]

end IsUniversalRMatrix

end Canon

end
