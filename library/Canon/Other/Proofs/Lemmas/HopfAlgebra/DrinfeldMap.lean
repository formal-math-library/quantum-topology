import Canon.Other.Proofs.HopfAlgebra.AdInvariant
import Canon.Other.Proofs.HopfAlgebra.Factorizable
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Quasitriangular

/-!
# Properties of the Drinfeld map

The counit goes to `1`, the two contractions of the monodromy are transposes of each other, and the
contraction with an ad-invariant functional in the second leg is central.
-/

open scoped TensorProduct
open Coalgebra HopfAlgebra

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H}

/-- The Drinfeld map sends the counit to the unit. -/
theorem drinfeldMap_counit (hR : IsUniversalRMatrix R) :
    drinfeldMap R (counit (R := k) (A := H)) = 1 := by
  let Φ : H ⊗[k] H →ₐ[k] H := (Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H))
  show Φ (monodromy R) = 1
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  have h₁ : Φ R = 1 := by
    conv_rhs => rw [← hR.sum_counit_smul_snd hs]
    simp [Φ, hs]
  have h₂ : Φ (tensorFlip k R) = 1 := by
    conv_rhs => rw [← hR.sum_counit_smul_fst hs]
    simp [Φ, hs, tensorFlip]
  rw [monodromy, map_mul, h₁, h₂, one_mul]

/-- The two contractions of the monodromy are transposes of each other. -/
theorem apply_drinfeldMap (f g : Module.Dual k H) :
    g (drinfeldMap R f) = f (TensorProduct.rid k H (g.lTensor H (monodromy R))) := by
  show g (TensorProduct.lid k H (f.rTensor H (monodromy R))) = _
  generalize monodromy R = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add z w hz hw => simp [hz, hw]

/-- The monodromy contracted in its second leg with an ad-invariant functional is central. -/
theorem commute_rid_lTensor_monodromy (hR : IsUniversalRMatrix R) {χ : H →ₗ[k] k}
    (hχ : IsAdInvariant χ) (h : H) :
    Commute h (TensorProduct.rid k H (χ.lTensor H (monodromy R))) := by
  set Q := monodromy R
  let e : H ⊗[k] H →ₗ[k] H := (TensorProduct.rid k H).toLinearMap ∘ₗ χ.lTensor H
  show h * e Q = e Q * h
  have hQ : ∀ x : H, Q * comul x = comul x * Q := fun x => by
    have h2 := congrArg (tensorFlip k) (hR.flip_comul_mul x)
    rw [map_mul, map_mul, show tensorFlip k (tensorFlip k (comul x)) = comul x from
      (TensorProduct.comm k H H).symm_apply_apply _] at h2
    simp only [Q, monodromy]
    rw [mul_assoc, ← hR.flip_comul_mul x, ← mul_assoc, ← h2, mul_assoc]
  have heL : ∀ (x : H) V, e ((x ⊗ₜ[k] (1 : H)) * V) = x * e V := fun x V => by
    induction V using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [e]
    | add V W hV hW => simp [mul_add, hV, hW]
  have heR : ∀ (x : H) V, e (V * (x ⊗ₜ[k] (1 : H))) = e V * x := fun x V => by
    induction V using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [e]
    | add V W hV hW => simp [add_mul, hV, hW]
  let incl : H →ₗ[k] H ⊗[k] H := TensorProduct.mk k H H 1
  let M : H ⊗[k] H →ₗ[k] H ⊗[k] H := LinearMap.mul' k (H ⊗[k] H) ∘ₗ
    TensorProduct.map (LinearMap.mulRight k Q ∘ₗ incl) (incl ∘ₗ antipode k)
  let K : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
    TensorProduct.lift ((LinearMap.mul k H).compl₂ (e ∘ₗ M))
  have hM : ∀ y : H, e (M (comul y)) = counit (R := k) y • e Q := fun y => by
    suffices hB : ∀ V : H ⊗[k] H, e ((LinearMap.mul' k (H ⊗[k] H) ∘ₗ
        TensorProduct.map (LinearMap.mulRight k V ∘ₗ incl) (incl ∘ₗ antipode k)) (comul y)) =
        counit (R := k) y • e V from hB Q
    intro V
    induction V using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have hb : χ (adjointValue (k := k) y b) = counit (R := k) y * χ b := hχ y b
      calc _ = χ (adjointValue (k := k) y b) • a := by
            unfold adjointValue
            generalize comul (R := k) y = W
            induction W using TensorProduct.induction_on with
            | zero => simp
            | tmul p q => simp [e, incl, mul_assoc]
            | add W X hW hX =>
              simp only [LinearMap.comp_apply] at hW hX
              simp [add_smul, hW, hX]
        _ = _ := by simp [hb, e, smul_smul]
    | add V W hV hW =>
      rw [map_add, smul_add, ← hV, ← hW, ← map_add]
      congr 1
      simp only [LinearMap.comp_apply]
      rw [← map_add]
      congr 1
      generalize comul (R := k) y = X
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp [mul_add, TensorProduct.add_tmul]
      | add X Y hX hY => simp only [map_add, hX, hY]; abel
  let J : H ⊗[k] H →ₗ[k] H ⊗[k] H := LinearMap.mul' k (H ⊗[k] H) ∘ₗ
    TensorProduct.map (comul (R := k) (A := H)) (incl ∘ₗ antipode k)
  let G : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    (LinearMap.mul' k H ∘ₗ (antipode k).lTensor H).lTensor H
  have hJG : ∀ z : H ⊗[k] H,
      J z = G (TensorProduct.assoc k H H H ((comul (R := k) (A := H)).rTensor H z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [J, G, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
        LinearMap.rTensor_tmul]
      generalize comul (R := k) x = W
      induction W using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp [incl]
      | add W X hW hX => simp [add_mul, TensorProduct.add_tmul, hW, hX]
    | add z w hz hw => simp [hz, hw]
  have hJ : J (comul h) = h ⊗ₜ[k] 1 := by
    rw [hJG, Coalgebra.coassoc_apply]
    show ((LinearMap.mul' k H ∘ₗ (antipode k).lTensor H).lTensor H)
      ((comul (R := k) (A := H)).lTensor H (comul h)) = _
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.comp_assoc,
      mul_antipode_lTensor_comul, LinearMap.lTensor_comp, LinearMap.comp_apply,
      lTensor_counit_comul]
    simp
  have hK : ∀ z : H ⊗[k] H,
      K (TensorProduct.assoc k H H H ((comul (R := k) (A := H)).rTensor H z)) = e (Q * J z) :=
    fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [J, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
        LinearMap.rTensor_tmul, ← mul_assoc Q, hQ]
      generalize comul (R := k) x = W
      induction W using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        simp only [K, M, incl, TensorProduct.assoc_tmul, TensorProduct.lift.tmul,
          LinearMap.compl₂_apply, LinearMap.mul_apply', LinearMap.comp_apply,
          TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mulRight_apply,
          TensorProduct.mk_apply]
        rw [← heL]
        simp [← mul_assoc]
      | add W X hW hX => simp [add_mul, TensorProduct.add_tmul, hW, hX]
    | add z w hz hw => simp [mul_add, hz, hw]
  rw [← heR, ← hJ, ← hK, Coalgebra.coassoc_apply]
  conv_lhs => rw [← show TensorProduct.rid k H ((counit (R := k) (A := H)).lTensor H (comul h)) = h
    by simp]
  generalize comul (R := k) h = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [K, hM]
  | add z w hz hw => simp [add_mul, hz, hw]

end Canon
