/-
The tensor product of two representations of `U_h(sl₂)`.
-/
import Canon.Lemmas.RepresentationRing.Weights
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tensor products of representations of `U_h(sl₂)`

Let `e`, `f`, `h` and `e'`, `f'`, `h'` be operators on free modules `V` and `W` of finite rank over
`ℚ⟦X⟧` that satisfy the relations of the generators of `U_h(sl₂)`.  Then so do the operators
`e ⊗ 1 + K ⊗ e'`, `f ⊗ K'⁻¹ + 1 ⊗ f'` and `h ⊗ 1 + 1 ⊗ h'` on `V ⊗ W`, where `K = exp (X h / 2)` and
`K' = exp (X h' / 2)`.

## Main results

* `ComparisonTheorems.RepresentationRing.isTriple_tensor`: the relations on the tensor product.
-/

open PowerSeries TensorProduct QuantumSl2 QuantumSl2.CartanSeries QuantumSl2.StructureMaps
  SharedLemmasB.HadicSlTwo

noncomputable section

namespace ComparisonTheorems.RepresentationRing

section Algebra

variable {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) B]
  {e₁ f₁ h₁ e₂ f₂ h₂ : B}

/-- The commutator of the coproduct of `E` with the coproduct of `H`. -/
theorem coproduct_h_e (he : h₁ * e₁ = e₁ * h₁ + (C 2 : ℚ⟦X⟧) • e₁)
    (he' : h₂ * e₂ = e₂ * h₂ + (C 2 : ℚ⟦X⟧) • e₂) (c1 : Commute h₂ e₁) (c2 : Commute h₁ e₂)
    (c3 : Commute h₂ h₁) :
    (h₁ + h₂) * (e₁ + expElt (1 / 2) h₁ * e₂) =
      (e₁ + expElt (1 / 2) h₁ * e₂) * (h₁ + h₂) + (C 2 : ℚ⟦X⟧) • (e₁ + expElt (1 / 2) h₁ * e₂) := by
  have k1 : h₁ * expElt (1 / 2) h₁ = expElt (1 / 2) h₁ * h₁ := commute_expElt (Commute.refl h₁) _
  have k2 : h₂ * expElt (1 / 2) h₁ = expElt (1 / 2) h₁ * h₂ := commute_expElt c3 _
  have e1 : h₁ * (expElt (1 / 2) h₁ * e₂) = expElt (1 / 2) h₁ * e₂ * h₁ := by
    rw [← mul_assoc, k1, mul_assoc, c2.eq, mul_assoc]
  have e2 : h₂ * (expElt (1 / 2) h₁ * e₂) =
      expElt (1 / 2) h₁ * e₂ * h₂ + (C 2 : ℚ⟦X⟧) • (expElt (1 / 2) h₁ * e₂) := by
    rw [← mul_assoc, k2, mul_assoc, he', mul_add, mul_smul_comm, mul_assoc]
  rw [add_mul, mul_add, mul_add, he, c1.eq, e1, e2, add_mul, mul_add, mul_add, smul_add]
  abel

/-- The commutator of the coproduct of `F` with the coproduct of `H`. -/
theorem coproduct_h_f (hf : h₁ * f₁ = f₁ * h₁ + (C (-2) : ℚ⟦X⟧) • f₁)
    (hf' : h₂ * f₂ = f₂ * h₂ + (C (-2) : ℚ⟦X⟧) • f₂) (c1 : Commute h₂ f₁) (c2 : Commute h₁ f₂)
    (c3 : Commute h₁ h₂) :
    (h₁ + h₂) * (f₁ * expElt (-1 / 2) h₂ + f₂) =
      (f₁ * expElt (-1 / 2) h₂ + f₂) * (h₁ + h₂) +
        (C (-2) : ℚ⟦X⟧) • (f₁ * expElt (-1 / 2) h₂ + f₂) := by
  have k1 : h₁ * expElt (-1 / 2) h₂ = expElt (-1 / 2) h₂ * h₁ := commute_expElt c3 _
  have k2 : h₂ * expElt (-1 / 2) h₂ = expElt (-1 / 2) h₂ * h₂ := commute_expElt (Commute.refl h₂) _
  have e1 : h₁ * (f₁ * expElt (-1 / 2) h₂) =
      f₁ * expElt (-1 / 2) h₂ * h₁ + (C (-2) : ℚ⟦X⟧) • (f₁ * expElt (-1 / 2) h₂) := by
    rw [← mul_assoc, hf, add_mul, mul_assoc, k1, smul_mul_assoc, mul_assoc]
  have e2 : h₂ * (f₁ * expElt (-1 / 2) h₂) = f₁ * expElt (-1 / 2) h₂ * h₂ := by
    rw [← mul_assoc, c1.eq, mul_assoc, k2, mul_assoc]
  rw [add_mul, mul_add, mul_add, e1, e2, c2.eq, hf', add_mul, mul_add, mul_add, smul_add]
  abel

/-- The commutator of the coproducts of `E` and `F`. -/
theorem coproduct_e_f (he' : h₂ * e₂ = e₂ * h₂ + (C 2 : ℚ⟦X⟧) • e₂)
    (hf : h₁ * f₁ = f₁ * h₁ + (C (-2) : ℚ⟦X⟧) • f₁)
    (hef : e₁ * f₁ = f₁ * e₁ + cartanScale • sinhQuot h₁)
    (hef' : e₂ * f₂ = f₂ * e₂ + cartanScale • sinhQuot h₂) (c1 : Commute e₁ h₂) (c2 : Commute e₁ f₂)
    (c3 : Commute h₁ f₂) (c4 : Commute h₁ h₂) (c5 : Commute e₂ f₁) :
    (e₁ + expElt (1 / 2) h₁ * e₂) * (f₁ * expElt (-1 / 2) h₂ + f₂) =
      (f₁ * expElt (-1 / 2) h₂ + f₂) * (e₁ + expElt (1 / 2) h₁ * e₂) +
        cartanScale • sinhQuot (h₁ + h₂) := by
  have k1 := expElt_mul_eq_smul hf (1 / 2)
  have k2 := expElt_mul_eq_smul he' (-1 / 2)
  have k3 : Commute (expElt (1 / 2) h₁) (expElt (-1 / 2) h₂) :=
    commute_expElt (commute_expElt c4.symm _).symm _
  have k4 : Commute (expElt (1 / 2) h₁) f₂ := (commute_expElt c3.symm _).symm
  have k5 : Commute e₁ (expElt (-1 / 2) h₂) := commute_expElt c1 _
  rw [sinhQuot_add c4]
  set K := expElt (1 / 2) h₁
  set L := expElt (-1 / 2) h₂
  have e1 : e₁ * (f₁ * L) = f₁ * L * e₁ + cartanScale • (sinhQuot h₁ * L) := by
    rw [← mul_assoc, hef, add_mul, mul_assoc, k5.eq, smul_mul_assoc, mul_assoc]
  have e2 : K * e₂ * (f₁ * L) = f₁ * L * (K * e₂) := by
    have e3 : K * e₂ * (f₁ * L) = K * f₁ * (e₂ * L) := by
      rw [mul_assoc, ← mul_assoc e₂, c5.eq, mul_assoc f₁, ← mul_assoc K]
    rw [e3, k1, mul_assoc f₁ L, ← mul_assoc L, ← k3.eq, mul_assoc K, k2, smul_mul_assoc,
      mul_smul_comm, mul_smul_comm, mul_assoc f₁]
    norm_num
  have e3 : K * e₂ * f₂ = f₂ * (K * e₂) + cartanScale • (K * sinhQuot h₂) := by
    rw [mul_assoc, hef', mul_add, ← mul_assoc, k4.eq, mul_assoc, mul_smul_comm]
  rw [add_mul, mul_add, mul_add, e1, e2, e3, c2.eq, add_mul, mul_add, mul_add, smul_add]
  abel

end Algebra

variable {V W : Type*} [AddCommGroup V] [Module ℚ⟦X⟧ V] [Module.Free ℚ⟦X⟧ V] [Module.Finite ℚ⟦X⟧ V]
  [AddCommGroup W] [Module ℚ⟦X⟧ W] [Module.Free ℚ⟦X⟧ W] [Module.Finite ℚ⟦X⟧ W]
  {e f h : Module.End ℚ⟦X⟧ V} {e' f' h' : Module.End ℚ⟦X⟧ W}

/-- **The tensor product of two representations** is a representation through the coproduct
`H ↦ H ⊗ 1 + 1 ⊗ H`, `E ↦ E ⊗ 1 + K ⊗ E`, `F ↦ F ⊗ K⁻¹ + 1 ⊗ F`. -/
theorem isTriple_tensor (t : IsTriple e f h) (t' : IsTriple e' f' h') :
    IsTriple (e.rTensor W + (expElt (1 / 2) h).rTensor W * e'.lTensor V)
      (f.rTensor W * (expElt (-1 / 2) h').lTensor V + f'.lTensor V)
      (h.rTensor W + h'.lTensor V) := by
  let A := Module.End.rTensorAlgHom ℚ⟦X⟧ V W
  let B := Module.End.lTensorAlgHom ℚ⟦X⟧ W V
  have hc : ∀ x y, Commute (A x) (B y) := fun x y =>
    (LinearMap.rTensor_comp_lTensor V x y).trans (LinearMap.lTensor_comp_rTensor V x y).symm
  have h1 : ∀ c : ℚ⟦X⟧, ∀ x, A (h * x) = A (x * h + c • x) → A h * A x = A x * A h + c • A x :=
    fun c x hx => by rwa [map_mul, map_add, map_mul, map_smul] at hx
  have h2 : ∀ c : ℚ⟦X⟧, ∀ x, B (h' * x) = B (x * h' + c • x) → B h' * B x = B x * B h' + c • B x :=
    fun c x hx => by rwa [map_mul, map_add, map_mul, map_smul] at hx
  have he := h1 _ _ (congrArg A t.h_mul_e)
  have hf := h1 _ _ (congrArg A t.h_mul_f)
  have he' := h2 _ _ (congrArg B t'.h_mul_e)
  have hf' := h2 _ _ (congrArg B t'.h_mul_f)
  have hef : A e * A f = A f * A e + cartanScale • sinhQuot (A h) := by
    rw [← map_sinhQuot, ← map_mul, t.e_mul_f, map_add, map_mul, map_smul]
  have hef' : B e' * B f' = B f' * B e' + cartanScale • sinhQuot (B h') := by
    rw [← map_sinhQuot, ← map_mul, t'.e_mul_f, map_add, map_mul, map_smul]
  have hK : (expElt (1 / 2) h).rTensor W = expElt (1 / 2) (A h) := map_expElt A _ _
  have hL : (expElt (-1 / 2) h').lTensor V = expElt (-1 / 2) (B h') := map_expElt B _ _
  rw [hK, hL]
  exact ⟨coproduct_h_e he he' (hc e h').symm (hc h e') (hc h h').symm,
    coproduct_h_f hf hf' (hc f h').symm (hc h f') (hc h h'),
    coproduct_e_f he' hf hef hef' (hc e h') (hc e f') (hc h f') (hc h h') (hc f e').symm⟩

end ComparisonTheorems.RepresentationRing

end
