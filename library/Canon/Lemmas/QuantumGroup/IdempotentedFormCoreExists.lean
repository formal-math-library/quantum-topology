/-
The form of the idempotented quantum group through `f ⊗ f` satisfies the adjunctions.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedTensorForm
import Canon.Lemmas.QuantumGroup.IdempotentedFormCore

/-!
# The adjunctions of the form of `U̇` through `f ⊗ f`

For a Cartan datum with simple roots `α i` and simple coroots `h i` such that
`⟨h_i, α_j⟩ = a_ij`, the pull-back `Udot.lusztigForm` of the product form of `f ⊗ f` along
`u ↦ u (1 ⊗ 1)` satisfies the two adjunctions and the normalisation of `Udot.IsLusztigFormCore`
(Lusztig, *Introduction to quantum groups*, Theorem 26.1.2).

## Main results

* `QuantumGroup.Udot.isLusztigFormCore_lusztigForm`: the form satisfies
  `Udot.IsLusztigFormCore`.
* `QuantumGroup.Udot.lusztigForm_EF`, `QuantumGroup.Udot.lusztigForm_FE`: the square lengths of
  `E_i F_i 1_lam` and `F_i E_i 1_lam`.
* `QuantumGroup.Udot.lusztigForm_EF_one`, `QuantumGroup.Udot.lusztigForm_FE_one`: their products
  with `1_lam`.
* `QuantumGroup.Udot.lusztigForm_wordClass_neg`: the form on the products of the `F_i`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Udot

open TensorRep UdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The product of the element of a letter `s` with `x` is the letter acting on `x`. -/
theorem coe_comp_wordClass_singleton (lam mu mu' : X) (s : ℤˣ × I) (hs : mu + wt α [s] = mu')
    (x : Hom C α h lam mu) :
    (comp C α h (RatFunc ℚ) indeterminate lam mu mu' (wordClass C α h mu mu' [s] hs) x).1 =
      FreeAlgebra.ι (RatFunc ℚ) s • x.1 := by
  change word (RatFunc ℚ) [s] • x.1 = _
  rw [word_cons, word_nil, mul_one]

/-- The form `lusztigForm` satisfies the adjunction and normalisation conditions
`IsLusztigFormCore`. -/
theorem isLusztigFormCore_lusztigForm (hα : ∀ i j, h i (α j) = C.cartan i j) :
    IsLusztigFormCore C α h (lusztigForm C α h hα) where
  adjoint_E i lam mu mu' hE hF x y := by
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have h1 : toTensor C α h hα lam (comp C α h (RatFunc ℚ) indeterminate lam mu mu'
        (wordClass C α h mu mu' [(1, i)] hE) x).1 =
        eOp C h lam i (toTensor C α h hα lam x.1) :=
      (congrArg (toTensor C α h hα lam)
        (coe_comp_wordClass_singleton C α h lam mu mu' (1, i) hE x)).trans
        ((toTensor_smul C α h hα lam _ _).trans (by rw [rep_ι_one]))
    have h2 : toTensor C α h hα lam (comp C α h (RatFunc ℚ) indeterminate lam mu' mu
        (wordClass C α h mu' mu [(-1, i)] hF) y).1 =
        fOp C h lam i (toTensor C α h hα lam y.1) :=
      (congrArg (toTensor C α h hα lam)
        (coe_comp_wordClass_singleton C α h lam mu' mu (-1, i) hF y)).trans
        ((toTensor_smul C α h hα lam _ _).trans (by rw [rep_ι_neg_one]))
    change tensorForm C (toTensor C α h hα lam (comp C α h (RatFunc ℚ) indeterminate lam mu mu'
        (wordClass C α h mu mu' [(1, i)] hE) x).1) (toTensor C α h hα lam y.1) =
      _ * tensorForm C (toTensor C α h hα lam x.1)
        (toTensor C α h hα lam (comp C α h (RatFunc ℚ) indeterminate lam mu' mu
          (wordClass C α h mu' mu [(-1, i)] hF) y).1)
    rw [h1, h2, form_eOp, tOp_toTensor C α h hα lam mu i x.2, map_smul, LinearMap.smul_apply,
      smul_eq_mul, ← mul_assoc, ← zpow_add₀ hX]
    congr 2
    rw [map_sub]
    ring
  adjoint_F i lam mu mu' hF hE x y := by
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have h1 : toTensor C α h hα lam (comp C α h (RatFunc ℚ) indeterminate lam mu mu'
        (wordClass C α h mu mu' [(-1, i)] hF) x).1 =
        fOp C h lam i (toTensor C α h hα lam x.1) :=
      (congrArg (toTensor C α h hα lam)
        (coe_comp_wordClass_singleton C α h lam mu mu' (-1, i) hF x)).trans
        ((toTensor_smul C α h hα lam _ _).trans (by rw [rep_ι_neg_one]))
    have h2 : toTensor C α h hα lam (comp C α h (RatFunc ℚ) indeterminate lam mu' mu
        (wordClass C α h mu' mu [(1, i)] hE) y).1 =
        eOp C h lam i (toTensor C α h hα lam y.1) :=
      (congrArg (toTensor C α h hα lam)
        (coe_comp_wordClass_singleton C α h lam mu' mu (1, i) hE y)).trans
        ((toTensor_smul C α h hα lam _ _).trans (by rw [rep_ι_one]))
    change tensorForm C (toTensor C α h hα lam (comp C α h (RatFunc ℚ) indeterminate lam mu mu'
        (wordClass C α h mu mu' [(-1, i)] hF) x).1) (toTensor C α h hα lam y.1) =
      _ * tensorForm C (toTensor C α h hα lam x.1)
        (toTensor C α h hα lam (comp C α h (RatFunc ℚ) indeterminate lam mu' mu
          (wordClass C α h mu' mu [(1, i)] hE) y).1)
    rw [h1, h2, form_fOp, tInvOp_toTensor C α h hα lam mu i x.2, map_smul, LinearMap.smul_apply,
      smul_eq_mul, ← mul_assoc, ← zpow_add₀ hX]
    congr 2
    rw [map_sub]
    ring
  restrict_pos lam mu w w' hw hw' := lusztigForm_word_pos C α h hα lam mu w w' _ _

/-- The square length of `E_i F_i 1_lam`:
`(E_i F_i 1_lam, E_i F_i 1_lam) = (1 + q_i^(2 - 2 ⟨h_i, lam⟩)) / (1 - q_i²)²`. -/
theorem lusztigForm_EF (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I) (lam : X)
    (hw : lam + wt α [((1 : ℤˣ), i), ((-1 : ℤˣ), i)] = lam) :
    lusztigForm C α h hα lam lam (wordClass C α h lam lam [(1, i), (-1, i)] hw)
        (wordClass C α h lam lam [(1, i), (-1, i)] hw) =
      (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * (C.d i : ℤ) * (1 - h i lam))) *
        ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  change tensorForm C (rep C h lam (word (RatFunc ℚ) [((1 : ℤˣ), i), ((-1 : ℤˣ), i)]) (vac C))
    (rep C h lam (word (RatFunc ℚ) [((1 : ℤˣ), i), ((-1 : ℤˣ), i)]) (vac C)) = _
  rw [rep_EF_vac, tensorForm_theta_add, coeffE]
  have e : ((RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + h i lam)) *
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ * (RatFunc.X : RatFunc ℚ) ^ (C.pairing i i)) ^ 2
      = (RatFunc.X : RatFunc ℚ) ^ (2 * (C.d i : ℤ) * (1 - h i lam)) *
        ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 := by
    have e2 : (RatFunc.X : RatFunc ℚ) ^ (2 * (C.d i : ℤ) * (1 - h i lam)) =
        ((RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + h i lam)) *
          (RatFunc.X : RatFunc ℚ) ^ (C.pairing i i)) ^ 2 := by
      rw [← zpow_add₀ hX, ← zpow_natCast, ← zpow_mul, CartanDatum.pairing, C.cartan_diag]
      congr 1
      push_cast
      ring
    rw [e2]
    ring
  rw [e]
  ring

/-- The square length of `F_i E_i 1_lam`:
`(F_i E_i 1_lam, F_i E_i 1_lam) = (1 + q_i^(2 + 2 ⟨h_i, lam⟩)) / (1 - q_i²)²`. -/
theorem lusztigForm_FE (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I) (lam : X)
    (hw : lam + wt α [((-1 : ℤˣ), i), ((1 : ℤˣ), i)] = lam) :
    lusztigForm C α h hα lam lam (wordClass C α h lam lam [(-1, i), (1, i)] hw)
        (wordClass C α h lam lam [(-1, i), (1, i)] hw) =
      (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * (C.d i : ℤ) * (1 + h i lam))) *
        ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  change tensorForm C (rep C h lam (word (RatFunc ℚ) [((-1 : ℤˣ), i), ((1 : ℤˣ), i)]) (vac C))
    (rep C h lam (word (RatFunc ℚ) [((-1 : ℤˣ), i), ((1 : ℤˣ), i)]) (vac C)) = _
  rw [rep_FE_vac, tensorForm_theta_add, coeffF]
  have e : ((RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 - h i lam)) *
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ * (RatFunc.X : RatFunc ℚ) ^ (C.pairing i i)) ^ 2
      = (RatFunc.X : RatFunc ℚ) ^ (2 * (C.d i : ℤ) * (1 + h i lam)) *
        ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 := by
    have e2 : (RatFunc.X : RatFunc ℚ) ^ (2 * (C.d i : ℤ) * (1 + h i lam)) =
        ((RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 - h i lam)) *
          (RatFunc.X : RatFunc ℚ) ^ (C.pairing i i)) ^ 2 := by
      rw [← zpow_add₀ hX, ← zpow_natCast, ← zpow_mul, CartanDatum.pairing, C.cartan_diag]
      congr 1
      push_cast
      ring
    rw [e2]
    ring
  rw [e]
  ring

/-- The value `(E_i F_i 1_lam, 1_lam) = q_i^(1 - ⟨h_i, lam⟩) / (1 - q_i²)`. -/
theorem lusztigForm_EF_one (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I) (lam : X)
    (hw : lam + wt α [((1 : ℤˣ), i), ((-1 : ℤˣ), i)] = lam)
    (h0 : lam + wt α ([] : List (ℤˣ × I)) = lam) :
    lusztigForm C α h hα lam lam (wordClass C α h lam lam [(1, i), (-1, i)] hw)
        (wordClass C α h lam lam [] h0) =
      (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * (1 - h i lam)) *
        (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  change tensorForm C (rep C h lam (word (RatFunc ℚ) [((1 : ℤˣ), i), ((-1 : ℤˣ), i)]) (vac C))
    (rep C h lam (word (RatFunc ℚ) []) (vac C)) = _
  rw [rep_EF_vac, word_nil, map_one, Module.End.one_apply, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, vac, tensorForm_tmul, tensorForm_tmul,
    form_theta_one, LusztigAlgebraB.form_one_one, coeffE, mul_zero, zero_add, mul_one,
    smul_eq_mul, mul_one, mul_right_comm, ← zpow_add₀ hX, CartanDatum.pairing, C.cartan_diag]
  congr 2
  ring

/-- The value `(F_i E_i 1_lam, 1_lam) = q_i^(1 + ⟨h_i, lam⟩) / (1 - q_i²)`. -/
theorem lusztigForm_FE_one (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I) (lam : X)
    (hw : lam + wt α [((-1 : ℤˣ), i), ((1 : ℤˣ), i)] = lam)
    (h0 : lam + wt α ([] : List (ℤˣ × I)) = lam) :
    lusztigForm C α h hα lam lam (wordClass C α h lam lam [(-1, i), (1, i)] hw)
        (wordClass C α h lam lam [] h0) =
      (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * (1 + h i lam)) *
        (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  change tensorForm C (rep C h lam (word (RatFunc ℚ) [((-1 : ℤˣ), i), ((1 : ℤˣ), i)]) (vac C))
    (rep C h lam (word (RatFunc ℚ) []) (vac C)) = _
  rw [rep_FE_vac, word_nil, map_one, Module.End.one_apply, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, vac, tensorForm_tmul, tensorForm_tmul,
    form_theta_one, LusztigAlgebraB.form_one_one, coeffF, mul_zero, zero_add, mul_one,
    smul_eq_mul, mul_one, mul_right_comm, ← zpow_add₀ hX, CartanDatum.pairing, C.cartan_diag]
  congr 2
  ring

/-- The form on the products of the `F_i`: `(F_w 1_lam, F_{w'} 1_lam) = (θ_w, θ_{w'})` for words
`w`, `w'` in the indices. -/
theorem lusztigForm_wordClass_neg (hα : ∀ i j, h i (α j) = C.cartan i j) (lam mu : X)
    (w w' : List I) (hw : lam + wt α (w.map fun i => ((-1 : ℤˣ), i)) = mu)
    (hw' : lam + wt α (w'.map fun i => ((-1 : ℤˣ), i)) = mu) :
    lusztigForm C α h hα lam mu (wordClass C α h lam mu (w.map fun i => ((-1 : ℤˣ), i)) hw)
        (wordClass C α h lam mu (w'.map fun i => ((-1 : ℤˣ), i)) hw') =
      LusztigFree.form C (LusztigFree.word w) (LusztigFree.word w') :=
  lusztigForm_word_neg C α h hα lam mu w w' _ _

end Udot

end QuantumGroup
