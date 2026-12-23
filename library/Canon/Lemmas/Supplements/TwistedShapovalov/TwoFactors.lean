/-
The inverse of the quasi-R-matrix on two factors.
-/
import Canon.Lemmas.FurtherNotions.TensorBar.TwoFactors

/-!
# The inverse of the quasi-R-matrix at `F v ⊗ v` and `v ⊗ F v`

Let `v` be the highest weight vector of the module `V(1)` of `𝔰𝔩₂`, and let `a = F v ⊗ v` and
`b = v ⊗ F v`.  The inverse of the quasi-R-matrix `Θ` has the values `Θ⁻¹ a = a` and
`Θ⁻¹ b = b + (q - q⁻¹) a`.

## Main results

* `inverse_quasiR_eq`: `Θ⁻¹ x = y` when `Θ y = x`.
* `two_sl2_inverse`: the factor-wise q-Shapovalov form at `a`, `b` and their images under `Θ⁻¹`.
-/

open scoped TensorProduct

namespace Supplements.TwistedShapovalov

open FurtherNotions.TensorBar QuantumGroup QuantumGroup.IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)

/-- `Θ⁻¹ x = y` when `Θ y = x`. -/
theorem inverse_quasiR_eq {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))
    {x y : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)} (h : quasiR W lam hlam y = x) :
    Ring.inverse (quasiR W lam hlam) x = y := by
  have hR : IsUnit (quasiR W lam hlam) := isUnit_quasiR C fun m => labels W (lam m)
  rw [← h]
  exact LinearMap.congr_fun (Ring.inverse_mul_cancel _ hR) y

/-- The values of the factor-wise q-Shapovalov form at `a = F v ⊗ v` and `b = v ⊗ F v` for `𝔰𝔩₂` and
`V(1) ⊗ V(1)`, with the inverse of the quasi-R-matrix in the second variable: `⟨a, Θ⁻¹ b⟩ = q - q⁻¹`
is the entry of the Gram matrix off the diagonal that is not zero; with it in the first variable
this entry is `⟨Θ⁻¹ b, a⟩ = -(q - q⁻¹)`. -/
theorem two_sl2_inverse (h1 : WeightLattice.sl2.IsDominant (1 : ℤ))
    {a b : ⨂[RatFunc ℚ] _ : Fin 2, IntegrableModule WeightLattice.sl2 1 h1}
    (ha : a = ⨂ₜ[RatFunc ℚ] m, Function.update (fun _ => vector WeightLattice.sl2 1 h1) 0
      (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        WeightLattice.sl2.torusDatum 0 • vector WeightLattice.sl2 1 h1) m)
    (hb : b = ⨂ₜ[RatFunc ℚ] m, Function.update (fun _ => vector WeightLattice.sl2 1 h1) 1
      (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        WeightLattice.sl2.torusDatum 0 • vector WeightLattice.sl2 1 h1) m) :
    let B := piTensorShapovalov WeightLattice.sl2 (fun _ => 1) fun _ => h1
    let R := Ring.inverse (quasiR WeightLattice.sl2 (fun _ => 1) fun _ => h1)
    (B a (R a) = 1 ∧ B a (R b) = RatFunc.X - RatFunc.X⁻¹ ∧ B b (R a) = 0 ∧ B b (R b) = 1) ∧
      B (R b) a = -(RatFunc.X - RatFunc.X⁻¹) := by
  obtain ⟨⟨haa, hab, hba, hbb⟩, hRa, hRb⟩ := two_sl2 h1 ha hb
  have hRa' := inverse_quasiR_eq WeightLattice.sl2 _ _ hRa
  have hRb' : Ring.inverse (quasiR WeightLattice.sl2 (fun _ => 1) fun _ => h1) b =
      b + ((RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹) • a :=
    inverse_quasiR_eq WeightLattice.sl2 _ _ (by rw [map_add, map_smul, hRa, hRb, sub_add_cancel])
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hRa', haa]
  · rw [hRb', map_add, map_smul, hab, haa, smul_eq_mul, mul_one, zero_add]
  · rw [hRa', hba]
  · rw [hRb', map_add, map_smul, hba, hbb, smul_zero, add_zero]
  · rw [hRb', map_add, LinearMap.map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, haa, hba,
      map_sub, map_inv₀, ratFuncBar_X, inv_inv, smul_eq_mul, mul_one, zero_add, neg_sub]

end Supplements.TwistedShapovalov
