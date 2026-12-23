import Canon.Other.Proofs.Algebra.CompletedQuasiHopf

/-!
# Continuous extensions of linear maps

A linear map of series that commutes with multiplication by `ℏ` is the continuous extension of
its restriction to the constants, and so is determined by it.

## Main definitions

* `Canon.HAdic.mapCoeff`: a linear map applied to every coefficient.

## Main statements

* `Canon.HAdic.extendLinear_eq`, `Canon.HAdic.contract_eq`
-/

open scoped TensorProduct

noncomputable section

namespace Canon.HAdic

open PowerSeries

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- A linear map applied to every coefficient. -/
def mapCoeff (L : A →ₗ[k] B) : PowerSeries A →ₗ[k] PowerSeries B where
  toFun u := PowerSeries.mk fun N ↦ L (coeff N u)
  map_add' u w := by ext N; simp
  map_smul' r u := by ext N; simp

@[simp]
theorem coeff_mapCoeff (L : A →ₗ[k] B) (u : PowerSeries A) (N : ℕ) :
    coeff N (mapCoeff L u) = L (coeff N u) :=
  coeff_mk N fun N ↦ L (coeff N u)

theorem mapCoeff_C (L : A →ₗ[k] B) (a : A) : mapCoeff L (C a) = C (L a) := by
  ext N
  rcases N with _ | N <;> simp

theorem mapCoeff_X_mul (L : A →ₗ[k] B) (u : PowerSeries A) :
    mapCoeff L (X * u) = X * mapCoeff L u := by
  ext N
  rcases N with _ | N <;> simp

/-- A linear map of series commuting with `ℏ` is the extension of its values on constants. -/
theorem extendLinear_eq (L : A →ₗ[k] PowerSeries B) (G : PowerSeries A →ₗ[k] PowerSeries B)
    (hX : ∀ u, G (X * u) = X * G u) (hC : ∀ a, G (C a) = L a) (u : PowerSeries A) :
    extendLinear L u = G u := by
  ext N
  induction N generalizing u with
  | zero =>
    have e : u = X * (PowerSeries.mk fun p ↦ coeff (p + 1) u) + C (constantCoeff u) :=
      eq_X_mul_shift_add_const u
    conv_rhs => rw [e, map_add, hX, hC, map_add, coeff_zero_X_mul, zero_add]
    simp [extendLinear]
  | succ N ih =>
    have e : u = X * (PowerSeries.mk fun p ↦ coeff (p + 1) u) + C (constantCoeff u) :=
      eq_X_mul_shift_add_const u
    conv_rhs => rw [e, map_add, hX, hC, map_add, coeff_succ_X_mul, ← ih]
    simp only [extendLinear, coeff_mk]
    rw [Finset.Nat.sum_antidiagonal_succ, coeff_zero_eq_constantCoeff_apply, add_comm]

/-- A linear map of series commuting with `ℏ` with the right values on pure tensors is the
contraction. -/
theorem contract_eq {n : ℕ} (f : Fin n → A →ₗ[k] PowerSeries A)
    (G : PowerSeries (⨂[k] _ : Fin n, A) →ₗ[k] PowerSeries A) (hX : ∀ u, G (X * u) = X * G u)
    (hC : ∀ a, G (C (PiTensorProduct.tprod k a)) = (List.ofFn fun i ↦ f i (a i)).prod)
    (u : PowerSeries (⨂[k] _ : Fin n, A)) : contract f u = G u :=
  extendLinear_eq _ G hX (fun z ↦ LinearMap.congr_fun
    (PiTensorProduct.ext (φ₁ := G ∘ₗ (constSeries k _).toLinearMap)
      (φ₂ := PiTensorProduct.lift
        ((MultilinearMap.mkPiAlgebraFin k n (PowerSeries A)).compLinearMap f))
      (MultilinearMap.ext fun a ↦ by simpa [constSeries] using hC a)) z) u

end Canon.HAdic

end
