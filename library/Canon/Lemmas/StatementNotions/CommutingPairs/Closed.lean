import Canon.Lemmas.StatementNotions.CommutingPairs.LieForms
import Mathlib.Algebra.Lie.BaseChange

/-!
# The Euler factors are closed

Let `a` and `b` commute. The differential of an Euler factor is a combination of the Euler factors
with odd coefficients. So the product of the Euler factors is closed.

## Main results

* `StatementNotions.CommutingPairs.IsDifferential.map_eulerFactor`
-/

open TensorProduct

noncomputable section

namespace StatementNotions.CommutingPairs

open TriangularBasis

variable {K L Q : Type*} [Field K] [LieRing L] [LieAlgebra K L] [CommRing Q] [Algebra K Q] {n : ℕ}

variable (K L Q n) in
/-- The bracket of forms with values in the Lie algebra. -/
abbrev bracket : Forms K Q n ⊗[K] L →ₗ[K] Forms K Q n ⊗[K] L →ₗ[K] Forms K Q n ⊗[K] L :=
  TensorProduct.map₂ (LinearMap.mul K _) (LieModule.toEnd K L L : L →ₗ[K] Module.End K L)

theorem bracket_coeff (a b : Q ⊗[K] L) : bracket K L Q n ((coeff K Q n).rTensor L a)
    ((coeff K Q n).rTensor L b) = (coeff K Q n).rTensor L ⁅a, b⁆ := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a a' h h' => simp only [map_add, LinearMap.add_apply, h, h', add_lie]
  | tmul q x =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b b' h h' => simp only [map_add, h, h', lie_add]
    | tmul r y => simp

theorem coordinate_bracket_tmul (ξ : Module.Dual K L) (ψ : L →ₗ[K] L) (b : Q ⊗[K] L)
    (u : Forms K Q n) (e : L) :
    coordinate ξ (bracket K L Q n (ψ.lTensor _ ((coeff K Q n).rTensor L b)) (u ⊗ₜ e)) =
      -(1 ⊗ₜ value (ξ ∘ₗ LieAlgebra.ad K L e ∘ₗ ψ) b * u) := by
  induction b using TensorProduct.induction_on with
  | zero => simp [value]
  | add b b' h h' =>
    simp only [map_add, LinearMap.add_apply, h, h', value, tmul_add, add_mul, neg_add]
  | tmul q x =>
    have h : ξ ⁅ψ x, e⁆ = -ξ ⁅e, ψ x⁆ := by rw [← lie_skew, map_neg]
    simp [value, h]

theorem coordinate_tmul_bracket (ξ : Module.Dual K L) (a : Q ⊗[K] L) (u : Forms K Q n) (e : L) :
    coordinate ξ (bracket K L Q n (u ⊗ₜ e) ((coeff K Q n).rTensor L a)) =
      1 ⊗ₜ value (ξ ∘ₗ LieAlgebra.ad K L e) a * u := by
  induction a using TensorProduct.induction_on with
  | zero => simp [value]
  | add a a' h h' => simp only [map_add, h, h', value, tmul_add, add_mul]
  | tmul q x =>
    have h : u * 1 ⊗ₜ q = 1 ⊗ₜ q * u := by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u v h h' => rw [add_mul, mul_add, h, h']
      | tmul v r => simp [mul_comm]
    simp [value, h]

theorem IsDifferential.twist_bracket {T : TriangularBasis K L n} {d : Fin n → Derivation K Q Q}
    {a b : Q ⊗[K] L} {D : Forms K Q n →ₗ[K] Forms K Q n} (hD : IsDifferential T d a b D)
    (X Y : Forms K Q n ⊗[K] L) : T.twist D (bracket K L Q n X Y) =
      bracket K L Q n (T.twist D X) Y +
        bracket K L Q n ((parity K Q n).toLinearMap.rTensor L X) (T.twist D Y) :=
  twist_map₂ hD.map_mul (oddVar_mul 0) (fun g x y ↦ leibniz_lie (T.f g) x y) X Y

theorem IsDifferential.map_eulerFactor [CharZero K] {T : TriangularBasis K L n}
    {d : Fin n → Derivation K Q Q} {a b : Q ⊗[K] L} {D : Forms K Q n →ₗ[K] Forms K Q n}
    (hD : IsDifferential T d a b D)
    (ha : ∀ i, (d i : Q →ₗ[K] Q).rTensor L a + (LieAlgebra.ad K L (T.f i)).lTensor Q a = 0)
    (hb : ∀ i, (d i : Q →ₗ[K] Q).rTensor L b + (LieAlgebra.ad K L (T.f i)).lTensor Q b = 0)
    (hab : ⁅a, b⁆ = 0) (i : Fin n) :
    D (T.eulerFactor a b i) =
      -∑ g, ∑ j, T.ξ i ⁅T.f g, T.e j⁆ • (oddVar K Q 0 g * T.eulerFactor a b j) := by
  let a₀ := (coeff K Q n).rTensor L a
  let Z := bracket K L Q n (T.borelPart D 1 b) (T.koszul Q 2) + bracket K L Q n (T.koszul Q 1) a₀
  have h₁ (i : Fin n) : coordinate (T.ξ i) (T.twist D Z) = 0 := by
    have e₂ : T.twist D (T.koszul Q 2) = a₀ - T.borelPart D 2 a := (sub_sub_cancel _ _).symm
    have e₁ : T.twist D (T.koszul Q 1) = (coeff K Q n).rTensor L b - T.borelPart D 1 b :=
      (sub_sub_cancel _ _).symm
    have hZ : T.twist D Z = -bracket K L Q n (T.borelPart D 1 b) (T.borelPart D 2 a) := by
      rw [map_add, hD.twist_bracket, hD.twist_bracket, twist_borelPart hD.map_one hD hb,
        parity_borelPart hD.map_one, twist_coeff hD ha, e₁, e₂, map_sub, map_sub,
        LinearMap.sub_apply, bracket_coeff, ← lie_skew, hab]
      simp only [neg_zero, _root_.map_zero, LinearMap.zero_apply, a₀]
      abel
    rw [hZ, map_neg, neg_eq_zero]
    exact T.map_eq_zero (coordinate_borelPart hD.map_one)
      (coordinate (T.ξ i) ∘ₗ (bracket K L Q n).flip (T.borelPart D 2 a)) fun u x hx ↦
        T.map_eq_zero (coordinate_borelPart hD.map_two)
          (coordinate (T.ξ i) ∘ₗ bracket K L Q n (u ⊗ₜ x)) fun v y hy ↦ by
            simp [T.ξ_lie x y hx hy]
  have h₂ (i : Fin n) : coordinate (T.ξ i) Z = T.eulerFactor a b i := by
    have e₁ := T.lTensor_proj (T.borelPart D 1 b)
    simp only [coordinate_borelPart hD.map_one, zero_tmul, Finset.sum_const_zero, sub_zero] at e₁
    have e₂ (i : Fin n) : T.proj (T.e i) = 0 := by simp [proj, T.ξ_e]
    have e₃ (F : Fin n → Fin n → Fin n → Forms K Q n) :
        ∑ j, ∑ k, ∑ g, F g k j = ∑ g, ∑ k, ∑ j, F g k j :=
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans Finset.sum_comm
    rw [map_add, ← e₁, borelPart, map_sub, map_sub, LinearMap.sub_apply, map_sub]
    simp only [koszul, map_sum, LinearMap.sum_apply, coordinate_bracket_tmul,
      coordinate_tmul_bracket, a₀]
    simp only [twist_tmul, map_add, map_sum, LinearMap.lTensor_tmul, e₂, tmul_zero, zero_add,
      LinearMap.sum_apply, map₂_apply_tmul, map_tmul, LinearMap.mul_apply_apply, coordinate_tmul,
      LieHom.coe_toLinearMap, LieModule.toEnd_apply_apply, LieAlgebra.ad_apply, eulerFactor,
      Finset.sum_neg_distrib]
    rw [← e₃]
    abel
  have h := T.coordinate_twist D i Z
  rw [h₁] at h
  simp only [h₂] at h
  exact eq_neg_of_add_eq_zero_left h.symm

end StatementNotions.CommutingPairs
