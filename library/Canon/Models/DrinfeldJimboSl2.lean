import Canon.Models.RootDatumSl2
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic

noncomputable section

open scoped Matrix

namespace DrinfeldJimboSl2

open QuantumGroup QuantumGroup.DrinfeldJimbo RootDatumSl2

variable (k : Type*) [Field k]

/-- `v^n` in `k(v)`. -/
abbrev vpow (n : ℤ) : RatFunc k := ((ratParam k ^ n : (RatFunc k)ˣ) : RatFunc k)

/-- `v^a v^b = v^{a+b}`. -/
theorem vpow_add (a b : ℤ) : vpow k a * vpow k b = vpow k (a + b) := by
  simp only [vpow, ← Units.val_mul, ← zpow_add]

/-- `v^0 = 1`. -/
theorem vpow_zero : vpow k 0 = 1 := by
  simp only [vpow, zpow_zero, Units.val_one]

/-- `v - v⁻¹ ≠ 0` in `k(v)`. -/
theorem vpow_one_sub_ne_zero : vpow k 1 - vpow k (-1) ≠ 0 := by
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  intro h
  have h' := sub_eq_zero.1 h
  simp only [vpow, zpow_one, zpow_neg, Units.val_inv_eq_inv_val, ratParam, Units.val_mk0] at h'
  have h2 : (RatFunc.X : RatFunc k) * RatFunc.X = 1 := by
    nth_rewrite 2 [h']
    exact mul_inv_cancel₀ hX
  have h3 : (Polynomial.X * Polynomial.X : Polynomial k) = 1 := by
    apply RatFunc.algebraMap_injective (K := k)
    simpa [RatFunc.algebraMap_X] using h2
  have h4 := congrArg (fun p : Polynomial k => p.coeff 0) h3
  simp at h4

/-- The matrices of the generators: `E ↦ e₁₂`, `F ↦ e₂₁`, `K_μ ↦ diag(v^μ, v^{-μ})`. -/
def genMatrix : Generator Unit Unit → Matrix (Fin 2) (Fin 2) (RatFunc k)
  | .E _ => !![0, 1; 0, 0]
  | .F _ => !![0, 0; 1, 0]
  | .K μ => !![vpow k (μ ()), 0; 0, vpow k (-μ ())]

/-- The torus exponent at `SL₂`: `(μ P)_α = 2 μ`. -/
theorem vecMul_gramSl2 (μ : Unit → ℤ) (i : Unit) : (μ ᵥ* gramSl2) i = 2 * μ () := by
  simp only [Matrix.vecMul, dotProduct, gramSl2, Matrix.of_apply, Fintype.sum_unique]
  exact mul_comm _ _

/-- The two-dimensional representation `U_q → M₂(k(v))` of the Drinfeld–Jimbo algebra of `SL₂`:
`E ↦ e₁₂`, `F ↦ e₂₁`, `K_μ ↦ diag(v^μ, v^{-μ})`. -/
def rep : DrinfeldJimbo k gramSl2 gramSl2 1 →ₐ[RatFunc k] Matrix (Fin 2) (Fin 2) (RatFunc k) :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (genMatrix k), by
    intro x y h
    cases h with
    | K_zero =>
      simp only [map_one, FreeAlgebra.lift_ι_apply, genMatrix, Pi.zero_apply, neg_zero,
        vpow_zero, Matrix.one_fin_two]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, genMatrix, Matrix.mul_fin_two, mul_zero,
        zero_mul, add_zero, zero_add, vpow_add, Pi.add_apply, neg_add]
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, genMatrix, Matrix.mul_fin_two,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, Matrix.smul_of,
        Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul, vpow_add]
      congr 4
      rw [vecMul_gramSl2]
      ring_nf
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, genMatrix, Matrix.mul_fin_two,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, Matrix.smul_of,
        Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul, vpow_add]
      congr 4
      rw [vecMul_gramSl2]
      ring_nf
    | E_F i j =>
      obtain rfl : i = () := Subsingleton.elim _ _
      obtain rfl : j = () := Subsingleton.elim _ _
      have hA : gramSl2 () () / 2 = 1 := rfl
      have hC : (1 : Matrix Unit Unit ℤ) () () = 1 := rfl
      have hne := vpow_one_sub_ne_zero k
      simp only [map_mul, map_sub, map_smul, FreeAlgebra.lift_ι_apply, if_true, genMatrix,
        Matrix.mul_fin_two, mul_zero, add_zero, zero_add, mul_one, hA, Pi.neg_apply, hC, neg_neg]
      simp only [Matrix.of_sub_of, Matrix.cons_sub_cons, Matrix.smul_of,
        Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul, sub_zero, zero_sub, sub_self, mul_zero,
        ← neg_sub (vpow k 1), mul_neg, inv_mul_cancel₀ hne, smul_zero, Matrix.zero_empty]
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

/-- `ρ(E) = e₁₂`, `ρ(F) = e₂₁`, `ρ(K_μ) = diag(v^μ, v^{-μ})`. -/
theorem rep_generators (μ : Unit → ℤ) :
    rep k (E ()) = !![0, 1; 0, 0] ∧ rep k (F ()) = !![0, 0; 1, 0] ∧
      rep k (K μ) = !![vpow k (μ ()), 0; 0, vpow k (-μ ())] :=
  ⟨(RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)⟩

/-- `E ≠ 0` in the Drinfeld–Jimbo algebra of `SL₂`. -/
theorem E_ne_zero : (E () : DrinfeldJimbo k gramSl2 gramSl2 1) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => rep k x 0 1) h
  simp only [(rep_generators k 0).1, map_zero] at h1
  simp at h1

/-- `F ≠ 0` in the Drinfeld–Jimbo algebra of `SL₂`. -/
theorem F_ne_zero : (F () : DrinfeldJimbo k gramSl2 gramSl2 1) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => rep k x 1 0) h
  simp only [(rep_generators k 0).2.1, map_zero] at h1
  simp at h1

end DrinfeldJimboSl2
