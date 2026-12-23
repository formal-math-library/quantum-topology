/-
The weight-graded divided-power data of the dual of the natural module of quantum `sl₃`.
-/
import Canon.Lemmas.QuantumGroup.WeightData

/-!
# Explicit weight-graded data: the dual of the natural module of quantum `sl₃`

The dual of the natural module of quantum `sl₃` is the natural module with the two simple roots
exchanged.  This file provides its data (`dual3E`, `dual3F`, `dual3W`) as `3 × 3` matrices, with
the weights `(0, 1)`, `(1, -1)`, `(-1, 0)` of the basis vectors `y₀, y₁, y₂`, and the diagonal
two-tensor of the natural module and its dual.  On the tensor product of the two modules the
root vectors of the three positive roots no longer commute, unlike on the tensor square of the
natural module.
-/

namespace QuantumGroup

namespace WeightData

variable (R : Type*) [CommRing R]

/-- The divided powers `E_i^(n)` on the dual of the natural module of quantum `sl₃`, the natural
data with the two indices exchanged: in the basis `y₀, y₁, y₂`, `E₁ y₁ = y₀` and `E₀ y₂ = y₁`. -/
def dual3E (i : Fin 2) : ℕ → Matrix (Fin 3) (Fin 3) R :=
  nat3E R i.rev

/-- The divided powers `F_i^(n)` on the dual of the natural module of quantum `sl₃`:
`F₁ y₀ = y₁` and `F₀ y₁ = y₂`. -/
def dual3F (i : Fin 2) : ℕ → Matrix (Fin 3) (Fin 3) R :=
  nat3F R i.rev

/-- The weight projections of the dual of the natural module of quantum `sl₃`: the basis vectors
`y₀, y₁, y₂` have the weights `(0, 1)`, `(1, -1)`, `(-1, 0)`, the negatives of the weights of
the basis vectors `x₂, x₁, x₀` of the natural module. -/
def dual3W (μ : Fin 2 → ℤ) : Matrix (Fin 3) (Fin 3) R :=
  nat3W R (μ ∘ Fin.rev)

open TensorProduct in
/-- The diagonal two-tensor `∑ χ(λ, μ) P_λ ⊗ P_μ` of the natural module of quantum `sl₃` and its
dual. -/
theorem cartan_nat3_dual3 (χ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → R) :
    ∑ᶠ x : (Fin 2 → ℤ) × (Fin 2 → ℤ), χ x.1 x.2 • (nat3W R x.1 ⊗ₜ[R] dual3W R x.2) =
      χ ![1, 0] ![0, 1] • (Matrix.single 0 0 1 ⊗ₜ[R] Matrix.single 0 0 1) +
      χ ![1, 0] ![1, -1] • (Matrix.single 0 0 1 ⊗ₜ[R] Matrix.single 1 1 1) +
      χ ![1, 0] ![-1, 0] • (Matrix.single 0 0 1 ⊗ₜ[R] Matrix.single 2 2 1) +
      χ ![-1, 1] ![0, 1] • (Matrix.single 1 1 1 ⊗ₜ[R] Matrix.single 0 0 1) +
      χ ![-1, 1] ![1, -1] • (Matrix.single 1 1 1 ⊗ₜ[R] Matrix.single 1 1 1) +
      χ ![-1, 1] ![-1, 0] • (Matrix.single 1 1 1 ⊗ₜ[R] Matrix.single 2 2 1) +
      χ ![0, -1] ![0, 1] • (Matrix.single 2 2 1 ⊗ₜ[R] Matrix.single 0 0 1) +
      χ ![0, -1] ![1, -1] • (Matrix.single 2 2 1 ⊗ₜ[R] Matrix.single 1 1 1) +
      χ ![0, -1] ![-1, 0] • (Matrix.single 2 2 1 ⊗ₜ[R] Matrix.single 2 2 1) := by
  have hrev : ∀ μ : Fin 2 → ℤ, (μ ∘ Fin.rev) ∘ Fin.rev = μ := fun μ => by
    funext j
    simp
  let e : (Fin 2 → ℤ) × (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
    { toFun := fun x => (x.1, x.2 ∘ Fin.rev)
      invFun := fun x => (x.1, x.2 ∘ Fin.rev)
      left_inv := fun x => by simp [hrev]
      right_inv := fun x => by simp [hrev] }
  have h := finsum_comp_equiv e
    (f := fun y : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
      χ y.1 (y.2 ∘ Fin.rev) • (nat3W R y.1 ⊗ₜ[R] nat3W R y.2))
  have h' : (fun x : (Fin 2 → ℤ) × (Fin 2 → ℤ) => χ x.1 x.2 • (nat3W R x.1 ⊗ₜ[R] dual3W R x.2)) =
      fun x => (fun y : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
        χ y.1 (y.2 ∘ Fin.rev) • (nat3W R y.1 ⊗ₜ[R] nat3W R y.2)) (e x) := by
    funext x
    simp [e, hrev, dual3W]
  rw [h', h, cartan_nat3 R fun μ ν => χ μ (ν ∘ Fin.rev)]
  have r1 : (![1, 0] : Fin 2 → ℤ) ∘ Fin.rev = ![0, 1] := by
    funext j
    fin_cases j <;> rfl
  have r2 : (![-1, 1] : Fin 2 → ℤ) ∘ Fin.rev = ![1, -1] := by
    funext j
    fin_cases j <;> rfl
  have r3 : (![0, -1] : Fin 2 → ℤ) ∘ Fin.rev = ![-1, 0] := by
    funext j
    fin_cases j <;> rfl
  simp only [r1, r2, r3]

end WeightData

end QuantumGroup
