/-
Covariant derivatives of tensors with two and three indices.
-/
import Canon.Published3.Riemannian.ConnectionDerivative

/-!
# Covariant derivatives in components

The general formula for the covariant derivative of a tensor field, written out for tensors with two
and with three indices, for computations.
-/

namespace Published3.Riemannian

variable {n : ℕ}

/-- The covariant derivative of a two-tensor in components. -/
theorem connectionDerivative_two
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) (S : CovariantTensor n 2) (y : EuclideanSpace ℝ (Fin n))
    (a i j : Fin n) :
    connectionDerivative Γ S ![a, i, j] y =
      fderiv ℝ (S ![i, j]) y (EuclideanSpace.single a 1) -
        (∑ k, Γ y (EuclideanSpace.single a 1) (EuclideanSpace.single i 1) k * S ![k, j] y +
          ∑ k, Γ y (EuclideanSpace.single a 1) (EuclideanSpace.single j 1) k * S ![i, k] y) := by
  have h0 : ∀ k, Function.update ![i, j] 0 k = ![k, j] := fun k => by
    ext s; fin_cases s <;> rfl
  have h1 : ∀ k, Function.update ![i, j] 1 k = ![i, k] := fun k => by
    ext s; fin_cases s <;> rfl
  have ht : Fin.tail ![a, i, j] = ![i, j] := rfl
  simp only [connectionDerivative, ht, Fin.sum_univ_two, h0, h1]
  rfl

/-- The covariant derivative of a three-tensor in components. -/
theorem connectionDerivative_three
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) (S : CovariantTensor n 3) (y : EuclideanSpace ℝ (Fin n))
    (a b i j : Fin n) :
    connectionDerivative Γ S ![a, b, i, j] y =
      fderiv ℝ (S ![b, i, j]) y (EuclideanSpace.single a 1) -
        (∑ k, Γ y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) k * S ![k, i, j] y +
          ∑ k, Γ y (EuclideanSpace.single a 1) (EuclideanSpace.single i 1) k * S ![b, k, j] y +
          ∑ k, Γ y (EuclideanSpace.single a 1) (EuclideanSpace.single j 1) k * S ![b, i, k] y) := by
  have h0 : ∀ k, Function.update ![b, i, j] 0 k = ![k, i, j] := fun k => by
    ext s; fin_cases s <;> rfl
  have h1 : ∀ k, Function.update ![b, i, j] 1 k = ![b, k, j] := fun k => by
    ext s; fin_cases s <;> rfl
  have h2 : ∀ k, Function.update ![b, i, j] 2 k = ![b, i, k] := fun k => by
    ext s; fin_cases s <;> rfl
  have ht : Fin.tail ![a, b, i, j] = ![b, i, j] := rfl
  simp only [connectionDerivative, ht, Fin.sum_univ_three, h0, h1, h2]
  rfl

end Published3.Riemannian
