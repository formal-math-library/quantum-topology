/-
Covariant derivatives of tensors with two upper indices, by components and in coordinates.
-/
import Canon.Lemmas.Riemannian.Surgery.Harnack.Comparison
import Canon.Lemmas.Riemannian.Tensor.SmoothAlgebra
import Canon.Published3.Riemannian.ContravariantDerivative

/-!
# Covariant derivatives of tensors with two upper indices

`TensorCalc.derivMat E θ H` is computed from a derivation `E` of a commutative algebra and from the
components `H b c` of a tensor and `θ m b` of a connection in this algebra. For the smooth functions
on an open subset of `ℝⁿ` and the derivative in a direction it is the official covariant derivative
in this direction.

## Main statement

* `Published3.Links.ContravariantDerivative.derivMat_eq`
-/

open TensorCalc

namespace Published3.Links.ContravariantDerivative

variable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}

/-- The derivative of a smooth function on an open set in a direction. -/
theorem evalAt_dirDeriv_eq (hU : IsOpen U) {f : smoothAlgebra U} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ p : U, evalAt p f = F p) (p : U) (u : EuclideanSpace ℝ (Fin n)) :
    evalAt p (dirDeriv hU.uniqueDiffOn u f) = fderiv ℝ F p u := by
  have h1 : extendZero f.1 =ᶠ[nhds (p : EuclideanSpace ℝ (Fin n))] F :=
    Filter.eventually_of_mem (hU.mem_nhds p.2) fun w hw =>
      (extendZero_of_mem f.1 hw).trans (h ⟨w, hw⟩)
  rw [evalAt_dirDeriv, fderivWithin_of_isOpen hU p.2, h1.fderiv_eq]

/-- On an open subset of `ℝⁿ` let `H'` be a field of tensors with two upper indices and let `Γ` be
the symbols of a connection. When the components of `H'` are the smooth functions `H b c` and the
components of `Γ(u, e_m)` are the smooth functions `θ m b`, the two covariant derivatives in the
direction `u` agree. -/
theorem derivMat_eq (hU : IsOpen U) {u : EuclideanSpace ℝ (Fin n)}
    {θ H : Fin n → Fin n → smoothAlgebra U}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)}
    {H' : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hθ : ∀ (p : U) (m b : Fin n), evalAt p (θ m b) = Γ p u (EuclideanSpace.single m 1) b)
    (hH : ∀ (p : U) (b c : Fin n), evalAt p (H b c) = H' p b c) (p : U) (b c : Fin n) :
    evalAt p (derivMat (dirDeriv hU.uniqueDiffOn u) θ H b c) =
      Published3.Riemannian.contravariantDerivative Γ H' p u b c := by
  simp only [derivMat, map_add, map_sum, map_mul, hθ, hH,
    evalAt_dirDeriv_eq hU (F := fun z => H' z b c) fun q => hH q b c]
  rfl

end Published3.Links.ContravariantDerivative
