/-
The chain rule for polynomial maps as elements of a tensor product.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gradient.Differential
import Canon.Lemmas.StatementNotions.Transporter.Value

/-!
# The chain rule for polynomial maps

A derivation of the polynomial functions on `V`, applied to the composite of a polynomial map
`V → L` and a polynomial function on `L`, is the differential of this function.

## Main results

* `StatementNotions.evalAt_derivation`: the chain rule.
-/

open Module TensorProduct

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

variable {K V L : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V] [AddCommGroup L]
  [Module K L]

/-- **The chain rule** for a polynomial function, a polynomial map and a derivation. -/
theorem evalAt_derivation {P : L → K} (hP : P ∈ polynomialFunctions K L)
    {m : FunctionRing K V ⊗[K] L} {c : FunctionRing K V} (hc : ∀ v, evalAt v c = P (valueAt v m))
    (D : Derivation K (FunctionRing K V) (FunctionRing K V)) (v : V) :
    evalAt v (D c) = differential P (valueAt v m) (valueAt v (derive L D m)) := by
  have h (f : FunctionRing K V →ₗ[K] K) : TensorProduct.rid K L
      (f.lTensor L (TensorProduct.comm K _ _ m)) = TensorProduct.lid K L (f.rTensor L m) := by
    rw [LinearMap.lTensor_comm, TensorProduct.rid_comm]
  obtain ⟨a, ha⟩ := exists_chainRule hP (TensorProduct.comm K _ _ m)
  obtain rfl : a = c := ext_evalAt fun v ↦ by rw [(ha _).1, h, hc]; rfl
  have h1 := (ha (evalAt v)).2 ((evalAt v).toLinearMap ∘ₗ D.toLinearMap) fun p q ↦ by
    simp [mul_comm]
  rw [h, h, LinearMap.rTensor_comp] at h1
  exact h1

end StatementNotions
