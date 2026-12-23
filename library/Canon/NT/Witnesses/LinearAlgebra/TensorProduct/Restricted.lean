import Canon.LinearAlgebra.TensorProduct.Restricted
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Complex.Basic

namespace NT.Witnesses.LinearAlgebra.TensorProduct.Restricted

open RestrictedTensorProduct

/-- The product `x ↦ ∏ᶠ λ, x λ` on restricted tuples of `ℂ` over `ℕ` with `e_λ = 1`: a genuine
restricted multilinear map on infinitely many complex factors (it sends `⊗ 1` to `1`).
Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, p. 153 (the test objects of the universal
property). -/
noncomputable def prodFunComplex : RestrictedMultilinearMap ℂ (fun _ : ℕ => (1 : ℂ)) ℂ where
  toFun x := ∏ᶠ i, x.1 i
  map_relation' x y z μ a b h hμ := by
    have fin : ∀ t : Tuple (fun _ : ℕ => (1 : ℂ)), Function.HasFiniteMulSupport t.1 := fun t =>
      Filter.eventually_cofinite.1 t.2
    rw [← mul_finprod_cond_ne μ (fin x), ← mul_finprod_cond_ne μ (fin y),
      ← mul_finprod_cond_ne μ (fin z)]
    have hy : (∏ᶠ (i) (_ : i ≠ μ), x.1 i) = ∏ᶠ (i) (_ : i ≠ μ), y.1 i :=
      finprod_congr fun i => finprod_congr fun hi => (h i hi).1
    have hz : (∏ᶠ (i) (_ : i ≠ μ), x.1 i) = ∏ᶠ (i) (_ : i ≠ μ), z.1 i :=
      finprod_congr fun i => finprod_congr fun hi => (h i hi).2
    rw [hμ, ← hy, ← hz, smul_eq_mul, smul_eq_mul]
    ring

/-- `prodFunComplex` sends the distinguished tuple `(1, 1, …)` to `1`, so it is non-zero. -/
theorem prodFunComplex_one :
    prodFunComplex ⟨fun _ => 1, Filter.Eventually.of_forall fun _ => rfl⟩ = 1 := by
  simp [prodFunComplex]

end NT.Witnesses.LinearAlgebra.TensorProduct.Restricted
