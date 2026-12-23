import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange

/-!
# Projections by interpolation at eigenvalues

If an operator `f` acts by the scalar `θ r j` on the part `e r x` of a vector `x` of label `j`,
with the scalars of each part distinct for finitely many labels, then a sum of Lagrange
polynomials in `f` keeps the vectors of one label and kills those of the others.

## Main definitions

* `Canon.interpolationProjection`: that sum.

## Main results

* `Canon.interpolationProjection_apply`: it keeps one label and kills the others.
* `Canon.map_interpolationProjection`: it is natural for homomorphisms of algebras.
-/

noncomputable section

open Polynomial

namespace Canon

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
  {ι R : Type*} [DecidableEq ι] [Fintype R]

/-- The sum over the parts of the Lagrange polynomial of the label `i` in `f`, after the operator
of the part. -/
def interpolationProjection {A : Type*} [Ring A] [Algebra K A] (s : Finset ι) (θ : R → ι → K)
    (f : A) (e : R → A) (i : ι) : A :=
  ∑ r, aeval f (Lagrange.basis s (θ r) i) * e r

/-- The projection keeps the vectors of the label `i` and kills those of the other labels. -/
theorem interpolationProjection_apply {s : Finset ι} {θ : R → ι → K}
    {f : Module.End K M} {e : R → Module.End K M} {i j : ι} (hθ : ∀ r, Set.InjOn (θ r) s)
    (hj : j ∈ s) {x : M} (hsum : ∑ r, e r x = x)
    (hx : ∀ r, f (e r x) = θ r j • e r x) :
    interpolationProjection s θ f e i x = if j = i then x else 0 := by
  have key : ∀ r, aeval f (Lagrange.basis s (θ r) i) (e r x) = if j = i then e r x else 0 := by
    intro r
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul (hx r)]
    split_ifs with h
    · subst h
      rw [Lagrange.eval_basis_self (hθ r) hj, one_smul]
    · rw [Lagrange.eval_basis_of_ne (Ne.symm h) hj, zero_smul]
  rw [interpolationProjection, LinearMap.sum_apply]
  simp only [Module.End.mul_apply, key]
  split_ifs
  · exact hsum
  · exact Finset.sum_const_zero

omit [AddCommGroup M] [Module K M] in
/-- A homomorphism of algebras carries projections to projections. -/
theorem map_interpolationProjection {A B : Type*} [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (φ : A →ₐ[K] B) (s : Finset ι) (θ : R → ι → K) (f : A) (e : R → A) (i : ι) :
    φ (interpolationProjection s θ f e i) =
      interpolationProjection s θ (φ f) (fun r => φ (e r)) i := by
  simp [interpolationProjection, aeval_algHom_apply]

end Canon
