/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Isometry
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The transport of a level of the string algebra through a biunitary connection

For a `Subfactor.Connection` `γ` from `K` to `L`, the transfer matrix `γ.ampMat n` of `n` cells
is a partial isometry from the pairs `(ξ, ê)` (a path of `K`, then a vertical edge) to the pairs
`(e, η)` (a vertical edge, then a path of `L`).  The transport of a matrix `x` on the paths of `K`
is `γ.transportMat n x = T (x ⊗ 1) T⋆`.  On the `n`-th level of the string algebra of `K` it is
multiplicative, it respects adjoints, and it sends `1` to the projection onto the pairs `(e, η)`
for which `η` starts at the lower end of `e`.

## Main definitions

* `Subfactor.Connection.ampMat`, `Subfactor.Connection.transportMat`.

## Main results

* `Subfactor.Connection.transportMat_mul`, `transportMat_conjTranspose`, `transportMat_one`.
* `Subfactor.Connection.transportMat_apply`: the formula for the entries.
-/

open Matrix
open scoped ComplexConjugate Kronecker

namespace Subfactor

namespace Connection

variable {K L : StringGraph} (γ : Connection K L) (n : ℕ)

/-- The transfer matrix of `n` cells. -/
def ampMat : Matrix (γ.E × L.Path n) (K.Path n × γ.E) ℂ :=
  Matrix.of fun q p => γ.amp p.1 q.2 q.1 p.2

/-- The entries of the matrix `γ.ampMat n` are the amplitudes. -/
@[simp] theorem ampMat_apply (q : γ.E × L.Path n) (p : K.Path n × γ.E) :
    γ.ampMat n q p = γ.amp p.1 q.2 q.1 p.2 :=
  rfl

/-- The projection onto the pairs of a path of `K` and a vertical edge out of its end. -/
def endSupp : Matrix (K.Path n × γ.E) (K.Path n × γ.E) ℂ :=
  Matrix.diagonal fun p => if γ.s p.2 = p.1.last then 1 else 0

/-- The projection onto the pairs of a vertical edge and a path of `L` from its lower end. -/
def startSupp : Matrix (γ.E × L.Path n) (γ.E × L.Path n) ℂ :=
  Matrix.diagonal fun q => if γ.t q.1 = q.2.1 0 then 1 else 0

/-- The adjoint of the amplitude matrix times the amplitude matrix is `γ.endSupp n`. -/
theorem conjTranspose_ampMat_mul_ampMat : (γ.ampMat n)ᴴ * γ.ampMat n = γ.endSupp n := by
  ext p p'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, ampMat_apply, Complex.star_def]
  rw [γ.sum_conj_amp_mul_amp p.1 p'.1 p.2 p'.2, endSupp, Matrix.diagonal_apply]
  by_cases h : p = p'
  · subst h
    by_cases hs : γ.s p.2 = p.1.last
    · rw [if_pos ⟨rfl, rfl, hs⟩, if_pos rfl, if_pos hs]
    · have hneg : ¬ (p.1 = p.1 ∧ p.2 = p.2 ∧ γ.s p.2 = p.1.last) := fun hh => hs hh.2.2
      rw [if_neg hneg, if_pos rfl, if_neg hs]
  · have hneg : ¬ (p.1 = p'.1 ∧ p.2 = p'.2 ∧ γ.s p.2 = p.1.last) := fun hh =>
      h (Prod.ext hh.1 hh.2.1)
    rw [if_neg hneg, if_neg h]

/-- The amplitude matrix times its adjoint is `γ.startSupp n`. -/
theorem ampMat_mul_conjTranspose_ampMat : γ.ampMat n * (γ.ampMat n)ᴴ = γ.startSupp n := by
  ext q q'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, ampMat_apply, Complex.star_def]
  rw [γ.sum_amp_mul_conj_amp q.2 q'.2 q.1 q'.1, startSupp, Matrix.diagonal_apply]
  by_cases h : q = q'
  · subst h
    by_cases hs : γ.t q.1 = q.2.1 0
    · rw [if_pos ⟨rfl, rfl, hs⟩, if_pos rfl, if_pos hs]
    · have hneg : ¬ (q.2 = q.2 ∧ q.1 = q.1 ∧ γ.t q.1 = q.2.1 0) := fun hh => hs hh.2.2
      rw [if_neg hneg, if_pos rfl, if_neg hs]
  · have hneg : ¬ (q.2 = q'.2 ∧ q.1 = q'.1 ∧ γ.t q.1 = q.2.1 0) := fun hh =>
      h (Prod.ext hh.2.1 hh.1)
    rw [if_neg hneg, if_neg h]

/-- The amplitude matrix is fixed by right multiplication with `γ.endSupp n`. -/
theorem ampMat_mul_endSupp : γ.ampMat n * γ.endSupp n = γ.ampMat n := by
  ext q p
  rw [endSupp, Matrix.mul_diagonal, ampMat_apply]
  by_cases hs : γ.s p.2 = p.1.last
  · rw [if_pos hs, mul_one]
  · rw [if_neg hs, mul_zero, γ.amp_eq_zero_of_s_ne hs]

/-- The amplitude matrix is fixed by left multiplication with `γ.startSupp n`. -/
theorem startSupp_mul_ampMat : γ.startSupp n * γ.ampMat n = γ.ampMat n := by
  ext q p
  rw [startSupp, Matrix.diagonal_mul, ampMat_apply]
  by_cases hs : γ.t q.1 = q.2.1 0
  · rw [if_pos hs, one_mul]
  · rw [if_neg hs, zero_mul, γ.amp_eq_zero_of_t_ne_zero hs]

/-- The matrix `x ⊗ 1` commutes with the projection `endSupp` when `x` is in the level. -/
theorem endSupp_mul_kronecker (x : K.Level n) :
    γ.endSupp n * (x.1 ⊗ₖ (1 : Matrix γ.E γ.E ℂ)) =
      (x.1 ⊗ₖ (1 : Matrix γ.E γ.E ℂ)) * γ.endSupp n := by
  ext p p'
  rw [endSupp, Matrix.diagonal_mul, Matrix.mul_diagonal, kronecker_apply, Matrix.one_apply]
  by_cases he : p.2 = p'.2
  · by_cases hl : p.1.last = p'.1.last
    · rw [he, hl]
      ring
    · rw [x.2 _ _ hl]
      ring
  · rw [if_neg he]
    ring

/-- The transport of a matrix on the paths of `K`: `T (x ⊗ 1) T⋆`. -/
def transportMat (x : Matrix (K.Path n) (K.Path n) ℂ) :
    Matrix (γ.E × L.Path n) (γ.E × L.Path n) ℂ :=
  γ.ampMat n * (x ⊗ₖ (1 : Matrix γ.E γ.E ℂ)) * (γ.ampMat n)ᴴ

/-- The transport of matrices is additive. -/
theorem transportMat_add (x y : Matrix (K.Path n) (K.Path n) ℂ) :
    γ.transportMat n (x + y) = γ.transportMat n x + γ.transportMat n y := by
  rw [transportMat, transportMat, transportMat, add_kronecker, Matrix.mul_add, Matrix.add_mul]

/-- The transport of matrices commutes with scalar multiplication. -/
theorem transportMat_smul (c : ℂ) (x : Matrix (K.Path n) (K.Path n) ℂ) :
    γ.transportMat n (c • x) = c • γ.transportMat n x := by
  rw [transportMat, transportMat, smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]

/-- The transport of matrices is multiplicative on the `n`-th level. -/
theorem transportMat_mul (x y : K.Level n) :
    γ.transportMat n (x.1 * y.1) = γ.transportMat n x.1 * γ.transportMat n y.1 := by
  have h1 : (x.1 * y.1) ⊗ₖ (1 : Matrix γ.E γ.E ℂ) =
      (x.1 ⊗ₖ (1 : Matrix γ.E γ.E ℂ)) * (y.1 ⊗ₖ (1 : Matrix γ.E γ.E ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  calc γ.transportMat n (x.1 * y.1)
      = γ.ampMat n * γ.endSupp n * ((x.1 ⊗ₖ (1 : Matrix γ.E γ.E ℂ)) *
          (y.1 ⊗ₖ (1 : Matrix γ.E γ.E ℂ))) * (γ.ampMat n)ᴴ := by
        rw [transportMat, h1, ampMat_mul_endSupp]
    _ = γ.ampMat n * (x.1 ⊗ₖ (1 : Matrix γ.E γ.E ℂ)) * γ.endSupp n *
          (y.1 ⊗ₖ (1 : Matrix γ.E γ.E ℂ)) * (γ.ampMat n)ᴴ := by
        rw [Matrix.mul_assoc (γ.ampMat n) (γ.endSupp n), ← Matrix.mul_assoc (γ.endSupp n),
          endSupp_mul_kronecker]
        simp only [Matrix.mul_assoc]
    _ = γ.transportMat n x.1 * γ.transportMat n y.1 := by
        rw [transportMat, transportMat, ← conjTranspose_ampMat_mul_ampMat]
        simp only [Matrix.mul_assoc]

/-- The transport of matrices commutes with the conjugate transpose. -/
theorem transportMat_conjTranspose (x : Matrix (K.Path n) (K.Path n) ℂ) :
    γ.transportMat n xᴴ = (γ.transportMat n x)ᴴ := by
  rw [transportMat, transportMat, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]

/-- The transport of the identity matrix is `γ.startSupp n`. -/
theorem transportMat_one : γ.transportMat n 1 = γ.startSupp n := by
  rw [transportMat, one_kronecker_one, Matrix.mul_one, ampMat_mul_conjTranspose_ampMat]

/-- The entries of the transport. -/
theorem transportMat_apply (x : Matrix (K.Path n) (K.Path n) ℂ) (q q' : γ.E × L.Path n) :
    γ.transportMat n x q q' =
      ∑ ξ, ∑ ξ', ∑ ê, γ.amp ξ q.2 q.1 ê * x ξ ξ' * conj (γ.amp ξ' q'.2 q'.1 ê) := by
  have h1 : ∀ p' : K.Path n × γ.E, (γ.ampMat n * (x ⊗ₖ (1 : Matrix γ.E γ.E ℂ))) q p' =
      ∑ ξ, γ.amp ξ q.2 q.1 p'.2 * x ξ p'.1 := by
    intro p'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.sum_eq_single p'.2]
    · rw [kronecker_apply, Matrix.one_apply_eq, mul_one, ampMat_apply]
    · intro ê _ hê
      rw [kronecker_apply, Matrix.one_apply_ne hê, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc γ.transportMat n x q q'
      = ∑ ξ', ∑ ê, ∑ ξ, γ.amp ξ q.2 q.1 ê * x ξ ξ' * conj (γ.amp ξ' q'.2 q'.1 ê) := by
        rw [transportMat, Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ξ' _ => Finset.sum_congr rfl fun ê _ => ?_
        rw [h1, Finset.sum_mul]
        rfl
    _ = ∑ ξ', ∑ ξ, ∑ ê, γ.amp ξ q.2 q.1 ê * x ξ ξ' * conj (γ.amp ξ' q'.2 q'.1 ê) :=
        Finset.sum_congr rfl fun ξ' _ => Finset.sum_comm
    _ = ∑ ξ, ∑ ξ', ∑ ê, γ.amp ξ q.2 q.1 ê * x ξ ξ' * conj (γ.amp ξ' q'.2 q'.1 ê) :=
        Finset.sum_comm

end Connection

end Subfactor
