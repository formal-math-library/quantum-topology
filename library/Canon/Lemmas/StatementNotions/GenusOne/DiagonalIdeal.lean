/-
The diagonal bimodule as a quotient of the enveloping algebra.
-/
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The diagonal ideal of the enveloping algebra

An algebra `B` is the quotient of its enveloping algebra `B ⊗[A] Bᵐᵒᵖ` by the left ideal of the
differences `b ⊗ 1 - 1 ⊗ b`.

## Main definitions

* `StatementNotions.GenusOne.diagonalIdeal`

## Main results

* `StatementNotions.GenusOne.mem_diagonalIdeal_iff`
* `StatementNotions.GenusOne.hasProjectiveDimensionLT_quotient`
-/

universe u

open CategoryTheory TensorProduct MulOpposite

attribute [local instance] TensorProduct.Algebra.module

noncomputable section

namespace StatementNotions.GenusOne

variable {A B : Type u} [CommRing A] [Ring B] [Algebra A B]

variable (A B) in
/-- The left ideal of the differences of the two actions in the enveloping algebra. -/
def diagonalIdeal : Ideal (B ⊗[A] Bᵐᵒᵖ) :=
  Ideal.span (Set.range fun b : B => b ⊗ₜ 1 - 1 ⊗ₜ op b)

/-- The elements of the enveloping algebra that kill `1`. -/
theorem mem_diagonalIdeal_iff (x : B ⊗[A] Bᵐᵒᵖ) : x ∈ diagonalIdeal A B ↔ x • (1 : B) = 0 := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · refine (Ideal.span_le (I := LinearMap.ker (LinearMap.toSpanSingleton (B ⊗[A] Bᵐᵒᵖ) B 1))).2
      ?_ hx
    rintro _ ⟨b, rfl⟩
    refine (sub_smul (b ⊗ₜ 1 : B ⊗[A] Bᵐᵒᵖ) (1 ⊗ₜ op b) (1 : B)).trans ?_
    simp [TensorProduct.Algebra.smul_def]
  · have h : (x • (1 : B)) ⊗ₜ 1 - x ∈ diagonalIdeal A B := by
      clear hx
      induction x with
      | zero =>
        have h0 := zero_smul (B ⊗[A] Bᵐᵒᵖ) (1 : B)
        rw [h0, zero_tmul, sub_zero]
        exact zero_mem _
      | add x y hx hy =>
        rw [add_smul, add_tmul, add_sub_add_comm]
        exact add_mem hx hy
      | tmul a b =>
        have h := (diagonalIdeal A B).mul_mem_left (a ⊗ₜ 1) (Ideal.subset_span ⟨b.unop, rfl⟩)
        simpa [TensorProduct.Algebra.smul_def, mul_sub] using h
    rw [hx, zero_tmul, zero_sub] at h
    exact neg_mem_iff.1 h

/-- The diagonal bimodule is the quotient of the enveloping algebra by this ideal. -/
theorem hasProjectiveDimensionLT_quotient {n : ℕ}
    (h : HasProjectiveDimensionLT (ModuleCat.of (B ⊗[A] Bᵐᵒᵖ) B) n) :
    HasProjectiveDimensionLT
      (ModuleCat.of (B ⊗[A] Bᵐᵒᵖ) ((B ⊗[A] Bᵐᵒᵖ) ⧸ diagonalIdeal A B)) n := by
  let g := LinearMap.toSpanSingleton (B ⊗[A] Bᵐᵒᵖ) B 1
  have hg : Function.Surjective g := fun b => ⟨b ⊗ₜ 1, by
    simp [g, TensorProduct.Algebra.smul_def]⟩
  let e := (Submodule.quotEquivOfEq (diagonalIdeal A B) (LinearMap.ker g)
    (Submodule.ext mem_diagonalIdeal_iff)).trans (g.quotKerEquivOfSurjective hg)
  exact hasProjectiveDimensionLT_of_iso e.toModuleIso.symm n

end StatementNotions.GenusOne
