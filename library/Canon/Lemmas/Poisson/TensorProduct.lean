/-
The tensor product of two Poisson algebras is determined by its factors.
-/
import Canon.RingTheory.Poisson.TensorProduct

/-!
# The factors of a tensor product of Poisson algebras

## Main results

* `PoissonAlgebra.eq_tensorProduct_iff`: the tensor product of two Poisson algebras is the only
  Poisson algebra on `A ⊗ B` whose factors are Poisson subalgebras that commute with each other.
-/

open TensorProduct

namespace PoissonAlgebra

variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {P : PoissonAlgebra R A} {Q : PoissonAlgebra R B}

private theorem bracket_one (P : PoissonAlgebra R A) (x : A) :
    P.bracket x 1 = 0 ∧ P.bracket 1 x = 0 := by
  have h := P.leibniz x 1 1
  rw [mul_one, one_mul, mul_one, left_eq_add] at h
  exact ⟨h, by rw [P.bracket_skew_and_leibniz.1, h, neg_zero]⟩

/-- **The tensor product of Poisson algebras** is the only Poisson algebra on `A ⊗ B` whose factors
`A` and `B` are Poisson subalgebras that commute with each other. -/
theorem eq_tensorProduct_iff {S : PoissonAlgebra R (A ⊗[R] B)} :
    S = P.tensorProduct Q ↔
      (∀ a c, S.bracket (a ⊗ₜ 1) (c ⊗ₜ 1) = P.bracket a c ⊗ₜ 1) ∧
        (∀ b d, S.bracket (1 ⊗ₜ b) (1 ⊗ₜ d) = 1 ⊗ₜ Q.bracket b d) ∧
          ∀ a b, S.bracket (a ⊗ₜ 1) (1 ⊗ₜ b) = 0 := by
  constructor
  · rintro rfl
    refine ⟨fun a c => ?_, fun b d => ?_, fun a b => ?_⟩ <;>
      refine (tensorProductBracket_tmul P Q _ _ _ _).trans ?_ <;>
        simp [bracket_one]
  · rintro ⟨hA, hB, hAB⟩
    suffices h : S.bracket = tensorProductBracket P Q by
      cases S
      exact (mk.injEq ..).mpr h
    refine TensorProduct.ext' fun a b => TensorProduct.ext' fun c d => ?_
    have hBA (b c) : S.bracket (1 ⊗ₜ b) (c ⊗ₜ 1) = 0 := by
      rw [S.bracket_skew_and_leibniz.1, hAB, neg_zero]
    have h (a : A) (b : B) : a ⊗ₜ[R] b = a ⊗ₜ 1 * 1 ⊗ₜ b := by simp
    rw [tensorProductBracket_tmul, h a b, h c d]
    simp only [S.leibniz, S.bracket_skew_and_leibniz.2, hA, hB, hAB, hBA]
    simp [mul_comm c a]

end PoissonAlgebra
