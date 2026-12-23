import Canon.FurtherTheory.TwoSidedIntegral
import Canon.Lemmas.HandleCalculus.TripletBracket.Cotraces
import Canon.Lemmas.Trisection.StateSum

/-!
# The trisection bracket and the normalised integrals

The state sum of a trisection diagram is often written with the two-sided integrals `Λ` of counit
`1` on the curves, in place of the cotraces of the trisection bracket.  A cotrace of an involutory
Hopf algebra is its dimension times `Λ`, so the two sums differ by a factor that depends on the
genus only.

## Main result

* `Trisection.Code.bracket_eq_pow_mul_stateSum`.
-/

universe u

open Coalgebra WithConv Module

namespace Trisection.Code

variable {k A B C : Type u} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C] {g : ℕ}

/-- The state sum with multiples of elements on the curves. -/
theorem stateSum_smul (D : Code g) (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] A →ₗ[k] k) (x y z : k) (ΛA : A) (ΛB : B) (ΛC : C) :
    D.stateSum P Q R (x • ΛA) (y • ΛB) (z • ΛC) = (x * y * z) ^ g * D.stateSum P Q R ΛA ΛB ΛC := by
  have h {X : Type u} [Ring X] [HopfAlgebra k X] (f : Fin g → WithConv (X →ₗ[k] k)) (c : k)
      (Λ : X) : ∏ i, f i (c • Λ) = c ^ g * ∏ i, f i Λ := by
    simp only [map_smul, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  simp only [stateSum, h, Finset.mul_sum, mul_pow]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- The trisection bracket is `(dim A * dim B * dim C) ^ g` times the state sum with the two-sided
integrals of counit `1` on the curves. -/
theorem bracket_eq_pow_mul_stateSum [CharZero k] (hA : Hopf.IsInvolutory k A)
    (hB : Hopf.IsInvolutory k B) (hC : Hopf.IsInvolutory k C) (D : Code g)
    (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k) {ΛA : A} {ΛB : B}
    {ΛC : C} (hΛA : FurtherTheory.IsTwoSidedIntegral k ΛA)
    (hΛB : FurtherTheory.IsTwoSidedIntegral k ΛB) (hΛC : FurtherTheory.IsTwoSidedIntegral k ΛC)
    (h1A : counit (R := k) ΛA = 1) (h1B : counit (R := k) ΛB = 1) (h1C : counit (R := k) ΛC = 1) :
    D.bracket P Q R =
      ((finrank k A : k) * finrank k B * finrank k C) ^ g * D.stateSum P Q R ΛA ΛB ΛC := by
  have h {X : Type u} [Ring X] [HopfAlgebra k X] [FiniteDimensional k X]
      (hX : Hopf.IsInvolutory k X) {Λ : X} (hΛ : FurtherTheory.IsTwoSidedIntegral k Λ)
      (h1 : counit (R := k) Λ = 1) : Hopf.regularElement k X = (finrank k X : k) • Λ :=
    HandleCalculus.regularElement_eq_of_isRightIntegral hX
      (fun x => by rw [smul_mul_assoc, hΛ.2 x, smul_comm])
      (by rw [map_smul, h1, smul_eq_mul, mul_one])
  rw [bracket_eq_stateSum, h hA hΛA h1A, h hB hΛB h1B, h hC hΛC h1C, stateSum_smul]

end Trisection.Code
