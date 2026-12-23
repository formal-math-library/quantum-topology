import Canon.Other.Proofs.QuantumGroup.PositiveEnveloping
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# The algebra on divided powers with the higher Serre relations

For a generalised Cartan matrix and a commutative ring `R` we define the `R`-algebra on symbols
`x i n` subject to the product rule of divided powers and the higher Serre relations
`∑ (-1)^r x i r * x j n * x i s = 0` over `r + s = m`, for `i ≠ j` and `m > -n a i j`.

## Main definitions

* `Canon.GeneralizedCartanMatrix.higherSerre`: the higher Serre element.
* `Canon.DividedPresentation C R`: the algebra, with generators `x i n` and `lift`.
-/

noncomputable section

open Finset

namespace Canon

variable {I : Type*}

namespace GeneralizedCartanMatrix

variable {A : Type*} [Ring A]

/-- The higher Serre element of `x` at `(i, j)`: the alternating sum over `r + s = m` of
`x i r * x j n * x i s`. -/
def higherSerre (x : I → ℕ → A) (i j : I) (n m : ℕ) : A :=
  ∑ p ∈ antidiagonal m, (-1 : ℤ) ^ p.1 • (x i p.1 * x j n * x i p.2)

lemma map_higherSerre {B : Type*} [Ring B] (φ : A →+* B) (x : I → ℕ → A) (i j : I) (n m : ℕ) :
    φ (higherSerre x i j n m) = higherSerre (fun l a => φ (x l a)) i j n m := by
  simp [higherSerre, map_sum]

variable (C : GeneralizedCartanMatrix I)

/-- The product rule of divided powers and the higher Serre relations, for a family `x`. -/
structure IsDividedFamily (x : I → ℕ → A) : Prop where
  zero (i : I) : x i 0 = 1
  mul (i : I) (a b : ℕ) : x i a * x i b = (a + b).choose a • x i (a + b)
  serre ⦃i j : I⦄ (h : i ≠ j) (n m : ℕ) (hn : 1 ≤ n) (hm : (n : ℤ) * -C.a i j < m) :
    higherSerre x i j n m = 0

variable {C} in
/-- The image of a divided family under a ring homomorphism is one. -/
lemma IsDividedFamily.map {B : Type*} [Ring B] {y : I → ℕ → A} (h : C.IsDividedFamily y)
    (φ : A →+* B) : C.IsDividedFamily fun i n => φ (y i n) where
  zero i := by rw [h.zero, map_one]
  mul i a b := by rw [← map_mul, h.mul, map_nsmul]
  serre i j hij n m hn hm := by
    rw [← map_higherSerre, h.serre hij n m hn hm, map_zero]

end GeneralizedCartanMatrix

variable (C : GeneralizedCartanMatrix I) (R : Type*) [CommRing R]

/-- The relations of divided powers on the free algebra. -/
inductive DividedPresentationRel : FreeAlgebra R (I × ℕ) → FreeAlgebra R (I × ℕ) → Prop
  | zero (i : I) : DividedPresentationRel (FreeAlgebra.ι R (i, 0)) 1
  | mul (i : I) (a b : ℕ) : DividedPresentationRel
      (FreeAlgebra.ι R (i, a) * FreeAlgebra.ι R (i, b))
      ((a + b).choose a • FreeAlgebra.ι R (i, a + b))
  | serre (i j : I) (h : i ≠ j) (n m : ℕ) (hn : 1 ≤ n) (hm : (n : ℤ) * -C.a i j < m) :
      DividedPresentationRel
        (GeneralizedCartanMatrix.higherSerre (fun l a => FreeAlgebra.ι R (l, a)) i j n m) 0

/-- The algebra on divided powers with the product rule and the higher Serre relations. -/
def DividedPresentation : Type _ := RingQuot (DividedPresentationRel C R)

namespace DividedPresentation

instance : Ring (DividedPresentation C R) := inferInstanceAs (Ring (RingQuot _))

instance : Algebra R (DividedPresentation C R) := inferInstanceAs (Algebra R (RingQuot _))

/-- The quotient map from the free algebra. -/
def mk : FreeAlgebra R (I × ℕ) →ₐ[R] DividedPresentation C R := RingQuot.mkAlgHom R _

lemma mk_surjective : Function.Surjective (mk C R) :=
  RingQuot.mkAlgHom_surjective R (DividedPresentationRel C R)

variable {C R}

/-- The generator `x i n`. -/
def x (i : I) (n : ℕ) : DividedPresentation C R := mk C R (FreeAlgebra.ι R (i, n))

lemma isDividedFamily_x : C.IsDividedFamily (x (C := C) (R := R)) where
  zero i := (RingQuot.mkAlgHom_rel R (.zero i)).trans (map_one (mk C R))
  mul i a b := by
    have h : mk C R (FreeAlgebra.ι R (i, a) * FreeAlgebra.ι R (i, b)) =
        mk C R ((a + b).choose a • FreeAlgebra.ι R (i, a + b)) :=
      RingQuot.mkAlgHom_rel R (.mul i a b)
    simpa [x, map_nsmul] using h
  serre i j h n m hn hm := by
    have h' : mk C R (GeneralizedCartanMatrix.higherSerre
        (fun l a => FreeAlgebra.ι R (l, a)) i j n m) = mk C R 0 :=
      RingQuot.mkAlgHom_rel R (.serre i j h n m hn hm)
    rw [map_zero] at h'
    exact (GeneralizedCartanMatrix.map_higherSerre (mk C R).toRingHom _ i j n m).symm.trans h'

variable {A : Type*} [Ring A] [Algebra R A]

/-- A family with the product rule and the higher Serre relations gives a homomorphism. -/
def lift (y : I → ℕ → A) (h : C.IsDividedFamily y) : DividedPresentation C R →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun p => y p.1 p.2, fun a b hab => by
    cases hab with
    | zero i => simpa using h.zero i
    | mul i a b => simpa [map_nsmul] using h.mul i a b
    | serre i j hij n m hn hm =>
      rw [map_zero]
      refine (GeneralizedCartanMatrix.map_higherSerre
        (FreeAlgebra.lift R fun p : I × ℕ => y p.1 p.2).toRingHom _ i j n m).trans ?_
      simpa using h.serre hij n m hn hm⟩

@[simp] lemma lift_x (y : I → ℕ → A) (h : C.IsDividedFamily y) (i : I) (n : ℕ) :
    lift (R := R) y h (x i n) = y i n :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (by simp)

/-- Two homomorphisms that agree on every generator are equal. -/
@[ext] lemma algHom_ext {φ ψ : DividedPresentation C R →ₐ[R] A}
    (h : ∀ i n, φ (x i n) = ψ (x i n)) : φ = ψ :=
  RingQuot.ringQuot_ext' R φ ψ (FreeAlgebra.hom_ext (funext fun p => h p.1 p.2))

end DividedPresentation

end Canon

end
