import Canon.Soergel.Singular.BraidComplex
import Canon.Lemmas.Soergel.Singular.Homogeneous

/-!
# The variables of `R^μ` as polynomials in the strands of the cable

For a colouring `c` of the variables by slots, the polynomial of a slot is the product of `T - x`
over its variables, and the variable `(s, r)` of `R^μ` becomes its coefficient of `T ^ r`.

## Main definitions

* `Soergel.Singular.blockPoly`, `Soergel.Singular.blockVar`.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

variable (k : Type) [CommRing k] {N n : ℕ}

/-- The monic polynomial whose roots are the variables of colour `s`. -/
def blockPoly (c : Fin N → Fin n) (s : Fin n) : (MvPolynomial (Fin N) k)[X] :=
  ∏ x ∈ Finset.univ.filter (fun x => c x = s), (X - C (MvPolynomial.X x))

/-- A variable of `R^μ` as a polynomial in the variables of the strands. -/
def blockVar (c : Fin N → Fin n) (μ : Fin n → ℕ) (y : ColourVar μ) : MvPolynomial (Fin N) k :=
  (blockPoly k c y.1).coeff (y.2 : ℕ)

/-- The polynomial of a slot is monic. -/
theorem monic_blockPoly (c : Fin N → Fin n) (s : Fin n) : (blockPoly k c s).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

variable {k}

/-- A product of `T - x` over `n` variables of degree two is homogeneous of degree `2 n`. -/
theorem isHomogeneousPoly_prod_X_sub_C (S : Finset (Fin N)) :
    IsHomogeneousPoly (MvPolynomial.weightedHomogeneousSubmodule k fun _ : Fin N => (2 : ℤ))
      (2 * S.card) (∏ x ∈ S, (X - C (MvPolynomial.X x : MvPolynomial (Fin N) k))) := by
  classical
  have : SetLike.GradedMonoid
      (MvPolynomial.weightedHomogeneousSubmodule k fun _ : Fin N => (2 : ℤ)) :=
    MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid
  induction S using Finset.induction_on with
  | empty =>
    intro t
    rw [Finset.prod_empty, coeff_one]
    split_ifs with h
    · subst h
      simp only [Finset.card_empty]
      exact mem_of_eq SetLike.GradedOne.one_mem (by norm_num)
    · exact zero_mem _
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have h1 : (MvPolynomial.X x : MvPolynomial (Fin N) k) ∈
        MvPolynomial.weightedHomogeneousSubmodule k (fun _ : Fin N => (2 : ℤ)) 2 :=
      (MvPolynomial.mem_weightedHomogeneousSubmodule k _ _ _).mpr
        (MvPolynomial.isWeightedHomogeneous_X k _ x)
    convert (IsHomogeneousPoly.X_sub_C h1).mul ih using 1
    push_cast
    ring

/-- The variables of `R^μ` are homogeneous of their degrees. -/
theorem isWeightedHomogeneous_blockVar (c : Fin N → Fin n) (μ : Fin n → ℕ)
    (hc : ∀ s, (Finset.univ.filter fun x => c x = s).card = μ s) (y : ColourVar μ) :
    MvPolynomial.IsWeightedHomogeneous (fun _ : Fin N => (2 : ℤ)) (blockVar k c μ y)
      (colourWeight μ y) := by
  have h := isHomogeneousPoly_prod_X_sub_C (k := k) (Finset.univ.filter fun x => c x = y.1)
    (y.2 : ℕ)
  rw [hc y.1, MvPolynomial.mem_weightedHomogeneousSubmodule] at h
  unfold colourWeight blockVar blockPoly
  convert h using 1
  ring

end Soergel.Singular
