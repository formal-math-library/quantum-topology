/-
The evaluation of Wehrli's category is faithful.
-/
import Canon.Lemmas.StatementNotions.Mutation.EmptySmoothing
import Canon.Lemmas.StatementNotions.Mutation.EvaluationFunctor
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# The evaluation in Laurent polynomials is faithful

In the Laurent polynomials over `𝔽₂` in a variable `s`, with `u` a square root of `s`, the `n`-th
power of the sphere with three dots evaluates to `s ^ n`.  So the evaluation is injective on the
endomorphisms of the empty smoothing, and, as every identity is cut by the empty smoothing, on
all morphisms between
smoothings without boundary points.

## Main results

* `KhovanovB.Wehrli.evalMatrix_injective`: equal matrices give equal morphisms.
-/

open CategoryTheory BarNatan Finset

noncomputable section

namespace KhovanovB.Wehrli

section

variable {R : Type} [CommRing R] [Algebra (ZMod 2) R] (u : Rˣ) {O O' : Smoothing 0}

/-- The matrix of a sum. -/
theorem evalMatrix_map_add (f g : CobEll.of O ⟶ CobEll.of O') :
    evalMatrix u O O' (f + g) = evalMatrix u O O' f + evalMatrix u O O' g := by
  conv_lhs => rw [← (CobEll.quotient 0).map_preimage f, ← (CobEll.quotient 0).map_preimage g]
  exact (congrArg (evalMatrix u O O') (CobEll.quotient 0).map_add.symm).trans
    ((evalMatrix_map u _).trans (map_add _ _ _))

/-- The matrix of a multiple. -/
theorem evalMatrix_map_smul (r : ZMod 2) (f : CobEll.of O ⟶ CobEll.of O') :
    evalMatrix u O O' (r • f) = r • evalMatrix u O O' f := by
  conv_lhs => rw [← (CobEll.quotient 0).map_preimage f]
  exact (evalMatrix_map u (r • (CobEll.quotient 0).preimage f)).trans (map_smul _ _ _)

/-- The evaluation as a linear map. -/
def evalLinear (O O' : Smoothing 0) :
    (CobEll.of O ⟶ CobEll.of O') →ₗ[ZMod 2] Matrix (Finset O.Loop) (Finset O'.Loop) R where
  toFun := evalMatrix u O O'
  map_add' := evalMatrix_map_add u
  map_smul' := evalMatrix_map_smul u

/-- The sphere with three dots, `n` times, evaluates to `u ^ (2 n)`. -/
theorem evalMatrix_threePow (n : ℕ) (S S' : Finset (Smoothing.circles 0).Loop) :
    evalMatrix u _ _ (CobEll.threePow n) S S' = (u : R) ^ (2 * n) := by
  have : Subsingleton (Finset (Smoothing.circles 0).Loop) :=
    ⟨fun _ _ => Finset.ext fun x => isEmptyElim x⟩
  have hadd : ∀ s c, (DottedCobordism.id (Smoothing.circles 0)).withClosed (c ::ₘ s) =
      ((DottedCobordism.id (Smoothing.circles 0)).withClosed s).addClosed c.1 c.2 := fun _ _ => rfl
  induction n with
  | zero =>
    rw [show CobEll.threePow 0 = 𝟙 _ from CobEll.scalar_zero, evalMatrix_id,
      Subsingleton.elim S S', Matrix.one_apply_eq, mul_zero, pow_zero]
  | succ n ih =>
    rw [CobEll.threePow, CobEll.scalar, Multiset.replicate_succ, hadd, evalMatrix_homMk,
      Matrix.of_apply, dotEntry_addClosed]
    rw [CobEll.threePow, CobEll.scalar, evalMatrix_homMk, Matrix.of_apply] at ih
    rw [ih]
    have h3 : (3 : R) = 1 := by linear_combination two_eq_zero_of_algebra (R := R)
    simp only [dotValue, loadValue, Nat.cast_ofNat, pow_zero, one_mul, add_zero, Nat.zero_ne_one,
      if_false, if_true, h3]
    calc (u : R) ^ 3 * ((u⁻¹ : Rˣ) : R) * (u : R) ^ (2 * n)
        = (u : R) ^ (2 * (n + 1)) * ((u : R) * ((u⁻¹ : Rˣ) : R)) := by ring
      _ = _ := by rw [Units.mul_inv, mul_one]

end

/-- The Laurent polynomials over `𝔽₂` in a variable `s`, with a square root of `s` adjoined. -/
abbrev RootRing : Type :=
  QuadraticAlgebra (LaurentPolynomial (ZMod 2)) (LaurentPolynomial.T 1) 0

/-- The square root of the variable, as a unit. -/
def rootVar : RootRingˣ where
  val := ⟨0, 1⟩
  inv := ⟨0, LaurentPolynomial.T (-1)⟩
  val_inv := by
    refine QuadraticAlgebra.ext ?_ ?_
    · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one, zero_mul, zero_add, mul_one,
        ← LaurentPolynomial.T_add]
      rfl
    · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
      ring
  inv_val := by
    refine QuadraticAlgebra.ext ?_ ?_
    · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one, zero_mul, zero_add, mul_one,
        ← LaurentPolynomial.T_add]
      rfl
    · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
      ring

/-- An even power of the square root is a power of the variable. -/
theorem rootVar_pow (n : ℕ) :
    (rootVar : RootRing) ^ (2 * n) = algebraMap (LaurentPolynomial (ZMod 2)) RootRing
      (LaurentPolynomial.T n) := by
  have h : (rootVar : RootRing) ^ 2 = algebraMap (LaurentPolynomial (ZMod 2)) RootRing
      (LaurentPolynomial.T 1) := by
    refine QuadraticAlgebra.ext ?_ ?_ <;> simp [rootVar, sq]
  rw [pow_mul, h, ← map_pow, LaurentPolynomial.T_pow, mul_one]

variable {O O' : Smoothing 0}

/-- An endomorphism of the empty smoothing with zero matrix is zero. -/
theorem eq_zero_of_evalMatrix_empty
    (f : CobEll.of (Smoothing.circles 0) ⟶ CobEll.of (Smoothing.circles 0))
    (h : evalMatrix rootVar _ _ f = 0) : f = 0 := by
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (CobEll.mem_span_threePow f)
  suffices hc : c = 0 by rw [hc, Finsupp.sum_zero_index]
  have hsum := congrArg (fun M => (M ∅ ∅).re)
    ((map_finsuppSum (evalLinear rootVar _ _) c _).symm.trans h)
  have hev : ∀ n : ℕ, evalLinear rootVar _ _ (CobEll.threePow n) ∅ ∅ =
      algebraMap (LaurentPolynomial (ZMod 2)) RootRing (LaurentPolynomial.T (n : ℤ)) := fun n =>
    (evalMatrix_threePow rootVar n ∅ ∅).trans (rootVar_pow n)
  simp only [Finsupp.sum, Matrix.sum_apply, map_smul, Matrix.smul_apply, Matrix.zero_apply, hev,
    ← QuadraticAlgebra.reₗ_apply, map_sum] at hsum
  ext a
  have hc := congrArg (fun p : LaurentPolynomial (ZMod 2) => p.coeff (a : ℤ)) hsum
  simpa [AddMonoidAlgebra.coeff_sum, Finset.sum_ite_eq', eq_comm] using hc

/-- A morphism with zero matrix is zero. -/
theorem eq_zero_of_evalMatrix (f : CobEll.of O ⟶ CobEll.of O')
    (h : evalMatrix rootVar O O' f = 0) : f = 0 := by
  suffices key : ∀ x : CobEll.of O ⟶ CobEll.of O, ∀ y : CobEll.of O' ⟶ CobEll.of O',
      x ≫ f ≫ y = 0 by simpa using key (𝟙 _) (𝟙 _)
  intro x y
  induction CobEll.mem_span_through x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl⟩ := hx
    induction CobEll.mem_span_through y using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a', b', rfl⟩ := hy
      have h0 : b ≫ f ≫ a' = 0 := eq_zero_of_evalMatrix_empty _ (by
        rw [evalMatrix_comp, evalMatrix_comp, h, Matrix.zero_mul, Matrix.mul_zero])
      calc (a ≫ b) ≫ f ≫ a' ≫ b' = a ≫ (b ≫ f ≫ a') ≫ b' := by simp only [Category.assoc]
        _ = 0 := by rw [h0, Limits.zero_comp, Limits.comp_zero]
    | zero => simp
    | add y z _ _ hy hz => simp only [Preadditive.comp_add, hy, hz, add_zero]
    | smul c y _ hy => simp only [Linear.comp_smul, hy, smul_zero]
  | zero => simp
  | add x z _ _ hx hz => simp only [Preadditive.add_comp, hx, hz, add_zero]
  | smul c x _ hx => simp only [Linear.smul_comp, hx, smul_zero]

/-- **The evaluation is faithful**: morphisms with equal matrices are equal. -/
theorem evalMatrix_injective : Function.Injective (evalMatrix rootVar O O') := by
  intro f g h
  have h2 : f + g = 0 := eq_zero_of_evalMatrix _ (by
    rw [evalMatrix_map_add, h, ← evalMatrix_map_add, CobEll.add_self, evalMatrix_zero])
  calc f = f + (g + g) := by rw [CobEll.add_self, add_zero]
    _ = g := by rw [← add_assoc, h2, zero_add]

end KhovanovB.Wehrli
