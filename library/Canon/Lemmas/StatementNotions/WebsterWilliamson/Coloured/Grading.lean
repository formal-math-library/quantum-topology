import Canon.Lemmas.Soergel.Internal
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Coefficients

/-!
# Gradings of the cohomology of quotient stacks

The cohomology of quotient stacks is graded. Inverse images preserve the degree, and the class of a
character has degree `2`. So the coefficient of the `i`-th power of a class has degree `-2 i`.

## Main definitions

* `WebsterWilliamson.QuotientStack.FlagTheory.Grading`: gradings with these properties.

## Main results

* `WebsterWilliamson.QuotientStack.FlagTheory.Grading.coefficient_mem`: the degree of coefficients.
-/

open CategoryTheory Soergel

noncomputable section

universe w

namespace WebsterWilliamson.QuotientStack.FlagTheory

variable {k R : Type} [CommRing k] [CommRing R] (T : FlagTheory.{w} k R)

/-- A grading of the modules of quotient stacks. Inverse images preserve the degree, and the classes
of characters have degree `2`. -/
structure Grading where
  /-- The part of one degree. -/
  piece (S : QuotientStack k) (p : ℤ) : Submodule R (T.H S)
  isInternal (S : QuotientStack k) : DirectSum.IsInternal (piece S)
  pull_mem {S S' : QuotientStack k} {φ : Map S S'} (hφ : φ.IsSmooth) {p : ℤ} {x : T.H S'}
    (hx : x ∈ piece S' p) : T.pull hφ x ∈ piece S p
  mul_mem {S : QuotientStack k} (χ : Character S) {p : ℤ} {x : T.H S} (hx : x ∈ piece S p) :
    T.mul χ x ∈ piece S (p + 2)

namespace Grading

variable {T} (G : T.Grading) {S S' : QuotientStack k} {φ : Map S S'} (hφ : φ.IsSmooth)
  (χ : Character S)

/-- The projection to the part of one degree. -/
def proj (S : QuotientStack k) (p : ℤ) : Module.End R (T.H S) :=
  Internal.proj _ (G.isInternal S) p

theorem proj_mem (p : ℤ) (x : T.H S) : G.proj S p x ∈ G.piece S p :=
  Internal.proj_mem _ _ p x

variable {G} in
theorem proj_of_mem {p : ℤ} {x : T.H S} (hx : x ∈ G.piece S p) : G.proj S p x = x :=
  Internal.proj_of_mem _ _ hx

/-- A map of degree `d` commutes with the projections. -/
theorem proj_add_apply {f : T.H S →ₗ[R] T.H S'} {d : ℤ}
    (hf : ∀ p, ∀ x ∈ G.piece S p, f x ∈ G.piece S' (p + d)) (p : ℤ) (x : T.H S) :
    G.proj S' (p + d) (f x) = f (G.proj S p x) := by
  refine LinearMap.congr_fun (f := G.proj S' (p + d) ∘ₗ f) (g := f ∘ₗ G.proj S p)
    (Internal.ext_of_isInternal _ (G.isInternal S) fun q x hx ↦ ?_) x
  obtain rfl | hpq := eq_or_ne p q
  · exact (proj_of_mem (hf p x hx)).trans (congrArg f (proj_of_mem hx).symm)
  · exact (Internal.proj_of_mem_ne _ (G.isInternal S') (by simpa using hpq) (hf q x hx)).trans
      ((congrArg f (Internal.proj_of_mem_ne _ (G.isInternal S) hpq hx)).trans (map_zero f)).symm

theorem proj_pull (p : ℤ) (x : T.H S') : G.proj S p (T.pull hφ x) = T.pull hφ (G.proj S' p x) := by
  simpa using G.proj_add_apply (f := T.pull hφ) (d := 0)
    (fun p x hx ↦ (add_zero p).symm ▸ G.pull_mem hφ hx) p x

theorem pow_mul_mem (i : ℕ) {p : ℤ} {x : T.H S} (hx : x ∈ G.piece S p) :
    (T.mul χ ^ i) x ∈ G.piece S (p + 2 * i) := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, show p + 2 * (i + 1 : ℕ) = p + 2 * i + 2 by push_cast; ring]
    exact G.mul_mem χ ih

theorem eval_monomial_mem {κ : Type} [Fintype κ] (χ : κ → Character S) (e : κ → ℕ) {p : ℤ}
    {x : T.H S} (hx : x ∈ G.piece S p) :
    T.eval χ (∏ i, MvPolynomial.X i ^ e i) x ∈ G.piece S (p + 2 * ∑ i, (e i : ℤ)) := by
  classical
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simpa using hx
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, map_mul, Module.End.mul_apply, map_pow, eval_X,
      mul_add, add_left_comm, add_comm]
    exact G.pow_mul_mem (χ i) (e i) ih

variable {hφ χ} {n : ℕ} (h : Function.Bijective (T.powerSum hφ χ n))

/-- The coefficient of the `i`-th power of a class has degree `-2 i`. -/
theorem coefficient_mem (i : Fin n) {p : ℤ} {x : T.H S} (hx : x ∈ G.piece S p) :
    coefficient h i x ∈ G.piece S' (p - 2 * i) := by
  obtain ⟨y, rfl⟩ := h.2 x
  rw [coefficient_powerSum]
  have key : (fun i : Fin n ↦ G.proj S' (p - 2 * i) (y i)) = y := by
    refine h.1 (.trans ?_ (proj_of_mem hx))
    rw [powerSum_apply, powerSum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← G.proj_pull, ← G.proj_add_apply (f := T.mul χ ^ (i : ℕ)) (d := 2 * i)
      (fun p x hx ↦ G.pow_mul_mem χ i hx), sub_add_cancel]
  exact congrFun key i ▸ G.proj_mem _ _

end Grading

end WebsterWilliamson.QuotientStack.FlagTheory
