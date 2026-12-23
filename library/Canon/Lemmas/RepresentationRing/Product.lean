/-
The Clebsch–Gordan rule defines a commutative ring.
-/
import Canon.Lemmas.Chebyshev.SMulS
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The product given by the Clebsch–Gordan rule

Let `R` be a module over a commutative ring `A` with a basis `b n`, `n ≥ 0`, and with a bilinear
product such that `b m * b n = b |m - n| + b (|m - n| + 2) + ⋯ + b (m + n)`.  The linear map to a
representation ring of quantum `sl₂` that matches the bases is bijective and multiplicative.
Taking the polynomial ring with the Chebyshev polynomials `S_n`, we see that the product is
associative and commutative and that `b 0` is its unit.

## Main results

* `ComparisonTheorems.RepresentationRing.map_mul_of_clebschGordan`: the comparison with a representation
  ring.
* `ComparisonTheorems.RepresentationRing.exists_commRing_of_clebschGordan`: the commutative algebra.
* `ComparisonTheorems.RepresentationRing.existsUnique_algEquiv`: uniqueness of the representation ring.
-/

open QuantumSl2

namespace ComparisonTheorems.RepresentationRing

section Comparison

variable {A R R' : Type*} [CommRing A] [AddCommGroup R] [Module A R] [Ring R'] [Algebra A R']
  (b : Module.Basis ℕ A R) {μ : R →ₗ[A] R →ₗ[A] R} {V : ℕ → R'}

/-- The linear map that sends the basis `b n` to the elements `V n` of a representation ring is
multiplicative. -/
theorem map_mul_of_clebschGordan
    (hμ : ∀ m n, μ (b m) (b n) = ∑ j ∈ Finset.range (min m n + 1), b (Nat.dist m n + 2 * j))
    (hV : IsRepresentationRing A V) {φ : R →ₗ[A] R'} (hφ : ∀ n, φ (b n) = V n) (x y : R) :
    φ (μ x y) = φ x * φ y := by
  have key : μ.compr₂ φ = (LinearMap.mul A R').compl₁₂ φ φ := b.ext fun m => b.ext fun n => by
    rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', hμ, hφ, hφ, hV.mul,
      map_sum]
    exact Finset.sum_congr rfl fun j _ => hφ _
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

/-- The linear equivalence that sends the basis `b n` to the elements `V n` of a representation
ring. -/
noncomputable def equivOfIsRepresentationRing (hV : IsRepresentationRing A V) : R ≃ₗ[A] R' :=
  b.equiv (Module.Basis.mk hV.linearIndependent hV.span_range.ge) (Equiv.refl ℕ)

/-- The values on the basis. -/
theorem equivOfIsRepresentationRing_apply (hV : IsRepresentationRing A V) (n : ℕ) :
    equivOfIsRepresentationRing b hV (b n) = V n := by
  rw [equivOfIsRepresentationRing, Module.Basis.equiv_apply, Module.Basis.mk_apply,
    Equiv.refl_apply]

end Comparison

/-- The unit of a representation ring is `V 0`. -/
theorem isRepresentationRing_zero {A R : Type*} [CommRing A] [Ring R] [Algebra A R] {V : ℕ → R}
    (hV : IsRepresentationRing A V) : V 0 = 1 := by
  have e : LinearMap.mulLeft A (V 0) = LinearMap.id :=
    (Module.Basis.mk hV.linearIndependent hV.span_range.ge).ext fun n => by
      rw [Module.Basis.mk_apply, LinearMap.mulLeft_apply, LinearMap.id_apply, hV.mul, Nat.zero_min,
        Finset.sum_range_one, Nat.dist_zero_left, mul_zero, add_zero]
  simpa using LinearMap.congr_fun e 1

/-- **Uniqueness of the representation ring**: there is one isomorphism of algebras that matches the
elements `V n` of two of them. -/
theorem existsUnique_algEquiv {A R R' : Type*} [CommRing A] [Ring R] [Algebra A R] [Ring R']
    [Algebra A R'] {V : ℕ → R} {V' : ℕ → R'} (hV : IsRepresentationRing A V)
    (hV' : IsRepresentationRing A V') : ∃! f : R ≃ₐ[A] R', ∀ n, f (V n) = V' n := by
  let b := Module.Basis.mk hV.linearIndependent hV.span_range.ge
  have hb : ∀ n, b n = V n := fun n => Module.Basis.mk_apply _ _ n
  let φ := equivOfIsRepresentationRing b hV'
  have hφ : ∀ n, φ (V n) = V' n := fun n => hb n ▸ equivOfIsRepresentationRing_apply b hV' n
  have h1 : φ 1 = 1 := by
    rw [← isRepresentationRing_zero hV, hφ, isRepresentationRing_zero hV']
  have hmul : ∀ x y, φ (x * y) = φ x * φ y :=
    map_mul_of_clebschGordan b (μ := LinearMap.mul A R) (fun m n => by
      simp only [LinearMap.mul_apply', hb, hV.mul]) hV' (φ := φ.toLinearMap) fun n => by
      rw [hb]; exact hφ n
  refine ⟨AlgEquiv.ofLinearEquiv φ h1 hmul, hφ, fun g hg => AlgEquiv.ext fun x => ?_⟩
  have e : g.toLinearMap = φ.toLinearMap := b.ext fun n => by
    rw [hb]; exact (hg n).trans (hφ n).symm
  exact LinearMap.congr_fun e x

/-- **The algebra given by the Clebsch–Gordan rule**: a module with a bilinear product that
satisfies the rule on a basis is a commutative algebra, with the first basis element as unit, and it
is a representation ring. -/
theorem exists_commRing_of_clebschGordan {A : Type*} {R : Type*} [CommRing A] [AddCommGroup R]
    [Module A R] (b : Module.Basis ℕ A R) {μ : R →ₗ[A] R →ₗ[A] R}
    (hμ : ∀ m n, μ (b m) (b n) = ∑ j ∈ Finset.range (min m n + 1), b (Nat.dist m n + 2 * j)) :
    ∃ e : R ≃ₗ[A] Polynomial A, (∀ x y, e (μ x y) = e x * e y) ∧ e (b 0) = 1 ∧
      IsRepresentationRing A fun n => e (b n) := by
  have hS : IsRepresentationRing A fun n : ℕ => Polynomial.Chebyshev.S A n :=
    ⟨Polynomial.Chebyshev.linearIndependent_S A, Polynomial.Chebyshev.span_range_S A,
      fun m n => Polynomial.Chebyshev.S_mul_S A m n⟩
  have he := equivOfIsRepresentationRing_apply b hS
  refine ⟨equivOfIsRepresentationRing b hS, map_mul_of_clebschGordan b hμ hS
    (φ := (equivOfIsRepresentationRing b hS).toLinearMap) he, ?_, ?_⟩
  · rw [he, Nat.cast_zero, Polynomial.Chebyshev.S_zero]
  · simpa only [he] using hS

end ComparisonTheorems.RepresentationRing
