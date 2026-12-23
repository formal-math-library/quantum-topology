/-
The ring of formal sums of homogeneous elements of a graded commutative algebra.
-/
import Canon.Lemmas.RingTheory.GradedCompletionAction
import Canon.Lemmas.RingTheory.GradedCompletion
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Formal sums of homogeneous elements form a ring

For a commutative algebra `A` with a multiplicative family of submodules `𝒜 : ℕ → Submodule R A`,
the formal sums `a₀ + a₁ + ⋯` with `a_d ∈ 𝒜 d`, kept as the families of their terms, are
multiplied by collecting the terms of equal degree (`GradedBilin.cauchyMul`); this product is
associative and commutative with unit `GradedBilin.cauchyOne`.  Sending a family to the power
series with these coefficients turns it into the product of `GradedCompletion 𝒜`
(`GradedBilin.mk_cauchyMul`, `GradedBilin.mk_cauchyOne`), and a formal sum whose term of degree
zero is `1` has an inverse (`GradedBilin.exists_cauchyMul_eq_one`).
-/

open Finset

namespace GradedBilin

section Symmetric

variable {R A N : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid N]
  [Module R N]

/-- The extension of a symmetric degree-adding bilinear map to formal sums is symmetric. -/
theorem extend_comm (𝒜 : ℕ → Submodule R A) (𝒩 : ℕ → Submodule R N) (B : A →ₗ[R] A →ₗ[R] N)
    (hB : ∀ p q, ∀ a ∈ 𝒜 p, ∀ x ∈ 𝒜 q, B a x ∈ 𝒩 (p + q)) (h : ∀ a b, B a b = B b a)
    (a b : (d : ℕ) → 𝒜 d) : extend 𝒜 𝒜 𝒩 B hB a b = extend 𝒜 𝒜 𝒩 B hB b a := by
  funext n
  apply Subtype.ext
  rw [extend_apply, extend_apply,
    ← Finset.Nat.sum_antidiagonal_swap (f := fun p => B (b p.1) (a p.2))]
  exact Finset.sum_congr rfl fun p _ => h _ _

end Symmetric

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
  [SetLike.GradedMonoid 𝒜]

/-- The multiplication of a graded algebra, as a bilinear map, adds degrees. -/
theorem mul_mem_add (p q : ℕ) (a : A) (ha : a ∈ 𝒜 p) (x : A) (hx : x ∈ 𝒜 q) :
    LinearMap.mul R A a x ∈ 𝒜 (p + q) :=
  SetLike.mul_mem_graded ha hx

/-- The product of formal sums of homogeneous elements of a graded algebra, as a bilinear map:
the term of degree `n` of the product is `∑_{p + q = n} a_p * b_q`. -/
def cauchyMul : ((d : ℕ) → 𝒜 d) →ₗ[R] ((d : ℕ) → 𝒜 d) →ₗ[R] ((d : ℕ) → 𝒜 d) :=
  extend 𝒜 𝒜 𝒜 (LinearMap.mul R A) (mul_mem_add 𝒜)

/-- The formal sum whose only term is `1`, in degree zero. -/
def cauchyOne : (d : ℕ) → 𝒜 d :=
  Pi.single 0 ⟨1, SetLike.GradedOne.one_mem⟩

/-- The term of degree `n` of a product of formal sums. -/
theorem cauchyMul_apply (a b : (d : ℕ) → 𝒜 d) (n : ℕ) :
    ((cauchyMul 𝒜 a b n : 𝒜 n) : A) = ∑ p ∈ antidiagonal n, (a p.1 : A) * (b p.2 : A) :=
  rfl

/-- The terms of the unit formal sum. -/
theorem cauchyOne_apply (n : ℕ) : ((cauchyOne 𝒜 n : 𝒜 n) : A) = if n = 0 then 1 else 0 := by
  unfold cauchyOne
  by_cases h : n = 0
  · subst h
    rw [Pi.single_eq_same, if_pos rfl]
  · rw [Pi.single_eq_of_ne h, if_neg h]
    rfl

/-- The product of formal sums is associative. -/
theorem cauchyMul_assoc (a b c : (d : ℕ) → 𝒜 d) :
    cauchyMul 𝒜 (cauchyMul 𝒜 a b) c = cauchyMul 𝒜 a (cauchyMul 𝒜 b c) :=
  (extend_extend_assoc 𝒜 𝒜 𝒜 𝒜 𝒜 𝒜 _ _ _ _ _ _ _ _
    (fun c a x => (mul_assoc c a x).symm) a b c).symm

/-- The product of formal sums is commutative. -/
theorem cauchyMul_comm (a b : (d : ℕ) → 𝒜 d) : cauchyMul 𝒜 a b = cauchyMul 𝒜 b a :=
  extend_comm 𝒜 𝒜 _ _ (fun a b => mul_comm a b) a b

/-- The unit formal sum is a unit for the product. -/
theorem cauchyOne_mul (a : (d : ℕ) → 𝒜 d) : cauchyMul 𝒜 (cauchyOne 𝒜) a = a := by
  funext n
  apply Subtype.ext
  exact (extend_single_zero 𝒜 𝒜 𝒜 (LinearMap.mul R A) (mul_mem_add 𝒜)
    ⟨1, SetLike.GradedOne.one_mem⟩ a n).trans (one_mul _)

/-- The power series of a product of formal sums is the product of the power series. -/
theorem mk_cauchyMul (a b : (d : ℕ) → 𝒜 d) :
    GradedCompletion.mk 𝒜 (cauchyMul 𝒜 a b)
      = GradedCompletion.mk 𝒜 a * GradedCompletion.mk 𝒜 b := by
  apply GradedCompletion.ext
  intro d
  rw [GradedCompletion.component_mk, GradedCompletion.component_mul, cauchyMul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [GradedCompletion.component_mk, GradedCompletion.component_mk]

/-- The power series of the unit formal sum is `1`. -/
theorem mk_cauchyOne : GradedCompletion.mk 𝒜 (cauchyOne 𝒜) = 1 := by
  apply GradedCompletion.ext
  intro d
  rw [GradedCompletion.component_mk, GradedCompletion.component_one, cauchyOne_apply]

/-- Two formal sums with the same power series are equal. -/
theorem mk_injective : Function.Injective (GradedCompletion.mk 𝒜) :=
  (GradedCompletion.equivPi 𝒜).symm.injective

/-- A formal sum of homogeneous elements whose term of degree zero is `1` has an inverse for the
product. -/
theorem exists_cauchyMul_eq_one (x : (d : ℕ) → 𝒜 d) (hx : ((x 0 : 𝒜 0) : A) = 1) :
    ∃ y : (d : ℕ) → 𝒜 d, cauchyMul 𝒜 x y = cauchyOne 𝒜 := by
  have hu : IsUnit (GradedCompletion.mk 𝒜 x) :=
    GradedCompletion.isUnit_of_component_zero_eq_one _
      (by rw [GradedCompletion.component_mk, hx])
  obtain ⟨z, hz⟩ := hu.exists_right_inv
  refine ⟨GradedCompletion.equivPi 𝒜 z, mk_injective 𝒜 ?_⟩
  rw [mk_cauchyMul, mk_cauchyOne]
  have hz' : GradedCompletion.mk 𝒜 (GradedCompletion.equivPi 𝒜 z) = z :=
    (GradedCompletion.equivPi 𝒜).symm_apply_apply z
  rw [hz', hz]

end GradedBilin
