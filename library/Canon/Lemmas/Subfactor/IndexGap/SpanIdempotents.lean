import Canon.Lemmas.Algebra.StarSemisimple
import Canon.Lemmas.Subfactor.EvenPartForm
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Basis

/-!
# Finite-dimensional algebras with a definite involution are spanned by idempotents

Let `B` be a complex algebra with a definite involution (a finite sum `∑ a⋆ a` vanishes only if
every `a` does) and `A` a subalgebra of finite dimension that is closed under the involution.
Then `A` is semisimple: its Jacobson radical is nilpotent, and a definite involution leaves no
nilpotent ideal. By the Wedderburn–Artin theorem over the complex numbers `A` is a finite product
of matrix algebras, and a matrix algebra is spanned by the idempotents `E j j` and
`E j j + E j k`. So every element of `A` is a linear combination of idempotents of `A`.

This is used for the relative commutant `N' ∩ M` of a subfactor of finite index: an identity that
is linear in an element of `N' ∩ M` need only be checked on idempotents.

## Main results

* `Subfactor.isSemisimpleRing_of_starMem`: `A` is a semisimple ring.
* `Subfactor.pi_matrix_mem_span_idempotents`: a finite product of matrix algebras over a field is
  spanned by its idempotents.
* `Subfactor.mem_span_idempotents_of_finiteDimensional`: every element of `A` lies in the span of
  the idempotents of `A`.
-/

universe u

namespace Subfactor

/-- Every element of a finite product of matrix algebras over a field is a linear combination of
idempotents: the matrix units `E j j` and the sums `E j j + E j k` are idempotent. -/
theorem pi_matrix_mem_span_idempotents {F : Type*} [Field F] {n : ℕ} (d : Fin n → ℕ)
    (x : ∀ i, Matrix (Fin (d i)) (Fin (d i)) F) :
    x ∈ Submodule.span F {p : ∀ i, Matrix (Fin (d i)) (Fin (d i)) F | p * p = p} := by
  classical
  let ι : ∀ i, Matrix (Fin (d i)) (Fin (d i)) F →ₗ[F] ∀ i, Matrix (Fin (d i)) (Fin (d i)) F :=
    LinearMap.single F (fun i => Matrix (Fin (d i)) (Fin (d i)) F)
  have hmul : ∀ (i : Fin n) (a b : Matrix (Fin (d i)) (Fin (d i)) F),
      ι i a * ι i b = ι i (a * b) := by
    intro i a b
    show (Pi.single i a : ∀ i, Matrix (Fin (d i)) (Fin (d i)) F) * Pi.single i b =
      Pi.single i (a * b)
    exact (Pi.single_mul (α := fun i => Matrix (Fin (d i)) (Fin (d i)) F) i a b).symm
  have hdiag : ∀ (i : Fin n) (j : Fin (d i)), ι i (Matrix.single j j (1 : F)) ∈
      {p : ∀ i, Matrix (Fin (d i)) (Fin (d i)) F | p * p = p} := by
    intro i j
    show ι i _ * ι i _ = _
    rw [hmul, Matrix.single_mul_single_same, mul_one]
  have hunit : ∀ (i : Fin n) (j k : Fin (d i)), ι i (Matrix.single j k (1 : F)) ∈
      Submodule.span F {p : ∀ i, Matrix (Fin (d i)) (Fin (d i)) F | p * p = p} := by
    intro i j k
    by_cases hjk : j = k
    · subst hjk
      exact Submodule.subset_span (hdiag i j)
    · have h : ι i (Matrix.single j k (1 : F)) =
          ι i (Matrix.single j j (1 : F) + Matrix.single j k (1 : F)) -
            ι i (Matrix.single j j (1 : F)) := by
        rw [map_add, add_sub_cancel_left]
      rw [h]
      refine Submodule.sub_mem _ (Submodule.subset_span ?_) (Submodule.subset_span (hdiag i j))
      show ι i _ * ι i _ = _
      rw [hmul]
      congr 1
      simp [add_mul, mul_add, Matrix.single_mul_single_of_ne, Ne.symm hjk]
  have hmat : ∀ (i : Fin n) (m : Matrix (Fin (d i)) (Fin (d i)) F), ι i m ∈
      Submodule.span F {p : ∀ i, Matrix (Fin (d i)) (Fin (d i)) F | p * p = p} := by
    intro i m
    rw [Matrix.matrix_eq_sum_single m, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    have h : Matrix.single j k (m j k) = m j k • Matrix.single j k (1 : F) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [h, map_smul]
    exact Submodule.smul_mem _ _ (hunit i j k)
  rw [← Finset.univ_sum_single x]
  exact Submodule.sum_mem _ fun i _ => hmat i (x i)

variable {B : Type u} [Ring B] [Algebra ℂ B] [StarRing B] [IsStarDefinite B]

/-- A subalgebra of finite dimension of a complex algebra with a definite involution, closed
under the involution, is a semisimple ring. -/
theorem isSemisimpleRing_of_starMem (A : Subalgebra ℂ B) (hA : ∀ a ∈ A, star a ∈ A)
    [FiniteDimensional ℂ A] : IsSemisimpleRing A := by
  let _ := starRingOfStarMem A hA
  have hdef := isStarDefinite_of_starMem A hA
  have : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
  exact Canon.isSemisimpleRing_of_star_mul_self_eq_zero fun a h =>
    hdef.eq_zero_of_sum_star_mul_self (fun _ : Unit => a) (by simpa using h) ()

/-- In a complex algebra with a definite involution, a finite-dimensional subalgebra closed
under the involution is spanned by its idempotents. -/
theorem mem_span_idempotents_of_finiteDimensional (A : Subalgebra ℂ B) (hA : ∀ a ∈ A, star a ∈ A)
    [FiniteDimensional ℂ ↥A] {x : B} (hx : x ∈ A) :
    x ∈ Submodule.span ℂ {p : B | p ∈ A ∧ p * p = p} := by
  have := isSemisimpleRing_of_starMem A hA
  obtain ⟨n, d, -, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A
  have h := Submodule.apply_mem_span_image_of_mem_span
    (A.val.toLinearMap.comp e.symm.toLinearMap) (pi_matrix_mem_span_idempotents d (e ⟨x, hx⟩))
  have hx' : (A.val.toLinearMap.comp e.symm.toLinearMap) (e ⟨x, hx⟩) = x := by simp
  rw [hx'] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨(e.symm p).2, ?_⟩
  have hpp : e.symm p * e.symm p = e.symm p := by rw [← map_mul, hp]
  exact congrArg Subtype.val hpp

end Subfactor
