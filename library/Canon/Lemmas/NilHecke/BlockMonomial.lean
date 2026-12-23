import Canon.Lemmas.NilHecke.BlockTwist
import Canon.Lemmas.NilHecke.StrandRep
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Polynomials in the dots of the nilHecke algebra

The polynomials in the dots form the image of an algebra map into `NilHecke.StrandAlgebra k n`
(`NilHecke.exists_dotAlgHom`); it acts on polynomials by multiplication, commutes with the
derivations that square the variables, with the crossings that fix the polynomial and with the
blocks of strands that do (`NilHecke.commute_dotAlgHom_crossing`,
`NilHecke.commute_dotAlgHom_strandShift`).
-/

noncomputable section

open MvPolynomial

/-- A derivation of an algebra with `x ↦ x²` on the images of the variables commutes with a map
out of polynomials with the derivation that squares the variables. -/
theorem MvPolynomial.algHom_derivation_of_sq {R σ A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)} (hD : ∀ i, D (X i) = X i ^ 2)
    {DA : A →ₗ[R] A} (hA : ∀ a b, DA (a * b) = DA a * b + a * DA b)
    (φ : MvPolynomial σ R →ₐ[R] A) (hx : ∀ i, DA (φ (X i)) = φ (X i) ^ 2)
    (f : MvPolynomial σ R) : DA (φ f) = φ (D f) := by
  have h1 : DA 1 = 0 := by simpa using hA 1 1
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [← algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap, map_zero,
      Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, hA, hp, hx, Derivation.leibniz, hD, smul_eq_mul, smul_eq_mul, map_add,
      ← map_pow, ← map_mul, ← map_mul, add_comm, mul_comm (X i)]

namespace NilHecke

variable {k : Type*} [CommRing k]

/-- Polynomials in the dots, as an algebra map. -/
theorem exists_dotAlgHom (n : ℕ) :
    ∃ φ : MvPolynomial (Fin n) k →ₐ[k] StrandAlgebra k n, ∀ i, φ (X i) = dot k i := by
  let B := Algebra.adjoin k (Set.range (dot (n := n) k))
  have hB : IsMulCommutative B := Algebra.isMulCommutative_adjoin k (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    simp only [dot, ← map_mul]
    exact RingQuot.mkAlgHom_rel k (StrandRel.dot_comm i j))
  let _ : CommSemiring B := { (inferInstance : Semiring B) with mul_comm := hB.is_comm.comm }
  exact ⟨B.val.comp (aeval fun i => ⟨dot k i, Algebra.subset_adjoin ⟨i, rfl⟩⟩),
    fun i => by simp⟩

section General

variable [IsDomain k] {n : ℕ} {φ : MvPolynomial (Fin n) k →ₐ[k] StrandAlgebra k n}
  (hφ : ∀ i, φ (X i) = dot k i)
  {ρ : StrandAlgebra k n →ₐ[k] Module.End k (MvPolynomial (Fin n) k)}
  (hρ : Function.Injective ρ) (hx : ∀ i, ρ (dot k i) = LinearMap.mulLeft k (X i))
  (hu : ∀ j P, (X (leftStrand j) - X (rightStrand j)) * ρ (crossing k j) P =
    P - rename (Equiv.swap (leftStrand j) (rightStrand j)) P)

omit [IsDomain k] in
include hφ hx in
/-- A polynomial in the dots acts by multiplication. -/
theorem rep_dotAlgHom (f P : MvPolynomial (Fin n) k) : ρ (φ f) P = f * P := by
  induction f using MvPolynomial.induction_on generalizing P with
  | C r =>
    rw [← algebraMap_eq, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Algebra.smul_def]
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, hp, hq, add_mul]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Module.End.mul_apply, hp, hφ, hx, LinearMap.mulLeft_apply, mul_assoc]

include hφ hρ hx hu in
/-- A polynomial in the dots fixed by the swap at a crossing commutes with the crossing. -/
theorem commute_dotAlgHom_crossing (j : Fin (n - 1)) {f : MvPolynomial (Fin n) k}
    (hf : rename (Equiv.swap (leftStrand j) (rightStrand j)) f = f) :
    Commute (φ f) (crossing k j) := by
  refine hρ (LinearMap.ext fun P => mul_left_cancel₀ (sub_ne_zero.mpr
    ((X_injective (R := k)).ne (Fin.ne_of_val_ne (by simp [leftStrand, rightStrand]) :
      leftStrand j ≠ rightStrand j))) ?_)
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, rep_dotAlgHom hφ hx,
    rep_dotAlgHom hφ hx, mul_left_comm, hu, hu, map_mul, hf, mul_sub]

include hφ hρ hx hu in
/-- A polynomial in the dots fixed by all swaps inside a block commutes with the block. -/
theorem commute_dotAlgHom_strandShift {m o : ℕ} (h : o + m ≤ n) {f : MvPolynomial (Fin n) k}
    (hf : ∀ j, rename (Equiv.swap (leftStrand (blockCrossing m n o h j))
      (rightStrand (blockCrossing m n o h j))) f = f) (g : StrandAlgebra k m) :
    Commute (φ f) (strandShift k m n o h g) := by
  induction (adjoin_range_dot_union_range_crossing k m ▸ Algebra.mem_top :
      g ∈ Algebra.adjoin k (Set.range (dot k) ∪ Set.range (crossing k)))
    using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [strandShift_dot, ← hφ, Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
    · rw [strandShift_crossing]
      exact commute_dotAlgHom_crossing hφ hρ hx hu _ (hf j)
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
  | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact h₁.mul_right h₂

end General

end NilHecke
