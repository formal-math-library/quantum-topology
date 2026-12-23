/-
The conjugate transpose of the coordinate ring of `SL_n` over the complex numbers.
-/
import Canon.Lemmas.QuantumMatrix.TransposeHom
import Mathlib.Data.Complex.Basic

/-!
# The conjugate transpose of `O_q(SL_n)` for a real parameter

Let `q` be a unit of `ℂ` that is real. The defining relations of `O_q(SL_n)` have real
coefficients, so the matrix of generators and its transpose satisfy them also for the conjugate
scalar multiplication on `O_q(SL_n)`.

* `QuantumGroup.ConjAlg B`: a complex algebra `B` with the conjugate scalar multiplication.
* `QuantumGroup.OqSL.conjTranspose`: the ring endomorphism `θ` of `O_q(SL_n)` with
  `θ (x i j) = x j i` that is conjugate-linear (`QuantumGroup.OqSL.conjTranspose_smul`). For
  `q = 1` it sends a function `f` on `SL_n` to the function `g ↦ conj (f (gᴴ))`.
-/

open scoped TensorProduct ComplexConjugate

namespace QuantumGroup

/-- A complex algebra with the conjugate scalar multiplication: the same ring, on which a complex
number `c` acts as its conjugate acts on `B`. -/
def ConjAlg (B : Type*) : Type _ := B

namespace ConjAlg

variable {B : Type*} [Ring B] [Algebra ℂ B]

/-- The ring structure of `ConjAlg B` is that of `B`. -/
instance : Ring (ConjAlg B) := inferInstanceAs (Ring B)

/-- The complex algebra structure of `ConjAlg B`: a complex number `c` acts as its conjugate acts on
`B`. -/
instance : Algebra ℂ (ConjAlg B) :=
  RingHom.toAlgebra' ((algebraMap ℂ B).comp (starRingEnd ℂ))
    fun c y => Algebra.commutes (R := ℂ) (A := B) (conj c) y

/-- In `ConjAlg B`, the scalar multiple `c • y` is the multiple of `y` by the conjugate of `c` in
`B`. -/
theorem smul_def (c : ℂ) (y : ConjAlg B) : c • y = (conj c • (show B from y) : B) := by
  change algebraMap ℂ B (conj c) * (show B from y) = _
  rw [Algebra.smul_def]

variable {n : ℕ}

/-- For a real parameter, the defining relations of `O_q(SL_n)` for a matrix, read for the
conjugate scalar multiplication, are the relations for the given one. -/
theorem rel_of_rel {q : ℂˣ} (hq : conj (q : ℂ) = q) {X : Fin n → Fin n → B}
    (hX : ∀ ⦃a b : B⦄, Rel q X a b → a = b) ⦃a b : ConjAlg B⦄
    (h : Rel q (B := ConjAlg B) X a b) : a = b := by
  have hqi : conj ((↑q⁻¹ : ℂ)) = (↑q⁻¹ : ℂ) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hq]
  obtain ⟨hQ, hdet⟩ := rel_iff.1 hX
  refine rel_iff.2 ⟨⟨fun i k l hkl => ?_, fun i j k hij => ?_, fun i j k l hij hkl => ?_,
    fun i j k l hij hkl => ?_⟩, ?_⟩ h
  · rw [smul_def, hq]
    exact hQ.row i hkl
  · rw [smul_def, hq]
    exact hQ.col hij k
  · exact hQ.anti hij hkl
  · rw [smul_def, map_sub, hq, hqi]
    exact hQ.diag hij hkl
  · refine Eq.trans ?_ hdet
    unfold qdet
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_def, map_pow, map_neg, hqi]
    rfl

end ConjAlg

namespace OqSL

variable {q : ℂˣ} {n : ℕ}

/-- The conjugate transpose of `O_q(SL_n)` for a real parameter `q`: the conjugate-linear ring
endomorphism `θ` with `θ (x i j) = x j i`. -/
noncomputable def conjTranspose (hq : conj (q : ℂ) = q) : (OqSL ℂ q n).1 →+* (OqSL ℂ q n).1 :=
  (lift (B := ConjAlg (OqSL ℂ q n).1) (fun i j => (x j i : (OqSL ℂ q n).1))
    (ConjAlg.rel_of_rel hq rel_x_transpose)).toRingHom

/-- The conjugate transpose is conjugate-linear. -/
theorem conjTranspose_smul (hq : conj (q : ℂ) = q) (c : ℂ) (a : (OqSL ℂ q n).1) :
    conjTranspose hq (c • a) = conj c • conjTranspose hq a := by
  change lift (B := ConjAlg (OqSL ℂ q n).1) (fun i j => (x j i : (OqSL ℂ q n).1))
    (ConjAlg.rel_of_rel hq rel_x_transpose) (c • a) = _
  rw [map_smul, ConjAlg.smul_def]
  rfl

/-- The conjugate transpose on the generators. -/
@[simp]
theorem conjTranspose_x (hq : conj (q : ℂ) = q) (i j : Fin n) :
    conjTranspose hq (x i j : (OqSL ℂ q n).1) = x j i :=
  lift_x (B := ConjAlg (OqSL ℂ q n).1) _ _ i j

end OqSL

end QuantumGroup
