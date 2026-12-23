import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Matrix representations given by weights

Matrices `E i`, `F i` that shift a list of weights by the simple roots, have the right commutators
and satisfy the quantum Serre relations define a representation of `U_q(𝔤)` in which each `K i`
is diagonal.
-/

namespace QuantumGroup

open Matrix

variable {I : Type*} {k : Type*} [Field k] {m : ℕ} (C : CartanDatum I) (q : kˣ)

/-- The diagonal matrix of `K i` for the weights `w`. -/
def weightTorus (w : Fin m → I → ℤ) (i : I) : Matrix (Fin m) (Fin m) k :=
  Matrix.diagonal fun a => (((q ^ C.d i) ^ w a i : kˣ) : k)

/-- The invertible matrix of `K i` for the weights `w`. -/
def weightTorusUnit (w : Fin m → I → ℤ) (i : I) : (Matrix (Fin m) (Fin m) k)ˣ where
  val := weightTorus C q w i
  inv := weightTorus C q (-w) i
  val_inv := by simp [weightTorus, Matrix.diagonal_mul_diagonal, zpow_ne_zero]
  inv_val := by simp [weightTorus, Matrix.diagonal_mul_diagonal, zpow_ne_zero]

/-- Conjugation of a matrix of a given weight by a torus matrix. -/
theorem weightTorus_conj (w : Fin m → I → ℤ) (i : I) (X : Matrix (Fin m) (Fin m) k) (z : ℤ)
    (hX : ∀ a b, X a b ≠ 0 → w a i - w b i = z) :
    (weightTorusUnit C q w i : Matrix (Fin m) (Fin m) k) * X *
        ((weightTorusUnit C q w i)⁻¹ : (Matrix (Fin m) (Fin m) k)ˣ) =
      (((q ^ C.d i) ^ z : kˣ) : k) • X := by
  ext a b
  change (weightTorus C q w i * X * weightTorus C q (-w) i) a b = _
  rw [weightTorus, weightTorus, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
    smul_eq_mul]
  by_cases h : X a b = 0
  · simp [h]
  · rw [← hX a b h, mul_right_comm, ← Units.val_mul, ← zpow_add]
    rfl

/-- The representation given by weights and matrices for `E i`, `F i`. -/
noncomputable def weightRep (w : Fin m → I → ℤ) (e f : I → Matrix (Fin m) (Fin m) k)
    (hq : ∀ i, ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k) ≠ 0)
    (he : ∀ i j a b, e j a b ≠ 0 → w a i - w b i = C.cartan i j)
    (hf : ∀ i j a b, f j a b ≠ 0 → w a i - w b i = -C.cartan i j)
    (hef : ∀ i, (((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k)) • (e i * f i - f i * e i) =
      weightTorus C q w i - weightTorus C q (-w) i)
    (hef' : ∀ i j, i ≠ j → e i * f j = f j * e i)
    (hse : ∀ i j, i ≠ j → ∀ l ≤ C.serreExp i j, e i ^ (C.serreExp i j - l) * e j * e i ^ l = 0)
    (hsf : ∀ i j, i ≠ j → ∀ l ≤ C.serreExp i j, f i ^ (C.serreExp i j - l) * f j * f i ^ l = 0) :
    Uq k q (RootDatum.rootLattice C) →ₐ[k] Matrix (Fin m) (Fin m) k :=
  Uq.liftRootLattice e f (weightTorusUnit C q w)
    (fun i j => Units.ext (by
      simp [weightTorusUnit, weightTorus, Matrix.diagonal_mul_diagonal, mul_comm]))
    (fun i j => weightTorus_conj C q w i _ _ (he i j))
    (fun i j => weightTorus_conj C q w i _ _ (hf i j))
    (fun i => by
      change _ = _ • (weightTorus C q w i - weightTorus C q (-w) i)
      rw [← hef, smul_smul, inv_mul_cancel₀ (hq i), one_smul])
    hef'
    (fun i j h => Finset.sum_eq_zero fun l hl => by
      rw [hse i j h l (Nat.le_of_lt_succ (Finset.mem_range.1 hl)), smul_zero])
    (fun i j h => Finset.sum_eq_zero fun l hl => by
      rw [hsf i j h l (Nat.le_of_lt_succ (Finset.mem_range.1 hl)), smul_zero])

end QuantumGroup
