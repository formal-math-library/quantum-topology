/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorLoci

/-!
# The parabolic of a crossing and its graph

On the zeros of the equations of `u = g₁⁻¹ g₂` of a crossing, `u` lies in the parabolic of the two
strands. Inside, the equation `Ad g₁ Y₁ = Ad g₂ Y₂` cuts out the support of the structure module
of a crossing.

## Main definitions

* `OblomkovRozansky.adjointY`: `Ad g_k Y_k`.
* `OblomkovRozansky.parabolicLocus`, `OblomkovRozansky.parabolicGraph`: the two loci.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

variable {n ℓ : ℕ}

/-- The matrix `Ad g_k Y_k`. -/
def adjointY (k : Fin ℓ) (z : (configurationSpace n ℓ).Point) : Matrix (Fin n) (Fin n) ℂ :=
  (z.g k).val * z.Y k * ((z.g k)⁻¹).val

/-- The action on `Ad g_k Y_k`. -/
theorem adjointY_smul (k : Fin ℓ) (s : EquivGroup (GL (Fin n) ℂ) n ℓ)
    (z : (configurationSpace n ℓ).Point) :
    adjointY k (s • z) = ((s.2.2.1 ^ 2 * s.2.2.2 ^ 2 : ℂˣ) : ℂ) •
      (s.1.val * adjointY k z * (s.1⁻¹).val) := by
  have hg : (s • z).g k = s.1 * z.g k * (s.2.1 k : GL (Fin n) ℂ)⁻¹ := smul_g s z k
  have hY : (s • z).Y k = ((s.2.2.1 ^ 2 * s.2.2.2 ^ 2 : ℂˣ) : ℂ) •
      ((s.2.1 k : GL (Fin n) ℂ).val * z.Y k * ((s.2.1 k : GL (Fin n) ℂ)⁻¹).val) := smul_Y s z k
  simp only [adjointY, hg, hY, _root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]

/-- The entries of `Ad g_k Y_k` are regular functions. -/
theorem adjointY_mem (k : Fin ℓ) (i j : Fin n) :
    (fun z => adjointY k z i j) ∈ configRing n ℓ :=
  matrixMul_mem (matrixMul_mem (g_mem_configRing k) (Y_mem_configRing k)) (gInv_mem_configRing k)
    i j

variable (i : Fin (n - 1))

/-- The points where `u` lies in the parabolic of the strands `i` and `i + 1`. -/
def parabolicLocus :
    SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point where
  carrier := {z | ∀ k l : Fin n, l < k → (k, l) ≠ (rightStrand i, leftStrand i) →
    transition z k l = 0}
  smul_mem' s z hz k l h hne := by
    have hii := leftStrand_covBy_rightStrand i
    have hB : ∀ {M : Matrix (Fin n) (Fin n) ℂ}, (∀ p q : Fin n, q < p → M p q = 0) →
        M.BlockTriangular (pairBlock (leftStrand i) (rightStrand i)) := fun hM p q hpq =>
      hM p q (lt_of_pairBlock_lt hii hpq).1
    rw [transition_smul]
    exact apply_eq_zero_of_pairBlock hii
      (((hB (borel_apply_eq_zero (s.2.1 0)).1).mul (blockTriangular_pairBlock hii hz)).mul
        (hB (borel_apply_eq_zero (s.2.1 1)).2)) h hne

variable {i}

theorem mem_parabolicLocus {z : (configurationSpace n 2).Point} :
    z ∈ parabolicLocus i ↔ ∀ k l : Fin n, l < k → (k, l) ≠ (rightStrand i, leftStrand i) →
      transition z k l = 0 :=
  Iff.rfl

instance : Fact ((configurationSpace n 2).IsClosedLocus (parabolicLocus i)) :=
  ⟨fun _ h k l hlk hne => h _ (transition_mem k l).1 fun _ hy => hy k l hlk hne⟩

variable (i)

/-- The part of the parabolic locus where `Ad g₁ Y₁ = Ad g₂ Y₂`. -/
def parabolicGraph :
    SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point where
  carrier := {z | z ∈ parabolicLocus i ∧ adjointY 0 z = adjointY 1 z}
  smul_mem' s z hz := ⟨(parabolicLocus i).smul_mem s hz.1, by
    rw [adjointY_smul, adjointY_smul, hz.2]⟩

variable {i}

theorem mem_parabolicGraph {z : (configurationSpace n 2).Point} :
    z ∈ parabolicGraph i ↔ z ∈ parabolicLocus i ∧ adjointY 0 z = adjointY 1 z :=
  Iff.rfl

instance : Fact ((configurationSpace n 2).IsClosedLocus (parabolicGraph i)) :=
  ⟨fun _ h => ⟨fun k l hlk hne => h _ (transition_mem k l).1 fun _ hy => hy.1 k l hlk hne,
    Matrix.ext fun k l => sub_eq_zero.1 <| h _ (sub_mem (adjointY_mem 0 k l) (adjointY_mem 1 k l))
      fun _ hy => sub_eq_zero.2 (congrFun₂ hy.2 k l)⟩⟩

theorem crossingLocus_le_parabolicLocus {z : (configurationSpace n 2).Point}
    (hz : z ∈ crossingLocus i) : z ∈ parabolicLocus i :=
  (forall_crossingRow_eq_zero_iff.1 hz).2.1

end OblomkovRozansky
