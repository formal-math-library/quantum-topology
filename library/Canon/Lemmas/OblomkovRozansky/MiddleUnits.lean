/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CrossingPair
import Canon.Lemmas.OblomkovRozansky.LocusPresentations
import Canon.Lemmas.OblomkovRozansky.PathReversal

/-!
# Minors of transitions in a parabolic

Where `u = g₁⁻¹ g₂` lies in the parabolic of the strands `t, t + 1`, the determinant of `u⁻¹` on a
window that is this pair or avoids it is invertible, with inverse the determinant of `u`, and
changes by a character under the Borel subgroups. These are the invertible semi-invariants on the
fibre products of the relations between crossings.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.windowMinor`, `OblomkovRozansky.windowMinorInv`: the two functions.
* `OblomkovRozansky.windowMinor_mul_inv`, `OblomkovRozansky.windowMinor_pull_torus`,
  `OblomkovRozansky.windowMinor_pull_root`.
-/

noncomputable section

open Matrix MatrixFactorization
open MatrixFactorization.BorelSpace (Morphism)

namespace OblomkovRozansky

variable {n i m t : ℕ} (h : i + m ≤ n)

/-- The determinant of `u⁻¹` on a window. -/
def windowMinor : (configurationSpace n 2).leftInvariants :=
  ⟨fun w => (block h (transitionInv w)).det,
    matrixDet_mem fun a b => transitionInv_mem (windowIdx h a) (windowIdx h b)⟩

/-- The determinant of `u` on a window. -/
def windowMinorInv : (configurationSpace n 2).leftInvariants :=
  ⟨fun w => (block h (transition w)).det,
    matrixDet_mem fun a b => transition_mem (windowIdx h a) (windowIdx h b)⟩

variable (hsep : i + m ≤ t ∨ t + 2 ≤ i ∧ m ≤ 2 ∨ i = t ∧ m = 2)

include hsep in
/-- The window of the pair separates the window. -/
theorem window_separated (k : Fin n) (a : Fin m) :
    ((k : ℕ) < i → window t 2 k < window t 2 (windowIdx h a)) ∧
      (i + m ≤ k → window t 2 (windowIdx h a) < window t 2 k) := by
  have ha := a.2
  have hval : ((windowIdx h a : Fin n) : ℕ) = i + a := rfl
  have key : (i = t ∧ m = 2 ∧ window t 2 (windowIdx h a) = t) ∨
      ((i + m ≤ t ∨ t + 2 ≤ i) ∧ window t 2 (windowIdx h a) = i + a) := by
    rcases hsep with h₀ | ⟨h₀, -⟩ | ⟨h₀, h₁⟩
    · exact .inr ⟨.inl h₀, by rw [hval]; exact if_neg (by omega)⟩
    · exact .inr ⟨.inr h₀, by rw [hval]; exact if_neg (by omega)⟩
    · exact .inl ⟨h₀, h₁, by rw [hval]; exact if_pos (by omega)⟩
  rcases key with ⟨h₀, h₁, e⟩ | ⟨h₀, e⟩ <;> rw [e] <;> unfold window <;> constructor <;>
    intro hk <;> split_ifs <;> omega

include hsep in
/-- The determinant on the window is multiplicative in the parabolic. -/
theorem det_block_mul {M N : Matrix (Fin n) (Fin n) ℂ} (hM : IsParabolic t 2 M)
    (hN : IsParabolic t 2 N) :
    (block h (M * N)).det = (block h M).det * (block h N).det := by
  rw [block_mul_of_blockTriangular h (window_separated h hsep) hM hN, Matrix.det_mul]

/-- The determinant of an upper triangular matrix on a window. -/
theorem det_block_upper {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsUpperTriangular) :
    (block h M).det = ∏ a : Fin m, M (windowIdx h a) (windowIdx h a) :=
  Matrix.det_of_isUpperTriangular (block_isUpperTriangular h hM)

/-- The parabolic locus in terms of windows. -/
theorem isParabolic_of_mem_parabolicLocus {k : Fin (n - 1)}
    {w : (configurationSpace n 2).Point} (hw : w ∈ parabolicLocus k) :
    IsParabolic k.val 2 (transition w) := fun p q hpq => by
  have hlt : (q : ℕ) < p := lt_of_not_ge fun hle => (window_monotone _ _ hle).not_gt hpq
  refine hw p q hlt fun e => ?_
  simp only [Prod.ext_iff, Fin.ext_iff, rightStrand, leftStrand] at e
  simp only [window] at hpq
  split_ifs at hpq <;> omega

include hsep in
/-- The two functions are inverse in the parabolic. -/
theorem windowMinor_mul_inv {w : (configurationSpace n 2).Point}
    (hw : IsParabolic t 2 (transition w)) :
    (windowMinor h).1 w * (windowMinorInv h).1 w = 1 := by
  show (block h (transitionInv w)).det * (block h (transition w)).det = 1
  rw [← det_block_mul h hsep (blockTriangular_of_mul_eq_one hw (transitionInv_mul_transition w))
    hw, transitionInv_mul_transition, block_one, Matrix.det_one]

/-- The action on `u⁻¹`. -/
theorem transitionInv_smul (s : EquivGroup (GL (Fin n) ℂ) n 2)
    (w : (configurationSpace n 2).Point) :
    transitionInv (s • w) = (s.2.1 1 : GL (Fin n) ℂ).val * transitionInv w *
      ((s.2.1 0 : GL (Fin n) ℂ)⁻¹).val := by
  have hg : ∀ k, (s • w).g k = s.1 * w.g k * (s.2.1 k : GL (Fin n) ℂ)⁻¹ := smul_g s w
  simp [transitionInv, hg, mul_assoc]

include hsep in
/-- The Borel subgroups multiply the minor by their diagonals. -/
theorem windowMinor_smul (s : EquivGroup (GL (Fin n) ℂ) n 2)
    {w : (configurationSpace n 2).Point} (hw : IsParabolic t 2 (transition w)) :
    (windowMinor h).1 (s • w) = (∏ a : Fin m,
      (s.2.1 1 : GL (Fin n) ℂ).val (windowIdx h a) (windowIdx h a) *
        ((s.2.1 0 : GL (Fin n) ℂ)⁻¹).val (windowIdx h a) (windowIdx h a)) *
      (windowMinor h).1 w := by
  have hu : ∀ b : borelSubgroup n, (b : GL (Fin n) ℂ).val.IsUpperTriangular ∧
      ((b : GL (Fin n) ℂ)⁻¹).val.IsUpperTriangular := fun b =>
    ⟨fun k l hkl => (borel_apply_eq_zero b).1 k l hkl,
      fun k l hkl => (borel_apply_eq_zero b).2 k l hkl⟩
  have hi := blockTriangular_of_mul_eq_one hw (transitionInv_mul_transition w)
  have h₁ := isParabolic_of_isUpperTriangular (hu (s.2.1 1)).1 t 2
  show (block h (transitionInv (s • w))).det = _ * (block h (transitionInv w)).det
  rw [transitionInv_smul, det_block_mul h hsep (h₁.mul hi)
    (isParabolic_of_isUpperTriangular (hu (s.2.1 0)).2 t 2), det_block_mul h hsep h₁ hi,
    det_block_upper h (hu _).1, det_block_upper h (hu _).2, Finset.prod_mul_distrib]
  ring

variable (φ : Morphism (configurationSpace n 3) (configurationSpace n 2))

/-- The character by which the torus of `𝒳_3` divides a pulled back minor. -/
def windowWeight (x : ScaledTorus n 3) : ℂˣ :=
  ∏ a : Fin m, x.1 (φ.copies 1) (windowIdx h a) * (x.1 (φ.copies 0) (windowIdx h a))⁻¹

variable {z : (configurationSpace n 3).Point} (hz : IsParabolic t 2 (transition (φ.toFun z)))

include hsep hz in
/-- The weight of a pulled back minor. -/
theorem windowMinor_pull_torus (x : ScaledTorus n 3) :
    (windowWeight h φ x : ℂ) *
        (windowMinor h).1 (φ.toFun ((torusIncl (GL (Fin n) ℂ) n 3 x)⁻¹ • z)) =
      (windowMinor h).1 (φ.toFun z) := by
  rw [← map_inv, φ.map_smul, windowMinor_smul h hsep _ hz, ← mul_assoc, windowWeight,
    Units.coe_prod, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun a _ => ?_, one_mul]
  show ((x.1 (φ.copies 1) (windowIdx h a) * (x.1 (φ.copies 0) (windowIdx h a))⁻¹ : ℂˣ) : ℂ) *
    ((borelDiag (x.1 (φ.copies 1))⁻¹ : GL (Fin n) ℂ).val (windowIdx h a) (windowIdx h a) *
      (((borelDiag (x.1 (φ.copies 0))⁻¹ : borelSubgroup n) : GL (Fin n) ℂ)⁻¹).val (windowIdx h a)
        (windowIdx h a)) = 1
  rw [← Subgroup.coe_inv, ← map_inv, inv_inv, coe_borelDiag, coe_borelDiag,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  simp [mul_assoc]
  field_simp

include hsep hz in
/-- Root subgroups fix a pulled back minor. -/
theorem windowMinor_pull_root (r : Root n 3) (a : ℂ) :
    (windowMinor h).1 (φ.toFun ((rootSubgroup (G := GL (Fin n) ℂ) r a)⁻¹ • z)) =
      (windowMinor h).1 (φ.toFun z) := by
  rw [rootSubgroup_inv, φ.map_smul, windowMinor_smul h hsep _ hz,
    Finset.prod_eq_one fun k _ => ?_, one_mul]
  show (((rootSubgroup (G := GL (Fin n) ℂ) r (-a)).2.1 (φ.copies 1) : borelSubgroup n) :
      GL (Fin n) ℂ).val _ _ * ((((rootSubgroup (G := GL (Fin n) ℂ) r (-a)).2.1 (φ.copies 0) :
      borelSubgroup n) : GL (Fin n) ℂ)⁻¹).val _ _ = 1
  obtain ⟨e₁, -⟩ := rootSubgroup_diag r (-a) (φ.copies 1) (windowIdx h k)
  obtain ⟨-, e₀⟩ := rootSubgroup_diag r (-a) (φ.copies 0) (windowIdx h k)
  rw [e₁, e₀, one_mul]

end OblomkovRozansky
