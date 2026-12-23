/-
The normal coordinates at a character do not depend on the logarithm, up to phases.
-/
import Canon.Lemmas.Walker.Turning.Argument

/-!
# Half integers added to the logarithm

The normal space at a character `χ` depends on the square of `χ` alone, so it is the same for two
logarithms that differ by half integers.  The two sets of coordinates differ by phases.  The matrix
of a Lagrangian subspace is multiplied by diagonal matrices on both sides, so the argument of its
determinant changes by a linear function of the logarithm, and the angle between two subspaces does
not change.

## Main definition

* `ComparisonTheorems.Walker.halfPhase`: the phases.

## Main results

* `ComparisonTheorems.Walker.HasMatrix.add_half`
* `ComparisonTheorems.Walker.IsArgument.add_half`
* `ComparisonTheorems.Walker.meetingAngle_add_half`
-/

open Complex Set Matrix
open scoped ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F : Type*} [Group F] {a b : Fin g → F} {S : Type*} [TopologicalSpace S]

/-- The phase of the coordinates on the handle `i` when half integers are added to the logarithm. -/
def halfPhase (x : ℝ) (s m k : ℤ) : ℂ :=
  (-1) ^ k * (I * exp (4 * π * x * I) ^ (-s)) ^ (m + k)

/-- The phases have absolute value one. -/
lemma halfPhase_mul_conj (x : ℝ) (s m k : ℤ) :
    halfPhase x s m k * conj (halfPhase x s m k) = 1 := by
  have h : conj ((-1 : ℂ) ^ k) = (-1) ^ k := by rw [map_zpow₀, map_neg, map_one]
  rw [halfPhase, map_mul, h, mul_mul_mul_comm, norm_phase, mul_one, ← mul_zpow]
  simp

/-- The form of a handle is conjugate linear in the second argument. -/
lemma handleForm_smul_right (α β c : ℂ) (z w : ℂ × ℂ) :
    handleForm α β z (c • w) = conj c * handleForm α β z w := by
  simpa using handleForm_smul_smul α β 1 c z w

/-- The product of the two phases at a handle. -/
lemma conj_halfPhase_mul (x : ℝ) (m k : ℤ) : conj (halfPhase x (-1) m k) * halfPhase x 1 m k =
    exp (-(2 * π * (4 * x * (m + k)) * I)) := by
  have h : conj ((-1 : ℂ) ^ k) = (-1) ^ k := by rw [map_zpow₀, map_neg, map_one]
  have h1 : conj (exp (4 * π * x * I)) = exp (-(4 * π * x * I)) := by
    rw [← exp_conj]
    simp [Complex.conj_ofNat]
  rw [halfPhase, halfPhase, map_mul, h, mul_mul_mul_comm, ← mul_zpow, map_zpow₀, map_mul, conj_I,
    neg_neg, zpow_one, h1, ← mul_zpow, _root_.zpow_neg_one, ← exp_neg, mul_mul_mul_comm, ← exp_add,
    neg_one_mul, neg_neg, _root_.one_zpow, one_mul, neg_mul, I_mul_I, neg_neg, one_mul,
    ← exp_int_mul]
  congr 1
  push_cast
  ring

/-- The coordinates change by phases when half integers are added to the logarithm. -/
lemma coordinate_add_half {v ν : Additive F →+ ℝ} {m k : Fin g → ℤ}
    (hm : ∀ i, ν (.ofMul (a i)) = m i / 2) (hk : ∀ i, ν (.ofMul (b i)) = k i / 2) (s : ℤ)
    (z : F → ℂ) (i : Fin g) : coordinate a b (v + ν) s z i =
      conj (halfPhase (v (.ofMul (a i))) s (m i) (k i)) * coordinate a b v s z i := by
  have h (x : ℝ) (n : ℤ) : exp (4 * π * (x + n / 2 : ℝ) * I) = exp (4 * π * x * I) := by
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨n, by push_cast; ring⟩
  simp only [coordinate, LinearMap.coe_mk, AddHom.coe_mk, handleValue, squareCharacter_character,
    AddMonoidHom.add_apply, hm, hk, h, frameVector_add_half]
  rw [handleForm_smul_right, halfPhase]

/-- **Half integers are added to the logarithms**: the matrix is multiplied by phases. -/
lemma HasMatrix.add_half {v ν : Additive F →+ ℝ} {m k : Fin g → ℤ} {V : Matrix (Fin g) (Fin g) ℂ}
    {L : Set (F → ℂ)} (h : HasMatrix a b v V L) (hm : ∀ i, ν (.ofMul (a i)) = m i / 2)
    (hk : ∀ i, ν (.ofMul (b i)) = k i / 2) :
    HasMatrix a b (v + ν)
      (diagonal (fun i => conj (halfPhase (v (.ofMul (a i))) (-1) (m i) (k i))) * V *
        diagonal fun i => halfPhase (v (.ofMul (a i))) 1 (m i) (k i)) L := by
  have hc (s : ℤ) (z : F → ℂ) : coordinate a b (v + ν) s z =
      diagonal (fun i => conj (halfPhase (v (.ofMul (a i))) s (m i) (k i))) *ᵥ
        coordinate a b v s z := funext fun i => by
    rw [mulVec_diagonal, coordinate_add_half hm hk]
  have h1 : diagonal (fun i => halfPhase (v (.ofMul (a i))) 1 (m i) (k i)) *
      diagonal (fun i => conj (halfPhase (v (.ofMul (a i))) 1 (m i) (k i))) = 1 := by
    rw [diagonal_mul_diagonal]
    simp only [halfPhase_mul_conj, diagonal_one]
  refine ⟨eq_univ_of_forall fun y => ?_, fun z hz => ?_⟩
  · obtain ⟨z, hz, h2⟩ : diagonal (fun i => halfPhase (v (.ofMul (a i))) 1 (m i) (k i)) *ᵥ y ∈
        coordinate a b v 1 '' L := by rw [h.1]; trivial
    refine ⟨z, hz, ?_⟩
    rw [hc, h2, mulVec_mulVec, mul_eq_one_comm.1 h1, one_mulVec]
  · rw [hc, hc, h.2 z hz, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (_ * V), h1, mul_one]

/-- **Half integers are added to the logarithms**: the argument changes by a linear function. -/
lemma IsArgument.add_half {v : S → Additive F →+ ℝ} {ν : Additive F →+ ℝ} {m k : Fin g → ℤ}
    {L : S → Set (F → ℂ)} {θ : S → ℝ} (h : IsArgument a b v L θ)
    (hm : ∀ i, ν (.ofMul (a i)) = m i / 2) (hk : ∀ i, ν (.ofMul (b i)) = k i / 2)
    (hv : ∀ i, Continuous fun p => v p (.ofMul (a i))) :
    IsArgument a b (fun p => v p + ν) L
      (fun p => θ p - ∑ i, 4 * v p (.ofMul (a i)) * (m i + k i)) := by
  refine ⟨h.1.sub (continuous_finsetSum _ fun i _ => (continuous_const.mul (hv i)).mul
    continuous_const), fun p => ?_⟩
  obtain ⟨V, h1, h2⟩ := h.2 p
  refine ⟨_, h1.add_half hm hk, ?_⟩
  rw [det_mul, det_mul, det_diagonal, det_diagonal, h2, mul_right_comm, ← Finset.prod_mul_distrib]
  simp only [conj_halfPhase_mul]
  rw [← exp_sum, ← exp_add]
  congr 1
  push_cast
  rw [Finset.sum_neg_distrib, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, neg_add_eq_sub]

/-- **Half integers are added to the logarithm**: the angle between two spaces does not change. -/
lemma meetingAngle_add_half {v ν : Additive F →+ ℝ} {m k : Fin g → ℤ} {L L' : Set (F → ℂ)}
    (hL : ∃ V, HasMatrix a b v V L) (hL' : ∃ W, HasMatrix a b v W L')
    (hm : ∀ i, ν (.ofMul (a i)) = m i / 2) (hk : ∀ i, ν (.ofMul (b i)) = k i / 2) :
    meetingAngle a b (v + ν) L L' = meetingAngle a b v L L' := by
  obtain ⟨V, hV⟩ := hL
  obtain ⟨W, hW⟩ := hL'
  rw [hV.meetingAngle_eq hW, (hV.add_half hm hk).meetingAngle_eq (hW.add_half hm hk)]
  have h1 : (diagonal fun i => conj (halfPhase (v (.ofMul (a i))) (-1) (m i) (k i)))ᴴ *
      diagonal (fun i => conj (halfPhase (v (.ofMul (a i))) (-1) (m i) (k i))) = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    simp only [Pi.star_apply, star_def, conj_conj, halfPhase_mul_conj, diagonal_one]
  have h2 : diagonal (fun i => halfPhase (v (.ofMul (a i))) 1 (m i) (k i)) *
      (diagonal fun i => halfPhase (v (.ofMul (a i))) 1 (m i) (k i))ᴴ = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    simp only [Pi.star_apply, star_def, halfPhase_mul_conj, diagonal_one]
  generalize diagonal (fun i => conj (halfPhase (v (.ofMul (a i))) (-1) (m i) (k i))) = P at h1 ⊢
  generalize diagonal (fun i => halfPhase (v (.ofMul (a i))) 1 (m i) (k i)) = Q at h2 ⊢
  have h3 : 1 - (P * W * Q)ᴴ * (P * V * Q) = Qᴴ * (1 - Wᴴ * V) * Q := by
    calc _ = 1 - Qᴴ * (Wᴴ * (Pᴴ * P) * V) * Q := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [h1, mul_one, Matrix.mul_sub, Matrix.sub_mul, mul_one, mul_eq_one_comm.1 h2]
  rw [h3, phase, phase, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, h2, one_mul]

end ComparisonTheorems.Walker
