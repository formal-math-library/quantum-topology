import Canon.Lemmas.Quantum.Wire.OpAt
import Canon.Lemmas.Quantum.Register.Standard

/-!
# The Hadamard test

On a register made of a first qubit and `k` other qubits, the Hadamard test of a matrix `A` on
the other qubits applies the Hadamard matrix to the first qubit, then `A` controlled by the first
qubit, then the Hadamard matrix again. Started in the basis state `|0, Z⟩`, it ends in a state
whose first qubit shows `0` with probability `(1 + Re ⟨Z|A|Z⟩) / 2`, when the column `Z` of `A`
has norm `1` (`sum_normSq_hadamardTest`).
-/

namespace Quantum

open Complexity.CircuitAcceptance Matrix

namespace Wire

variable {k : ℕ}

/-- The Hadamard matrix is unitary. -/
theorem hadamard_mem_unitaryGroup :
    Register.hadamard ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star Register.hadamard = Register.hadamard := by
    ext x y
    rw [Matrix.star_apply]
    simp only [Register.hadamard, Matrix.of_apply, Bool.and_comm (y 0) (x 0)]
    split_ifs <;> simp
  rw [hstar, Register.hadamard_mul_self]

/-- The Hadamard matrix applied to the first qubit of a register: the amplitude at a bit string
is the sum or the difference of the amplitudes at the two bit strings with the same other
bits, divided by `√2`. -/
theorem opAt_hadamard_mulVec_cons (ψ : (Fin (k + 1) → Bool) → ℂ) (b : Bool)
    (v : Fin k → Bool) :
    (opAt Register.hadamard (fun _ : Fin 1 => (0 : Fin (k + 1)))).mulVec ψ (Fin.cons b v) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (ψ (Fin.cons false v) + (if b then -1 else 1) * ψ (Fin.cons true v)) := by
  have hinj : Function.Injective (fun _ : Fin 1 => (0 : Fin (k + 1))) := fun a b _ =>
    Subsingleton.elim a b
  have hov : ∀ c : Bool,
      override (Fin.cons b v : Fin (k + 1) → Bool) (fun _ : Fin 1 => (0 : Fin (k + 1)))
        (fun _ => c) = Fin.cons c v := by
    intro c
    funext e
    refine Fin.cases ?_ (fun e' => ?_) e
    · exact override_apply hinj _ _ 0
    · rw [override_of_forall_ne _ _ fun _ h => (Fin.succ_ne_zero e') h.symm, Fin.cons_succ,
        Fin.cons_succ]
  rw [opAt_mulVec_apply _ hinj, Register.sum_fin_one_bool, hov, hov]
  simp only [Register.hadamard, Matrix.of_apply, Fin.cons_zero, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, if_false]
  cases b <;> simp <;> ring

/-- A matrix that reads its first qubit acts on a state by the chosen matrix on the amplitudes
with the same first bit. -/
theorem fork_mulVec_cons (g₀ g₁ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (ψ : (Fin (k + 1) → Bool) → ℂ) (b : Bool) (v : Fin k → Bool) :
    (fork g₀ g₁).mulVec ψ (Fin.cons b v) =
      ((if b then g₁ else g₀).mulVec fun v' => ψ (Fin.cons b v')) v := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← (consEquiv k).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [Fintype.sum_bool]
  simp only [consEquiv, Equiv.coe_fn_mk, fork_apply, Fin.cons_zero, Fin.tail_cons]
  cases b <;> simp

/-- The matrix of the Hadamard test of `A`: the Hadamard matrix on the first qubit, the matrix
`A` on the other qubits controlled by the first, and the Hadamard matrix on the first qubit. -/
noncomputable def hadamardTest (A : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ :=
  opAt Register.hadamard (fun _ : Fin 1 => (0 : Fin (k + 1))) * ctrl A *
    opAt Register.hadamard (fun _ : Fin 1 => (0 : Fin (k + 1)))

/-- The amplitudes of the final state of the Hadamard test of `A` started in `|0, Z⟩`. -/
theorem hadamardTest_mulVec_single_cons (A : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (Z v : Fin k → Bool) (b : Bool) :
    (hadamardTest A).mulVec (Pi.single (Fin.cons false Z) 1) (Fin.cons b v) =
      2⁻¹ * ((if v = Z then 1 else 0) + (if b then -1 else 1) * A v Z) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsingle : ∀ (c : Bool) (u : Fin k → Bool),
      (Pi.single (Fin.cons false Z) 1 : (Fin (k + 1) → Bool) → ℂ) (Fin.cons c u) =
        if c = false ∧ u = Z then 1 else 0 := by
    intro c u
    rw [Pi.single_apply]
    refine if_congr ?_ rfl rfl
    rw [Fin.cons_inj]
  -- after the first Hadamard matrix
  have h1 : ∀ (c : Bool) (u : Fin k → Bool),
      (opAt Register.hadamard (fun _ : Fin 1 => (0 : Fin (k + 1)))).mulVec
        (Pi.single (Fin.cons false Z) 1) (Fin.cons c u) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * if u = Z then 1 else 0 := by
    intro c u
    rw [opAt_hadamard_mulVec_cons, hsingle, hsingle]
    simp
  -- after the controlled matrix
  have h2 : ∀ (c : Bool) (u : Fin k → Bool),
      (ctrl A).mulVec ((opAt Register.hadamard (fun _ : Fin 1 => (0 : Fin (k + 1)))).mulVec
        (Pi.single (Fin.cons false Z) 1)) (Fin.cons c u) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * if c then A u Z else if u = Z then 1 else 0 := by
    intro c u
    rw [ctrl, fork_mulVec_cons]
    simp only [h1]
    cases c
    · simp only [Bool.false_eq_true, if_false, Matrix.one_mulVec]
    · simp only [if_true, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single Z]
      · simp [mul_comm]
      · intro u' _ hu'
        simp [hu']
      · intro h
        exact absurd (Finset.mem_univ _) h
  rw [hadamardTest, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, opAt_hadamard_mulVec_cons,
    h2, h2]
  simp only [Bool.false_eq_true, if_false, if_true]
  rw [← hs]
  ring

/-- The outcome of the Hadamard test: started in `|0, Z⟩`, the first qubit shows `0` with
probability `(1 + Re ⟨Z|A|Z⟩) / 2` and `1` with probability `(1 - Re ⟨Z|A|Z⟩) / 2`, when the
column `Z` of `A` has norm `1`. -/
theorem sum_normSq_hadamardTest (A : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (Z : Fin k → Bool) (hA : ∑ v, Complex.normSq (A v Z) = 1) (b : Bool) :
    (∑ y : Fin (k + 1) → Bool,
      if y 0 = b then
        Complex.normSq ((hadamardTest A).mulVec (Pi.single (Fin.cons false Z) 1) y) else 0) =
      (1 + (if b then -1 else 1) * (A Z Z).re) / 2 := by
  rw [← (consEquiv k).sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ v : Fin k → Bool,
      (∑ c : Bool, if (consEquiv k (v, c)) 0 = b then
        Complex.normSq ((hadamardTest A).mulVec (Pi.single (Fin.cons false Z) 1)
          (consEquiv k (v, c))) else 0) =
      4⁻¹ * ((if v = Z then 1 else 0) + 2 * (if b then -1 else 1) *
        (if v = Z then (A v Z).re else 0) + Complex.normSq (A v Z)) := by
    intro v
    rw [Fintype.sum_bool]
    simp only [consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, hadamardTest_mulVec_single_cons]
    cases b <;> by_cases hv : v = Z <;>
      simp [hv, Complex.normSq_apply] <;> ring
  simp only [hinner]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, hA, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

end Wire

end Quantum
