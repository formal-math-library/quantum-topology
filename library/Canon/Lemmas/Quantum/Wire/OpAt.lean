import Canon.Lemmas.Quantum.Wire.Control

/-!
# Algebra of matrices applied to wires of a labelled register

The map `g ↦ opAt g ι`, for injective wires `ι`, respects products, scalar multiples and
conjugate transposes, so it sends unitary matrices to unitary matrices. A matrix that reads its
first qubit, applied to the first wire and to wires among the others of a register with a first
wire, reads the first wire of the register.
-/

namespace Quantum

open Complexity.CircuitAcceptance Matrix

namespace Wire

variable {X : Type} {k : ℕ}

/-- The conjugate transpose of a matrix applied to wires is the conjugate transpose of the matrix,
applied to the same wires. -/
theorem opAt_conjTranspose (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (ι : Fin k → X) :
    (opAt g ι)ᴴ = opAt gᴴ ι := by
  classical
  ext x y
  rw [Matrix.conjTranspose_apply, opAt_apply, opAt_apply]
  have hiff : (∀ e : X, (∀ m, ι m ≠ e) → y e = x e) ↔ ∀ e : X, (∀ m, ι m ≠ e) → x e = y e :=
    forall₂_congr fun e _ => eq_comm
  by_cases h : ∀ e : X, (∀ m, ι m ≠ e) → x e = y e
  · rw [if_pos h, if_pos (hiff.2 h), Matrix.conjTranspose_apply]
  · rw [if_neg h, if_neg fun h' => h (hiff.1 h'), star_zero]

/-- A scalar multiple of a matrix, applied to wires. -/
theorem opAt_smul (z : ℂ) (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (ι : Fin k → X) :
    opAt (z • g) ι = z • opAt g ι := by
  classical
  ext x y
  rw [Matrix.smul_apply, opAt_apply, opAt_apply]
  split_ifs
  · rw [Matrix.smul_apply]
  · rw [smul_zero]

variable [Fintype X] [DecidableEq X]

/-- The product of two matrices applied to the same wires is their product, applied to these
wires. -/
theorem opAt_mul (g g' : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) {ι : Fin k → X}
    (hι : Function.Injective ι) : opAt g ι * opAt g' ι = opAt (g * g') ι := by
  ext x y
  have h1 : (opAt g ι * opAt g' ι) x y = (opAt g ι).mulVec (fun z => opAt g' ι z y) x := rfl
  rw [h1, opAt_mulVec_apply g hι, opAt_apply]
  have hagree : ∀ u : Fin k → Bool, (∀ e : X, (∀ m, ι m ≠ e) → override x ι u e = y e) ↔
      ∀ e : X, (∀ m, ι m ≠ e) → x e = y e := by
    intro u
    refine forall₂_congr fun e he => ?_
    rw [override_of_forall_ne x u he]
  by_cases h : ∀ e : X, (∀ m, ι m ≠ e) → x e = y e
  · rw [if_pos h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [opAt_apply, if_pos ((hagree u).2 h)]
    congr 2
    funext m
    exact override_apply hι x u m
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [opAt_apply, if_neg fun h' => h ((hagree u).1 h'), mul_zero]

/-- A unitary matrix applied to distinct wires of a labelled register is unitary. -/
theorem opAt_mem_unitaryGroup {g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin k → Bool) ℂ) {ι : Fin k → X}
    (hι : Function.Injective ι) : opAt g ι ∈ Matrix.unitaryGroup (X → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, opAt_conjTranspose,
    opAt_mul g gᴴ hι, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.1 hg, opAt_one]

/-- A matrix that reads its first qubit, applied to the first wire of a register and to wires
among the others, reads the first wire and applies the chosen matrix to these other wires. -/
theorem opAt_fork_cons {n : ℕ} (g₀ g₁ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (w : Fin k → Fin n) :
    opAt (fork g₀ g₁) (Fin.cons 0 fun m => (w m).succ : Fin (k + 1) → Fin (n + 1)) =
      fork (opAt g₀ w) (opAt g₁ w) := by
  classical
  ext x y
  rw [opAt_apply, fork_apply, fork_apply]
  have htail : ∀ z : Fin (n + 1) → Bool,
      Fin.tail (fun m => z ((Fin.cons 0 fun m => (w m).succ : Fin (k + 1) → Fin (n + 1)) m)) =
        fun m => Fin.tail z (w m) := by
    intro z
    funext m
    simp [Fin.tail]
  have hzero : ∀ z : Fin (n + 1) → Bool,
      z ((Fin.cons 0 fun m => (w m).succ : Fin (k + 1) → Fin (n + 1)) 0) = z 0 := by
    intro z
    simp
  have hiff : (∀ e : Fin (n + 1),
      (∀ m, (Fin.cons 0 fun m => (w m).succ : Fin (k + 1) → Fin (n + 1)) m ≠ e) → x e = y e) ↔
        ∀ e : Fin n, (∀ m, w m ≠ e) → Fin.tail x e = Fin.tail y e := by
    constructor
    · intro h e he
      refine h e.succ fun m => ?_
      refine Fin.cases ?_ (fun m' => ?_) m
      · simpa using (Fin.succ_ne_zero e).symm
      · simpa using he m'
    · intro h e he
      revert he
      refine Fin.cases ?_ (fun e' => ?_) e
      · intro he
        exact absurd (by simp) (he 0)
      · intro he
        refine h e' fun m hm => he m.succ ?_
        simp [hm]
  rw [hzero x, hzero y, htail x, htail y]
  by_cases h0 : x 0 = y 0
  · rw [if_pos h0, if_pos h0]
    by_cases h : ∀ e : Fin n, (∀ m, w m ≠ e) → Fin.tail x e = Fin.tail y e
    · rw [if_pos (hiff.2 h)]
      cases x 0
      · simp only [Bool.false_eq_true, if_false]
        rw [opAt_apply, if_pos h]
      · simp only [if_true]
        rw [opAt_apply, if_pos h]
    · rw [if_neg fun h' => h (hiff.1 h')]
      cases x 0
      · simp only [Bool.false_eq_true, if_false]
        rw [opAt_apply, if_neg h]
      · simp only [if_true]
        rw [opAt_apply, if_neg h]
  · rw [if_neg h0, if_neg h0]
    split_ifs <;> rfl

/-- A controlled gate, applied to the first wire of a register as its control and to wires among
the others, is the controlled gate of the gate applied to these other wires. -/
theorem opAt_ctrl_cons {n : ℕ} (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (w : Fin k → Fin n) :
    opAt (ctrl g) (Fin.cons 0 fun m => (w m).succ : Fin (k + 1) → Fin (n + 1)) =
      ctrl (opAt g w) := by
  rw [ctrl, opAt_fork_cons, opAt_one]
  rfl

end Wire

end Quantum
