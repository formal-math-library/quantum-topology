import Canon.Lemmas.Quantum.Wire.Basic

/-!
# Gates that read their first qubit

A gate on `k + 1` qubits that acts on the last `k` qubits by one of two matrices, chosen by the
first qubit, without changing the first qubit. Two cases:

* `Quantum.Wire.ctrl g`: the controlled gate, the identity when the first qubit is `0` and `g`
  when it is `1`;
* `Quantum.Wire.idle g`: `g` when the first qubit is `0` and the entrywise conjugate of `g` when
  it is `1`. It has determinant `1` when `g` is unitary, and acts as `g` on the states in which
  the wire of its first qubit holds `0`.

On a state in which the wire of the first qubit holds one value `b`, such a gate acts by the
matrix chosen by `b` on the other wires (`opAt_fork_mulVec`).
-/

namespace Quantum

open Complexity.CircuitAcceptance Matrix

namespace Wire

/-- A bit string of `k + 1` qubits as its last `k` bits and its first bit. -/
def consEquiv (k : ℕ) : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) where
  toFun p := Fin.cons p.2 p.1
  invFun x := (Fin.tail x, x 0)
  left_inv p := by simp
  right_inv x := by simp

/-- The matrix on `k + 1` qubits that keeps the first qubit and acts on the others by `g₀` when
the first qubit is `0` and by `g₁` when it is `1`. -/
noncomputable def fork {k : ℕ} (g₀ g₁ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ :=
  Matrix.reindex (consEquiv k) (consEquiv k)
    (Matrix.blockDiagonal fun b : Bool => if b then g₁ else g₀)

variable {k : ℕ}

/-- The entries of a matrix that reads its first qubit. -/
theorem fork_apply (g₀ g₁ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (x y : Fin (k + 1) → Bool) :
    fork g₀ g₁ x y =
      if x 0 = y 0 then (if x 0 then g₁ else g₀) (Fin.tail x) (Fin.tail y) else 0 := by
  simp only [fork, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
    consEquiv, Equiv.coe_fn_symm_mk]

/-- Matrices that read their first qubit are multiplied choice by choice. -/
theorem fork_mul (g₀ g₁ h₀ h₁ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    fork (g₀ * h₀) (g₁ * h₁) = fork g₀ g₁ * fork h₀ h₁ := by
  simp only [fork, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
  congr 2
  funext b
  cases b <;> simp

/-- The identity in both cases is the identity. -/
theorem fork_one : fork (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) 1 = 1 := by
  simp only [fork, Matrix.reindex_apply]
  have : (fun b : Bool => if b then (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) else 1) = 1 := by
    funext b
    cases b <;> rfl
  rw [this, Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]

/-- The conjugate transpose of a matrix that reads its first qubit. -/
theorem fork_conjTranspose (g₀ g₁ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    (fork g₀ g₁)ᴴ = fork g₀ᴴ g₁ᴴ := by
  simp only [fork, Matrix.reindex_apply]
  rw [Matrix.conjTranspose_submatrix, Matrix.blockDiagonal_conjTranspose]
  congr 2
  funext b
  cases b <;> simp

/-- A matrix that reads its first qubit and acts by unitary matrices is unitary. -/
theorem fork_mem_unitaryGroup {g₀ g₁ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (h₀ : g₀ ∈ Matrix.unitaryGroup (Fin k → Bool) ℂ)
    (h₁ : g₁ ∈ Matrix.unitaryGroup (Fin k → Bool) ℂ) :
    fork g₀ g₁ ∈ Matrix.unitaryGroup (Fin (k + 1) → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, fork_conjTranspose, ← fork_mul,
    ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.1 h₀, Matrix.mem_unitaryGroup_iff.1 h₁, fork_one]

/-- The determinant of a matrix that reads its first qubit. -/
theorem det_fork (g₀ g₁ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    (fork g₀ g₁).det = g₁.det * g₀.det := by
  rw [fork, Matrix.det_reindex_self, Matrix.det_blockDiagonal, Fintype.prod_bool]
  simp

/-- The controlled gate of a matrix `g` on `k` qubits: on `k + 1` qubits, the identity when the
first qubit is `0`, and `g` on the other qubits when it is `1`. -/
noncomputable def ctrl (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ :=
  fork 1 g

/-- The matrix `g` with an idle first qubit: on `k + 1` qubits, `g` on the other qubits when the
first qubit is `0`, and the entrywise conjugate of `g` when it is `1`. -/
noncomputable def idle (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ :=
  fork g (g.map star)

/-- The controlled gate of a unitary matrix is unitary. -/
theorem ctrl_mem_unitaryGroup {g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (h : g ∈ Matrix.unitaryGroup (Fin k → Bool) ℂ) :
    ctrl g ∈ Matrix.unitaryGroup (Fin (k + 1) → Bool) ℂ :=
  fork_mem_unitaryGroup (one_mem _) h

/-- The entrywise conjugate of a unitary matrix is unitary. -/
theorem map_star_mem_unitaryGroup {m : Type*} [Fintype m] [DecidableEq m] {g : Matrix m m ℂ}
    (h : g ∈ Matrix.unitaryGroup m ℂ) : g.map star ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at h ⊢
  have h1 : (g.map star)ᴴ = gᴴ.map star :=
    (Matrix.conjTranspose_map star fun _ => rfl).symm
  have h2 : g.map star * gᴴ.map star = (g * gᴴ).map (starRingEnd ℂ) :=
    (Matrix.map_mul (f := starRingEnd ℂ)).symm
  rw [Matrix.star_eq_conjTranspose, h1, h2, ← Matrix.star_eq_conjTranspose, h]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- A unitary matrix with an idle first qubit is special unitary: its determinant is the
determinant of the matrix times its conjugate. -/
theorem idle_mem_specialUnitaryGroup {g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (h : g ∈ Matrix.unitaryGroup (Fin k → Bool) ℂ) :
    idle g ∈ Matrix.specialUnitaryGroup (Fin (k + 1) → Bool) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨fork_mem_unitaryGroup h (map_star_mem_unitaryGroup h), ?_⟩
  have hdet : (g.map star).det = star g.det := ((starRingEnd ℂ).map_det g).symm
  rw [idle, det_fork, hdet]
  have h1 := Matrix.det_of_mem_unitary h
  rw [Unitary.mem_iff] at h1
  exact h1.1

/-- The controlled gate of a gate: one more qubit, the first, controls the gate. -/
noncomputable def ctrlGate (g : Gate) : Gate :=
  ⟨g.1 + 1, ctrl g.2.1, ctrl_mem_unitaryGroup g.2.2⟩

/-- A gate with an idle first qubit, of determinant `1`. -/
noncomputable def idleGate (g : Gate) : Gate :=
  ⟨g.1 + 1, idle g.2.1, (idle_mem_specialUnitaryGroup g.2.2).1⟩

section OpAt

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The identity applied to some qubits of a labelled register is the identity. -/
theorem opAt_one (ι : Fin k → X) :
    opAt (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) ι = 1 := by
  ext x y
  rw [opAt_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [Matrix.one_apply_ne hxy]
    split_ifs with h
    · rw [Matrix.one_apply_ne]
      intro h'
      apply hxy
      funext e
      by_cases he : ∃ m, ι m = e
      · obtain ⟨m, rfl⟩ := he
        exact congrFun h' m
      · exact h e fun m hm => he ⟨m, hm⟩
    · rfl

/-- A gate applied to wires other than `c` keeps the states in which the wire `c` holds `b`:
if the amplitudes of a state vanish at the bit strings with another value at `c`, so do those of
its image. -/
theorem opAt_mulVec_eq_zero_of_ne (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) {ι : Fin k → X}
    (hι : Function.Injective ι) {c : X} (hc : ∀ m, ι m ≠ c) {b : Bool} {φ : (X → Bool) → ℂ}
    (hφ : ∀ y, y c ≠ b → φ y = 0) (y : X → Bool) (hy : y c ≠ b) :
    (opAt g ι).mulVec φ y = 0 := by
  rw [opAt_mulVec_apply g hι]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [hφ _ (by rw [override_of_forall_ne y u hc]; exact hy), mul_zero]

/-- A matrix that reads its first qubit, applied to wires of a labelled register, acts on a
state in which the wire of its first qubit holds the value `b` by the matrix chosen by `b`,
applied to the other wires. -/
theorem opAt_fork_mulVec (g₀ g₁ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) {ι : Fin (k + 1) → X}
    (hι : Function.Injective ι) (b : Bool) {φ : (X → Bool) → ℂ}
    (hφ : ∀ y, y (ι 0) ≠ b → φ y = 0) :
    (opAt (fork g₀ g₁) ι).mulVec φ =
      (opAt (if b then g₁ else g₀) fun m => ι m.succ).mulVec φ := by
  have hι' : Function.Injective fun m : Fin k => ι m.succ := fun m m' h =>
    Fin.succ_injective _ (hι h)
  have hne : ∀ m : Fin k, ι m.succ ≠ ι 0 := fun m h => Fin.succ_ne_zero m (hι h)
  funext x
  by_cases hx : x (ι 0) = b
  · rw [opAt_mulVec_apply _ hι, opAt_mulVec_apply _ hι',
      ← Equiv.sum_comp (consEquiv k), Fintype.sum_prod_type, Finset.sum_comm,
      Fintype.sum_bool]
    have hov : ∀ (c : Bool) (u : Fin k → Bool),
        override x ι (consEquiv k (u, c)) (ι 0) = c := fun c u => by
      rw [override_apply hι]
      rfl
    have hzero : ∀ c : Bool, c ≠ b → ∑ u : Fin k → Bool,
        fork g₀ g₁ (fun m => x (ι m)) (consEquiv k (u, c)) *
          φ (override x ι (consEquiv k (u, c))) = 0 := fun c hcb =>
      Finset.sum_eq_zero fun u _ => by
        rw [hφ _ (by rw [hov]; exact hcb), mul_zero]
    have hmain : ∑ u : Fin k → Bool, fork g₀ g₁ (fun m => x (ι m)) (consEquiv k (u, b)) *
        φ (override x ι (consEquiv k (u, b))) =
        ∑ u : Fin k → Bool, (if b then g₁ else g₀) (fun m => x (ι m.succ)) u *
          φ (override x (fun m => ι m.succ) u) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : fork g₀ g₁ (fun m => x (ι m)) (consEquiv k (u, b)) =
          (if b then g₁ else g₀) (fun m => x (ι m.succ)) u := by
        rw [fork_apply]
        have h0 : (consEquiv k (u, b)) 0 = b := rfl
        have ht : Fin.tail (consEquiv k (u, b)) = u := Fin.tail_cons _ _
        rw [h0, ht, if_pos hx, hx]
        rfl
      have h2 : override x ι (consEquiv k (u, b)) = override x (fun m => ι m.succ) u := by
        funext e
        by_cases he : ∃ m, ι m = e
        · obtain ⟨m, rfl⟩ := he
          rw [override_apply hι]
          refine Fin.cases ?_ (fun m' => ?_) m
          · rw [override_of_forall_ne x u hne, hx]
            rfl
          · rw [override_apply hι']
            simp [consEquiv]
        · rw [override_of_forall_ne x _ fun m hm => he ⟨m, hm⟩,
            override_of_forall_ne x _ fun m hm => he ⟨m.succ, hm⟩]
      rw [h1, h2]
    cases b
    · rw [hzero true (by simp), zero_add]
      exact hmain
    · rw [hzero false (by simp), add_zero]
      exact hmain
  · rw [opAt_mulVec_eq_zero_of_ne _ hι' hne hφ x hx, opAt_mulVec_apply _ hι]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : u 0 = b
    · have : fork g₀ g₁ (fun m => x (ι m)) u = 0 := by
        rw [fork_apply, if_neg]
        rw [hu]
        exact hx
      rw [this, zero_mul]
    · rw [hφ _ (by rw [override_apply hι]; exact hu), mul_zero]

/-- A controlled gate applied to wires of a labelled register, on a state in which the wire of
the control holds `true`, is the gate applied to the other wires. -/
theorem opAt_ctrl_mulVec_of_true (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    {ι : Fin (k + 1) → X} (hι : Function.Injective ι) {φ : (X → Bool) → ℂ}
    (hφ : ∀ y, y (ι 0) ≠ true → φ y = 0) :
    (opAt (ctrl g) ι).mulVec φ = (opAt g fun m => ι m.succ).mulVec φ := by
  rw [ctrl, opAt_fork_mulVec 1 g hι true hφ]
  rfl

/-- A controlled gate applied to wires of a labelled register does nothing to a state in which
the wire of the control holds `false`. -/
theorem opAt_ctrl_mulVec_of_false (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    {ι : Fin (k + 1) → X} (hι : Function.Injective ι) {φ : (X → Bool) → ℂ}
    (hφ : ∀ y, y (ι 0) ≠ false → φ y = 0) :
    (opAt (ctrl g) ι).mulVec φ = φ := by
  rw [ctrl, opAt_fork_mulVec 1 g hι false hφ]
  simp only [Bool.false_eq_true, if_false]
  rw [opAt_one, Matrix.one_mulVec]

/-- A gate with an idle first qubit, applied to wires of a labelled register, on a state in which
the wire of the idle qubit holds `false`, is the gate applied to the other wires. -/
theorem opAt_idle_mulVec (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    {ι : Fin (k + 1) → X} (hι : Function.Injective ι) {φ : (X → Bool) → ℂ}
    (hφ : ∀ y, y (ι 0) ≠ false → φ y = 0) :
    (opAt (idle g) ι).mulVec φ = (opAt g fun m => ι m.succ).mulVec φ := by
  rw [idle, opAt_fork_mulVec g (g.map star) hι false hφ]
  rfl

end OpAt

end Wire

end Quantum
