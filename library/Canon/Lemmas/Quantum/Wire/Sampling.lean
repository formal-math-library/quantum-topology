import Canon.Lemmas.Complexity.CircuitAcceptance.Circuit
import Canon.Lemmas.Quantum.Wire.Copies
import Canon.Lemmas.Quantum.Wire.HadamardTest
import Canon.Lemmas.Quantum.Wire.Program

/-!
# Sampling circuits: Hadamard tests on independent copies of a register

A sampling circuit on a register of `n` qubits runs a classical program, then a Hadamard test on
each of `Tn` copies of a register made of a control qubit and `q` other qubits, then a second
classical program. The copy `t` occupies the wires `base + t * (q + 1), …`, its control qubit
first. Each Hadamard test is a list of instructions `(i, c, ws)`: the gate `B i`, controlled by
the control qubit of the copy and by the classical wire `c`, on the wires `ws` of the copy.

* `Wire.instrStep`, `Wire.testSteps`, `Wire.samplingSteps`: the wire circuits.
* `Wire.instrMatrix`, `Wire.testMatrix`: the matrix of an instruction and the matrix tested by
  a list of instructions, on the `q` other qubits of a copy, given the values of the classical
  wires.
* `Wire.measureProb_samplingSteps`: the outcome bits of the control qubits are independent, the
  control qubit of the copy `t` showing `0` with probability `(1 + Re ⟨Z t|A t|Z t⟩) / 2`,
  where `A t` is the tested matrix and `Z t` the bit string that the first program leaves in
  the copy.
-/

namespace Quantum

open Complexity.CircuitAcceptance Matrix

namespace Wire

/-- The Hadamard gate on one qubit. -/
noncomputable def hadamardGate : Gate :=
  ⟨1, Register.hadamard, hadamard_mem_unitaryGroup⟩

section CopyWire

variable {n base q Tn : ℕ}

/-- The wire `j` of the copy `t`, in a register of `n` qubits that holds `Tn` copies of a
register of `q + 1` qubits from the wire `base` on. -/
def copyWire (h : base + Tn * (q + 1) ≤ n) (t : Fin Tn) (j : Fin (q + 1)) : Fin n :=
  ⟨base + t * (q + 1) + j, by
    have h1 : (t.val + 1) * (q + 1) ≤ Tn * (q + 1) := Nat.mul_le_mul_right _ t.2
    have h2 := j.2
    rw [Nat.succ_mul] at h1
    omega⟩

/-- The number of the wire `j` of the copy `t`. -/
theorem copyWire_val (h : base + Tn * (q + 1) ≤ n) (t : Fin Tn) (j : Fin (q + 1)) :
    (copyWire h t j : ℕ) = base + t * (q + 1) + j :=
  rfl

/-- Different wires of the copies are different wires of the register. -/
theorem copyWire_inj (h : base + Tn * (q + 1) ≤ n) (t t' : Fin Tn) (j j' : Fin (q + 1))
    (heq : copyWire h t j = copyWire h t' j') : t = t' ∧ j = j' := by
  have hval : base + t.val * (q + 1) + j.val = base + t'.val * (q + 1) + j'.val :=
    congrArg Fin.val heq
  have h2 := j.2
  have h2' := j'.2
  have ht : t.val = t'.val := by
    rcases lt_trichotomy t.val t'.val with hlt | heq' | hgt
    · have h1 : (t.val + 1) * (q + 1) ≤ t'.val * (q + 1) := Nat.mul_le_mul_right _ hlt
      rw [Nat.succ_mul] at h1
      omega
    · exact heq'
    · have h1 : (t'.val + 1) * (q + 1) ≤ t.val * (q + 1) := Nat.mul_le_mul_right _ hgt
      rw [Nat.succ_mul] at h1
      omega
  refine ⟨Fin.ext ht, Fin.ext ?_⟩
  rw [ht] at hval
  omega

/-- The wires of the register before or after the copies are classical. -/
theorem isClassical_copyWire (h : base + Tn * (q + 1) ≤ n) {i : Fin n}
    (hi : (i : ℕ) < base ∨ base + Tn * (q + 1) ≤ (i : ℕ)) : IsClassical (copyWire h) i := by
  intro t j heq
  have hval : base + t.val * (q + 1) + j.val = (i : ℕ) := congrArg Fin.val heq
  have h1 : (t.val + 1) * (q + 1) ≤ Tn * (q + 1) := Nat.mul_le_mul_right _ t.2
  have h2 := j.2
  rw [Nat.succ_mul] at h1
  omega

end CopyWire

section Steps

variable {ι : Type*}

/-- The wire step of the instruction `(i, c, ws)` for the copy whose control qubit is the wire
`cb`: the gate of index `i` on the classical wire `c`, the control qubit, and the wires `ws` of
the copy, which follow its control qubit. -/
def instrStep (cb : ℕ) (x : ι × ℕ × List ℕ) : ι × List ℕ :=
  (x.1, x.2.1 :: cb :: x.2.2.map fun j => cb + 1 + j)

/-- The wire circuit of the Hadamard test of the copy whose control qubit is the wire `cb`: the
Hadamard gate of index `iH` on the control qubit, the instructions, and the Hadamard gate. -/
def testSteps (iH : ι) (cb : ℕ) (I : List (ι × ℕ × List ℕ)) : List (ι × List ℕ) :=
  (iH, [cb]) :: (I.map (instrStep cb) ++ [(iH, [cb])])

/-- The wire circuit of a sampling circuit: the program `P`, the Hadamard tests of the `Tn`
copies with the instructions `I t`, the program `F`. The controlled negation on `k` wires has
the index `idx k`. -/
def samplingSteps (idx : ℕ → ι) (iH : ι) (P F : List (List ℕ)) (Tn base q : ℕ)
    (I : ℕ → List (ι × ℕ × List ℕ)) : List (ι × List ℕ) :=
  (P.map fun op => (idx op.length, op)) ++
    ((List.range Tn).flatMap fun t => testSteps iH (base + t * (q + 1)) (I t)) ++
      F.map fun op => (idx op.length, op)

/-- The matrix of the instruction `(i, c, ws)` on the `q` qubits of a copy other than its
control qubit, when the classical wires hold the values `s`: the gate `B i` on the wires `ws`
when `c` holds `true`, the identity when it holds `false`. -/
noncomputable def instrMatrix (B : ι → Gate) (q : ℕ) (s : ℕ → Bool) (x : ι × ℕ × List ℕ) :
    Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  if h : IsValid (B x.1).1 q x.2.2 then (if s x.2.1 then opAt (B x.1).2.1 (toFun h) else 1)
  else 1

/-- The matrix tested by a list of instructions: the product of their matrices, the first
instruction being applied first. -/
noncomputable def testMatrix (B : ι → Gate) (q : ℕ) (s : ℕ → Bool)
    (I : List (ι × ℕ × List ℕ)) : Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  (I.map (instrMatrix B q s)).reverse.prod

/-- The matrix tested by no instruction is the identity. -/
theorem testMatrix_nil (B : ι → Gate) (q : ℕ) (s : ℕ → Bool) : testMatrix B q s [] = 1 :=
  rfl

/-- The first instruction is applied first. -/
theorem testMatrix_cons (B : ι → Gate) (q : ℕ) (s : ℕ → Bool) (x : ι × ℕ × List ℕ)
    (I : List (ι × ℕ × List ℕ)) :
    testMatrix B q s (x :: I) = testMatrix B q s I * instrMatrix B q s x := by
  simp [testMatrix]

/-- The matrix tested by a concatenation of lists of instructions. -/
theorem testMatrix_append (B : ι → Gate) (q : ℕ) (s : ℕ → Bool)
    (I I' : List (ι × ℕ × List ℕ)) :
    testMatrix B q s (I ++ I') = testMatrix B q s I' * testMatrix B q s I := by
  simp [testMatrix]

/-- The matrix of an instruction is unitary. -/
theorem instrMatrix_mem_unitaryGroup (B : ι → Gate) (q : ℕ) (s : ℕ → Bool)
    (x : ι × ℕ × List ℕ) : instrMatrix B q s x ∈ Matrix.unitaryGroup (Fin q → Bool) ℂ := by
  unfold instrMatrix
  split_ifs with h hs
  · exact opAt_mem_unitaryGroup (B x.1).2.2 (toFun_injective h)
  · exact one_mem _
  · exact one_mem _

/-- The matrix tested by a list of instructions is unitary. -/
theorem testMatrix_mem_unitaryGroup (B : ι → Gate) (q : ℕ) (s : ℕ → Bool)
    (I : List (ι × ℕ × List ℕ)) : testMatrix B q s I ∈ Matrix.unitaryGroup (Fin q → Bool) ℂ := by
  induction I with
  | nil => exact one_mem _
  | cons x I ih =>
    rw [testMatrix_cons]
    exact mul_mem ih (instrMatrix_mem_unitaryGroup B q s x)

/-- A property of every step of a sampling circuit follows from the property for the steps of
the two programs, for the Hadamard gates and for the steps of the instructions. -/
theorem forall_mem_samplingSteps (idx : ℕ → ι) (iH : ι) (P F : List (List ℕ)) (Tn base q : ℕ)
    (I : ℕ → List (ι × ℕ × List ℕ)) (Pr : ι × List ℕ → Prop)
    (hP : ∀ op ∈ P, Pr (idx op.length, op)) (hF : ∀ op ∈ F, Pr (idx op.length, op))
    (hH : ∀ t < Tn, Pr (iH, [base + t * (q + 1)]))
    (hI : ∀ t < Tn, ∀ x ∈ I t, Pr (instrStep (base + t * (q + 1)) x)) :
    ∀ s ∈ samplingSteps idx iH P F Tn base q I, Pr s := by
  intro s hs
  simp only [samplingSteps, testSteps, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with (⟨op, hop, rfl⟩ | ⟨t, ht, rfl | ⟨x, hx, rfl⟩ | rfl⟩) | ⟨op, hop, rfl⟩
  · exact hP op hop
  · exact hH t ht
  · exact hI t ht x hx
  · exact hH t ht
  · exact hF op hop

end Steps

section ProdState

variable {ι : Type*} (C B : ι → Gate) {n base q Tn : ℕ}

/-- The Hadamard gate on the control qubit of the copy `t` acts on the state of that copy. -/
theorem wireStepMatrix_hadamard_mulVec_prodState {iH : ι} (hH : C iH = hadamardGate)
    (h : base + Tn * (q + 1) ≤ n) (s : Fin n → Bool)
    (φ : Fin Tn → (Fin (q + 1) → Bool) → ℂ) (t : Fin Tn) :
    (wireStepMatrix C n (iH, [base + t * (q + 1)])).mulVec (prodState (copyWire h) s φ) =
      prodState (copyWire h) s (Function.update φ t
        ((opAt Register.hadamard (fun _ : Fin 1 => (0 : Fin (q + 1)))).mulVec (φ t))) := by
  have hv : IsValid 1 n [base + t * (q + 1)] :=
    ⟨rfl, List.nodup_singleton _, fun a ha => by
      rw [List.mem_singleton] at ha
      rw [ha]
      exact (copyWire h t 0).2⟩
  have hfun : toFun hv =
      fun m : Fin 1 => copyWire h t ((fun _ : Fin 1 => (0 : Fin (q + 1))) m) := by
    funext m
    refine Fin.ext ?_
    rw [toFun_val, copyWire_val]
    simp
  have key : ∀ g : Gate, g = hadamardGate →
      (if h' : IsValid g.1 n [base + t * (q + 1)] then opAt g.2.1 (toFun h') else 1) =
        opAt Register.hadamard (toFun hv) := by
    rintro g rfl
    rw [dif_pos (show IsValid hadamardGate.1 n [base + t * (q + 1)] from hv)]
    rfl
  have hstep : wireStepMatrix C n (iH, [base + t * (q + 1)]) =
      opAt Register.hadamard (toFun hv) := key _ hH
  rw [hstep, hfun]
  exact opAt_mulVec_prodState Register.hadamard (copyWire h) (copyWire_inj h) s φ t
    fun a b _ => Subsingleton.elim a b

/-- The wires of the step of an instruction are valid. -/
theorem isValid_instrStep (h : base + Tn * (q + 1) ≤ n) (t : Fin Tn) {k : ℕ} {c : ℕ}
    {ws : List ℕ} (hv : IsValid k q ws) (hc : c < n)
    (hcl : c < base ∨ base + Tn * (q + 1) ≤ c) :
    IsValid (k + 1 + 1) n
      (c :: (base + t * (q + 1)) :: ws.map fun j => base + t * (q + 1) + 1 + j) := by
  have h1 : (t.val + 1) * (q + 1) ≤ Tn * (q + 1) := Nat.mul_le_mul_right _ t.2
  rw [Nat.succ_mul] at h1
  refine ⟨by simp [hv.1], ?_, ?_⟩
  · rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_⟩
    · intro hmem
      rcases List.mem_cons.1 hmem with hmem | hmem
      · omega
      · obtain ⟨j, hj, hjc⟩ := List.mem_map.1 hmem
        have := hv.2.2 j hj
        omega
    · intro hmem
      obtain ⟨j, -, hjc⟩ := List.mem_map.1 hmem
      omega
    · exact hv.2.1.map fun a b hab => by omega
  · intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hc
    rcases List.mem_cons.1 ha with rfl | ha
    · omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
      have := hv.2.2 j hj
      omega

/-- The step of an instruction for the copy `t` acts on the state of that copy by the
controlled matrix of the instruction. -/
theorem wireStepMatrix_instrStep_mulVec_prodState (h : base + Tn * (q + 1) ≤ n)
    (s : Fin n → Bool) (φ : Fin Tn → (Fin (q + 1) → Bool) → ℂ) (t : Fin Tn)
    {x : ι × ℕ × List ℕ} (hC : C x.1 = ctrlGate (ctrlGate (B x.1)))
    (hv : IsValid (B x.1).1 q x.2.2) (hc : x.2.1 < n)
    (hcl : x.2.1 < base ∨ base + Tn * (q + 1) ≤ x.2.1) :
    (wireStepMatrix C n (instrStep (base + t * (q + 1)) x)).mulVec
        (prodState (copyWire h) s φ) =
      prodState (copyWire h) s (Function.update φ t
        ((ctrl (instrMatrix B q (extend s) x)).mulVec (φ t))) := by
  have hL := isValid_instrStep h t hv hc hcl
  -- the wires of the controlled gate inside the copy
  have hvinj : Function.Injective
      (Fin.cons 0 fun m => (toFun hv m).succ : Fin ((B x.1).1 + 1) → Fin (q + 1)) := by
    refine Fin.cons_injective_iff.2
      ⟨?_, fun a b hab => toFun_injective hv (Fin.succ_injective _ hab)⟩
    rintro ⟨m, hm⟩
    exact Fin.succ_ne_zero _ hm
  have hfun : toFun hL = (Fin.cons ⟨x.2.1, hc⟩ fun m => copyWire h t
      ((Fin.cons 0 fun m => (toFun hv m).succ : Fin ((B x.1).1 + 1) → Fin (q + 1)) m) :
        Fin ((B x.1).1 + 1 + 1) → Fin n) := by
    funext m
    refine Fin.ext ?_
    rw [toFun_val]
    refine Fin.cases ?_ (fun m' => ?_) m
    · simp
    · refine Fin.cases ?_ (fun m'' => ?_) m'
      · simp [copyWire_val]
      · simp only [Fin.val_succ, Fin.cons_succ, copyWire_val, List.getElem_cons_succ,
          List.getElem_map, toFun_val]
        omega
  have key : ∀ g : Gate, g = ctrlGate (ctrlGate (B x.1)) →
      (if h' : IsValid g.1 n (instrStep (base + t * (q + 1)) x).2 then opAt g.2.1 (toFun h')
        else 1) = opAt (ctrl (ctrl (B x.1).2.1)) (toFun hL) := by
    rintro g rfl
    rw [dif_pos (show IsValid (ctrlGate (ctrlGate (B x.1))).1 n
      (instrStep (base + t * (q + 1)) x).2 from hL)]
    rfl
  have hstep : wireStepMatrix C n (instrStep (base + t * (q + 1)) x) =
      opAt (ctrl (ctrl (B x.1).2.1)) (toFun hL) := key _ hC
  rw [hstep, hfun, opAt_ctrl_mulVec_prodState (ctrl (B x.1).2.1) (copyWire h) (copyWire_inj h) s φ
    (isClassical_copyWire h (i := ⟨x.2.1, hc⟩) hcl) t hvinj]
  have hext : extend s x.2.1 = s ⟨x.2.1, hc⟩ := extend_of_lt s hc
  unfold instrMatrix
  rw [dif_pos hv, hext]
  by_cases hs : s ⟨x.2.1, hc⟩ = true
  · rw [if_pos hs, if_pos hs, opAt_ctrl_cons]
  · rw [if_neg hs, if_neg hs]
    have h1 : ctrl (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) = 1 := fork_one
    rw [h1, Matrix.one_mulVec, Function.update_eq_self]

/-- The controlled gate of a product is the product of the controlled gates. -/
theorem ctrl_mul {k : ℕ} (g g' : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    ctrl (g * g') = ctrl g * ctrl g' := by
  have h := fork_mul (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) g 1 g'
  rw [one_mul] at h
  exact h

/-- The steps of the instructions of the copy `t` act on the state of that copy by the
controlled matrix that the instructions test. -/
theorem wireCircuitMatrix_instrSteps_mulVec_prodState (h : base + Tn * (q + 1) ≤ n)
    (s : Fin n → Bool) (t : Fin Tn) (I : List (ι × ℕ × List ℕ))
    (hI : ∀ x ∈ I, C x.1 = ctrlGate (ctrlGate (B x.1)) ∧ IsValid (B x.1).1 q x.2.2 ∧
      x.2.1 < n ∧ (x.2.1 < base ∨ base + Tn * (q + 1) ≤ x.2.1))
    (φ : Fin Tn → (Fin (q + 1) → Bool) → ℂ) :
    (wireCircuitMatrix C n (I.map (instrStep (base + t * (q + 1))))).mulVec
        (prodState (copyWire h) s φ) =
      prodState (copyWire h) s (Function.update φ t
        ((ctrl (testMatrix B q (extend s) I)).mulVec (φ t))) := by
  induction I generalizing φ with
  | nil =>
    have h1 : ctrl (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) = 1 := fork_one
    rw [List.map_nil, wireCircuitMatrix_nil, Matrix.one_mulVec, testMatrix_nil, h1,
      Matrix.one_mulVec, Function.update_eq_self]
  | cons x I ih =>
    obtain ⟨hC, hv, hc, hcl⟩ := hI x List.mem_cons_self
    rw [List.map_cons, wireCircuitMatrix_cons, ← Matrix.mulVec_mulVec,
      wireStepMatrix_instrStep_mulVec_prodState C B h s φ t hC hv hc hcl,
      ih (fun x' hx' => hI x' (List.mem_cons_of_mem _ hx')), Function.update_self,
      Function.update_idem, testMatrix_cons, ctrl_mul, Matrix.mulVec_mulVec]

/-- The Hadamard test of the copy `t` acts on the state of that copy by the matrix of the
Hadamard test of the matrix that the instructions test. -/
theorem wireCircuitMatrix_testSteps_mulVec_prodState {iH : ι} (hH : C iH = hadamardGate)
    (h : base + Tn * (q + 1) ≤ n) (s : Fin n → Bool) (t : Fin Tn)
    (I : List (ι × ℕ × List ℕ))
    (hI : ∀ x ∈ I, C x.1 = ctrlGate (ctrlGate (B x.1)) ∧ IsValid (B x.1).1 q x.2.2 ∧
      x.2.1 < n ∧ (x.2.1 < base ∨ base + Tn * (q + 1) ≤ x.2.1))
    (φ : Fin Tn → (Fin (q + 1) → Bool) → ℂ) :
    (wireCircuitMatrix C n (testSteps iH (base + t * (q + 1)) I)).mulVec
        (prodState (copyWire h) s φ) =
      prodState (copyWire h) s (Function.update φ t
        ((hadamardTest (testMatrix B q (extend s) I)).mulVec (φ t))) := by
  rw [testSteps, wireCircuitMatrix_cons, wireCircuitMatrix_append, wireCircuitMatrix_cons,
    wireCircuitMatrix_nil, one_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    wireStepMatrix_hadamard_mulVec_prodState C hH h s φ t,
    wireCircuitMatrix_instrSteps_mulVec_prodState C B h s t I hI,
    wireStepMatrix_hadamard_mulVec_prodState C hH h s _ t]
  simp only [Function.update_self, Function.update_idem]
  rw [hadamardTest, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]

/-- The Hadamard tests of a list of distinct copies act on the states of these copies. -/
theorem wireCircuitMatrix_flatMap_testSteps_mulVec_prodState {iH : ι}
    (hH : C iH = hadamardGate) (h : base + Tn * (q + 1) ≤ n) (s : Fin n → Bool)
    (I : ℕ → List (ι × ℕ × List ℕ)) (ts : List (Fin Tn)) (hts : ts.Nodup)
    (hI : ∀ t ∈ ts, ∀ x ∈ I t, C x.1 = ctrlGate (ctrlGate (B x.1)) ∧
      IsValid (B x.1).1 q x.2.2 ∧ x.2.1 < n ∧ (x.2.1 < base ∨ base + Tn * (q + 1) ≤ x.2.1))
    (φ : Fin Tn → (Fin (q + 1) → Bool) → ℂ) :
    (wireCircuitMatrix C n
        (ts.flatMap fun t : Fin Tn => testSteps iH (base + t * (q + 1)) (I t))).mulVec
        (prodState (copyWire h) s φ) =
      prodState (copyWire h) s fun t =>
        if t ∈ ts then (hadamardTest (testMatrix B q (extend s) (I t))).mulVec (φ t)
        else φ t := by
  induction ts generalizing φ with
  | nil => simp [wireCircuitMatrix_nil]
  | cons t ts ih =>
    rw [List.nodup_cons] at hts
    rw [List.flatMap_cons, wireCircuitMatrix_append, ← Matrix.mulVec_mulVec,
      wireCircuitMatrix_testSteps_mulVec_prodState C B hH h s t (I t)
        (hI t List.mem_cons_self),
      ih hts.2 fun t' ht' => hI t' (List.mem_cons_of_mem _ ht')]
    congr 1
    funext t'
    by_cases htt : t' = t
    · subst htt
      rw [if_neg hts.1, if_pos List.mem_cons_self, Function.update_self]
    · rw [Function.update_of_ne htt]
      by_cases hmem : t' ∈ ts
      · rw [if_pos hmem, if_pos (List.mem_cons_of_mem _ hmem)]
      · rw [if_neg hmem, if_neg fun h' => hmem ((List.mem_cons.1 h').resolve_left htt)]

/-- The outcome of a sampling circuit. Let `s₁` be the bit string that the program `P` makes
of the input `s₀`, with `false` on the control qubit of every copy, and let the program `F` send
an outcome of the Hadamard tests into the set `A` or not according to the bits `b` of the
control qubits only, as `Fb b` tells. Then the probability of `A` is the sum over `b` of `Fb b`
times the probability of `b` for independent control qubits, the control qubit of the copy `t`
showing `0` with probability `(1 + Re ⟨Z|M|Z⟩) / 2`, where `M` is the matrix tested by the
instructions of the copy and `Z` the bit string of `s₁` on the other qubits of the copy. -/
theorem measureProb_samplingSteps (idx : ℕ → ι)
    (hidx : ∀ k, k < 3 → C (idx (k + 1)) = mcxGate k) {iH : ι} (hH : C iH = hadamardGate)
    (h : base + Tn * (q + 1) ≤ n) (P F : List (List ℕ))
    (hP : ∀ op ∈ P, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, a < n)
    (hF : ∀ op ∈ F, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, a < n)
    (I : ℕ → List (ι × ℕ × List ℕ))
    (hI : ∀ t < Tn, ∀ x ∈ I t, C x.1 = ctrlGate (ctrlGate (B x.1)) ∧
      IsValid (B x.1).1 q x.2.2 ∧ x.2.1 < n ∧ (x.2.1 < base ∨ base + Tn * (q + 1) ≤ x.2.1))
    (s₀ : Fin n → Bool) (hctl : ∀ t : Fin Tn, opsFun n P s₀ (copyWire h t 0) = false)
    (A : Set (Fin n → Bool)) (Fb : (Fin Tn → Bool) → ℝ)
    (hFb : ∀ y : Fin n → Bool,
      (∀ i : Fin n, ((i : ℕ) < base ∨ base + Tn * (q + 1) ≤ (i : ℕ)) →
        y i = opsFun n P s₀ i) →
      (opsFun n F ⁻¹' A).indicator (1 : (Fin n → Bool) → ℝ) y =
        Fb fun t => y (copyWire h t 0)) :
    measureProb (wireCircuitMatrix C n (samplingSteps idx iH P F Tn base q I)) s₀ A =
      ∑ b : Fin Tn → Bool, Fb b * ∏ t : Fin Tn, (1 + (if b t then -1 else 1) *
        (testMatrix B q (extend (opsFun n P s₀)) (I t)
          (fun j => opsFun n P s₀ (copyWire h t j.succ))
          (fun j => opsFun n P s₀ (copyWire h t j.succ))).re) / 2 := by
  classical
  set s₁ := opsFun n P s₀ with hs₁
  -- the state before the second program
  have hrange : (List.range Tn).flatMap (fun t => testSteps iH (base + t * (q + 1)) (I t)) =
      (List.finRange Tn).flatMap fun t : Fin Tn =>
        testSteps iH (base + t * (q + 1)) (I t) := by
    rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  have hstate : (wireCircuitMatrix C n ((P.map fun op => (idx op.length, op)) ++
      (List.range Tn).flatMap fun t => testSteps iH (base + t * (q + 1)) (I t))).mulVec
        (Pi.single s₀ 1) =
      prodState (copyWire h) s₁ fun t =>
        (hadamardTest (testMatrix B q (extend s₁) (I t))).mulVec
          (Pi.single (Fin.cons false fun j => s₁ (copyWire h t j.succ)) 1) := by
    rw [wireCircuitMatrix_append, ← Matrix.mulVec_mulVec,
      wireCircuitMatrix_ops_mulVec_single C idx hidx P hP s₀, ← hs₁,
      single_eq_prodState (copyWire h) s₁, hrange,
      wireCircuitMatrix_flatMap_testSteps_mulVec_prodState C B hH h s₁ I (List.finRange Tn)
        (List.nodup_finRange Tn) fun t _ => hI t t.2]
    congr 1
    funext t
    rw [if_pos (List.mem_finRange t)]
    congr 2
    funext m
    refine Fin.cases ?_ (fun j => ?_) m
    · rw [Fin.cons_zero]
      exact hctl t
    · rw [Fin.cons_succ]
  have hcol : ∀ y, wireCircuitMatrix C n (samplingSteps idx iH P F Tn base q I) y s₀ =
      (wireCircuitMatrix C n (F.map fun op => (idx op.length, op))).mulVec
        (prodState (copyWire h) s₁ fun t =>
          (hadamardTest (testMatrix B q (extend s₁) (I t))).mulVec
            (Pi.single (Fin.cons false fun j => s₁ (copyWire h t j.succ)) 1)) y := by
    intro y
    rw [← hstate, Matrix.mulVec_mulVec, ← wireCircuitMatrix_append,
      Complexity.CircuitAcceptance.mulVec_single_one]
    rfl
  unfold measureProb
  simp only [hcol]
  rw [sum_indicator_normSq_ops_mulVec C idx hidx F hF]
  have hind : ∀ y : Fin n → Bool, (opsFun n F ⁻¹' A).indicator
      (fun y => Complex.normSq (prodState (copyWire h) s₁ (fun t =>
        (hadamardTest (testMatrix B q (extend s₁) (I t))).mulVec
          (Pi.single (Fin.cons false fun j => s₁ (copyWire h t j.succ)) 1)) y)) y =
      Complex.normSq (prodState (copyWire h) s₁ (fun t =>
        (hadamardTest (testMatrix B q (extend s₁) (I t))).mulVec
          (Pi.single (Fin.cons false fun j => s₁ (copyWire h t j.succ)) 1)) y) *
        (opsFun n F ⁻¹' A).indicator (1 : (Fin n → Bool) → ℝ) y := by
    intro y
    by_cases hy : y ∈ opsFun n F ⁻¹' A
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  simp only [hind]
  rw [sum_normSq_prodState_mul (copyWire h) (copyWire_inj h) s₁ _ 0 _ Fb
    fun y hy => hFb y fun i hi => hy i (isClassical_copyWire h hi)]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  exact sum_normSq_hadamardTest _ _
    (sum_normSq_col (testMatrix_mem_unitaryGroup B q (extend s₁) (I t)) _) (b t)

end ProdState

end Wire

end Quantum
