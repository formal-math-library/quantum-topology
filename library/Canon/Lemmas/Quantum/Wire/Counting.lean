import Canon.Lemmas.Quantum.Wire.Route
import Canon.Lemmas.Quantum.Wire.Sampling

/-!
# Counting circuits

A counting circuit on a register of `n` qubits applies the Hadamard gate to each of the `m`
wires `base, …, base + m - 1` and then runs a classical program. Started in a basis state that
shows `false` on these wires, it ends in the uniform superposition of the images, under the
program, of the `2 ^ m` bit strings obtained by writing a word on these wires. So the
probability of a set of outcomes is the number of words whose image lies in the set, divided by
`2 ^ m`.

* `Wire.countingSteps`: the wire circuit.
* `Wire.writeBits`: a bit string with a word written on the `m` wires.
* `Wire.measureProb_countingSteps`: the probability of a set of outcomes.
* `Wire.loadWord`: the values of all the wires when a word is written from a wire on and every
  other wire holds `false`.
* `Wire.measureProb_route_countingSteps`: for a program that leaves on a wire `out` the value
  `R y` of a relation at the word `y` written on the `m` wires, followed by a controlled
  negation of the wire `0` by the wire `out`, the circuit on consecutive qubits
  (`Wire.route`), started in the zero state, shows `true` on the qubit `0` with probability
  `#{y | R y} / 2 ^ m`.
-/

namespace Quantum

open Complexity.CircuitAcceptance Matrix

namespace Wire

variable {ι : Type*}

/-- The wire circuit of a counting circuit: the Hadamard gate of index `iH` on each of the `m`
wires from `base` on, then the program `ops`, the controlled negation on `k` wires having the
index `idx k`. -/
def countingSteps (idx : ℕ → ι) (iH : ι) (base m : ℕ) (ops : List (List ℕ)) :
    List (ι × List ℕ) :=
  ((List.range m).map fun t => (iH, [base + t])) ++ ops.map fun op => (idx op.length, op)

/-- The bit string of a register of `n` qubits that shows the bits of the word `b` on the `m`
wires from `base` on and the bits of `s` on the other wires. -/
def writeBits {n m : ℕ} (base : ℕ) (b : Fin m → Bool) (s : Fin n → Bool) : Fin n → Bool :=
  fun i => if h : base ≤ (i : ℕ) ∧ (i : ℕ) < base + m then b ⟨i - base, by omega⟩ else s i

section ProdState

variable (C : ι → Gate) {n base q Tn : ℕ}

/-- The Hadamard gates on the control qubits of a list of distinct copies act on the states of
these copies. -/
theorem wireCircuitMatrix_map_hadamard_mulVec_prodState {iH : ι} (hH : C iH = hadamardGate)
    (h : base + Tn * (q + 1) ≤ n) (s : Fin n → Bool) (ts : List (Fin Tn)) (hts : ts.Nodup)
    (φ : Fin Tn → (Fin (q + 1) → Bool) → ℂ) :
    (wireCircuitMatrix C n (ts.map fun t : Fin Tn => (iH, [base + t * (q + 1)]))).mulVec
        (prodState (copyWire h) s φ) =
      prodState (copyWire h) s fun t =>
        if t ∈ ts then
          (opAt Register.hadamard (fun _ : Fin 1 => (0 : Fin (q + 1)))).mulVec (φ t)
        else φ t := by
  induction ts generalizing φ with
  | nil => simp [wireCircuitMatrix_nil]
  | cons t ts ih =>
    rw [List.nodup_cons] at hts
    rw [List.map_cons, wireCircuitMatrix_cons, ← Matrix.mulVec_mulVec,
      wireStepMatrix_hadamard_mulVec_prodState C hH h s φ t, ih hts.2]
    congr 1
    funext t'
    by_cases htt : t' = t
    · subst htt
      rw [if_neg hts.1, if_pos List.mem_cons_self, Function.update_self]
    · rw [Function.update_of_ne htt]
      by_cases hmem : t' ∈ ts
      · rw [if_pos hmem, if_pos (List.mem_cons_of_mem _ hmem)]
      · rw [if_neg hmem, if_neg fun h' => hmem ((List.mem_cons.1 h').resolve_left htt)]

/-- The Hadamard matrix sends the basis state `|0⟩` of one qubit to a state that shows each of
the two bits with probability `1 / 2`. -/
theorem sum_normSq_hadamard_mulVec_single (b : Bool) :
    (∑ v : Fin (0 + 1) → Bool, if v 0 = b then
      Complex.normSq ((opAt Register.hadamard (fun _ : Fin 1 => (0 : Fin (0 + 1)))).mulVec
        (Pi.single (fun _ => false) 1) v) else 0) = 1 / 2 := by
  have hv : ∀ v : Fin (0 + 1) → Bool,
      Complex.normSq ((opAt Register.hadamard (fun _ : Fin 1 => (0 : Fin (0 + 1)))).mulVec
        (Pi.single (fun _ => false) 1) v) = 1 / 2 := by
    intro v
    have hcons : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
    have hf : (fun _ => false : Fin (0 + 1) → Bool) = Fin.cons false (Fin.tail v) := by
      funext j
      refine Fin.cases ?_ (fun j' => j'.elim0) j
      rw [Fin.cons_zero]
    have hne : (Fin.cons true (Fin.tail v) : Fin (0 + 1) → Bool) ≠ Fin.cons false (Fin.tail v) :=
      fun h => by simpa using congrFun h 0
    rw [hcons, opAt_hadamard_mulVec_cons, hf, Pi.single_eq_same, Pi.single_eq_of_ne hne,
      mul_zero, add_zero, mul_one, map_inv₀, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [hv]
  rw [Register.sum_fin_one_bool]
  cases b <;> simp

/-- The outcome of a counting circuit. Started in a basis state `s₀` that shows `false` on the
`m` wires from `base` on, the circuit ends in a set `A` of outcomes with the probability
`N / 2 ^ m`, where `N` is the number of words `b` of `m` bits such that the program sends the
bit string `s₀` with `b` written on these wires into `A`. -/
theorem measureProb_countingSteps (idx : ℕ → ι)
    (hidx : ∀ k, k < 3 → C (idx (k + 1)) = mcxGate k) {iH : ι} (hH : C iH = hadamardGate)
    {m : ℕ} (h : base + m ≤ n) (ops : List (List ℕ))
    (hops : ∀ op ∈ ops, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, a < n)
    (s₀ : Fin n → Bool)
    (hs₀ : ∀ i : Fin n, base ≤ (i : ℕ) → (i : ℕ) < base + m → s₀ i = false)
    (A : Set (Fin n → Bool)) :
    measureProb (wireCircuitMatrix C n (countingSteps idx iH base m ops)) s₀ A =
      (Nat.card {b : Fin m → Bool // opsFun n ops (writeBits base b s₀) ∈ A} : ℝ) / 2 ^ m := by
  classical
  have h' : base + m * (0 + 1) ≤ n := by omega
  have hrange : (List.range m).map (fun t => (iH, [base + t])) =
      (List.finRange m).map fun t : Fin m => (iH, [base + (t : ℕ) * (0 + 1)]) := by
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    refine List.map_congr_left fun t _ => ?_
    simp
  -- the state before the program
  have hstate : (wireCircuitMatrix C n ((List.range m).map fun t => (iH, [base + t]))).mulVec
      (Pi.single s₀ 1) = prodState (copyWire h') s₀ fun _ : Fin m =>
        (opAt Register.hadamard (fun _ : Fin 1 => (0 : Fin (0 + 1)))).mulVec
          (Pi.single (fun _ => false) 1) := by
    rw [single_eq_prodState (copyWire h') s₀, hrange,
      wireCircuitMatrix_map_hadamard_mulVec_prodState C hH h' s₀ (List.finRange m)
        (List.nodup_finRange m)]
    congr 1
    funext t
    rw [if_pos (List.mem_finRange t)]
    congr 2
    funext j
    refine hs₀ _ ?_ ?_
    · rw [copyWire_val]
      omega
    · have := j.2
      have := t.2
      rw [copyWire_val]
      omega
  have hcol : ∀ y, wireCircuitMatrix C n (countingSteps idx iH base m ops) y s₀ =
      (wireCircuitMatrix C n (ops.map fun op => (idx op.length, op))).mulVec
        (prodState (copyWire h') s₀ fun _ : Fin m =>
          (opAt Register.hadamard (fun _ : Fin 1 => (0 : Fin (0 + 1)))).mulVec
            (Pi.single (fun _ => false) 1)) y := by
    intro y
    rw [← hstate, Matrix.mulVec_mulVec, ← wireCircuitMatrix_append,
      Complexity.CircuitAcceptance.mulVec_single_one]
    rfl
  unfold measureProb
  simp only [hcol]
  rw [sum_indicator_normSq_ops_mulVec C idx hidx ops hops]
  have hind : ∀ y : Fin n → Bool, (opsFun n ops ⁻¹' A).indicator
      (fun y => Complex.normSq (prodState (copyWire h') s₀ (fun _ : Fin m =>
        (opAt Register.hadamard (fun _ : Fin 1 => (0 : Fin (0 + 1)))).mulVec
          (Pi.single (fun _ => false) 1)) y)) y =
      Complex.normSq (prodState (copyWire h') s₀ (fun _ : Fin m =>
        (opAt Register.hadamard (fun _ : Fin 1 => (0 : Fin (0 + 1)))).mulVec
          (Pi.single (fun _ => false) 1)) y) *
        (opsFun n ops ⁻¹' A).indicator (1 : (Fin n → Bool) → ℝ) y := by
    intro y
    by_cases hy : y ∈ opsFun n ops ⁻¹' A
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  simp only [hind]
  -- an outcome that agrees with `s₀` outside the `m` wires is `s₀` with a word written on them
  have hwrite : ∀ y : Fin n → Bool, (∀ i, IsClassical (copyWire h') i → y i = s₀ i) →
      y = writeBits base (fun t => y (copyWire h' t 0)) s₀ := by
    intro y hy
    funext i
    unfold writeBits
    split_ifs with hi
    · congr 1
      refine Fin.ext ?_
      rw [copyWire_val]
      simp only [Fin.val_zero]
      omega
    · exact hy i (isClassical_copyWire h' (by omega))
  rw [sum_normSq_prodState_mul (copyWire h') (copyWire_inj h') s₀ _ 0 _
    (fun b => (opsFun n ops ⁻¹' A).indicator (1 : (Fin n → Bool) → ℝ) (writeBits base b s₀))
    fun y hy => by rw [← hwrite y hy]]
  simp only [sum_normSq_hadamard_mulVec_single, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Finset.sum_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum : ∑ b : Fin m → Bool,
      (opsFun n ops ⁻¹' A).indicator (1 : (Fin n → Bool) → ℝ) (writeBits base b s₀) =
      ((Finset.univ.filter fun b : Fin m → Bool =>
        opsFun n ops (writeBits base b s₀) ∈ A).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : opsFun n ops (writeBits base b s₀) ∈ A
    · rw [Set.indicator_of_mem (show writeBits base b s₀ ∈ opsFun n ops ⁻¹' A from hb),
        if_pos hb, Pi.one_apply, Nat.cast_one]
    · rw [Set.indicator_of_notMem (show writeBits base b s₀ ∉ opsFun n ops ⁻¹' A from hb),
        if_neg hb, Nat.cast_zero]
  rw [hsum, one_div, inv_pow, div_eq_mul_inv]

end ProdState

/-- A property of every step of a counting circuit follows from the property for the Hadamard
gates and for the steps of the program. -/
theorem forall_mem_countingSteps (idx : ℕ → ι) (iH : ι) (base m : ℕ) (ops : List (List ℕ))
    (Pr : ι × List ℕ → Prop) (hH : ∀ t < m, Pr (iH, [base + t]))
    (hops : ∀ op ∈ ops, Pr (idx op.length, op)) :
    ∀ s ∈ countingSteps idx iH base m ops, Pr s := by
  intro s hs
  simp only [countingSteps, List.mem_append, List.mem_map, List.mem_range] at hs
  rcases hs with ⟨t, ht, rfl⟩ | ⟨op, hop, rfl⟩
  · exact hH t ht
  · exact hops op hop

/-- The values of all the wires when the word `y` is written on the wires from `base` on and
every other wire holds `false`. -/
def loadWord (base : ℕ) (y : List Bool) : ℕ → Bool :=
  fun j => decide (base ≤ j) && y.getD (j - base) false

/-- A wire before `base` holds `false`. -/
theorem loadWord_of_lt (y : List Bool) {base j : ℕ} (h : j < base) : loadWord base y j = false := by
  simp [loadWord, Nat.not_le.2 h]

/-- The wire `base + t` holds the bit `t` of the word. -/
theorem loadWord_add (base : ℕ) (y : List Bool) (t : ℕ) :
    loadWord base y (base + t) = y.getD t false := by
  simp [loadWord]

/-- The bit string of a register with a word written on `m` of its wires and `false` on the
others gives the values of all the wires with that word written. -/
theorem extend_writeBits {n m base : ℕ} (h : base + m ≤ n) (b : Fin m → Bool) :
    extend (writeBits base b fun _ : Fin n => false) = loadWord base (List.ofFn b) := by
  funext j
  unfold loadWord
  by_cases hj : j < n
  · rw [extend_of_lt _ hj]
    unfold writeBits
    split_ifs with hb
    · have hb' : base ≤ j ∧ j < base + m := hb
      have h1 : decide (base ≤ j) = true := decide_eq_true hb'.1
      have h2 : j - base < (List.ofFn b).length := by
        rw [List.length_ofFn]
        omega
      rw [h1, Bool.true_and, List.getD_eq_getElem _ _ h2, List.getElem_ofFn]
    · have hb' : ¬(base ≤ j ∧ j < base + m) := hb
      by_cases hb1 : base ≤ j
      · have h2 : (List.ofFn b).length ≤ j - base := by
          rw [List.length_ofFn]
          omega
        rw [List.getD_eq_default _ _ h2, Bool.and_false]
      · rw [decide_eq_false hb1, Bool.false_and]
  · have h2 : (List.ofFn b).length ≤ j - base := by
      rw [List.length_ofFn]
      omega
    rw [extend_of_le _ (by omega), List.getD_eq_default _ _ h2, Bool.and_false]

/-- **The counting circuit of a program that decides a relation.** Let the program `ops`, on
wires `1, …, B - 1`, leave on the wire `out` the value `R y` when it starts with the word `y` of
`m` bits written on the wires from `base` on and `false` everywhere else. The circuit on
consecutive qubits of the counting circuit of `ops` followed by a controlled negation of the
wire `0` by the wire `out`, started in the zero state, shows `true` on the qubit `0` with
probability `N / 2 ^ m`, where `N` is the number of words `y` of `m` bits with `R y = true`. -/
theorem measureProb_route_countingSteps {ι : Type} (H : ι → Gate) (idx : ℕ → ι)
    (hidx : ∀ k, k < 3 → H (idx (k + 1)) = mcxGate k) {iH iS : ι} (hH : H iH = hadamardGate)
    (hS : H iS = swapGate) {n B base m out : ℕ} (hn : B + 3 ≤ n) (hbase : 0 < base)
    (hm : base + m ≤ B) (hout : 0 < out) (houtB : out < B) (ops : List (List ℕ))
    (hops : ∀ op ∈ ops, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, 0 < a ∧ a < B)
    (R : List Bool → Bool)
    (hR : ∀ y : List Bool, y.length = m → runOps ops (loadWord base y) out = R y) :
    measureProb (circuitMatrix H n (route iS B
        (countingSteps idx iH base m (ops ++ [[out, 0]])))) (fun _ => false)
        {y | y ⟨0, by omega⟩ = true} =
      (Nat.card {y : List Bool // y.length = m ∧ R y = true} : ℝ) / 2 ^ m := by
  have hops' : ∀ op ∈ ops ++ [[out, 0]],
      op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, a < B := by
    intro op hop
    rcases List.mem_append.1 hop with hop | hop
    · obtain ⟨h1, h2, h3, h4⟩ := hops op hop
      exact ⟨h1, h2, h3, fun a ha => (h4 a ha).2⟩
    · rw [List.mem_singleton] at hop
      subst hop
      refine ⟨by simp, by simp, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_true]
        omega
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        omega
  have hroute : circuitMatrix H n (route iS B
      (countingSteps idx iH base m (ops ++ [[out, 0]]))) =
      wireCircuitMatrix H n (countingSteps idx iH base m (ops ++ [[out, 0]])) := by
    refine circuitMatrix_route H hS _ (forall_mem_countingSteps idx iH base m _ _ ?_ ?_)
    · intro t ht
      refine ⟨?_, List.nodup_singleton _, ?_, ?_⟩
      · rw [hH]
        rfl
      · intro a ha
        rw [List.mem_singleton] at ha
        omega
      · rw [hH]
        change B + 1 ≤ n
        omega
    · intro op hop
      obtain ⟨h1, h2, h3, h4⟩ := hops' op hop
      obtain ⟨k, hk⟩ : ∃ k, op.length = k + 1 :=
        ⟨op.length - 1, by have := List.length_pos_iff.2 h1; omega⟩
      have hg : H (idx op.length) = mcxGate k := by
        rw [hk]
        exact hidx k (by omega)
      refine ⟨?_, h3, h4, ?_⟩
      · rw [hg]
        exact hk
      · rw [hg]
        change B + (k + 1) ≤ n
        omega
  rw [hroute, measureProb_countingSteps H idx hidx hH (show base + m ≤ n by omega) _
    (fun op hop => ⟨(hops' op hop).1, (hops' op hop).2.1, (hops' op hop).2.2.1,
      fun a ha => ((hops' op hop).2.2.2 a ha).trans_le (by omega)⟩)
    (fun _ => false) (fun _ _ _ => rfl)]
  congr 2
  -- the wire `0` after the program shows the value of the relation
  have hkey : ∀ b : Fin m → Bool,
      opsFun n (ops ++ [[out, 0]]) (writeBits base b fun _ => false) ⟨0, by omega⟩ =
        R (List.ofFn b) := by
    intro b
    unfold opsFun
    rw [extend_writeBits (by omega) b, runOps_append, runOps_cons, runOps_nil, applyOp_pair,
      Function.update_self, hR _ (List.length_ofFn),
      runOps_of_forall_ne ops _ (i := 0) fun op hop c hc =>
        ((hops op hop).2.2.2 c (List.mem_of_getLast? hc)).1.ne,
      loadWord_of_lt _ hbase, Bool.false_xor]
  have hofFn : ∀ y : {y : List Bool // y.length = m ∧ R y = true},
      List.ofFn (fun i : Fin m => y.1[i.1]'(by rw [y.2.1]; exact i.2)) = y.1 := by
    intro y
    refine List.ext_getElem (by rw [List.length_ofFn, y.2.1]) fun i h1 h2 => ?_
    rw [List.getElem_ofFn]
  refine Nat.card_congr ⟨fun b => ⟨List.ofFn b.1, List.length_ofFn, (hkey b.1).symm.trans b.2⟩,
    fun y => ⟨fun i => y.1[i.1]'(by rw [y.2.1]; exact i.2), ?_⟩, fun b => ?_, fun y => ?_⟩
  · change opsFun n (ops ++ [[out, 0]]) (writeBits base _ fun _ => false) ⟨0, by omega⟩ = true
    rw [hkey, hofFn y]
    exact y.2.2
  · refine Subtype.ext ?_
    funext i
    change (List.ofFn b.1)[i.1]'(by rw [List.length_ofFn]; exact i.2) = b.1 i
    rw [List.getElem_ofFn]
  · exact Subtype.ext (hofFn y)

end Wire

end Quantum
