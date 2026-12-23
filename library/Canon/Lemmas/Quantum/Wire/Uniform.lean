import Canon.Lemmas.Complexity.PolyTime.RawCircuit
import Canon.Lemmas.Quantum.Wire.Route
import Canon.Lemmas.Quantum.Wire.Sampling

/-!
# Wire circuits are written in polynomial time

The circuit `Quantum.Wire.route iS B c` of a wire circuit `c` and the wire circuit
`Quantum.Wire.samplingSteps` of a sampling circuit are list programs. This file shows that they
are computed in polynomial time from their parameters, in the typed layer
`Complexity.PolyTime`: wires and positions are numbers in binary, the bench `B` and the number
of copies are given in unary.

* `Quantum.Wire.polyTime_swapPath`, `Quantum.Wire.polyTime_benchSwaps`: the exchanges of
  neighbours that exchange two wires, and that bring a list of wires to the bench.
* `Quantum.Wire.polyTime_route`: the circuit of a wire circuit.
* `Quantum.Wire.le_of_mem_route`: its positions are bounded, and
  `Quantum.Wire.inFP_circuitCode_route`: a family of such circuits is polynomial-time uniform.
* `Quantum.Wire.polyTime_testSteps`, `Quantum.Wire.polyTime_samplingSteps`: the wire circuit of a
  Hadamard test and of a sampling circuit.
-/

namespace Quantum

namespace Wire

open Complexity

variable {γ : Type} [PCode γ]

/-! ### Routing -/

/-- The numbers below `b` that are at least `a` are the `b - a` numbers from `a` on. -/
theorem filter_range_le (a b : ℕ) :
    ((List.range b).filter fun i => decide (a ≤ i)) = List.range' a (b - a) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : a ≤ b
    · have e : ([b].filter fun i => decide (a ≤ i)) = [b] := by simp [h]
      have e' : b + 1 - a = (b - a) + 1 := by omega
      rw [e, e', List.range'_concat, Nat.one_mul, Nat.add_sub_cancel' h]
    · have e : ([b].filter fun i => decide (a ≤ i)) = [] := by simp [h]
      have e₁ : b - a = 0 := by omega
      have e₂ : b + 1 - a = 0 := by omega
      rw [e, e₁, e₂, List.append_nil]

/-- The exchanges of neighbours that exchange two wires are computed in polynomial time, the
second wire being given in unary. -/
theorem polyTime_swapPath {a b : γ → ℕ} (ha : PolyTime a)
    (hb : PolyTime fun c => List.replicate (b c) ()) :
    PolyTime fun c => swapPath (a c) (b c) := by
  have hb' : PolyTime fun c => List.replicate (b c - 1) () :=
    hb.tail.congr fun c => List.tail_replicate
  have htest : PolyTime fun p : γ × ℕ => decide (a p.1 ≤ p.2) :=
    PolyTime.natLE (ha.comp PolyTime.fst') PolyTime.snd'
  have h₁ : PolyTime fun c => (List.range (b c)).filter fun i => decide (a c ≤ i) :=
    PolyTime.filter (p := fun c i => decide (a c ≤ i)) htest (PolyTime.listRange hb)
  have h₂ : PolyTime fun c => (List.range (b c - 1)).filter fun i => decide (a c ≤ i) :=
    PolyTime.filter (p := fun c i => decide (a c ≤ i)) htest (PolyTime.listRange hb')
  refine (h₁.append h₂.reverse).congr fun c => ?_
  rw [swapPath, filter_range_le, filter_range_le, Nat.sub_right_comm]

/-- The exchanges that bring a list of wires to the bench: those of the `j`-th wire and the
qubit `B + j`, one wire after the other. -/
theorem benchSwaps_eq_flatMap (B : ℕ) (ws : List ℕ) :
    benchSwaps B ws =
      (ws.zip (List.range ws.length)).flatMap fun p => swapPath p.1 (B + p.2) := by
  induction ws generalizing B with
  | nil => rfl
  | cons a ws ih =>
    rw [benchSwaps, ih, List.length_cons, List.range_succ_eq_map, List.zip_cons_cons,
      List.flatMap_cons, List.zip_map_right, List.flatMap_map, Nat.add_zero]
    congr 1
    refine List.flatMap_congr fun p _ => ?_
    change swapPath p.1 (B + 1 + p.2) = swapPath p.1 (B + (p.2 + 1))
    rw [Nat.add_assoc, Nat.add_comm 1]

/-- The exchanges that bring a list of wires to the bench are computed in polynomial time, the
first qubit of the bench being given in unary. -/
theorem polyTime_benchSwaps {B : γ → ℕ} {ws : γ → List ℕ}
    (hB : PolyTime fun c => List.replicate (B c) ()) (hws : PolyTime ws) :
    PolyTime fun c => benchSwaps (B c) (ws c) := by
  have hmin : PolyTime fun x : γ × ℕ × ℕ => List.replicate (min x.2.2 (ws x.1).length) () :=
    PolyTime.unaryMin (n := fun x : γ × ℕ × ℕ => x.2.2) (b := fun x => (ws x.1).length)
      (PolyTime.snd'.comp PolyTime.snd') (hws.comp PolyTime.fst').length
  have hsum : PolyTime fun x : γ × ℕ × ℕ =>
      List.replicate (B x.1 + min x.2.2 (ws x.1).length) () :=
    ((hB.comp PolyTime.fst').append hmin).congr fun x => List.replicate_append_replicate
  have hpath : PolyTime fun x : γ × ℕ × ℕ =>
      swapPath x.2.1 (B x.1 + min x.2.2 (ws x.1).length) :=
    polyTime_swapPath (PolyTime.fst'.comp PolyTime.snd') hsum
  have hzip : PolyTime fun c => (ws c).zip (List.range (ws c).length) :=
    hws.zip (PolyTime.listRange hws.length)
  refine (PolyTime.flatMap
    (g := fun c (p : ℕ × ℕ) => swapPath p.1 (B c + min p.2 (ws c).length)) hpath hzip).congr
    fun c => ?_
  rw [benchSwaps_eq_flatMap]
  refine List.flatMap_congr fun p hp => ?_
  have h : p.2 < (ws c).length := List.mem_range.1 (List.of_mem_zip hp).2
  rw [min_eq_left h.le]

/-- **The circuit of a wire circuit is computed in polynomial time** from the wire circuit, the
first qubit of the bench being given in unary. -/
theorem polyTime_route {ι : Type} [PCode ι] (iS : ι) {B : γ → ℕ} {c : γ → List (ι × List ℕ)}
    (hB : PolyTime fun x => List.replicate (B x) ()) (hc : PolyTime c) :
    PolyTime fun x => route iS (B x) (c x) := by
  have hbs : PolyTime fun p : γ × ι × List ℕ => benchSwaps (B p.1) p.2.2 :=
    polyTime_benchSwaps (hB.comp PolyTime.fst') (PolyTime.snd'.comp PolyTime.snd')
  have hBn : PolyTime fun p : γ × ι × List ℕ => B p.1 :=
    (PolyTime.of_unary hB).comp PolyTime.fst'
  have hpair : PolyTime fun p : (γ × ι × List ℕ) × ℕ => (iS, p.2) :=
    (polyTime_const iS).prodMk PolyTime.snd'
  have hgate : PolyTime fun p : γ × ι × List ℕ => (p.2.1, B p.1) :=
    (PolyTime.fst'.comp PolyTime.snd').prodMk hBn
  have hstep : PolyTime fun p : γ × ι × List ℕ => routeStep iS (B p.1) p.2 :=
    (PolyTime.map (g := fun (_ : γ × ι × List ℕ) (q : ℕ) => (iS, q)) hpair hbs).append
      (hgate.cons (PolyTime.map (g := fun (_ : γ × ι × List ℕ) (q : ℕ) => (iS, q)) hpair
        hbs.reverse))
  exact PolyTime.flatMap (g := fun x s => routeStep iS (B x) s) hstep hc

/-- The exchanges that bring a list of wires to the bench are at positions before the last qubit
of the bench that is used, wherever the wires are. -/
theorem lt_add_length_of_mem_benchSwaps {ws : List ℕ} {B p : ℕ} (hp : p ∈ benchSwaps B ws) :
    p < B + ws.length := by
  rw [benchSwaps_eq_flatMap] at hp
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.1 hp
  have h₁ := lt_of_mem_swapPath hp
  have h₂ : x.2 < ws.length := List.mem_range.1 (List.of_mem_zip hx).2
  omega

/-- The positions of the circuit of a wire circuit are at most the last qubit of the bench that
is used, when every step has at most `k` wires. -/
theorem le_of_mem_route {ι : Type} (iS : ι) {B k : ℕ} {c : List (ι × List ℕ)}
    (hc : ∀ s ∈ c, s.2.length ≤ k) {s : ι × ℕ} (hs : s ∈ route iS B c) : s.2 ≤ B + k := by
  obtain ⟨t, ht, hs⟩ := List.mem_flatMap.1 hs
  have h₁ := hc t ht
  simp only [routeStep, List.mem_append, List.mem_map, List.mem_cons, List.mem_reverse] at hs
  rcases hs with ⟨p, hp, rfl⟩ | rfl | ⟨p, hp, rfl⟩
  · have := lt_add_length_of_mem_benchSwaps hp
    change p ≤ B + k
    omega
  · exact Nat.le_add_right B k
  · have := lt_add_length_of_mem_benchSwaps hp
    change p ≤ B + k
    omega

/-- **A family of circuits of wire circuits is polynomial-time uniform** as soon as the wire
circuit for `n` qubits is computed in polynomial time from `n` in unary, the first qubit of the
bench is computed in unary in polynomial time, and every step has at most `k` wires. -/
theorem inFP_circuitCode_route {N : ℕ} (iS : Fin N) {B : ℕ → ℕ}
    {c : ℕ → List (Fin N × List ℕ)}
    (hB : PolyTime fun l : List Unit => List.replicate (B l.length) ())
    (hc : PolyTime fun l : List Unit => c l.length) {k : ℕ}
    (hk : ∀ n, ∀ s ∈ c n, s.2.length ≤ k) :
    InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode
      fun n => route iS (B n) (c n) := by
  obtain ⟨q, hq⟩ := hB.size_le
  refine inFP_circuitCode_of_polyTime_of_le (polyTime_route iS hB hc) (q + Polynomial.C k)
    fun n s hs => ?_
  have h₁ := le_of_mem_route iS (hk n) hs
  have h₂ := hq (List.replicate n ())
  rw [size_replicate_unit, List.length_replicate, size_replicate_unit] at h₂
  simp only [Polynomial.eval_add, Polynomial.eval_C]
  omega

/-! ### Sampling circuits -/

/-- The wire circuit of a Hadamard test is computed in polynomial time from its control qubit
and its instructions. -/
theorem polyTime_testSteps {ι : Type} [PCode ι] (iH : ι) {cb : γ → ℕ}
    {I : γ → List (ι × ℕ × List ℕ)} (hcb : PolyTime cb) (hI : PolyTime I) :
    PolyTime fun c => testSteps iH (cb c) (I c) := by
  unfold testSteps instrStep
  fun_prop

/-- **The wire circuit of a sampling circuit is computed in polynomial time** from its two
programs, the number of copies in unary, the first wire and the size of the copies, and the
instructions of each copy. -/
theorem polyTime_samplingSteps {ι : Type} [PCode ι] {idx : ℕ → ι} (hidx : PolyTime idx) (iH : ι)
    {P F : γ → List (List ℕ)} {Tn base q : γ → ℕ} {I : γ → ℕ → List (ι × ℕ × List ℕ)}
    (hP : PolyTime P) (hF : PolyTime F) (hTn : PolyTime fun c => List.replicate (Tn c) ())
    (hbase : PolyTime base) (hq : PolyTime q) (hI : PolyTime fun p : γ × ℕ => I p.1 p.2) :
    PolyTime fun c => samplingSteps idx iH (P c) (F c) (Tn c) (base c) (q c) (I c) := by
  have hop : PolyTime fun p : γ × List ℕ => (idx p.2.length, p.2) :=
    (hidx.comp (PolyTime.natLength PolyTime.snd')).prodMk PolyTime.snd'
  have htest : PolyTime fun p : γ × ℕ =>
      testSteps iH (base p.1 + p.2 * (q p.1 + 1)) (I p.1 p.2) :=
    polyTime_testSteps iH (by fun_prop) hI
  have hmid : PolyTime fun c => (List.range (Tn c)).flatMap fun t =>
      testSteps iH (base c + t * (q c + 1)) (I c t) :=
    PolyTime.flatMap (g := fun c t => testSteps iH (base c + t * (q c + 1)) (I c t)) htest
      (PolyTime.listRange hTn)
  have hPm : PolyTime fun c => (P c).map fun op => (idx op.length, op) :=
    PolyTime.map (g := fun (_ : γ) (op : List ℕ) => (idx op.length, op)) hop hP
  have hFm : PolyTime fun c => (F c).map fun op => (idx op.length, op) :=
    PolyTime.map (g := fun (_ : γ) (op : List ℕ) => (idx op.length, op)) hop hF
  exact (hPm.append hmid).append hFm

end Wire

end Quantum
