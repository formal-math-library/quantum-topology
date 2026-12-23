import Canon.Lemmas.Quantum.Wire.Basic

/-!
# Wire circuits as circuits on consecutive qubits

A gate applied to arbitrary wires is obtained from the gate placed on consecutive qubits by
exchanges of neighbouring qubits. The gate is placed on a *bench*, the qubits `B, B + 1, …` at
the end of the register; the wires of the step, all before the bench, are exchanged with the
qubits of the bench, the gate is applied, and the exchanges are undone.

* `Quantum.Wire.swapPath a b`: the exchanges of neighbours that exchange the wires `a < b`.
* `Quantum.Wire.benchSwaps B ws`: the exchanges that bring the wires `ws` to the bench.
* `Quantum.Wire.routeStep iS B s`, `Quantum.Wire.route iS B c`: the circuit of a wire step and
  of a wire circuit, the swap gate having the index `iS`.
* `Quantum.Wire.circuitMatrix_route`: the circuit has the matrix of the wire circuit.
-/

namespace Quantum

open Complexity.CircuitAcceptance

namespace Wire

variable {n : ℕ}

/-- The exchange of the neighbouring wires `p` and `p + 1` of a register of `n` qubits, as a
permutation of the wires; the identity if they are not both wires of the register. -/
def adjSwap (n p : ℕ) : Equiv.Perm (Fin n) :=
  if h : p + 1 < n then Equiv.swap ⟨p, by omega⟩ ⟨p + 1, h⟩ else 1

/-- The exchange of two neighbouring wires, done twice, is the identity. -/
theorem adjSwap_mul_self (n p : ℕ) : adjSwap n p * adjSwap n p = 1 := by
  unfold adjSwap
  split_ifs
  · exact Equiv.swap_mul_self _ _
  · exact one_mul 1

/-- The permutation of the wires made by a list of exchanges of neighbours, the first exchange
of the list being done first. -/
def permOfSwaps (n : ℕ) : List ℕ → Equiv.Perm (Fin n)
  | [] => 1
  | p :: l => permOfSwaps n l * adjSwap n p

/-- The permutation of a concatenation of lists of exchanges. -/
theorem permOfSwaps_append (l l' : List ℕ) :
    permOfSwaps n (l ++ l') = permOfSwaps n l' * permOfSwaps n l := by
  induction l with
  | nil => simp [permOfSwaps]
  | cons p l ih => simp only [List.cons_append, permOfSwaps, ih, mul_assoc]

/-- The exchanges in the reverse order undo the exchanges. -/
theorem permOfSwaps_reverse (l : List ℕ) :
    permOfSwaps n l.reverse = (permOfSwaps n l)⁻¹ := by
  induction l with
  | nil => simp [permOfSwaps]
  | cons p l ih =>
    rw [List.reverse_cons, permOfSwaps_append, ih]
    simp only [permOfSwaps, mul_inv_rev]
    congr 1
    exact eq_inv_of_mul_eq_one_left (adjSwap_mul_self n p)

/-- The exchange gate on the qubits `p`, `p + 1` moves the wires by the exchange of `p` and
`p + 1`. -/
theorem placeGate_swap (p : ℕ) (h : p + 2 ≤ n) :
    placeGate (permMatrix swapPerm) n p h = moveMatrix (adjSwap n p) := by
  have hp : p + 1 < n := by omega
  ext x y
  simp only [placeGate, Matrix.of_apply, permMatrix, moveMatrix, adjSwap, dif_pos hp]
  have hsymm : ((Equiv.swap (⟨p, by omega⟩ : Fin n) ⟨p + 1, hp⟩).symm : Fin n → Fin n) =
      Equiv.swap (⟨p, by omega⟩ : Fin n) ⟨p + 1, hp⟩ := rfl
  rw [hsymm]
  by_cases hxy : x = y ∘ Equiv.swap (⟨p, by omega⟩ : Fin n) ⟨p + 1, hp⟩
  · have h1 : ∀ i : Fin n, (i : ℕ) < p ∨ p + 2 ≤ (i : ℕ) → x i = y i := by
      intro i hi
      rw [hxy, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne]
      · exact fun h' => by have := congrArg Fin.val h'; simp at this; omega
      · exact fun h' => by have := congrArg Fin.val h'; simp at this; omega
    have h2 : (fun j : Fin 2 => x ⟨p + j, by omega⟩) =
        swapPerm fun j : Fin 2 => y ⟨p + j, by omega⟩ := by
      funext j
      rw [hxy]
      fin_cases j
      · simp [swapPerm, Function.Involutive.toPerm]
      · simp [swapPerm, Function.Involutive.toPerm]
    rw [if_pos h1, if_pos h2, if_pos hxy]
  · rw [if_neg hxy]
    split_ifs with h1 h2
    · exfalso
      apply hxy
      funext i
      by_cases hi : (i : ℕ) = p
      · have hi' : i = ⟨p, by omega⟩ := Fin.ext hi
        have := congrFun h2 0
        simp only [swapPerm, Function.Involutive.toPerm, Equiv.coe_fn_mk] at this
        rw [hi', Function.comp_apply, Equiv.swap_apply_left]
        simpa using this
      · by_cases hi2 : (i : ℕ) = p + 1
        · have hi' : i = ⟨p + 1, hp⟩ := Fin.ext hi2
          have := congrFun h2 1
          simp only [swapPerm, Function.Involutive.toPerm, Equiv.coe_fn_mk] at this
          rw [hi', Function.comp_apply, Equiv.swap_apply_right]
          simpa using this
        · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
            (fun h' => hi (congrArg Fin.val h')) (fun h' => hi2 (congrArg Fin.val h'))]
          exact h1 i (by omega)
    · rfl
    · rfl

/-- The step of a circuit that places the swap gate on the qubits `p`, `p + 1` moves the wires by
the exchange of `p` and `p + 1`. -/
theorem stepMatrix_swap {ι : Type} (H : ι → Gate) {iS : ι} (hS : H iS = swapGate) (n p : ℕ) :
    stepMatrix H n (iS, p) = moveMatrix (adjSwap n p) := by
  have key : ∀ g : Gate, g = swapGate →
      (if h' : p + g.1 ≤ n then placeGate g.2.1 n p h' else 1) = moveMatrix (adjSwap n p) := by
    rintro g rfl
    by_cases h : p + 2 ≤ n
    · rw [dif_pos (show p + swapGate.1 ≤ n from h)]
      exact placeGate_swap p h
    · rw [dif_neg (show ¬ p + swapGate.1 ≤ n from h)]
      have : adjSwap n p = 1 := by
        unfold adjSwap
        rw [dif_neg (by omega)]
      rw [this, moveMatrix_one]
  exact key _ hS

/-- A circuit of swap gates moves the wires by the permutation of its exchanges. The swap gate
may be any gate whose step at the qubit `p` moves the wires by the exchange of `p` and `p + 1`,
for the positions `p` of the list. -/
theorem circuitMatrix_map_swap_of_forall {ι : Type} (H : ι → Gate) (iS : ι) (n : ℕ) (l : List ℕ)
    (hS : ∀ p ∈ l, stepMatrix H n (iS, p) = moveMatrix (adjSwap n p)) :
    circuitMatrix H n (l.map fun p => (iS, p)) = moveMatrix (permOfSwaps n l) := by
  induction l with
  | nil => simp [circuitMatrix, permOfSwaps, moveMatrix_one]
  | cons p l ih =>
    rw [List.map_cons, circuitMatrix, ih fun q hq => hS q (List.mem_cons_of_mem _ hq),
      hS p List.mem_cons_self, permOfSwaps, moveMatrix_mul]

/-- A circuit of swap gates moves the wires by the permutation of its exchanges. -/
theorem circuitMatrix_map_swap {ι : Type} (H : ι → Gate) {iS : ι} (hS : H iS = swapGate)
    (n : ℕ) (l : List ℕ) :
    circuitMatrix H n (l.map fun p => (iS, p)) = moveMatrix (permOfSwaps n l) :=
  circuitMatrix_map_swap_of_forall H iS n l fun p _ => stepMatrix_swap H hS n p

/-- The exchanges of neighbours that exchange the wires `a < b`: the content of `a` is carried
up to `b`, then the former content of `b` is carried down to `a`. -/
def swapPath (a b : ℕ) : List ℕ :=
  List.range' a (b - a) ++ (List.range' a (b - a - 1)).reverse

/-- Neighbouring wires are exchanged by one exchange. -/
theorem swapPath_succ_self (a : ℕ) : swapPath a (a + 1) = [a] := by
  simp [swapPath]

/-- The exchanges for `a` and `b`, when `b` is not the neighbour of `a`: exchange `a` with its
neighbour, exchange that neighbour with `b`, exchange `a` with its neighbour again. -/
theorem swapPath_of_lt {a b : ℕ} (h : a + 1 < b) :
    swapPath a b = a :: (swapPath (a + 1) b ++ [a]) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + (d + 1) := ⟨b - a - 2, by omega⟩
  have h1 : a + 1 + (d + 1) - a = (d + 1) + 1 := by omega
  have h3 : a + 1 + (d + 1) - (a + 1) = d + 1 := by omega
  simp only [swapPath, h1, h3]
  have e1 : d + 1 + 1 - 1 = d + 1 := rfl
  have e2 : d + 1 - 1 = d := rfl
  rw [e1, e2, List.range'_succ (s := a) (n := d), List.reverse_cons]
  simp [List.range'_succ]

/-- The exchanges of `swapPath a b` exchange the wires `a` and `b`. -/
theorem permOfSwaps_swapPath {a b : ℕ} (hab : a < b) (hb : b < n) :
    permOfSwaps n (swapPath a b) = Equiv.swap ⟨a, by omega⟩ ⟨b, hb⟩ := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
  induction d generalizing a with
  | zero =>
    rw [swapPath_succ_self]
    simp only [permOfSwaps, one_mul, adjSwap]
    rw [dif_pos (by omega)]
  | succ d ih =>
    rw [swapPath_of_lt (by omega)]
    have h' := ih (a := a + 1) (by omega) (by omega)
    have hidx : a + 1 + d + 1 = a + (d + 1) + 1 := by omega
    simp only [hidx] at h'
    rw [permOfSwaps, permOfSwaps_append, h']
    simp only [permOfSwaps, one_mul, adjSwap]
    rw [dif_pos (by omega)]
    have hne1 : (⟨a + (d + 1) + 1, hb⟩ : Fin n) ≠ ⟨a + 1, by omega⟩ := by
      intro h
      have h0 : a + (d + 1) + 1 = a + 1 := congrArg Fin.val h
      omega
    have hne2 : (⟨a + (d + 1) + 1, hb⟩ : Fin n) ≠ ⟨a, by omega⟩ := by
      intro h
      have h0 : a + (d + 1) + 1 = a := congrArg Fin.val h
      omega
    have key := Equiv.swap_mul_swap_mul_swap hne1 hne2
    rw [Equiv.swap_comm (⟨a, by omega⟩ : Fin n) ⟨a + 1, by omega⟩,
      Equiv.swap_comm (⟨a + 1, by omega⟩ : Fin n) ⟨a + (d + 1) + 1, hb⟩]
    exact key

/-- The exchanges that bring the wires of the list `ws` to the bench that starts at the qubit
`B`: the first wire is exchanged with `B`, the second with `B + 1`, and so on. -/
def benchSwaps (B : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: ws => swapPath a B ++ benchSwaps (B + 1) ws

/-- The exchanges that bring wires to the bench fix every wire that is neither one of them nor
on the bench. -/
theorem permOfSwaps_benchSwaps_of_notMem (ws : List ℕ) (B : ℕ) (hws : ∀ a ∈ ws, a < B)
    (hB : B + ws.length ≤ n) (i : Fin n) (hi : (i : ℕ) ∉ ws)
    (hi' : (i : ℕ) < B ∨ B + ws.length ≤ (i : ℕ)) :
    permOfSwaps n (benchSwaps B ws) i = i := by
  induction ws generalizing B with
  | nil => simp [benchSwaps, permOfSwaps]
  | cons a ws ih =>
    have ha : a < B := hws a (List.mem_cons_self)
    have hlen : (a :: ws).length = ws.length + 1 := List.length_cons
    rw [hlen] at hB hi'
    rw [benchSwaps, permOfSwaps_append, permOfSwaps_swapPath ha (by omega), Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne]
    · exact ih (B + 1) (fun b hb => (hws b (List.mem_cons_of_mem _ hb)).trans (Nat.lt_succ_self B))
        (by omega) (fun h => hi (List.mem_cons_of_mem _ h)) (by omega)
    · intro h
      exact hi (by rw [h]; exact List.mem_cons_self)
    · intro h
      have := congrArg Fin.val h
      simp at this
      omega

/-- The exchanges that bring the distinct wires `ws`, all before the bench, to the bench move
the wire `ws[j]` to the qubit `B + j`. -/
theorem permOfSwaps_benchSwaps_getElem (ws : List ℕ) (B : ℕ) (hnd : ws.Nodup)
    (hws : ∀ a ∈ ws, a < B) (hB : B + ws.length ≤ n) (j : ℕ) (hj : j < ws.length) :
    permOfSwaps n (benchSwaps B ws) ⟨ws[j], by have := hws _ (List.getElem_mem hj); omega⟩ =
      ⟨B + j, by omega⟩ := by
  induction ws generalizing B j with
  | nil => simp at hj
  | cons a ws ih =>
    have ha : a < B := hws a (List.mem_cons_self)
    have hlen : (a :: ws).length = ws.length + 1 := List.length_cons
    rw [hlen] at hB
    have hws' : ∀ b ∈ ws, b < B + 1 := fun b hb =>
      (hws b (List.mem_cons_of_mem _ hb)).trans (Nat.lt_succ_self B)
    rw [benchSwaps, permOfSwaps_append, permOfSwaps_swapPath ha (by omega), Equiv.Perm.mul_apply]
    cases j with
    | zero =>
      have h0 : ∀ h : (a :: ws)[0] < n, (⟨(a :: ws)[0], h⟩ : Fin n) = ⟨a, by omega⟩ :=
        fun _ => rfl
      rw [h0, Equiv.swap_apply_left]
      exact permOfSwaps_benchSwaps_of_notMem ws (B + 1) hws' (by omega) ⟨B, by omega⟩
        (fun h => absurd (hws B (List.mem_cons_of_mem _ h)) (lt_irrefl B)) (Or.inl (by simp))
    | succ j =>
      have hj' : j < ws.length := by simpa using hj
      have hmem : ws[j] ∈ ws := List.getElem_mem hj'
      have h0 : ∀ h : (a :: ws)[j + 1] < n, (⟨(a :: ws)[j + 1], h⟩ : Fin n) =
          ⟨ws[j], by have := hws' _ hmem; omega⟩ := fun _ => rfl
      rw [h0, Equiv.swap_apply_of_ne_of_ne]
      · have := ih (B + 1) (List.nodup_cons.1 hnd).2 hws' (by omega) j hj'
        rw [this]
        exact Fin.ext (by simp; omega)
      · intro h
        have h1 : ws[j] = a := congrArg Fin.val h
        exact (List.nodup_cons.1 hnd).1 (h1 ▸ hmem)
      · intro h
        have h1 : ws[j] = B := congrArg Fin.val h
        have := hws _ (List.mem_cons_of_mem a hmem)
        omega

/-- The circuit of a wire step `(i, ws)`, for a bench that starts at the qubit `B` and a swap
gate of index `iS`: the wires are exchanged with the qubits of the bench, the gate `i` is placed
at the beginning of the bench, and the exchanges are undone. -/
def routeStep {ι : Type} (iS : ι) (B : ℕ) (s : ι × List ℕ) : List (ι × ℕ) :=
  (benchSwaps B s.2).map (fun p => (iS, p)) ++
    (s.1, B) :: (benchSwaps B s.2).reverse.map fun p => (iS, p)

/-- The circuit of a wire circuit, for a bench that starts at the qubit `B` and a swap gate of
index `iS`: the circuits of its steps, one after the other. -/
def route {ι : Type} (iS : ι) (B : ℕ) (c : List (ι × List ℕ)) : List (ι × ℕ) :=
  c.flatMap (routeStep iS B)

/-- The exchanges of `swapPath a b` are at positions before `b`. -/
theorem lt_of_mem_swapPath {a b p : ℕ} (hp : p ∈ swapPath a b) : p < b := by
  simp only [swapPath, List.mem_append, List.mem_reverse, List.mem_range'_1] at hp
  omega

/-- The exchanges that bring the wires `ws`, all before the bench, to the bench are at positions
before the last qubit of the bench that is used. -/
theorem lt_of_mem_benchSwaps {ws : List ℕ} {B p : ℕ} (hws : ∀ a ∈ ws, a < B)
    (hp : p ∈ benchSwaps B ws) : p + 1 < B + ws.length := by
  induction ws generalizing B with
  | nil => simp [benchSwaps] at hp
  | cons a ws ih =>
    rw [benchSwaps, List.mem_append] at hp
    rw [List.length_cons]
    rcases hp with hp | hp
    · have := lt_of_mem_swapPath hp
      omega
    · have := ih (fun b hb => (hws b (List.mem_cons_of_mem _ hb)).trans (Nat.lt_succ_self B)) hp
      omega

/-- The circuit of a wire step has the matrix of the wire step, when the wires of the step are
distinct, as many as the qubits of its gate, and all before the bench, and the bench has room
for the gate. The swap gate may be any gate whose step at a qubit `p` of the register, not among
the last `e` ones, moves the wires by the exchange of `p` and `p + 1`; the bench is then followed
by `e` more qubits. -/
theorem circuitMatrix_routeStep_of_forall {ι : Type} (H : ι → Gate) (iS : ι) {B e : ℕ}
    (hS : ∀ p, p + 1 + e < n → stepMatrix H n (iS, p) = moveMatrix (adjSwap n p))
    (s : ι × List ℕ) (hlen : s.2.length = (H s.1).1) (hnd : s.2.Nodup)
    (hws : ∀ a ∈ s.2, a < B) (hB : B + (H s.1).1 + e ≤ n) :
    circuitMatrix H n (routeStep iS B s) = wireStepMatrix H n s := by
  have hB' : B + (H s.1).1 ≤ n := by omega
  have hvalid : IsValid (H s.1).1 n s.2 := ⟨hlen, hnd, fun a ha => (hws a ha).trans_le (by omega)⟩
  have hS1 : ∀ p ∈ benchSwaps B s.2, stepMatrix H n (iS, p) = moveMatrix (adjSwap n p) :=
    fun p hp => hS p (by have := lt_of_mem_benchSwaps hws hp; omega)
  have hS2 : ∀ p ∈ (benchSwaps B s.2).reverse,
      stepMatrix H n (iS, p) = moveMatrix (adjSwap n p) :=
    fun p hp => hS1 p (List.mem_reverse.1 hp)
  rw [wireStepMatrix_of_isValid H n hvalid, routeStep, circuitMatrix_append_mul, circuitMatrix,
    circuitMatrix_map_swap_of_forall H iS n _ hS1, circuitMatrix_map_swap_of_forall H iS n _ hS2,
    permOfSwaps_reverse]
  have hstep : stepMatrix H n (s.1, B) =
      opAt (H s.1).2.1 (fun m : Fin (H s.1).1 => (⟨B + m, by omega⟩ : Fin n)) := by
    rw [opAt_eq_placeGate _ B hB']
    unfold stepMatrix
    rw [dif_pos hB']
  rw [hstep]
  have hconj := moveMatrix_mul_opAt_mul (permOfSwaps n (benchSwaps B s.2))⁻¹ (H s.1).2.1
    (fun m : Fin (H s.1).1 => (⟨B + m, by omega⟩ : Fin n))
  rw [inv_inv] at hconj
  rw [hconj]
  congr 1
  funext m
  rw [Equiv.Perm.inv_eq_iff_eq]
  have hm : (m : ℕ) < s.2.length := by rw [hlen]; exact m.2
  exact (permOfSwaps_benchSwaps_getElem (n := n) s.2 B hnd hws (by omega) m hm).symm

/-- The circuit of a wire step has the matrix of the wire step, when the wires of the step are
distinct, as many as the qubits of its gate, and all before the bench, and the bench has room
for the gate. -/
theorem circuitMatrix_routeStep {ι : Type} (H : ι → Gate) {iS : ι} (hS : H iS = swapGate)
    {B : ℕ} (s : ι × List ℕ) (hlen : s.2.length = (H s.1).1) (hnd : s.2.Nodup)
    (hws : ∀ a ∈ s.2, a < B) (hB : B + (H s.1).1 ≤ n) :
    circuitMatrix H n (routeStep iS B s) = wireStepMatrix H n s :=
  circuitMatrix_routeStep_of_forall H iS (e := 0) (fun p _ => stepMatrix_swap H hS n p) s hlen hnd
    hws (by omega)

/-- The circuit of a wire circuit has the matrix of the wire circuit, when the wires of each
step are distinct, as many as the qubits of its gate, and all before the bench, and the bench,
followed by `e` more qubits, has room for each gate. The swap gate may be any gate whose step at
a qubit `p` of the register, not among the last `e` ones, moves the wires by the exchange of `p`
and `p + 1`. -/
theorem circuitMatrix_route_of_forall {ι : Type} (H : ι → Gate) (iS : ι) {B e : ℕ}
    (hS : ∀ p, p + 1 + e < n → stepMatrix H n (iS, p) = moveMatrix (adjSwap n p))
    (c : List (ι × List ℕ))
    (hc : ∀ s ∈ c, s.2.length = (H s.1).1 ∧ s.2.Nodup ∧ (∀ a ∈ s.2, a < B) ∧
      B + (H s.1).1 + e ≤ n) :
    circuitMatrix H n (route iS B c) = wireCircuitMatrix H n c := by
  induction c with
  | nil => rfl
  | cons s c ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hc s (List.mem_cons_self)
    rw [route, List.flatMap_cons, circuitMatrix_append_mul, wireCircuitMatrix_cons,
      circuitMatrix_routeStep_of_forall H iS hS s h1 h2 h3 h4]
    congr 1
    exact ih fun s' hs' => hc s' (List.mem_cons_of_mem _ hs')

/-- The circuit of a wire circuit has the matrix of the wire circuit, when the wires of each
step are distinct, as many as the qubits of its gate, and all before the bench, and the bench has
room for each gate. -/
theorem circuitMatrix_route {ι : Type} (H : ι → Gate) {iS : ι} (hS : H iS = swapGate)
    {B : ℕ} (c : List (ι × List ℕ))
    (hc : ∀ s ∈ c, s.2.length = (H s.1).1 ∧ s.2.Nodup ∧ (∀ a ∈ s.2, a < B) ∧
      B + (H s.1).1 ≤ n) :
    circuitMatrix H n (route iS B c) = wireCircuitMatrix H n c :=
  circuitMatrix_route_of_forall H iS (e := 0) (fun p _ => stepMatrix_swap H hS n p) c
    fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hc s hs
      exact ⟨h1, h2, h3, by omega⟩

end Wire

end Quantum
