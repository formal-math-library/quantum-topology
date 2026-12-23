/-
The counting program: orbit counting within its fuel, in polynomial time.
-/
import Canon.Lemmas.Complexity.PolyTime.IntDet
import Canon.Lemmas.NormalSurfaces.Counting.InputProgram
import Canon.Lemmas.NormalSurfaces.OrbitCount.Bounds
import Canon.Lemmas.NormalSurfaces.OrbitCount.StepPolyTime
import Canon.Lemmas.NormalSurfaces.OrbitCount.Termination

/-!
# The cost of orbit counting

The number of steps of orbit counting is polynomial in the number of pairings and the bit length
of the universe, and after so many steps the bit lengths and the lengths of the lists of a state
are polynomial in those of the start.  So the whole reduction, and with it the passage from the
list of an instance to the numbers of its answer, is computed in polynomial time.

## Main definitions

* `NormalSurfaces.countingProgram`: the numbers of the answer, from the list of an instance.

## Main results

* `NormalSurfaces.OrbitCount.polyTime_iterate_step`: the reduction, for steps counted in unary.
* `NormalSurfaces.programStart_inputList`, `NormalSurfaces.polyTime_countingProgram`.
-/

namespace NormalSurfaces

open Complexity Complexity.PCode OrbitCount

attribute [local instance] intCode

namespace OrbitCount

/-- The size of a state within bounds, in terms of a number `B` above all its numbers. -/
theorem State.Within.size_le {s : State ℤ} {N k l L S B : ℕ} (h : s.Within N k l L S)
    (hs : s.IsValid) (hN : N ≤ B) (hS : S ≤ B) :
    size s ≤ B.size + k * (3 * B.size + 3) + 2 * (l * (3 * B.size + 1)) +
      L * (3 * B.size + 2) := by
  have hnat : ∀ a ≤ B, size a ≤ B.size := fun a ha =>
    (size_nat a).le.trans (Nat.size_le_size ha)
  have hint : ∀ z : ℤ, z.natAbs ≤ B → size z ≤ 2 * B.size := fun z hz => by
    change size (z.toNat, (-z).toNat) ≤ _
    have h₁ := hnat z.toNat (by omega)
    have h₂ := hnat (-z).toNat (by omega)
    simp only [size_prod]
    omega
  have hbool : ∀ b : Bool, size b = 1 := fun _ => rfl
  have hjumps : ∀ J : List (ℕ × ℤ), J.length ≤ l → (∀ j ∈ J, j.1 ≤ N) → absSum J < S →
      size J ≤ l * (3 * B.size + 1) := fun J hlen hpos hsum =>
    (IntDet.size_list_le J (3 * B.size) fun j hj => by
      rw [size_prod]
      have := hnat j.1 ((hpos j hj).trans hN)
      have := hint j.2 (((natAbs_le_absSum hj).trans hsum.le).trans hS)
      omega).trans (Nat.mul_le_mul_right _ hlen)
  have hb := hnat s.bound (h.bound_le.trans hN)
  have hw := hjumps _ h.weight_le h.weight_pos h.weight_sum
  have hm := hjumps _ h.mark_le h.mark_pos h.mark_sum
  have hp : size s.pairings ≤ k * (3 * B.size + 2 + 1) :=
      (IntDet.size_list_le _ (3 * B.size + 2) fun p hp => by
    change size (p.low, p.high, p.width, p.rev, p.odd) ≤ _
    have hle := h.bound_le.trans hN
    obtain ⟨h₁, h₂, h₃⟩ := hs.fields_le hp
    have := hnat p.low (h₁.trans hle)
    have := hnat p.high (h₂.trans hle)
    have := hnat p.width (h₃.trans hle)
    simp only [size_prod, hbool]
    omega).trans (Nat.mul_le_mul_right _ h.length_le)
  have hf : size s.found ≤ L * (3 * B.size + 1 + 1) :=
      (IntDet.size_list_le _ (3 * B.size + 1) fun x hx => by
    obtain ⟨h₁, h₂⟩ := h.found_small x hx
    have := hnat x.1 (h₁.trans hN)
    have := hint x.2.1 (h₂.le.trans hS)
    simp only [size_prod, hbool]
    omega).trans (Nat.mul_le_mul_right _ h.found_le)
  simp only [Nat.add_assoc, Nat.reduceAdd] at hp hf
  change size (s.bound, s.pairings, s.weight, s.mark, s.found) ≤ _
  simp only [size_prod]
  omega

variable {α : Type} [PCode α]

/-- The fuel is computed in unary in polynomial time. -/
theorem polyTime_fuel {k N : α → ℕ} (hk : PolyTime fun a => List.replicate (k a) ())
    (hN : PolyTime N) : PolyTime fun a => List.replicate (fuel (k a) (N a)) () := by
  have hk' : PolyTime fun a => List.replicate (k a + 1) () :=
    (hk.append (polyTime_const [()])).congr fun a => by simp [← List.replicate_succ']
  have hL : PolyTime fun a => List.replicate ((N a).size + 3) () :=
    ((PolyTime.natSize hN).append (polyTime_const (List.replicate 3 ()))).congr fun a => by
      rw [List.replicate_add]
  have h := (((((PolyTime.unaryMul (polyTime_const (List.replicate 64 ())) hk').unaryMul
    hk').unaryMul hk').unaryMul hk').unaryMul hk').unaryMul (hL.unaryMul hL)
  exact h.congr fun a => congrArg (List.replicate · ()) (by unfold fuel; ring)

/-- **Orbit counting is computed in polynomial time** for a number of steps computed in unary, from
a universe, pairings and weights inside it. -/
theorem polyTime_iterate_step {N m : α → ℕ} {ps : α → List Pairing} {w : α → List (ℕ × ℤ)}
    (hN : PolyTime N) (hps : PolyTime ps) (hw : PolyTime w)
    (hm : PolyTime fun a => List.replicate (m a) ())
    (hvalid : ∀ a, ∀ p ∈ ps a, p.low + p.width ≤ N a ∧ p.high + p.width ≤ N a)
    (hweight : ∀ a, ∀ j ∈ w a, j.1 ≤ N a) :
    PolyTime fun a => State.step^[m a] (State.start (N a) (ps a) (w a) []) := by
  have hinit := polyTime_start hN hps hw (polyTime_const [])
  let l : α → ℕ := fun a => (w a).length + 2 * (ps a).length
  let S : α → ℕ := fun a => absSum (w a) + 2 * (ps a).length + 1
  let B : α → ℕ := fun a => N a + ((2 * N a + 6) * (2 * (ps a).length + 3)) ^ m a * S a
  have hk : PolyTime fun a => List.replicate (ps a).length () := hps.length
  have hl : PolyTime fun a => List.replicate (l a) () :=
    (hw.length.append (hk.append hk)).congr fun a => by
      simp only [← List.replicate_add, l, two_mul]
  have hS : PolyTime S := by
    have hsum : PolyTime fun a => ((w a).map fun j => j.2.natAbs).sum :=
      polyTime_listSum (PolyTime.map (g := fun (_ : α) (j : ℕ × ℤ) => j.2.natAbs) (by fun_prop) hw)
    exact (hsum.add ((polyTime_const 2).mul hps.natLength)).add (polyTime_const 1)
  have hB : PolyTime B :=
    hN.add ((PolyTime.natPow (((polyTime_const 2).mul hN |>.add (polyTime_const 6)).mul
      ((polyTime_const 2).mul hps.natLength |>.add (polyTime_const 3))) hm).mul hS)
  obtain ⟨qm, hqm⟩ := hm.size_le
  obtain ⟨qk, hqk⟩ := hk.size_le
  obtain ⟨ql, hql⟩ := hl.size_le
  obtain ⟨qB, hqB⟩ := hB.size_le
  simp only [size_replicate_unit] at hqm hqk hql
  refine polyTime_iterate_of_invariant (f := fun _ s => s.step) (n := m)
    (polyTime_step PolyTime.snd') hinit hm
    (fun a i b => b = State.step^[i] (State.start (N a) (ps a) (w a) []))
    (qB + qk * (3 * qB + 3) + 2 * ((ql + qm * (2 * qk + 3)) * (3 * qB + 1)) +
      qm * (2 * (ql + qm * (2 * qk + 3)) + 1) * (3 * qB + 2))
    (fun a => rfl) (fun a i b _ hb => hb ▸ (Function.iterate_succ_apply' State.step i _).symm)
    fun a i b hi hb => ?_
  subst hb
  have hv := State.isValid_start (hvalid a) (w a) (mark := []) fun i _ => by simp [valueAt]
  have hwi := (State.within_start (hvalid a) (hweight a) (mark := []) (by simp)).iterate hv i
  simp only [absSum, List.map_nil, List.sum_nil, List.length_nil, Nat.add_zero,
    Nat.zero_add] at hwi
  have hpow : ((2 * N a + 6) * (2 * (ps a).length + 3)) ^ i * S a ≤
      ((2 * N a + 6) * (2 * (ps a).length + 3)) ^ m a * S a :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) hi)
  refine (hwi.size_le (State.iterate_step_spec hv i).1 (B := B a) (Nat.le_add_right _ _)
    (hpow.trans (Nat.le_add_left _ _))).trans ?_
  have h₁ : i ≤ qm.eval (size a) := hi.trans (hqm a)
  have h₂ := hqk a
  have h₃ := hql a
  have h₄ : (B a).size ≤ qB.eval (size a) := (size_nat _).ge.trans (hqB a)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one]
  gcongr

end OrbitCount

/-- The state from which orbit counting starts on the instance that a list writes: the pairings
and weights inside the universe. -/
def programStart (L : List ℕ) : State ℤ :=
  let i := programInput L
  State.start i.1
    ((i.2.1.map fun e => (⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2⟩ : Pairing)).filter fun p =>
      decide (p.low + p.width ≤ i.1) && decide (p.high + p.width ≤ i.1))
    ((i.2.2.map fun e => (e.1, (e.2.1 : ℤ) - e.2.2)).filter fun j => decide (j.1 ≤ i.1)) []

/-- The absolute values and signs of the answer to the instance that a list writes. -/
def countingProgram (L : List ℕ) : List (ℕ × Bool) :=
  let s := programStart L
  answerNumbers ((State.step^[fuel s.pairings.length s.bound] s).found.map fun e =>
    (e.1, absSign e.2.1, e.2.2))

/-- **The program is computed in polynomial time.** -/
theorem polyTime_countingProgram : PolyTime countingProgram := by
  have hN : PolyTime fun L => (programInput L).1 := polyTime_programInput.fst
  have hps : PolyTime fun L => ((programInput L).2.1.map fun e : ℕ × ℕ × ℕ × Bool × Bool =>
      (⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2⟩ : Pairing)).filter fun p =>
        decide (p.low + p.width ≤ (programInput L).1) &&
          decide (p.high + p.width ≤ (programInput L).1) :=
    PolyTime.filter (PolyTime.band
      (PolyTime.natLE (by fun_prop) (hN.comp PolyTime.fst'))
      (PolyTime.natLE (by fun_prop) (hN.comp PolyTime.fst')))
      (PolyTime.map (by fun_prop) polyTime_programInput.snd.fst)
  have hw : PolyTime fun L => ((programInput L).2.2.map fun e : ℕ × ℕ × ℕ =>
      (e.1, (e.2.1 : ℤ) - e.2.2)).filter fun j => decide (j.1 ≤ (programInput L).1) :=
    PolyTime.filter (PolyTime.natLE (by fun_prop) (hN.comp PolyTime.fst'))
      (PolyTime.map (by fun_prop) polyTime_programInput.snd.snd)
  have hstart : PolyTime programStart := polyTime_start hN hps hw (polyTime_const [])
  have hrun := polyTime_iterate_step hN hps hw
    (polyTime_fuel (polyTime_pairings hstart).length (polyTime_bound hstart))
    (fun L p hp => by simpa using (List.mem_filter.1 hp).2)
    fun L j hj => by simpa using (List.mem_filter.1 hj).2
  have hcode : PolyTime fun e : ℕ × ℤ × Bool => (e.1, absSign e.2.1, e.2.2) := by
    unfold absSign
    fun_prop
  exact polyTime_answerNumbers.comp
    (PolyTime.map (g := fun (_ : List ℕ) (e : ℕ × ℤ × Bool) => (e.1, absSign e.2.1, e.2.2))
      (hcode.comp PolyTime.snd') (polyTime_found hrun))

variable {n : ℕ} (G : PartialGluing n) (x : Fin n × Fin 7 → ℕ)

/-- Orbit counting starts from the system of the gluing and the coordinates. -/
theorem programStart_inputList :
    programStart (inputList G x) =
      State.start (total (extendCoordinates x))
        (properPairings G (extendCoordinates x))
        (blockWeights (extendCoordinates x) fun q =>
          eulerWeight G (leastEdges G) q.1 q.2) [] := by
  obtain ⟨h₁, h₂, h₃⟩ := programInput_inputList G x
  have hps : ∀ p ∈ properPairings G (extendCoordinates x),
      (decide (p.low + p.width ≤ total (extendCoordinates x)) &&
        decide (p.high + p.width ≤ total (extendCoordinates x))) = true :=
    fun p hp => by simpa using properPairings_le hp
  have hw : ∀ j ∈ blockWeights (extendCoordinates x)
      (fun q => eulerWeight G (leastEdges G) q.1 q.2),
      decide (j.1 ≤ total (extendCoordinates x)) = true := fun j hj => by
    simp only [blockWeights, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hj
    obtain ⟨q, -, rfl | rfl⟩ := hj <;>
      simpa using le_trans (by omega) (blockStart_add_le_total _ q)
  simp only [programStart]
  rw [h₁, ← h₃, h₂, List.map_map, List.filter_eq_self.2 hw]
  congr 1
  exact (congrArg _ (List.map_id _)).trans (List.filter_eq_self.2 hps)

end NormalSurfaces
