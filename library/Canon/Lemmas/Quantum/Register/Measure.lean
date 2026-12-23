import Canon.Quantum.Circuit
import Canon.Lemmas.Quantum.Register.Place
import Canon.Lemmas.Quantum.Register.Standard

/-!
# Measuring the first qubit after a one-qubit gate

Elementary values of `Quantum.measureProb`, in the form used by the examples
for `Complexity.InBQP`.

* `Quantum.Register.placeGate_eq_place`: `Quantum.placeGate` is `Quantum.Register.place`.
* `Quantum.Register.measureProb_one`: without gates the outcome is the input.
* `Quantum.Register.measureProb_place_first`: after a one-qubit matrix `V` on the first qubit,
  the first measured bit is `b` with probability `|V b x₀|²`.
* `Quantum.Register.circuitMatrix_single_zero`: the circuit of one step on the first qubits.
* `Quantum.Register.take_one_ofFn`: the first measured bit as a word.
-/

namespace Quantum.Register

open Matrix

/-- The matrix `Id_p ⊗ g ⊗ Id_q` of `Canon/Quantum/Circuit.lean` is the matrix
`Quantum.Register.place g n p h`. -/
theorem placeGate_eq_place {k : ℕ} (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (n p : ℕ)
    (h : p + k ≤ n) : placeGate g n p h = place g n p h :=
  rfl

/-- The first letter of the word of a bit string, as a word. -/
theorem take_one_ofFn {K : ℕ} (hK : 0 < K) (y : Fin K → Bool) :
    (List.ofFn y).take 1 = [y ⟨0, hK⟩] := by
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
  obtain rfl : i = 0 := by simpa using h₂
  simp

/-- Without any gate the outcome of a measurement is the input, with probability one. -/
theorem measureProb_one {n : ℕ} (x : Fin n → Bool) (A : Set (Fin n → Bool)) :
    measureProb (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x A = A.indicator (fun _ => 1) x := by
  unfold measureProb
  rw [Finset.sum_eq_single x]
  · by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Matrix.one_apply_eq, map_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  · intro y _ hy
    by_cases hyA : y ∈ A
    · rw [Set.indicator_of_mem hyA, Matrix.one_apply_ne hy, map_zero]
    · rw [Set.indicator_of_notMem hyA]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- After a one-qubit matrix `V` on the first qubit, the first measured bit is `b` with
probability `|V b x₀|²`, where `x₀` is the first bit of the input. -/
theorem measureProb_place_first {K : ℕ} (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
    (h : 0 + 1 ≤ K) (x : Fin K → Bool) (b : Bool) :
    measureProb (placeGate V K 0 h) x {y | y ⟨0, by omega⟩ = b} =
      Complex.normSq (V (fun _ => b) (fun _ => x ⟨0, by omega⟩)) := by
  have hw : window h x = fun _ => x ⟨0, by omega⟩ := by
    funext j
    rw [Subsingleton.elim j 0]
    rfl
  have hs : ∀ u : Fin 1 → Bool, splice 0 x u ⟨0, by omega⟩ = u 0 := fun u => by
    simp [splice]
  unfold measureProb
  have hsum : ∀ y : Fin K → Bool,
      Set.indicator {y : Fin K → Bool | y ⟨0, by omega⟩ = b}
        (fun y => Complex.normSq (placeGate V K 0 h y x)) y =
      if ∀ i : Fin K, (i : ℕ) < 0 ∨ 0 + 1 ≤ (i : ℕ) → x i = y i then
        (if y ⟨0, by omega⟩ = b then Complex.normSq (V (window h y) (window h x)) else 0)
      else 0 := by
    intro y
    have e : (∀ i : Fin K, (i : ℕ) < 0 ∨ 0 + 1 ≤ (i : ℕ) → y i = x i) ↔
        ∀ i : Fin K, (i : ℕ) < 0 ∨ 0 + 1 ≤ (i : ℕ) → x i = y i := by
      simp only [eq_comm]
    rw [Set.indicator_apply, placeGate_eq_place, place_apply, if_congr e rfl rfl]
    by_cases hy : ∀ i : Fin K, (i : ℕ) < 0 ∨ 0 + 1 ≤ (i : ℕ) → x i = y i
    · rw [if_pos hy, if_pos hy]
      rfl
    · rw [if_neg hy, if_neg hy]
      simp
  rw [Finset.sum_congr rfl fun y _ => hsum y, sum_agree h, sum_fin_one_bool]
  simp only [hs, window_splice, hw]
  cases b <;> simp

/-- Over a gate set with one gate, the circuit of the single step `(0, 0)` is the matrix of the
gate placed on the first qubits of the register. -/
theorem circuitMatrix_single_zero (g : Gate) (K : ℕ) (hK : 0 + g.1 ≤ K) :
    circuitMatrix ![g] K [(0, 0)] = placeGate g.2.1 K 0 hK := by
  change 1 * stepMatrix ![g] K (0, 0) = _
  rw [one_mul]
  unfold stepMatrix
  rw [dif_pos (by simpa using hK)]
  rfl

end Quantum.Register
