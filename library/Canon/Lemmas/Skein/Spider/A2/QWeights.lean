/-
The quantum weights of A2 webs.
-/
import Canon.Lemmas.Skein.Spider.A2.Leading
import Canon.Lemmas.Skein.Spider.A2.Features
import Canon.QuantumGroup.QNumber
import Mathlib.Tactic.Ring

/-!
# Quantum weights of A2 webs

The states `0, 1, 2` of an end are the three weight vectors of the natural module or of its dual,
the highest first. An arc with left state `j` weighs `q ^ (1 - j)` and a vertex the signed power
`(-q⁻¹) ^ ℓ` of the inversion number `ℓ` of its states, times a normalisation.

## Main definitions

* `Skein.A2Layers.qWeights`: these weights.

## Main results

* `Skein.A2Layers.loopVal_qWeights`, `Skein.A2Layers.amp_bigon_q`,
  `Skein.A2Layers.amp_square_q`: the three relations.
-/

noncomputable section

namespace Skein.A2Layers

open Finsupp

variable {K : Type*} [CommRing K] (q : Kˣ)

/-- The weight `q ^ (1 - j)` of an arc. -/
def arcWeight : Fin 3 → Kˣ
  | 0 => q
  | 1 => 1
  | 2 => q⁻¹

/-- The number of inversions of three states. -/
def inversions (a b c : Fin 3) : ℕ :=
  (if b < a then 1 else 0) + (if c < a then 1 else 0) + (if c < b then 1 else 0)

/-- The normalisation of the two vertices. -/
def vertexScale : Bool → Kˣ
  | true => 1
  | false => -q ^ 3

/-- The quantum weights. -/
def qWeights : Weights K where
  cup _ j := arcWeight q j
  cap _ j := arcWeight q j
  vert x a b c :=
    if a ≠ b ∧ b ≠ c ∧ a ≠ c then (vertexScale q x * (-q⁻¹) ^ inversions a b c : Kˣ) else 0
  zig x j := by fin_cases j <;> simp [arcWeight]
  turn x a b c := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [arcWeight, inversions, Units.val_mul] <;> grind [q.mul_inv]
  vert_eq_zero x a b c h := if_neg (by tauto)
  vert_isUnit x a b c h₁ h₂ h₃ := by
    rw [if_pos ⟨h₁, h₂, h₃⟩]
    exact Units.isUnit _

/-- The loop is the quantum integer `3`. -/
theorem loopVal_qWeights (x : Bool) :
    loopVal (qWeights q) x = QuantumGroup.qInt q 3 := by
  simp [loopVal, qWeights, arcWeight, Fin.sum_univ_three, QuantumGroup.qInt,
    Finset.sum_range_succ, ← pow_two, show (3 : ℤ).sign = 1 from rfl]

/-- The bigon is minus the quantum integer `2` times a strand. -/
theorem amp_bigon_q (x : Bool) (j : Fin 3) :
    amp (qWeights q) (fork 0 x ++ join 0 x) (single [(!x, j)] 1) =
      (-QuantumGroup.qInt q 2) • single [(!x, j)] 1 := by
  have h : ∀ (a b : Fin 3) (r : K), amp (qWeights q) (join 0 x) (single [(x, a), (x, b)] r) =
      r • ∑ b' : Fin 3, single [(!x, b')] ((qWeights q).vert (!x) a.rev b' b.rev *
        ((qWeights q).cap (!x) b.rev * (qWeights q).cap x a)) := fun a b r => by
    rw [← amp_join, ← map_smul, smul_single, smul_eq_mul, mul_one]
  rw [amp_append, amp_fork]
  simp only [map_sum, h]
  cases x <;> fin_cases j <;>
    simp [Fin.sum_univ_three, qWeights, arcWeight, inversions, vertexScale,
      QuantumGroup.qInt, Finset.sum_range_succ, show (2 : ℤ).sign = 1 from rfl,
      ← single_add, ← single_neg] <;>
    congr 1 <;> grind [q.mul_inv]

/-- The states of an H-shaped piece on the states `c, d`, with their weights. -/
def hTable (x : Bool) : Fin 3 → Fin 3 → List End →₀ K
  | 0, 0 => single [(x, 0), (!x, 0)] 1
  | 0, 1 => single [(x, 1), (!x, 0)] 1
  | 0, 2 => single [(x, 0), (!x, 2)] (-(q : K)) +
      single [(x, 1), (!x, 1)] (-1)
  | 1, 0 => single [(x, 0), (!x, 1)] 1
  | 1, 1 => single [(x, 0), (!x, 2)] (-1) +
      single [(x, 2), (!x, 0)] (-1)
  | 1, 2 => single [(x, 2), (!x, 1)] 1
  | 2, 0 => single [(x, 1), (!x, 1)] (-1) +
      single [(x, 2), (!x, 0)] (-((q⁻¹ : Kˣ) : K))
  | 2, 1 => single [(x, 1), (!x, 2)] 1
  | 2, 2 => single [(x, 2), (!x, 2)] 1

/-- The state sum of an H-shaped piece with quantum weights. -/
theorem amp_hPiece_q (x : Bool) (c d : Fin 3) :
    amp (qWeights q) (hPiece 0 x) (single [(!x, c), (x, d)] 1) = hTable q x c d := by
  rw [amp_hPiece]
  cases x <;> fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_three, qWeights, arcWeight, inversions, vertexScale, hTable,
      - single_neg] <;>
    (try congr 1) <;> (try congr 1) <;> grind [q.mul_inv]

/-- An upper arc followed by a lower arc on a pair of states. -/
theorem amp_cap_cup_q (x : Bool) (c d : Fin 3) :
    amp (qWeights q) [(0, .cap (!x)), (0, .cup (!x))] (single [(!x, c), (x, d)] 1) =
      if d = c.rev then ∑ j : Fin 3, single [(!x, j), (x, j.rev)]
        ((arcWeight q c : K) * arcWeight q j) else 0 := by
  cases x <;> fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_three, qWeights, map_add, amp_cons_single, stepAt, loc, Kind.dom,
      mapDomain_add, mapDomain_single, smul_single, smul_add]

/-- The square is the sum of the two pairings. -/
theorem amp_square_q (x : Bool) (c d : Fin 3) :
    amp (qWeights q) (hPiece 0 x ++ hPiece 0 (!x)) (single [(!x, c), (x, d)] 1) =
      single [(!x, c), (x, d)] 1 +
        amp (qWeights q) [(0, .cap (!x)), (0, .cup (!x))] (single [(!x, c), (x, d)] 1) := by
  have h : ∀ (a b : Fin 3) (r : K),
      amp (qWeights q) (hPiece 0 (!x)) (single [(x, a), (!x, b)] r) = r • hTable q (!x) a b :=
    fun a b r => by
      have := amp_hPiece_q q (!x) a b
      simp only [Bool.not_not] at this
      rw [← this, ← map_smul, smul_single, smul_eq_mul, mul_one]
  rw [amp_append, amp_hPiece_q, amp_cap_cup_q]
  cases x <;> fin_cases c <;> fin_cases d <;>
    simp [hTable, arcWeight, Fin.sum_univ_three, map_add] at h ⊢ <;>
    simp [h, smul_single, smul_add, - single_add, ← single_neg] <;>
    abel

end Skein.A2Layers
