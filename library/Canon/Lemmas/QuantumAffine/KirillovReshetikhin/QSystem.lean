import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.TSystemIdentity
import Canon.Lemmas.QuantumAffine.ScreeningDominant
import Mathlib.Data.Rat.Floor

/-!
# From the T-system to the Q-system

Forgetting the points, the lengths of the T-system factors at the node `j` are the numbers
`⌊(C_{ji} m - t) / C_{ij}⌋`, `t < -C_{ij}`.
-/

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} (q : ℂˣ)

omit [DecidableEq I] in
/-- The product over the lengths of the factors at a node is the product of the Q-system. -/
theorem prod_tSystemParameters_lengths {R : Type*} [CommRing R] (hC : C.IsFiniteType) {i j : I}
    (hji : j ≠ i) (hne : C.cartan j i ≠ 0) (m : ℕ) (a : ℂˣ) (f : ℕ → R) :
    ((tSystemParameters C q i j m a).map fun p => f p.1).prod =
      ∏ t ∈ Finset.range (-C.cartan i j).toNat,
        f ⌊((C.cartan j i * m - t : ℤ) : ℚ) / (C.cartan i j : ℚ)⌋.toNat := by
  have hfl : ∀ s τ t : ℕ, C.cartan j i = -(s : ℤ) → C.cartan i j = -(τ : ℤ) →
      ⌊((C.cartan j i * m - t : ℤ) : ℚ) / (C.cartan i j : ℚ)⌋.toNat = (s * m + t) / τ := by
    intro s τ t hs hτ
    rw [hs, hτ, show ((-(s : ℤ) * m - t : ℤ) : ℚ) / ((-(τ : ℤ) : ℤ) : ℚ) =
      ((s * m + t : ℕ) : ℚ) / (τ : ℚ) by push_cast; rw [← neg_div_neg_eq]; congr 1 <;> ring,
      Rat.floor_natCast_div_natCast, ← Int.natCast_ediv, Int.toNat_natCast]
  have hsym := C.symm i j
  have hdi := C.d_pos i
  have hdj := C.d_pos j
  rcases edge_cases hC hji with h | ⟨h, hd⟩ | ⟨h, hd⟩
  · exact absurd h hne
  · have key : ∀ τ : ℕ, C.d j = τ * C.d i → C.cartan i j = -(τ : ℤ) := fun τ hτ => by
      rw [h, hτ] at hsym
      push_cast at hsym
      exact mul_left_cancel₀ (show (C.d i : ℤ) ≠ 0 by omega) (by linear_combination hsym)
    rcases hd with hd | hd | hd
    · have hij := key 1 (by omega)
      rw [tSystemParameters, if_pos h, if_neg (by omega), if_neg (by omega)]
      rw [Finset.prod_congr rfl fun t _ => congrArg f (hfl 1 1 t h hij), hij]
      simp
    · have hij := key 2 hd
      rw [tSystemParameters, if_pos h, if_neg (by omega), if_pos hd]
      rw [Finset.prod_congr rfl fun t _ => congrArg f (hfl 1 2 t h hij), hij]
      simp [Finset.prod_range_succ, mul_comm]
    · have hij := key 3 hd
      rw [tSystemParameters, if_pos h, if_pos hd]
      rw [Finset.prod_congr rfl fun t _ => congrArg f (hfl 1 3 t h hij), hij]
      simp [Finset.prod_range_succ, mul_comm, mul_left_comm]
  · have hji' := C.cartan_nonpos j i hji
    have hs : C.cartan j i = -((-C.cartan j i).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega), neg_neg]
    have hij : C.cartan i j = -((1 : ℕ) : ℤ) := by
      have hd' : (C.d i : ℤ) = ((-C.cartan j i).toNat : ℤ) * C.d j := by exact_mod_cast hd
      push_cast
      refine mul_left_cancel₀ (show ((-C.cartan j i).toNat : ℤ) * C.d j ≠ 0 from
        mul_ne_zero (by omega) (by omega)) ?_
      linear_combination hsym - C.cartan i j * hd' + (C.d j : ℤ) * hs
    rw [tSystemParameters, if_neg h]
    rw [Finset.prod_congr rfl fun t _ => congrArg f (hfl _ 1 t hs hij), hij]
    simp

/-- The neighbours of a node in the two spellings. -/
theorem toFinset_eq_filter_cartan_neg {i : I} {L : List I}
    (hL : ∀ j, j ∈ L ↔ j ≠ i ∧ C.cartan j i ≠ 0) :
    L.toFinset = Finset.univ.filter fun j => C.cartan i j < 0 := by
  ext j
  rw [List.mem_toFinset, hL, Finset.mem_filter]
  have hsym := C.symm i j
  have hdi : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hdj : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
  constructor
  · rintro ⟨hne, h0⟩
    refine ⟨Finset.mem_univ j, lt_of_le_of_ne (C.cartan_nonpos i j hne.symm) fun he => h0 ?_⟩
    rw [he, mul_zero] at hsym
    exact (mul_eq_zero.mp hsym.symm).resolve_left hdj.ne'
  · rintro ⟨-, hlt⟩
    refine ⟨fun he => ?_, fun h0 => ?_⟩
    · subst he
      rw [C.cartan_diag] at hlt
      omega
    · rw [h0, mul_zero] at hsym
      exact hlt.ne ((mul_eq_zero.mp hsym).resolve_left hdi.ne')

end QuantumGroup.QuantumAffine
