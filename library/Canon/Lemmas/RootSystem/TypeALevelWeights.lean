/-
The weights of a level in type A and Young diagrams.
-/
import Canon.Lemmas.KazhdanWenzl.AlcoveRotate
import Canon.Lemmas.RootSystem.Comark
import Canon.Lemmas.RootSystem.TypeASimple
import Canon.RootSystem.LevelWeights
import Canon.Skein.Hecke.MarkovTrace
import Mathlib

/-!
# The weights of a level in type `A`

In type `A_(N-1)` the coroot of the highest root pairs with a weight by the sum of its
coordinates, so the weights of level `K` are the successive differences of the rows of the Young
diagrams with fewer than `N` rows and at most `K` columns.

## Main results

* `QuantumGroup.CartanDatum.eq_typeA_of_cartan_eq`: a datum with the Cartan matrix of `A_n` and
  symmetrisers `1` is `typeA n`.
* `QuantumGroup.CartanDatum.mem_levelWeights_typeA_iff`: the weights of level `K`.
* `YoungDiagram.natCard_admissible`: they are as many as the admissible diagrams.
-/

namespace QuantumGroup.CartanDatum

/-- A Cartan datum with the matrix of type `A_n` and symmetrisers `1` is `typeA n`. -/
theorem eq_typeA_of_cartan_eq {n : ℕ} (C : CartanDatum (Fin n))
    (hC : C.cartan = CartanMatrix.A n) (hd : ∀ i, C.d i = 1) : C = typeA n := by
  obtain ⟨a, d, _, _, _, _⟩ := C
  obtain rfl : a = CartanMatrix.A n := hC
  obtain rfl : d = fun _ => 1 := funext hd
  rfl

/-- The weights of level `K` of type `A_n`: non-negative coordinates with sum at most `K`. -/
theorem mem_levelWeights_typeA_iff {n : ℕ} (hn : 1 ≤ n) {K : ℕ} {x : Fin n → ℤ} :
    x ∈ (typeA n).levelWeights K ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ K := by
  have h : (typeA n).corootPairing (typeA n).highestRoot x = ∑ i, x i := by
    rw [corootPairing_highestRoot_eq_sum_comark]
    simp [typeA_comark]
  constructor
  · rintro ⟨-, -, hx, -, hK⟩
    exact ⟨hx, h ▸ hK⟩
  · rintro ⟨hx, hK⟩
    refine ⟨(isSimple_typeA hn).1, (isSimple_typeA hn).2.1, hx, ?_, h.symm ▸ hK⟩
    exact h.symm ▸ Finset.sum_nonneg fun i _ => hx i

end QuantumGroup.CartanDatum

namespace YoungDiagram

open QuantumGroup CartanDatum

variable {N K : ℕ}

/-- The admissible diagrams are as many as the weights of level `K` of type `A_(N-1)`. -/
theorem natCard_admissible (hN : 2 ≤ N) :
    Nat.card (admissible N K) = Nat.card ((typeA (N - 1)).levelWeights K) := by
  let f : admissible N K → (typeA (N - 1)).levelWeights K := fun μ =>
    ⟨fun i => (μ.1.rowLen i : ℤ) - μ.1.rowLen (i + 1), by
      refine (mem_levelWeights_typeA_iff (by omega)).2 ⟨fun i => ?_, ?_⟩
      · have := μ.1.rowLen_anti i (i + 1) (Nat.le_succ _)
        omega
      · rw [Fin.sum_univ_eq_sum_range fun i => (μ.1.rowLen i : ℤ) - μ.1.rowLen (i + 1),
          Finset.sum_range_sub']
        have := μ.2.1
        omega⟩
  refine Nat.card_eq_of_bijective f ⟨fun μ ν h => Subtype.ext ?_, fun x => ?_⟩
  · have hz : ∀ (ρ : admissible N K) i, N - 1 ≤ i → ρ.1.rowLen i = 0 := fun ρ i hi => by
      by_contra h0
      have h1 : (i, 0) ∈ ρ.1 := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h0)
      rw [mem_iff_lt_colLen] at h1
      have := ρ.2.2
      omega
    refine eq_of_forall_rowLen fun i => ?_
    suffices hm : ∀ m i, N - 1 ≤ i + m → μ.1.rowLen i = ν.1.rowLen i from hm (N - 1) i (by omega)
    intro m
    induction m with
    | zero => intro i hi; rw [hz μ i (by omega), hz ν i (by omega)]
    | succ m ih =>
      intro i hi
      by_cases h1 : N - 1 ≤ i
      · rw [hz μ i h1, hz ν i h1]
      have h2 := congrFun (congrArg Subtype.val h) ⟨i, by omega⟩
      have h3 := ih (i + 1) (by omega)
      simp only [f] at h2
      omega
  · obtain ⟨hx, hK⟩ := (mem_levelWeights_typeA_iff (by omega)).1 x.2
    let g : ℕ → ℕ := fun i => ∑ j : Fin (N - 1), if i ≤ (j : ℕ) then (x.1 j).toNat else 0
    have hg : ∀ i j, i ≤ j → g j ≤ g i := fun i j hij => Finset.sum_le_sum fun a _ => by
      split_ifs <;> omega
    have hr : ∀ i, (ofRowFun (N - 1) g hg).rowLen i = g i := by
      intro i
      rw [rowLen_ofRowFun]
      split_ifs with hi
      · rfl
      · exact (Finset.sum_eq_zero fun a _ => if_neg (by omega)).symm
    refine ⟨⟨ofRowFun (N - 1) g hg, ?_, ?_⟩, Subtype.ext (funext fun i => ?_)⟩
    · rw [hr]
      have h0 : (g 0 : ℤ) = ∑ j, x.1 j := by
        simp only [g, Nat.zero_le, if_true, Nat.cast_sum]
        exact Finset.sum_congr rfl fun j _ => Int.toNat_of_nonneg (hx j)
      omega
    · have := colLen_ofRowFun_le (N - 1) g hg
      omega
    · have hs : g i = (x.1 i).toNat + g ((i : ℕ) + 1) := by
        simp only [g]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos le_rfl,
          ← Finset.add_sum_erase (f := fun j : Fin (N - 1) =>
            if (i : ℕ) + 1 ≤ j then (x.1 j).toNat else 0) _ (Finset.mem_univ i),
          if_neg (by omega), zero_add]
        refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
        have : (j : ℕ) ≠ i := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
        split_ifs <;> omega
      simp only [f, hr]
      have := hx i
      omega

end YoungDiagram
