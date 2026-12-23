/-
The Cartan data of the simple Lie algebras of rank two.
-/
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.RootSystem.SemisimpleCoprime
import Canon.Lemmas.RootSystem.SmallRank
import Canon.QuantumInvariant.WeightForm

/-!
# The simple Lie algebras of rank two

The Cartan data `typeA 2`, `typeB2` and `typeG2` are those of the simple Lie algebras of rank two,
with the first simple root not longer than the second, and there are no others.

## Main results

* `QuantumGroup.CartanDatum.isSimple_iff_of_le`: the classification in rank two.
* `QuantumGroup.CartanDatum.eq_typeB2_iff`, `QuantumGroup.CartanDatum.eq_typeG2_iff`: the ratio of
  the square lengths of a long and a short root tells them apart.
-/

namespace QuantumGroup.CartanDatum

/-- Two Cartan data of rank two agree if their symmetrizers and the two Cartan integers off the
diagonal do. -/
private theorem eq_of_fin_two {C D : CartanDatum (Fin 2)} (h0 : C.d 0 = D.d 0) (h1 : C.d 1 = D.d 1)
    (h01 : C.cartan 0 1 = D.cartan 0 1) (h10 : C.cartan 1 0 = D.cartan 1 0) : C = D := by
  have hc : C.cartan = D.cartan := Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j
    exacts [(C.cartan_diag 0).trans (D.cartan_diag 0).symm, h01, h10,
      (C.cartan_diag 1).trans (D.cartan_diag 1).symm]
  have hd : C.d = D.d := funext fun i => by fin_cases i <;> assumption
  cases C
  cases D
  obtain rfl := hc
  obtain rfl := hd
  rfl

/-- **The simple Lie algebras of rank two.**  A Cartan datum with two simple roots, the first of
them not longer than the second, is that of a simple Lie algebra exactly when it is `typeA 2`,
`typeB2` or `typeG2`. -/
theorem isSimple_iff_of_le {C : CartanDatum (Fin 2)} (h : C.d 0 ≤ C.d 1) :
    C.IsSimple ↔ C = typeA 2 ∨ C = typeB2 ∨ C = typeG2 := by
  refine ⟨fun ⟨hC, hI, i, hi⟩ => ?_, ?_⟩
  · have hp := C.d_pos 0
    have h0 : C.d 0 = 1 := by
      fin_cases i
      exacts [hi, by simp only [Fin.mk_one] at hi; omega]
    have hs := C.symm 0 1
    rw [h0, Nat.cast_one, one_mul] at hs
    have hne : C.cartan 1 0 ≠ 0 := fun hz => by
      have := hI.2 {1} ⟨1, by simp⟩ fun i hi j hj => by
        fin_cases i <;> fin_cases j <;> simp_all
      exact absurd (this ▸ Finset.mem_univ (0 : Fin 2)) (by decide)
    have hn := lt_of_le_of_ne (C.cartan_nonpos 1 0 (by decide)) hne
    have h4 := hC.cartan_mul_cartan_lt_four (i := 0) (j := 1) (by decide)
    rw [hs] at h4
    have h1 : C.cartan 1 0 = -1 := by
      have h1 : (0 : ℤ) ≤ C.d 1 - 1 := by have := C.d_pos 1; omega
      nlinarith [mul_nonneg h1 (sq_nonneg (C.cartan 1 0))]
    rw [h1] at hs h4
    obtain h1' | h1' | h1' : C.d 1 = 1 ∨ C.d 1 = 2 ∨ C.d 1 = 3 := by omega
    · exact .inl (eq_of_fin_two h0 h1' (by rw [hs, h1']; rfl) h1)
    · exact .inr (.inl (eq_of_fin_two h0 h1' (by rw [hs, h1']; rfl) h1))
    · exact .inr (.inr (eq_of_fin_two h0 h1' (by rw [hs, h1']; rfl) h1))
  · rintro (rfl | rfl | rfl)
    · exact ⟨typeA2_isFiniteType_and_isIndecomposable.1,
        typeA2_isFiniteType_and_isIndecomposable.2, 0, rfl⟩
    · exact ⟨typeB2_isFiniteType_and_isIndecomposable.1,
        typeB2_isFiniteType_and_isIndecomposable.2, 0, rfl⟩
    · exact ⟨typeG2_isFiniteType_and_isIndecomposable.1,
        typeG2_isFiniteType_and_isIndecomposable.2, 0, rfl⟩

/-- The Cartan datum `typeB2` is that of the simple Lie algebra of rank two in which the square
length of a long root is twice that of a short one, the first simple root being short. -/
theorem eq_typeB2_iff {C : CartanDatum (Fin 2)} (h : C.d 0 ≤ C.d 1) :
    C = typeB2 ↔ C.IsSimple ∧ C.lacingNumber = 2 := by
  rw [isSimple_iff_of_le h]
  refine ⟨fun hC => ⟨.inr (.inl hC), hC ▸ typeB2_lacingNumber⟩, ?_⟩
  rintro ⟨rfl | rfl | rfl, hl⟩
  · exact absurd (typeA2_lacingNumber.symm.trans hl) (by decide)
  · rfl
  · exact absurd (typeG2_lacingNumber.symm.trans hl) (by decide)

/-- The Cartan datum `typeG2` is that of the simple Lie algebra of rank two in which the square
length of a long root is three times that of a short one, the first simple root being short. -/
theorem eq_typeG2_iff {C : CartanDatum (Fin 2)} (h : C.d 0 ≤ C.d 1) :
    C = typeG2 ↔ C.IsSimple ∧ C.lacingNumber = 3 := by
  rw [isSimple_iff_of_le h]
  refine ⟨fun hC => ⟨.inr (.inr hC), hC ▸ typeG2_lacingNumber⟩, ?_⟩
  rintro ⟨rfl | rfl | rfl, hl⟩
  · exact absurd (typeA2_lacingNumber.symm.trans hl) (by decide)
  · exact absurd (typeB2_lacingNumber.symm.trans hl) (by decide)
  · rfl

end QuantumGroup.CartanDatum
