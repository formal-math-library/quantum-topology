/-
Kosaki's index and the minimal index by operator-valued weights.
-/
import Canon.Lemmas.FurtherNotions.KosakiIndex.Value
import Canon.Lemmas.VonNeumann.MinimalIndex

/-!
# Kosaki's index and the minimal index by operator-valued weights

Kosaki defines the index of a conditional expectation `E` as the value `E⁻¹ 1` of an operator-valued
weight.  It agrees with the index from finite bases, for factors of every type and for all maps `E`,
since an expectation with a finite basis is normal and faithful.  So the minimal index is the least
value of either.

## Main results

* `Subfactor.kosakiIndex_eq`: the two indices agree.
* `VonNeumannAlgebra.minimalIndex_eq_iInf_kosakiIndex`: the minimal index is the least value of
  `E⁻¹ 1`.
-/

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The index from finite bases is Kosaki's index** `E⁻¹ 1`, defined by operator-valued weights,
for factors of every type and all maps `E`. -/
theorem Subfactor.kosakiIndex_eq (N M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → H →L[ℂ] H) :
    kosakiIndex N M E = FurtherNotions.kosakiIndex N M E := by
  by_cases h : Nontrivial H ∧ N.IsFactorB ∧ M.IsFactorB ∧ IsExpectation N M E ∧ IsNormalOn M E ∧
      IsFaithfulOn M E
  · have := h.1
    exact (FurtherNotions.kosakiIndex_eq_kosakiIndex h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2).symm
  · have h1 : FurtherNotions.kosakiIndex N M E = ⊤ := sInf_eq_top.2 fun _ ⟨hH, hN, hM, _, hT, _⟩ =>
      (h ⟨hH, hN, hM, hT.1, hT.2.1, hT.2.2.1⟩).elim
    refine h1.symm ▸ iInf_eq_top.2 fun hd => not_ne_iff.1 fun h2 => h ?_
    have := hd.1
    obtain ⟨n, b, r, hb, hr⟩ := exists_basis_of_quasiBasisIndex_ne_top h2
    have hr1 : 1 ≤ r := by
      have h3 := one_le_quasiBasisIndex hd.2.2.2
      rwa [quasiBasisIndex_eq hd.2.2.2 hb hr, ENNReal.one_le_coe_iff] at h3
    exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, hb.isNormalOn hd.2.2.2,
      hb.isFaithfulOn hd.2.2.2 (r := r) hr (NNReal.coe_pos.2 (zero_lt_one.trans_le hr1))⟩

/-- The minimal index is the least value of Kosaki's index `E⁻¹ 1`, defined by operator-valued
weights, for factors of every type. -/
theorem VonNeumannAlgebra.minimalIndex_eq_iInf_kosakiIndex (N M : VonNeumannAlgebra H) :
    minimalIndex N M = ⨅ E, FurtherNotions.kosakiIndex N M E := by
  simp only [← Subfactor.kosakiIndex_eq]
  refine le_antisymm (le_iInf fun E => ?_) (le_iInf₂ fun E _ => iInf_le _ E)
  by_cases h : Subfactor.kosakiIndex N M E = ⊤
  · exact h ▸ le_top
  · have hE : Subfactor.IsExpectation N M E :=
      not_not.1 fun h' => h (iInf_neg fun hd => h' hd.2.2.2)
    exact iInf₂_le E ⟨hE, Subfactor.isNormalOn_of_kosakiIndex_ne_top hE h⟩
