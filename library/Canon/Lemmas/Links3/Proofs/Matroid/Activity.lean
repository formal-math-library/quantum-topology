import Canon.Lemmas.Graph.TutteActivities
import Canon.Published3.Matroid.Activity
import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Activities for a rank function

The proof of the spanning tree expansion defines the active elements of a finite set by a rank
function. For the bases of a matroid they are the official ones, and every rank function on a finite
set is that of a matroid.

## Main results

* `Published3.Links.Activity.exists_matroid`: a rank function on a finite set comes from a matroid.
* `Published3.Links.Activity.coe_internallyActive`: the internally active elements agree.
* `Published3.Links.Activity.coe_externallyActive`: the externally active elements agree.
-/

namespace Published3.Links.Activity

variable {β : Type*} [LinearOrder β] {ρ : Finset β → ℕ} {E T : Finset β} {M : Matroid β}

/-- A rank function on a finite set is the rank function of a matroid. -/
theorem exists_matroid (h : Graph.IsRankFunction ρ) (E : Finset β) :
    ∃ M : Matroid β, M.E = E ∧ ∀ A ⊆ E, M.eRk A = ρ A := by
  -- an independent set that cannot be enlarged within `A` has the rank of `A`
  have key {I A : Finset β} (hA : A ⊆ E) (hI : I ⊆ E ∧ ρ I = I.card) (hIA : I ⊆ A)
      (hmax : ∀ e ∈ A, e ∉ I → ¬(insert e I ⊆ E ∧ ρ (insert e I) = (insert e I).card)) :
      ρ A = I.card := by
    have h1 := h.union_eq_of_forall_insert_eq (A := I) (B := A) fun e he => by
      by_cases heI : e ∈ I
      · rw [Finset.insert_eq_of_mem heI]
      · refine (h.insert_eq_or I e).resolve_right fun h2 => hmax e he heI
          ⟨Finset.insert_subset (hA he) hI.1, ?_⟩
        rw [h2, hI.2, Finset.card_insert_of_notMem heI]
    rwa [Finset.union_eq_right.2 hIA, hI.2] at h1
  let N : IndepMatroid β := IndepMatroid.ofFinset E (fun I => I ⊆ E ∧ ρ I = I.card)
    ⟨Finset.empty_subset _, h.1⟩ (fun I J hJ hIJ => ⟨hIJ.trans hJ.1, h.eq_card_of_subset hIJ hJ.2⟩)
    (fun I J hI hJ hlt => by
      by_contra hcon
      push Not at hcon
      have h1 := key (A := I ∪ J) (Finset.union_subset hI.1 hJ.1) hI Finset.subset_union_left
        fun e he heI h2 => hcon e ((Finset.mem_union.1 he).resolve_left heI) heI h2.1 h2.2
      have h2 := h.mono (Finset.subset_union_right (s₁ := I) (s₂ := J))
      rw [h1, hJ.2] at h2
      omega) fun I hI => Finset.coe_subset.2 hI.1
  have hN (I : Finset β) : N.matroid.Indep I ↔ I ⊆ E ∧ ρ I = I.card := by
    simp only [N, IndepMatroid.matroid_indep_iff, IndepMatroid.ofFinset_indep]
  refine ⟨N.matroid, rfl, fun A hA => ?_⟩
  obtain ⟨I, hI⟩ := N.matroid.exists_isBasis (A : Set β) (Finset.coe_subset.2 hA)
  lift I to Finset β using A.finite_toSet.subset hI.subset
  rw [hI.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard, key hA ((hN I).1 hI.indep)
    (Finset.coe_subset.1 hI.subset)]
  intro e he heI h2
  rw [← hN] at h2
  have h3 := hI.eq_of_subset_indep h2 (Finset.coe_subset.2 (Finset.subset_insert e I))
    (Finset.coe_subset.2 (Finset.insert_subset he (Finset.coe_subset.1 hI.subset)))
  exact heI ((Finset.coe_injective h3).symm ▸ Finset.mem_insert_self e I)

omit [LinearOrder β] in
/-- The rank of the ground set is the number of elements of a base. -/
theorem rank_eq_card (hE : M.E = E) (hρ : ∀ A ⊆ E, M.eRk A = ρ A) (hT : M.IsBase T) :
    ρ E = T.card := by
  have h1 := hρ E subset_rfl
  rw [← hE, M.eRk_ground, ← hT.encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard] at h1
  exact_mod_cast h1.symm

/-- An element can be exchanged for another one in a base exactly when the new set has the rank of
the ground set. -/
theorem exchange_iff (hE : M.E = E) (hρ : ∀ A ⊆ E, M.eRk A = ρ A) (hT : M.IsBase T) {e f : β}
    (he : e ∈ E) (heT : e ∉ T) (hf : f ∈ T) :
    f ∈ M.fundCircuit e T ↔ ρ ((insert e T).erase f) = ρ E := by
  have hcl : e ∈ M.closure T := by
    rw [hT.closure_eq, hE]
    exact he
  have hTE : T ⊆ E := by exact_mod_cast hE ▸ hT.subset_ground
  have hsub : (insert e T).erase f ⊆ E :=
    (Finset.erase_subset _ _).trans (Finset.insert_subset he hTE)
  have hcard : ((insert e T).erase f).card = T.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hf), Finset.card_insert_of_notMem heT,
      Nat.add_sub_cancel]
  rw [hT.indep.mem_fundCircuit_iff hcl (by exact_mod_cast heT), ← Finset.coe_insert,
    ← Finset.coe_erase, M.indep_iff_eRk_eq_encard_of_finite (Finset.finite_toSet _), hρ _ hsub,
    Set.encard_coe_eq_coe_finsetCard, hcard, rank_eq_card hE hρ hT, Nat.cast_inj]

/-- **Internally active elements agree** for the bases of a matroid. -/
theorem coe_internallyActive (hE : M.E = E) (hρ : ∀ A ⊆ E, M.eRk A = ρ A) (hT : M.IsBase T) :
    (Graph.internallyActive ρ E T : Set β) = Matroid.internallyActive M T := by
  have hTE : T ⊆ E := by exact_mod_cast hE ▸ hT.subset_ground
  ext g
  rw [Graph.internallyActive, Finset.mem_coe, Finset.mem_filter]
  refine and_congr_right fun hg => ⟨fun h f hf => ?_, fun h f hf hr => ?_⟩
  · rcases M.fundCocircuit_subset_insert_compl g T hf with rfl | ⟨hfE, hfT⟩
    · exact le_rfl
    have hfE' : f ∈ E := by exact_mod_cast hE ▸ hfE
    have hfT' : f ∉ T := by exact_mod_cast hfT
    refine h f hfE' ?_
    rw [← Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hg hfT').symm]
    exact (exchange_iff hE hρ hT hfE' hfT' hg).1 (hT.mem_fundCocircuit_iff_mem_fundCircuit.1 hf)
  · by_cases hfT : f ∈ T
    · rcases eq_or_ne f g with rfl | hfg
      · exact le_rfl
      have h1 := M.eRk_le_encard (T.erase g : Finset β)
      rw [Finset.insert_eq_of_mem (Finset.mem_erase.2 ⟨hfg, hfT⟩)] at hr
      rw [hρ _ ((Finset.erase_subset g T).trans hTE), hr, rank_eq_card hE hρ hT,
        Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at h1
      exact absurd (Finset.card_erase_lt_of_mem hg) h1.not_gt
    · refine h f (hT.mem_fundCocircuit_iff_mem_fundCircuit.2
        ((exchange_iff hE hρ hT hf hfT hg).2 ?_))
      rwa [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hg hfT).symm]

/-- **Externally active elements agree** for the bases of a matroid. -/
theorem coe_externallyActive (hE : M.E = E) (hρ : ∀ A ⊆ E, M.eRk A = ρ A) (hT : M.IsBase T) :
    (Graph.externallyActive ρ E T : Set β) = Matroid.externallyActive M T := by
  ext g
  rw [Graph.externallyActive, Finset.mem_coe, Finset.mem_filter, Matroid.externallyActive, hE,
    ← Finset.coe_sdiff]
  refine and_congr_right fun hg => ?_
  obtain ⟨hgE, hgT⟩ := Finset.mem_sdiff.1 hg
  refine ⟨fun h f hf => ?_, fun h f hf hr => h f ((exchange_iff hE hρ hT hgE hgT hf).2 hr)⟩
  rcases M.fundCircuit_subset_insert g T hf with rfl | hfT
  · exact le_rfl
  · exact h f hfT ((exchange_iff hE hρ hT hgE hgT hfT).1 hf)

end Published3.Links.Activity
