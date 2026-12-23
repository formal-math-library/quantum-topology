import Canon.Lemmas.Quantum.SymplecticCode.Cleaning
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Walks that build a Pauli vector one qubit at a time along a height function

A vector orthogonal to every generator is built from zero by switching on its qubits in the order
of a height function. The partly built vector is the restriction to a lower set `T`, and a
generator pairs nontrivially with it only when the support of the generator meets the support of
the vector both inside and outside `T`, that is, near the cut.
-/

namespace Quantum.SymplecticCode

variable {ι : Type*} [Fintype ι] {α : Type*}

/-- A generator that anticommutes with a partly built logical vector meets its support on both
sides of the cut. -/
theorem exists_mem_notMem_of_pairing_ne_zero {u v : ι → ZMod 2 × ZMod 2}
    (huv : pairing ι u v = 0) {T : Set ι} (h : pairing ι u (restrict T v) ≠ 0) :
    ∃ i ∈ T, ∃ j ∉ T, (u i ≠ 0 ∧ v i ≠ 0) ∧ (u j ≠ 0 ∧ v j ≠ 0) := by
  obtain ⟨i, hiT, hi⟩ : ∃ i ∈ T, u i ≠ 0 ∧ v i ≠ 0 := by
    by_contra hc
    refine h (pairing_eq_zero_of_disjoint fun i => ?_)
    by_cases hi : i ∈ T
    · rw [restrict_of_mem hi]
      exact (em (u i = 0)).imp_right fun hu => by_contra fun hv => hc ⟨i, hi, hu, hv⟩
    · exact Or.inr (restrict_of_notMem hi v)
  refine ⟨i, hiT, ?_⟩
  by_contra hc
  refine h ?_
  rw [← huv, pairing_apply, pairing_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ T
  · rw [restrict_of_mem hj]
  · rw [restrict_of_notMem hj]
    rcases em (u j = 0) with hu | hu
    · simp [hu]
    · have hvj : v j = 0 := by_contra fun hv => hc ⟨j, hj, hi, hu, hv⟩
      simp [hvj]

/-- If each site meets at most `m` generators, then at most `|S| m` generators meet a finite set
`S` of sites. -/
theorem ncard_le_card_mul [Finite α] {σ : Type*} (site : ι → σ) (g : α → ι → ZMod 2 × ZMod 2)
    {m : ℕ} (hm : ∀ s, {a | ∃ i, site i = s ∧ g a i ≠ 0}.ncard ≤ m) (S : Finset σ) {A : Set α}
    (hA : ∀ a ∈ A, ∃ i, site i ∈ S ∧ g a i ≠ 0) : A.ncard ≤ S.card * m := by
  classical
  have := Fintype.ofFinite α
  have hsub : A.toFinset ⊆
      S.biUnion fun s => ({a | ∃ i, site i = s ∧ g a i ≠ 0} : Set α).toFinset := by
    intro a ha
    obtain ⟨i, hi, hai⟩ := hA a (Set.mem_toFinset.mp ha)
    exact Finset.mem_biUnion.mpr ⟨site i, hi, Set.mem_toFinset.mpr ⟨i, rfl, hai⟩⟩
  rw [Set.ncard_eq_toFinset_card']
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans
    ((Finset.sum_le_card_nsmul S _ m fun s _ => ?_).trans_eq (smul_eq_mul _ _)))
  rw [← Set.ncard_eq_toFinset_card']
  exact hm s

/-- A vector is reached from zero by single-qubit steps, each intermediate vector pairing
nontrivially with at most `E` generators, when this bound holds for its restriction to every set
`T` that lies below its complement for the height `h`. -/
theorem exists_walk_of_height (g : α → ι → ZMod 2 × ZMod 2) (v : ι → ZMod 2 × ZMod 2) (h : ι → ℤ)
    {E : ℕ} (hE : ∀ T : Set ι, (∀ i ∈ T, ∀ j ∉ T, h i ≤ h j) →
      {a | pairing ι (g a) (restrict T v) ≠ 0}.ncard ≤ E) :
    ∃ p : ℕ → ι → ZMod 2 × ZMod 2, p 0 = 0 ∧ p (Fintype.card ι) = v ∧
      (∀ t, {i | p (t + 1) i ≠ p t i}.ncard ≤ 1) ∧
      ∀ t, {a | pairing ι (g a) (p t) ≠ 0}.ncard ≤ E := by
  let e0 : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let e : Fin (Fintype.card ι) ≃ ι := (Tuple.sort (h ∘ e0)).trans e0
  have he : Monotone (h ∘ e) := Tuple.monotone_sort (h ∘ e0)
  let pre : ℕ → Set ι := fun t => {i | (e.symm i : ℕ) < t}
  have hpre : ∀ t, ∀ i ∈ pre t, ∀ j ∉ pre t, h i ≤ h j := by
    intro t i hi j hj
    have hij : (e.symm i : ℕ) ≤ (e.symm j : ℕ) := by
      simp only [pre, Set.mem_ofPred_eq] at hi hj
      lia
    simpa using he (show e.symm i ≤ e.symm j from hij)
  refine ⟨fun t => restrict (pre t) v, ?_, ?_, fun t => ?_, fun t => hE _ (hpre t)⟩
  · exact funext fun i => restrict_of_notMem (by simp [pre]) v
  · exact funext fun i => restrict_of_mem (show i ∈ pre (Fintype.card ι) from (e.symm i).isLt) v
  · rw [Set.ncard_le_one_iff]
    have key : ∀ i, restrict (pre (t + 1)) v i ≠ restrict (pre t) v i → (e.symm i : ℕ) = t := by
      intro i hi
      by_contra hne
      refine hi ?_
      by_cases hlt : (e.symm i : ℕ) < t
      · rw [restrict_of_mem (show i ∈ pre (t + 1) from Nat.lt_succ_of_lt hlt),
          restrict_of_mem (show i ∈ pre t from hlt)]
      · have hge : i ∉ pre (t + 1) := fun h' => by
          simp only [pre, Set.mem_ofPred_eq] at h'
          lia
        rw [restrict_of_notMem hge, restrict_of_notMem (show i ∉ pre t from hlt)]
    intro i j hi hj
    exact e.symm.injective (Fin.ext ((key i hi).trans (key j hj).symm))

end Quantum.SymplecticCode
