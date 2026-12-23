import Canon.Lemmas.SingularHomology.EulerOpenUnion

/-!
# The Euler characteristic of a partition into open sets

## Main results

* `AlgebraicTopology.exists_isHomologyFinite_sum_of_partition`: additivity over a finite
  partition into open sets.
-/

open Set Function

namespace AlgebraicTopology

/-- **Additivity over a finite open partition.**  If a space is the disjoint union of finitely
many open sets with homology of finite type, then so is it, and its Euler characteristic is the
sum of theirs. -/
theorem exists_isHomologyFinite_sum_of_partition {Y : Type} [TopologicalSpace Y] {ι : Type*}
    [Fintype ι] (U : ι → Set Y) (hU : ∀ i, IsOpen (U i)) (hdisj : Pairwise (Disjoint on U))
    (hcov : ⋃ i, U i = univ) (hfin : ∀ i, ∃ n, IsHomologyFinite ↥(U i) n) :
    (∃ n, IsHomologyFinite Y n) ∧ eulerCharacteristic Y = ∑ i, eulerCharacteristic ↥(U i) := by
  classical
  have key : ∀ s : Finset ι, (∃ n, IsHomologyFinite ↥(⋃ i ∈ s, U i) n) ∧
      eulerCharacteristic ↥(⋃ i ∈ s, U i) = ∑ i ∈ s, eulerCharacteristic ↥(U i) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have hE : IsEmpty ↥(⋃ i ∈ (∅ : Finset ι), U i) := ⟨fun z => by simpa using z.2⟩
      exact ⟨⟨0, isHomologyFinite_of_isEmpty⟩, by simp [eulerCharacteristic_of_isEmpty]⟩
    | insert a s ha ih =>
      obtain ⟨⟨n, fs⟩, hs⟩ := ih
      obtain ⟨m, fa⟩ := hfin a
      have hE : IsEmpty ↥(U a ∩ ⋃ i ∈ s, U i) := ⟨fun z => by
        obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 z.2.2
        exact (hdisj (ne_of_mem_of_not_mem hi ha).symm).le_bot ⟨z.2.1, hz⟩⟩
      obtain ⟨f, hf⟩ := IsHomologyFinite.union_of_isOpen (hU a)
        (isOpen_biUnion fun i _ => hU i) (N := max m n) (fa.mono (le_max_left _ _))
        (fs.mono (le_max_right _ _)) (isHomologyFinite_of_isEmpty.mono (Nat.zero_le _))
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← hs]
      refine ⟨⟨_, f⟩, hf.trans ?_⟩
      erw [eulerCharacteristic_of_isEmpty (X := ↥(U a ∩ ⋃ i ∈ s, U i)), sub_zero]
      rfl
  obtain ⟨⟨n, f⟩, h⟩ := key Finset.univ
  have hu : (⋃ i ∈ (Finset.univ : Finset ι), U i) = univ := by simpa using hcov
  rw [hu] at f h
  exact ⟨⟨n, f.of_homeomorph (Homeomorph.Set.univ Y)⟩,
    (eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ Y)).symm.trans h⟩

end AlgebraicTopology
