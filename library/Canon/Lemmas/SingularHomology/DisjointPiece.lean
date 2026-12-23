import Canon.Lemmas.SingularHomology.PairAdditivity

/-!
# A disjoint closed piece

## Main results

* `AlgebraicTopology.injective_homologyMap_union`: the homology of one of two disjoint closed sets
  injects into that of their union.
* `AlgebraicTopology.relativeHomology.bijective_map_union`: a disjoint closed piece common to both
  spaces of a pair does not change the relative homology.
-/

noncomputable section

namespace AlgebraicTopology

universe u

variable {M : Type u} [TopologicalSpace M]

/-- Two disjoint closed sets are relatively open in their union. -/
theorem exists_isOpen_inter_iUnion_pair {A B : Set M} (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) (i : Fin 2) : ∃ O, IsOpen O ∧ O ∩ ⋃ j, ![A, B] j = ![A, B] i := by
  have hu : ⋃ j, ![A, B] j = A ∪ B := by
    ext x
    simp [Fin.exists_fin_two]
  rw [hu]
  fin_cases i
  · refine ⟨Bᶜ, hB.isOpen_compl, ?_⟩
    simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
    rw [Set.inter_union_distrib_left, Set.compl_inter_self, Set.union_empty, Set.inter_eq_right]
    exact Set.subset_compl_iff_disjoint_right.2 hd
  · refine ⟨Aᶜ, hA.isOpen_compl, ?_⟩
    simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Set.inter_union_distrib_left, Set.compl_inter_self, Set.empty_union, Set.inter_eq_right]
    exact Set.subset_compl_iff_disjoint_left.2 hd

omit [TopologicalSpace M] in
/-- Two disjoint sets form a pairwise disjoint family. -/
theorem pairwise_disjoint_pair {A B : Set M} (hd : Disjoint A B) :
    Pairwise (Function.onFun Disjoint ![A, B]) := fun i j hij => by
  fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, hd.symm]

/-- The homology of one of two disjoint closed sets injects into that of their union. -/
theorem injective_homologyMap_union {A B Y : Set M} (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) (hY : Y = A ∪ B) (hi : Set.MapsTo (ContinuousMap.id M) A Y) (n : ℕ) :
    Function.Injective (HomologicalComplex.homologyMap
      (singularChainMap ℤ (restrictPair (ContinuousMap.id M) hi)) n).hom := by
  obtain rfl : Y = ⋃ i, ![A, B] i := by
    ext x
    simp [hY, Fin.exists_fin_two]
  have h := SingularHomology.isDisjointCover_iUnion ![A, B] (pairwise_disjoint_pair hd)
    (exists_isOpen_inter_iUnion_pair hA hB hd)
  have h0 := congrArg (HomologicalComplex.homologyMap · n)
    (singularChainMap_comp_iUnionProj_self ℤ ![A, B] h 0)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at h0
  exact Function.LeftInverse.injective fun x => congrArg (fun f => f.hom x) h0

/-- A disjoint closed piece common to both spaces does not change the relative homology. -/
theorem relativeHomology.bijective_map_union {X L C : Set M} (hL : L ⊆ X) (hX : IsClosed X)
    (hC : IsClosed C) (hd : Disjoint X C) (n : ℕ) :
    Function.Bijective (relativeHomology.map ℤ (ContinuousMap.id M) hL
      (Set.union_subset_union_left C hL) Set.subset_union_left Set.subset_union_left n).hom := by
  let W : Fin 2 → Set M := ![X, C]
  let V : Fin 2 → Set M := ![L, C]
  have hVW : ∀ i, V i ⊆ W i := Fin.forall_fin_two.2 ⟨hL, subset_rfl⟩
  have key : ∀ (X' L' : Set M) (h' : L' ⊆ X') (hX' : Set.MapsTo (ContinuousMap.id M) X X')
      (hL' : Set.MapsTo (ContinuousMap.id M) L L'), X' = (⋃ i, W i) → L' = (⋃ i, V i) →
      Function.Bijective (relativeHomology.map ℤ (ContinuousMap.id M) hL h' hX' hL' n).hom := by
    rintro _ _ h' hX' hL' rfl rfl
    have hsum := relativeHomology.bijective_toModule_iUnion ℤ W V hVW
      (pairwise_disjoint_pair hd) (exists_isOpen_inter_iUnion_pair hX hC hd) n
    have hlof : Function.Bijective
        (DirectSum.lof ℤ (Fin 2) (fun i => relativeHomology ℤ (W i) (V i) (hVW i) n) 0) := by
      refine ⟨fun x y hxy => ?_, fun z => ⟨DirectSum.component ℤ _ _ 0 z, ?_⟩⟩
      · simpa [DirectSum.component.lof_self] using congrArg (DirectSum.component ℤ (Fin 2) _ 0) hxy
      · refine DirectSum.ext_component ℤ fun i => ?_
        fin_cases i
        · exact DirectSum.component.lof_self ℤ _ _
        · exact (relativeHomology.subsingleton_of_subset (R := ℤ) (hVW 1) subset_rfl n).elim _ _
    refine (congrArg Function.Bijective (funext fun x => ?_)).mp (hsum.comp hlof)
    exact DirectSum.toModule_lof ℤ (M := fun i => relativeHomology ℤ (W i) (V i) (hVW i) n) 0 x
  have hpair : ∀ A B : Set M, A ∪ B = ⋃ i, ![A, B] i := fun A B => by
    ext x
    simp [Fin.exists_fin_two]
  exact key (X ∪ C) (L ∪ C) _ _ _ (hpair X C) (hpair L C)

end AlgebraicTopology
