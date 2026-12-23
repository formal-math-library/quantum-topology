import Canon.Lemmas.SingularHomology.DetectionBasic

/-!
# Homology along a union of two closed sets

For closed subsets `A` and `B` of a space `Y`, a class of `H_i(Y | A ∪ B; R)` whose restrictions
to `A` and to `B` vanish is zero as soon as `H_{i+1}(Y | A ∩ B; R)` vanishes.  The proof uses the
exact sequences of the triples `(Y, Y ∖ A, Y ∖ (A ∪ B))` and `(Y, Y ∖ (A ∩ B), Y ∖ B)` and the
excision of `A ∖ B` from the pair `(Y ∖ (A ∩ B), Y ∖ B)`.  Consequently vanishing above a degree
and detection by points pass from `A`, `B` and `A ∩ B` to `A ∪ B`, and to finite unions of
members of a family of closed sets that is stable under intersections.

## Main results

* `AlgebraicTopology.homologyAlong.eq_zero_of_restrict_union_eq_zero`: the union step.
* `AlgebraicTopology.VanishesAlongAbove.union`, `AlgebraicTopology.IsDetectedAlong.union`.
* `AlgebraicTopology.vanishesAlongAbove_and_isDetectedAlong_biUnion`: finite unions of members
  of a family stable under intersections.
-/

open CategoryTheory Limits Set

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {Y : Type u} [TopologicalSpace Y]

/-- The homology of a space along the empty set vanishes. -/
theorem homologyAlong.eq_zero_of_empty {A : Set Y} (hA : A = ∅) (i : ℕ)
    (α : homologyAlong R A i) : α = 0 := by
  subst hA
  have := relativeHomology.subsingleton_of_subset R (subset_univ (∅ᶜ : Set Y))
    (fun x _ => by simp) i
  exact Subsingleton.elim _ _

/-- **The union step.**  Let `A` and `B` be closed subsets of a space `Y` such that
`H_{i+1}(Y | A ∩ B; R) = 0`.  A class of `H_i(Y | A ∪ B; R)` whose restrictions to `A` and to `B`
vanish is zero. -/
theorem homologyAlong.eq_zero_of_restrict_union_eq_zero {A B : Set Y} (hA : IsClosed A)
    (hB : IsClosed B) (i : ℕ) (h0 : ∀ γ : homologyAlong R (A ∩ B) (i + 1), γ = 0)
    (α : homologyAlong R (A ∪ B) i)
    (hαA : (homologyAlong.restrict R (subset_union_left : A ⊆ A ∪ B) i).hom α = 0)
    (hαB : (homologyAlong.restrict R (subset_union_right : B ⊆ A ∪ B) i).hom α = 0) :
    α = 0 := by
  -- the two triples
  have h₁ : Aᶜ ⊆ (univ : Set Y) := subset_univ _
  have h₂ : (A ∪ B)ᶜ ⊆ Aᶜ := compl_subset_compl.2 subset_union_left
  have k₁ : (A ∩ B)ᶜ ⊆ (univ : Set Y) := subset_univ _
  have k₂ : Bᶜ ⊆ (A ∩ B)ᶜ := compl_subset_compl.2 inter_subset_right
  -- exactness of the first triple at `H_i(Y, Y ∖ (A ∪ B))`
  obtain ⟨β, hβ⟩ := (ShortComplex.moduleCat_exact_iff _).1
    ((tripleShortComplex_shortExact R (univ : Set Y) Aᶜ (A ∪ B)ᶜ h₁ h₂).homology_exact₂ i) α hαA
  -- excision
  have hexc : IsIso (relativeHomology.map R (ContinuousMap.id Y) h₂ k₂
      (fun x hx => compl_subset_compl.2 inter_subset_left hx)
      (fun x hx => compl_subset_compl.2 subset_union_right hx) i) := by
    refine relativeHomology.isIso_map_excision' R (Z := A \ B) (O := Bᶜ) k₂ h₂ ?_ ?_
      ?_ ?_ ?_ _ _ i
    · ext x
      simp only [mem_compl_iff, mem_sdiff, mem_inter_iff]
      tauto
    · ext x
      simp only [mem_compl_iff, mem_sdiff, mem_union]
      tauto
    · exact hB.isOpen_compl
    · rintro x ⟨hx, hxAB⟩
      have hxA : x ∈ A := hA.closure_subset_iff.2 sdiff_subset hx
      exact fun hxB => hxAB ⟨hxA, hxB⟩
    · exact inter_subset_left
  -- the image of `β` under excision dies in `H_i(Y, Y ∖ B)`
  set β' := (relativeHomology.map R (ContinuousMap.id Y) h₂ k₂
      (fun x hx => compl_subset_compl.2 inter_subset_left hx)
      (fun x hx => compl_subset_compl.2 subset_union_right hx) i).hom β with hβ'
  have hβ'0 : (HomologicalComplex.homologyMap
      (tripleShortComplex R (univ : Set Y) (A ∩ B)ᶜ Bᶜ k₁ k₂).f i).hom β' = 0 := by
    have e1 := relativeHomology.map_id_comp_map_id R h₂ k₂ (k₂.trans k₁)
      (fun x hx => compl_subset_compl.2 inter_subset_left hx)
      (fun x hx => compl_subset_compl.2 subset_union_right hx)
      (fun x hx => k₁ hx) (fun x hx => hx) (fun x hx => h₁ hx)
      (fun x hx => compl_subset_compl.2 subset_union_right hx) i
    have e2 := relativeHomology.map_id_comp_map_id R h₂ (h₂.trans h₁) (k₂.trans k₁)
      (fun x hx => h₁ hx) (fun x hx => hx) (fun x hx => hx)
      (fun x hx => compl_subset_compl.2 subset_union_right hx) (fun x hx => h₁ hx)
      (fun x hx => compl_subset_compl.2 subset_union_right hx) i
    have e3 : (relativeHomology.map R (ContinuousMap.id Y) k₂ (k₂.trans k₁)
        (fun x hx => k₁ hx) (fun x hx => hx) i).hom β' =
          (relativeHomology.map R (ContinuousMap.id Y) (h₂.trans h₁) (k₂.trans k₁)
            (fun x hx => hx) (fun x hx => compl_subset_compl.2 subset_union_right hx) i).hom
            ((relativeHomology.map R (ContinuousMap.id Y) h₂ (h₂.trans h₁)
              (fun x hx => h₁ hx) (fun x hx => hx) i).hom β) :=
      congrArg (fun f => f.hom β) (e1.trans e2.symm)
    refine e3.trans ?_
    have hβ2 : (relativeHomology.map R (ContinuousMap.id Y) h₂ (h₂.trans h₁)
        (fun x hx => h₁ hx) (fun x hx => hx) i).hom β = α := hβ
    rw [hβ2]
    exact hαB
  -- exactness of the second triple at `H_i(Y ∖ (A ∩ B), Y ∖ B)`
  obtain ⟨γ, hγ⟩ := (ShortComplex.moduleCat_exact_iff _).1
    ((tripleShortComplex_shortExact R (univ : Set Y) (A ∩ B)ᶜ Bᶜ k₁ k₂).homology_exact₁
      (i + 1) i rfl) β' hβ'0
  have hγ0 : γ = 0 := h0 γ
  have hβ'z : β' = 0 := by
    rw [← hγ, hγ0]
    exact map_zero _
  have hinj : Function.Injective (relativeHomology.map R (ContinuousMap.id Y) h₂ k₂
      (fun x hx => compl_subset_compl.2 inter_subset_left hx)
      (fun x hx => compl_subset_compl.2 subset_union_right hx) i).hom :=
    ((ModuleCat.mono_iff_injective _).1 inferInstance)
  have hβz : β = 0 := hinj (hβ'z.trans (map_zero _).symm)
  rw [← hβ, hβz]
  exact map_zero _

/-- Vanishing above degree `n` passes from closed sets `A`, `B` and `A ∩ B` to `A ∪ B`. -/
theorem VanishesAlongAbove.union {n : ℕ} {A B : Set Y} (hA : IsClosed A) (hB : IsClosed B)
    (h1 : VanishesAlongAbove R n A) (h2 : VanishesAlongAbove R n B)
    (h12 : VanishesAlongAbove R n (A ∩ B)) : VanishesAlongAbove R n (A ∪ B) := fun i hi α =>
  homologyAlong.eq_zero_of_restrict_union_eq_zero R hA hB i (h12 (i + 1) (Nat.lt_succ_of_le hi.le))
      α
    (h1 i hi _) (h2 i hi _)

/-- Detection by points in degree `n` passes from closed sets `A` and `B` to `A ∪ B` when the
homology along `A ∩ B` vanishes above degree `n`. -/
theorem IsDetectedAlong.union {n : ℕ} {A B : Set Y} (hA : IsClosed A) (hB : IsClosed B)
    (h1 : IsDetectedAlong R n A) (h2 : IsDetectedAlong R n B)
    (h12 : VanishesAlongAbove R n (A ∩ B)) : IsDetectedAlong R n (A ∪ B) := by
  intro α hα
  refine homologyAlong.eq_zero_of_restrict_union_eq_zero R hA hB n (h12 (n + 1)
      (Nat.lt_of_succ_le le_rfl)) α
    (h1 _ fun x hx => ?_) (h2 _ fun x hx => ?_)
  · rw [homologyAlong.restrict_restrict]
    exact hα x (Or.inl hx)
  · rw [homologyAlong.restrict_restrict]
    exact hα x (Or.inr hx)

/-- **Finite unions.**  Let `𝒦` be a family of closed subsets of `Y` which is stable under
intersections of two members and whose members have vanishing homology above degree `n` and
classes of degree `n` detected by points.  Then every finite union of members of `𝒦` has these
two properties. -/
theorem vanishesAlongAbove_and_isDetectedAlong_biUnion {n : ℕ} {𝒦 : Set (Set Y)}
    (hcl : ∀ K ∈ 𝒦, IsClosed K) (hint : ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ∩ K' ∈ 𝒦)
    (hK : ∀ K ∈ 𝒦, VanishesAlongAbove R n K ∧ IsDetectedAlong R n K)
    {ι : Type*} (t : Finset ι) (K : ι → Set Y) (hKt : ∀ j ∈ t, K j ∈ 𝒦) :
    VanishesAlongAbove R n (⋃ j ∈ t, K j) ∧ IsDetectedAlong R n (⋃ j ∈ t, K j) := by
  classical
  induction t using Finset.induction_on generalizing K with
  | empty =>
    have h : (⋃ j ∈ (∅ : Finset ι), K j) = ∅ := by simp
    exact ⟨fun i _ α => homologyAlong.eq_zero_of_empty R h i α,
      fun α _ => homologyAlong.eq_zero_of_empty R h n α⟩
  | insert a t _ ih =>
    rw [Finset.set_biUnion_insert]
    have hB := ih K (fun j hj => hKt j (Finset.mem_insert_of_mem hj))
    have hAB : K a ∩ ⋃ j ∈ t, K j = ⋃ j ∈ t, (K a ∩ K j) := by rw [inter_iUnion₂]
    have hI := ih (fun j => K a ∩ K j) (fun j hj =>
      hint _ (hKt a (Finset.mem_insert_self a t)) _ (hKt j (Finset.mem_insert_of_mem hj)))
    rw [← hAB] at hI
    have hca : IsClosed (K a) := hcl _ (hKt a (Finset.mem_insert_self a t))
    have hct : IsClosed (⋃ j ∈ t, K j) :=
      t.finite_toSet.isClosed_biUnion fun j hj => hcl _ (hKt j (Finset.mem_insert_of_mem hj))
    have hA := hK _ (hKt a (Finset.mem_insert_self a t))
    exact ⟨VanishesAlongAbove.union R hca hct hA.1 hB.1 hI.1,
      IsDetectedAlong.union R hca hct hA.2 hB.2 hI.1⟩

/-- **Compact sets.**  Suppose that every point of a Hausdorff space `Y` has a closed
neighbourhood `N` such that every compact subset of `N` has vanishing homology above degree `n`
and classes of degree `n` detected by points.  Then every compact subset of `Y` has these two
properties. -/
theorem vanishesAlongAbove_and_isDetectedAlong_of_isCompact [T2Space Y] {n : ℕ}
    (hloc : ∀ y : Y, ∃ N ∈ nhds y, IsClosed N ∧
      ∀ A ⊆ N, IsCompact A → VanishesAlongAbove R n A ∧ IsDetectedAlong R n A)
    {A : Set Y} (hA : IsCompact A) : VanishesAlongAbove R n A ∧ IsDetectedAlong R n A := by
  choose N hN hNcl hNP using hloc
  obtain ⟨t, -, ht⟩ := hA.elim_nhds_subcover N (fun y _ => hN y)
  have hAeq : A = ⋃ y ∈ t, (A ∩ N y) := by
    rw [← inter_iUnion₂]
    exact (inter_eq_left.2 ht).symm
  rw [hAeq]
  refine vanishesAlongAbove_and_isDetectedAlong_biUnion R
    (𝒦 := {K | IsCompact K ∧ ∃ y, K ⊆ N y}) (fun K hK => hK.1.isClosed) ?_ ?_ t _ ?_
  · rintro K ⟨hK, y, hy⟩ K' ⟨hK', -⟩
    exact ⟨hK.inter hK', y, inter_subset_left.trans hy⟩
  · rintro K ⟨hK, y, hy⟩
    exact hNP y K hy hK
  · intro y _
    exact ⟨hA.inter_right (hNcl y), y, inter_subset_right⟩

end AlgebraicTopology
