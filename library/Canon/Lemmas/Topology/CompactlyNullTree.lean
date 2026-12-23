import Canon.Lemmas.Topology.CompactlyNull

/-!
# Compactly null unions along a tree

An open family whose nerve is a tree, with compactly null members and compactly null edges, has
compactly null union. A product of a compactly null space with a contractible one is compactly
null.

* `IsCompactlyNull.iUnion_of_tree`: the union along a tree.
* `IsCompactlyNull.univ_prod`: the product with a contractible space.
-/

open Set

namespace IsCompactlyNull

universe u v w

variable {X : Type u} [TopologicalSpace X]

/-- A product of a compactly null space and a contractible space is compactly null. -/
theorem univ_prod {C : Type v} [TopologicalSpace C] [ContractibleSpace C]
    (h : IsCompactlyNull (univ : Set X)) : IsCompactlyNull (univ : Set (X × C)) := by
  obtain ⟨x₀, -⟩ := h.1
  obtain ⟨c₀, hc⟩ := id_nullhomotopic C
  refine ⟨⟨(x₀, c₀), trivial⟩, fun K _ _ _ f => ?_⟩
  let f₁ : C(K, (univ : Set X)) := ⟨fun k => ⟨(f k).1.1, trivial⟩, by fun_prop⟩
  let f₂ : C(K, C) := ⟨fun k => (f k).1.2, by fun_prop⟩
  obtain ⟨a, ha⟩ := h.2 K f₁
  let m : C(↥(univ : Set X) × C, ↥(univ : Set (X × C))) :=
    ⟨fun z => ⟨(z.1.1, z.2), trivial⟩, by fun_prop⟩
  refine ⟨⟨(a.1, c₀), trivial⟩, ?_⟩
  have hf : f = m.comp (f₁.prodMk f₂) := rfl
  rw [hf]
  exact (ContinuousMap.Homotopic.refl m).comp
    (ha.prodMk ((hc.comp (ContinuousMap.Homotopic.refl f₂)).trans
      (ContinuousMap.Homotopic.refl (ContinuousMap.const K c₀))))

variable {ι : Type w} {V : ι → Set X} {rank : ι → ℕ} {parent : ι → ι} {root : ι}

/-- The union of a finite part of a tree that contains the root and parents is compactly null. -/
private theorem biUnion_of_tree (hopen : ∀ i, IsOpen (V i)) (hnull : ∀ i, IsCompactlyNull (V i))
    (hlt : ∀ i, i ≠ root → rank (parent i) < rank i)
    (hinter : ∀ i, i ≠ root → IsCompactlyNull (V i ∩ V (parent i)))
    (hadj : ∀ i j, i ≠ j → rank j ≤ rank i → (V i ∩ V j).Nonempty → i ≠ root ∧ j = parent i)
    (F : Finset ι) (hroot : root ∈ F) (hF : ∀ i ∈ F, i ≠ root → parent i ∈ F) :
    IsCompactlyNull (⋃ i ∈ F, V i) := by
  classical
  induction F using Finset.strongInduction with
  | _ F ih =>
    by_cases h : ∀ i ∈ F, i = root
    · convert hnull root using 1
      refine subset_antisymm (iUnion₂_subset fun i hi => by rw [h i hi]) ?_
      exact subset_biUnion_of_mem (u := V) hroot
    push Not at h
    obtain ⟨i, hi, hmax⟩ := (F.filter (· ≠ root)).exists_max_image rank (by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, Finset.mem_filter.2 hj⟩)
    rw [Finset.mem_filter] at hi
    have hrootF : root ∈ F.erase i := Finset.mem_erase.2 ⟨Ne.symm hi.2, hroot⟩
    have hpar : parent i ∈ F.erase i :=
      Finset.mem_erase.2 ⟨fun he => (hlt i hi.2).ne (congrArg rank he), hF i hi.1 hi.2⟩
    have hih := ih _ (Finset.erase_ssubset hi.1) hrootF fun j hj hjr => by
      have hj' := Finset.mem_erase.1 hj
      refine Finset.mem_erase.2 ⟨fun he => ?_, hF j hj'.2 hjr⟩
      have h1 := hlt j hjr
      rw [he] at h1
      exact (hmax j (Finset.mem_filter.2 ⟨hj'.2, hjr⟩)).not_gt h1
    have hint : (⋃ j ∈ F.erase i, V j) ∩ V i = V i ∩ V (parent i) := by
      refine subset_antisymm ?_ fun x hx => ⟨mem_biUnion hpar hx.2, hx.1⟩
      rintro x ⟨hx, hxi⟩
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
      have hj' := Finset.mem_erase.1 hj
      by_cases hjr : j = root
      · subst hjr
        rcases le_total (rank j) (rank i) with hle | hle
        · rw [(hadj i j (Ne.symm hj'.1) hle ⟨x, hxi, hxj⟩).2] at hxj
          exact ⟨hxi, hxj⟩
        · exact absurd rfl (hadj j i hj'.1 hle ⟨x, hxj, hxi⟩).1
      · rw [(hadj i j (Ne.symm hj'.1) (hmax j (Finset.mem_filter.2 ⟨hj'.2, hjr⟩))
          ⟨x, hxi, hxj⟩).2] at hxj
        exact ⟨hxi, hxj⟩
    have hset : (⋃ j ∈ F, V j) = (⋃ j ∈ F.erase i, V j) ∪ V i := by
      conv_lhs => rw [← Finset.insert_erase hi.1]
      rw [Finset.set_biUnion_insert, union_comm]
    rw [hset]
    exact hih.union (isOpen_biUnion fun j _ => hopen j) (hopen i) (hnull i)
      (hint.symm ▸ hinter i hi.2)

/-- **Union along a tree**: let every member other than the root have a parent of smaller rank,
which is the only member of no larger rank that meets it. If the members and their intersections
with the parents are compactly null, so is the union. -/
theorem iUnion_of_tree (hopen : ∀ i, IsOpen (V i)) (hnull : ∀ i, IsCompactlyNull (V i))
    (hlt : ∀ i, i ≠ root → rank (parent i) < rank i)
    (hinter : ∀ i, i ≠ root → IsCompactlyNull (V i ∩ V (parent i)))
    (hadj : ∀ i j, i ≠ j → rank j ≤ rank i → (V i ∩ V j).Nonempty → i ≠ root ∧ j = parent i) :
    IsCompactlyNull (⋃ i, V i) := by
  classical
  have hclosed : ∀ i, ∃ F : Finset ι, i ∈ F ∧ root ∈ F ∧
      ∀ j ∈ F, j ≠ root → parent j ∈ F := by
    intro i
    induction hn : rank i using Nat.strong_induction_on generalizing i with
    | _ n ih =>
      by_cases hi : i = root
      · exact ⟨{root}, by simp [hi]⟩
      obtain ⟨F, h1, h2, h3⟩ := ih _ (hn ▸ hlt i hi) (parent i) rfl
      refine ⟨insert i F, by simp, Finset.mem_insert_of_mem h2, fun j hj hjr => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact Finset.mem_insert_of_mem h1
      · exact Finset.mem_insert_of_mem (h3 j hj hjr)
  choose G hG hGroot hGpar using hclosed
  refine ⟨(hnull root).1.mono (subset_iUnion V root), fun K _ _ _ f => ?_⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun i => f ⁻¹' (Subtype.val ⁻¹' V i))
    (fun i => ((hopen i).preimage continuous_subtype_val).preimage f.continuous)
    fun k _ => by simpa using mem_iUnion.1 (f k).2
  let F := insert root (s.biUnion G)
  have hF : ∀ k, (f k : X) ∈ ⋃ i ∈ F, V i := fun k => by
    obtain ⟨i, hi, hk⟩ := mem_iUnion₂.1 (hs (mem_univ k))
    exact mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, hi, hG i⟩)) hk
  have hnullF := biUnion_of_tree hopen hnull hlt hinter hadj F (Finset.mem_insert_self ..) <| by
    intro i hi hir
    obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.1 ((Finset.mem_insert.1 hi).resolve_left hir)
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨j, hj, hGpar j i hij hir⟩)
  let g : C(K, ↥(⋃ i ∈ F, V i)) := ⟨fun k => ⟨f k, hF k⟩, by fun_prop⟩
  exact (hnullF.2 K g).comp_right
    ⟨fun y => (⟨(y : X), mem_iUnion₂.1 y.2 |>.elim fun i h => mem_iUnion.2 ⟨i, h.2⟩⟩ : ⋃ i, V i),
      by fun_prop⟩

end IsCompactlyNull
