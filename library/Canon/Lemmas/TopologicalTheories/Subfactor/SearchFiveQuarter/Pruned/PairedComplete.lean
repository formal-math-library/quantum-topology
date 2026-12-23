import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Pruned.OrbitComplete

/-!
# The pruned children at a new odd depth are complete

Under filters that pass part of a depth only if the closed filters of the search pass it, every
child at a new odd depth is found by the pruned enumeration: its rows pass by themselves, its
first parts pass the test, and they may still balance the paths round the square.

## Main results

* `FarTopology.Subf.mem_fastPaired`: the children are among the pruned ones.
-/

open SmallIndexSubfactors SmallIndexSubfactors.Enumeration

namespace FarTopology.Subf

/-- A product of filtered lists is the filtered product. -/
theorem filter_product_filter {α β : Type*} (f : α → Bool) (g : β → Bool) (A : List α)
    (B : List β) : A.filter f ×ˢ B.filter g = (A ×ˢ B).filter fun x => f x.1 && g x.2 := by
  induction A with
  | nil => rfl
  | cons a A ih => cases h : f a <;> simp [h, ih, List.filter_map, Function.comp_def]

variable {k p q : ℕ} {F : StateFilters} {s c : List LevelUnits}

/-- **The children at a new odd depth are among the pruned ones.** -/
theorem mem_fastPaired (hs : s.length % 2 = 0)
    (hF : ∀ u, F.paired s u = true → (closedFilters p q).paired s u = true)
    (hW : ∀ c, F.whole c = true → wholeAssocTest c = true)
    (h : c ∈ children k F s) : c ∈ fastPaired k p q s := by
  simp only [children, if_pos hs, List.mem_filter, List.mem_map] at h
  obtain ⟨⟨u, hu, rfl⟩, hw⟩ := h
  have hassoc := hW _ hw
  simp only [fastPaired, reducedSearchFilters_eq, List.mem_filter, List.mem_map]
  refine ⟨⟨u, ?_, rfl⟩, Bool.and_eq_true_iff.2 ⟨hassoc, rfl⟩⟩
  rw [pairedChildren] at hu
  simp only [closedFilters, Bool.and_eq_true, List.all_eq_true, List.mem_sublists] at hF
  simp only [soloRows, grownRows_eq, primitiveNorm_eq, filter_product_filter, List.filter_filter]
  refine mem_backMultisets
    (mem_multisets_filter _ (mem_multisets_of_sublist List.filter_sublist hu) fun x hxu => ?_)
    (fun v hv hne => ?_) fun rem v d he hd => mayBalance_of_prefix hd ?_
  · have ht := (List.mem_filter.1
      ((mem_cands_of_mem_multisets hu hxu).resolve_left List.not_mem_nil)).2
    simp only [pairedTest, Bool.and_eq_true, List.map_cons, List.map_nil] at ht ⊢
    obtain ⟨h1, h2, h3⟩ := ht
    obtain ⟨h5, h6⟩ := (hF _ h3).2 x List.mem_cons_self
    exact ⟨⟨h1, h2, (hF _ h3).1 _ (List.Sublist.refl _)⟩, ⟨h1, h5⟩, h2, h6⟩
  · have hu0 : u ≠ [] := fun h0 => hne (List.prefix_nil.1 (h0 ▸ hv))
    have ht := stages_of_mem_multisets hu (List.suffix_refl u)
      (List.length_pos_iff.2 hu0)
    simp only [pairedTest, Bool.and_eq_true] at ht ⊢
    exact ⟨columnsWithin_of_sublist (hv.sublist.map _) ht.1,
      columnsWithin_of_sublist (hv.sublist.map _) ht.2.1, (hF _ ht.2.2).1 _ hv.sublist⟩
  · rw [← he]
    exact pathCount_eq_of_wholeAssocTest hs hassoc

end FarTopology.Subf
