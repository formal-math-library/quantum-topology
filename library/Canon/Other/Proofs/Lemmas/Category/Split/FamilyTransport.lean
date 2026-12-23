import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple

/-!
# Transport of splitting families

A family isomorphic to a splitting family splits, and a fully faithful linear functor reflects
splitting families.

## Main statements

* `Canon.isSplittingFamily_of_iso`
* `Canon.IsSplittingFamily.of_fullyFaithful`
-/

open CategoryTheory Limits

namespace Canon

variable {k C : Type*} [Field k] [Category C] [Preadditive C] [Linear k C] {ι : Type*}

/-- A family isomorphic to a splitting family splits. -/
theorem isSplittingFamily_of_iso {s t : ι → C} (h : IsSplittingFamily k s) (e : ∀ i, s i ≅ t i) :
    IsSplittingFamily k t where
  eq_zero i j hij f := by
    have := h.eq_zero i j hij ((e i).hom ≫ f ≫ (e j).inv)
    rw [← cancel_epi (e i).hom, ← cancel_mono (e j).inv]
    simpa using this
  exists_smul i f := by
    obtain ⟨c, hc⟩ := h.exists_smul i ((e i).hom ≫ f ≫ (e i).inv)
    refine ⟨c, ?_⟩
    rw [← cancel_epi (e i).hom, ← cancel_mono (e i).inv, Category.assoc, hc]
    simp
  id_ne_zero i h0 := h.id_ne_zero i (by
    rw [← (e i).hom_inv_id, ← Category.id_comp (e i).inv, h0, zero_comp, comp_zero])
  id_mem_span X := Submodule.span_le.2 (by
    rintro _ ⟨i, u, v, rfl⟩
    exact Submodule.subset_span ⟨i, u ≫ (e i).hom, (e i).inv ≫ v, by simp⟩) (h.id_mem_span X)

/-- A fully faithful linear functor reflects splitting families. -/
theorem IsSplittingFamily.of_fullyFaithful {B : Type*} [Category B] [Preadditive B] [Linear k B]
    (F : B ⥤ C) [F.Additive] [F.Linear k] [F.Full] [F.Faithful] {s : ι → B}
    (h : IsSplittingFamily k fun i => F.obj (s i)) : IsSplittingFamily k s where
  eq_zero i j hij f := F.map_injective (by rw [h.eq_zero i j hij (F.map f), F.map_zero])
  exists_smul i f := by
    obtain ⟨c, hc⟩ := h.exists_smul i (F.map f)
    exact ⟨c, F.map_injective (by rw [hc, F.map_smul, F.map_id])⟩
  id_ne_zero i h0 := h.id_ne_zero i (by rw [← F.map_id, h0, F.map_zero])
  id_mem_span X := by
    have hle : Submodule.span k {f | ∃ i, ∃ u : F.obj X ⟶ F.obj (s i),
          ∃ v : F.obj (s i) ⟶ F.obj X, u ≫ v = f} ≤
        (Submodule.span k {f | ∃ i, ∃ u : X ⟶ s i, ∃ v : s i ⟶ X, u ≫ v = f}).map
          (F.mapLinearMap k) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, u, v, rfl⟩
      obtain ⟨u, rfl⟩ := F.map_surjective u
      obtain ⟨v, rfl⟩ := F.map_surjective v
      exact ⟨u ≫ v, Submodule.subset_span ⟨i, u, v, rfl⟩, F.map_comp u v⟩
    obtain ⟨g, hg, hgX⟩ := hle (h.id_mem_span (F.obj X))
    rwa [← F.map_injective (show F.map g = F.map (𝟙 X) by rw [F.map_id]; exact hgX)]

end Canon
