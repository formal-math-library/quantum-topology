import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple

/-!
# Transport of splitting families along bijections and isomorphisms
-/

open CategoryTheory Limits

namespace Canon.IsSplittingFamily

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  {ι ι' : Type*} {s : ι → C} {t : ι' → C}

/-- A family indexed along a bijection and isomorphic to a splitting family splits. -/
theorem of_equiv_iso (h : IsSplittingFamily k s) (σ : ι' ≃ ι) (e : ∀ j, s (σ j) ≅ t j) :
    IsSplittingFamily k t where
  eq_zero i j hij f := by
    have := h.eq_zero _ _ (σ.injective.ne hij) ((e i).hom ≫ f ≫ (e j).inv)
    rw [← cancel_epi (e i).hom, ← cancel_mono (e j).inv]
    simpa using this
  exists_smul i f := by
    obtain ⟨c, hc⟩ := h.exists_smul _ ((e i).hom ≫ f ≫ (e i).inv)
    refine ⟨c, ?_⟩
    rw [← cancel_epi (e i).hom, ← cancel_mono (e i).inv, Category.assoc, hc]
    simp
  id_ne_zero i h0 := h.id_ne_zero (σ i) (by
    rw [← (e i).hom_inv_id, ← Category.id_comp (e i).inv, h0, zero_comp, comp_zero])
  id_mem_span X := Submodule.span_le.2 (by
    rintro _ ⟨i, u, v, rfl⟩
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact Submodule.subset_span ⟨j, u ≫ (e j).hom, (e j).inv ≫ v, by simp⟩) (h.id_mem_span X)

end Canon.IsSplittingFamily
