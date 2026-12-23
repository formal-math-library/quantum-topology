import Canon.Other.Proofs.HigherCategory.Quasicategory.Basic

/-!
# Cocones and a change of the indexing simplicial set

An isomorphism of indexing simplicial sets identifies the spaces of cocones, and with them the
colimit cocones.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace SSet

variable {K K' X : SSet.{u}}

/-- Colimit cocones are known by their cone points and maps. -/
theorem isColimitCocone_congr {F F' : K ⟶ X} (h : F = F') {η : (coconeSpace_o F) _⦋0⦌}
    {η' : (coconeSpace_o F') _⦋0⦌} (ha : η.apex = η'.apex) (hh : η.hom = η'.hom) :
    IsColimitCocone_o η ↔ IsColimitCocone_o η' := by
  subst h
  rw [show η = η' from CoconeSimplex.ext ha hh]

/-- An isomorphism carries initial vertices to initial vertices. -/
theorem isInitialVertex_map_iff {Y Z : SSet.{u}} (i : Y ≅ Z) (y : Y _⦋0⦌) :
    IsInitialVertex_o (i.hom.app _ y) ↔ IsInitialVertex_o y := by
  constructor
  · intro h m φ hφ
    obtain ⟨σ, hσ⟩ := h m (φ ≫ i.hom) (congrArg (i.hom.app _) hφ)
    exact ⟨σ ≫ i.inv, by rw [← Category.assoc, hσ, Category.assoc, i.hom_inv_id, Category.comp_id]⟩
  · intro h m φ hφ
    obtain ⟨σ, hσ⟩ := h m (φ ≫ i.inv) ((congrArg (i.inv.app _) hφ).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app i.hom_inv_id _) y))
    exact ⟨σ ≫ i.hom, by rw [← Category.assoc, hσ, Category.assoc, i.inv_hom_id, Category.comp_id]⟩

namespace coconeSpace_o

/-- A cocone restricted along a map of indexing simplicial sets. -/
noncomputable def reindexSimplex (f : K' ⟶ K) {F : K ⟶ X} {m : SimplexCategoryᵒᵖ}
    (s : CoconeSimplex F m) : CoconeSimplex (f ≫ F) m where
  apex := s.apex
  hom := (f ▷ stdSimplex.obj m.unop) ▷ Δ[1] ≫ s.hom
  hom_zero := by rw [ι₀_comp_assoc, s.hom_zero, whiskerRight_fst_assoc]
  hom_one := by rw [ι₁_comp_assoc, s.hom_one, whiskerRight_snd_assoc]

/-- Restriction of cocones along a map of indexing simplicial sets. -/
noncomputable def reindex (f : K' ⟶ K) (F : K ⟶ X) : coconeSpace_o F ⟶ coconeSpace_o (f ≫ F) where
  app _ := ↾fun s ↦ reindexSimplex f s
  naturality _ _ a := ConcreteCategory.hom_ext _ _ fun s ↦ CoconeSimplex.ext rfl (by
    show (f ▷ _) ▷ Δ[1] ≫ (K ◁ stdSimplex.map a.unop) ▷ Δ[1] ≫ s.hom =
      (K' ◁ stdSimplex.map a.unop) ▷ Δ[1] ≫ (f ▷ _) ▷ Δ[1] ≫ s.hom
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whisker_exchange])

variable (e : K' ≅ K) (F : K ⟶ X)

/-- Restriction along an isomorphism is bijective. -/
theorem isIso_reindex : IsIso (reindex e.hom F) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rw [isIso_iff_bijective]
  refine ⟨fun s t h ↦ ?_, fun s ↦ ?_⟩
  · replace h : reindexSimplex e.hom s = reindexSimplex e.hom t := h
    have ha : s.apex = t.apex :=
      congrArg (fun u : CoconeSimplex (e.hom ≫ F) m ↦ u.apex) h
    have hh : (e.hom ▷ _) ▷ Δ[1] ≫ s.hom = (e.hom ▷ _) ▷ Δ[1] ≫ t.hom :=
      congrArg (fun u : CoconeSimplex (e.hom ≫ F) m ↦ u.hom) h
    exact CoconeSimplex.ext ha ((cancel_epi _).1 hh)
  · refine ⟨⟨s.apex, (e.inv ▷ _) ▷ Δ[1] ≫ s.hom, ?_, ?_⟩, CoconeSimplex.ext rfl ?_⟩
    · rw [ι₀_comp_assoc, s.hom_zero, whiskerRight_fst_assoc, e.inv_hom_id_assoc]
    · rw [ι₁_comp_assoc, s.hom_one, whiskerRight_snd_assoc]
    · show (e.hom ▷ _) ▷ Δ[1] ≫ (e.inv ▷ _) ▷ Δ[1] ≫ s.hom = s.hom
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight, e.hom_inv_id, id_whiskerRight,
        id_whiskerRight, Category.id_comp]

/-- A cocone is a colimit cocone exactly when its restriction along an isomorphism is one. -/
theorem isColimitCocone_reindex (η : (coconeSpace_o F) _⦋0⦌) :
    IsColimitCocone_o ((reindex e.hom F).app _ η) ↔ IsColimitCocone_o η :=
  have := isIso_reindex e F
  isInitialVertex_map_iff (asIso (reindex e.hom F)) η

/-- Every cocone under a restricted diagram is a restriction. -/
theorem exists_reindex (η : (coconeSpace_o (e.hom ≫ F)) _⦋0⦌) :
    ∃ θ : (coconeSpace_o F) _⦋0⦌, (reindex e.hom F).app _ θ = η := by
  have := isIso_reindex e F
  exact ⟨(inv (reindex e.hom F)).app _ η,
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id (reindex e.hom F)) _) η⟩

end coconeSpace_o

end SSet
