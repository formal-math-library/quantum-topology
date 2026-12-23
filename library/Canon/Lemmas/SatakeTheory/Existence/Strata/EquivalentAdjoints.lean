import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Adjoints of functors that agree up to equivalences

Let a functor agree, up to equivalences of its source and its target, with one that has a fully
faithful left or right adjoint.  Then it has one too.

## Main results

* `SatakeTheory.exists_leftAdjoint_of_equivalences`
* `SatakeTheory.exists_rightAdjoint_of_equivalences`
-/

open CategoryTheory

namespace SatakeTheory

variable {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D']
  {V : C ⥤ C'} {G : D ⥤ D'} {T : C ⥤ D} {K : C' ⥤ D'}

/-- The functor is determined by the other one. -/
theorem nonempty_iso_of_equivalence (hG : G.IsEquivalence) (e : T ⋙ G ≅ V ⋙ K) :
    Nonempty (V ⋙ K ⋙ G.inv ≅ T) :=
  ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft T G.asEquivalence.unitIso.symm ≪≫
      T.rightUnitor⟩

/-- **Left adjoints.** -/
theorem exists_leftAdjoint_of_equivalences (hV : V.IsEquivalence) (hG : G.IsEquivalence)
    (e : T ⋙ G ≅ V ⋙ K) {L₀ : D' ⥤ C'} (adj₀ : L₀ ⊣ K) (hu : IsIso adj₀.unit) :
    ∃ (L : D ⥤ C) (adj : L ⊣ T), IsIso adj.unit ∧
      ∀ B, Nonempty (V.obj (L.obj B) ≅ L₀.obj (G.obj B)) := by
  obtain ⟨i⟩ := nonempty_iso_of_equivalence hG e
  have h := adj₀.fullyFaithfulLOfIsIsoUnit
  have := h.full
  have := h.faithful
  exact ⟨_, ((G.asEquivalence.toAdjunction.comp adj₀).comp
    V.asEquivalence.symm.toAdjunction).ofNatIsoRight i, inferInstance, fun B =>
      ⟨V.asEquivalence.counitIso.app (L₀.obj (G.obj B))⟩⟩

/-- **Right adjoints.** -/
theorem exists_rightAdjoint_of_equivalences (hV : V.IsEquivalence) (hG : G.IsEquivalence)
    (e : T ⋙ G ≅ V ⋙ K) {R₀ : D' ⥤ C'} (adj₀ : K ⊣ R₀) (hc : IsIso adj₀.counit) :
    ∃ (R : D ⥤ C) (adj : T ⊣ R), IsIso adj.counit := by
  obtain ⟨i⟩ := nonempty_iso_of_equivalence hG e
  have h := adj₀.fullyFaithfulROfIsIsoCounit
  have := h.full
  have := h.faithful
  exact ⟨_, (V.asEquivalence.toAdjunction.comp (adj₀.comp
    G.asEquivalence.symm.toAdjunction)).ofNatIsoLeft i, inferInstance⟩

end SatakeTheory
