import Canon.Lemmas.TensorCat.Functor

/-!
# Monoidally isomorphic functors

Two monoidal functors are monoidally isomorphic when there is a monoidal natural isomorphism between
them: `CategoryTheory.Functor.MonoidallyIso F G`. This relation is an equivalence relation,
compatible with composition.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Functor

variable {B C D E : Type*} [Category* B] [MonoidalCategory B] [Category* C] [MonoidalCategory C]
  [Category* D] [MonoidalCategory D] [Category* E] [MonoidalCategory E]

/-- There is a monoidal natural isomorphism between two monoidal functors. -/
def MonoidallyIso (F G : C ⥤ D) [F.LaxMonoidal] [G.LaxMonoidal] : Prop :=
  ∃ i : F ≅ G, NatTrans.IsMonoidal i.hom

namespace MonoidallyIso

variable {F G H : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] [H.LaxMonoidal]

theorem refl (F : C ⥤ D) [F.LaxMonoidal] : MonoidallyIso F F :=
  ⟨Iso.refl F, inferInstanceAs (NatTrans.IsMonoidal (𝟙 F))⟩

theorem symm (h : MonoidallyIso F G) : MonoidallyIso G F := by
  obtain ⟨i, _⟩ := h
  exact ⟨i.symm, inferInstanceAs (NatTrans.IsMonoidal i.inv)⟩

theorem trans (h : MonoidallyIso F G) (h' : MonoidallyIso G H) : MonoidallyIso F H := by
  obtain ⟨i, _⟩ := h
  obtain ⟨j, _⟩ := h'
  exact ⟨i ≪≫ j, inferInstanceAs (NatTrans.IsMonoidal (i.hom ≫ j.hom))⟩

theorem comp_left (K : B ⥤ C) [K.LaxMonoidal] (h : MonoidallyIso F G) :
    MonoidallyIso (K ⋙ F) (K ⋙ G) := by
  obtain ⟨i, _⟩ := h
  exact ⟨isoWhiskerLeft K i, inferInstanceAs (NatTrans.IsMonoidal (whiskerLeft K i.hom))⟩

theorem comp_right (h : MonoidallyIso F G) (K : D ⥤ E) [K.LaxMonoidal] :
    MonoidallyIso (F ⋙ K) (G ⋙ K) := by
  obtain ⟨i, _⟩ := h
  exact ⟨isoWhiskerRight i K, inferInstanceAs (NatTrans.IsMonoidal (whiskerRight i.hom K))⟩

theorem assoc (K : B ⥤ C) [K.LaxMonoidal] (F : C ⥤ D) [F.LaxMonoidal] (L : D ⥤ E) [L.LaxMonoidal] :
    MonoidallyIso ((K ⋙ F) ⋙ L) (K ⋙ F ⋙ L) :=
  ⟨associator K F L, inferInstance⟩

theorem id_comp (F : C ⥤ D) [F.LaxMonoidal] : MonoidallyIso (𝟭 C ⋙ F) F :=
  ⟨F.leftUnitor, inferInstance⟩

theorem comp_id (F : C ⥤ D) [F.LaxMonoidal] : MonoidallyIso (F ⋙ 𝟭 D) F :=
  ⟨F.rightUnitor, inferInstance⟩

theorem unit (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal] :
    MonoidallyIso (e.functor ⋙ e.inverse) (𝟭 C) := by
  have h : NatTrans.IsMonoidal e.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.unit)
  exact ⟨e.unitIso.symm, inferInstanceAs (NatTrans.IsMonoidal e.unitIso.inv)⟩

theorem counit (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal] :
    MonoidallyIso (e.inverse ⋙ e.functor) (𝟭 D) :=
  ⟨e.counitIso, inferInstanceAs (NatTrans.IsMonoidal e.counit)⟩

/-- A fully faithful monoidal functor reflects monoidal isomorphism. -/
theorem of_comp_right (K : D ⥤ E) [K.Monoidal] [K.Full] [K.Faithful]
    (h : MonoidallyIso (F ⋙ K) (G ⋙ K)) : MonoidallyIso F G := by
  obtain ⟨i, hi⟩ := h
  refine ⟨NatIso.ofComponents (fun X => K.preimageIso (i.app X)) fun f => K.map_injective ?_, ?_⟩
  · simpa using i.hom.naturality f
  · constructor
    · refine K.map_injective ?_
      have h := hi.unit
      rw [LaxMonoidal.comp_ε, LaxMonoidal.comp_ε, Category.assoc, cancel_epi] at h
      simpa using h
    · intro X Y
      refine K.map_injective ?_
      have h := hi.tensor X Y
      rw [LaxMonoidal.comp_μ, LaxMonoidal.comp_μ, Category.assoc] at h
      have h' : (i.hom.app X ⊗ₘ i.hom.app Y) ≫ LaxMonoidal.μ K (G.obj X) (G.obj Y) =
          LaxMonoidal.μ K (F.obj X) (F.obj Y) ≫
            K.map (K.preimage (i.hom.app X) ⊗ₘ K.preimage (i.hom.app Y)) := by
        rw [← LaxMonoidal.μ_natural, K.map_preimage, K.map_preimage]
      rw [reassoc_of% h', cancel_epi] at h
      simpa using h

end MonoidallyIso

end CategoryTheory.Functor
