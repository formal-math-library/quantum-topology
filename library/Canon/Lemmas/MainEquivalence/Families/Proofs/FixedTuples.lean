import Canon.Lemmas.MainEquivalence.DegreeParts.TrivialActions
import Canon.Lemmas.MainEquivalence.Families.Proofs.ActedTuples

/-!
# Sheaves with an action at points that it fixes

A group acts on a sheaf on a prestack.  At points that an element of the group fixes it acts
trivially on the sheaf if it does so on the values of the sheaf.

## Main results

* `SatakeTheory.MainEquivalence.ActedObject.IsEquivariant.exists_map_move_eq`: isomorphic objects.
* `SatakeTheory.MainEquivalence.ActedSheaf.exists_map_move_eq`: sheaves.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.Operators DerivedGeometry LanglandsSpectral
  SatakeTheory.CoarseFunctor
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

namespace ActedObject

variable {C D H : Type*} [Category* C] [Category* D] [Group H] {P : H → C ⥤ C}
  {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} {c c' : ActedObject P hP} {θ : c.obj ⟶ c'.obj}

/-- **Maps that respect the actions** reflect triviality where they are isomorphisms. -/
theorem IsEquivariant.exists_map_move_eq (h : IsEquivariant c c' θ) {E : C ⥤ D} {σ : H}
    (hE : P σ ⋙ E = E) [IsIso (E.map θ)] (h' : ∃ e, E.map (c'.move σ).hom = eqToHom e) :
    ∃ e, E.map (c.move σ).hom = eqToHom e := by
  obtain ⟨e, he⟩ := h'
  refine ⟨(Functor.congr_obj hE c.obj).symm, ?_⟩
  have h₁ := Functor.congr_hom hE θ
  have h₂ := congrArg (fun f => E.map f) (h σ)
  simp only [Functor.comp_map, Functor.map_comp] at h₁ h₂
  rw [h₁, he] at h₂
  rw [← cancel_mono (eqToHom (Functor.congr_obj hE c.obj) ≫ E.map θ ≫
    eqToHom (Functor.congr_obj hE c'.obj).symm)]
  simpa using h₂

variable (c) in
/-- A faithful functor detects trivial actions. -/
theorem exists_map_move_eq_of_map {C' D' : Type*} [Category* C'] [Category* D'] {t : C ⥤ C'}
    {Q : H → C' ⥤ C'} {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)} (ht : ∀ σ, P σ ⋙ t = t ⋙ Q σ)
    {E : C' ⥤ D'} {F : C ⥤ D} {T : D ⥤ D'} [T.Faithful] (hF : F ⋙ T = t ⋙ E) {σ : H}
    (hσ : P σ ⋙ F = F) (h : ∃ e, E.map ((c.map t (hQ := hQ) ht).move σ).hom = eqToHom e) :
    ∃ e, F.map (c.move σ).hom = eqToHom e := by
  obtain ⟨(e : E.obj (t.obj c.obj) = E.obj ((Q σ).obj (t.obj c.obj))), he⟩ := h
  refine ⟨(Functor.congr_obj hσ c.obj).symm, T.map_injective ?_⟩
  have h₁ := Functor.congr_hom hF (c.move σ).hom
  simp only [Functor.comp_map] at h₁
  simp only [map, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.map_comp, eqToHom_map,
    comp_eqToHom_iff] at he
  simp [h₁, he, eqToHom_map]

end ActedObject

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k} {H : Type*} [Group H]
  {s : H → (Y ⟶ Y)} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)}

/-- **Sheaves whose values have a trivial action** at some points have one there. -/
theorem ActedSheaf.exists_map_move_eq {K : ActedSheaf hs} {M : ActedTuple hs}
    {i : (ActedSheaf.values K).obj ⟶ M.obj} [IsIso i] (hi : (ActedSheaf.values K).IsEquivariant M i)
    {t : Z ⟶ Y} {σ : H} (ht : t ≫ s σ = t)
    (h : ∃ r, (mapHo (pullValues t)).map (M.move σ).hom = eqToHom r) :
    ∃ r, (colourPullback t).map (K.move σ).hom = eqToHom r := by
  have : (sheafValues Z).Faithful := ⟨fun h =>
    (colourMap (isSymmetricMonoidalFunctor_toValues Z)).map_injective (Subtype.ext h)⟩
  exact ActedObject.exists_map_move_eq_of_map K _ (sheafValues_pull t) (colourPullback_of_comp ht)
    (hi.exists_map_move_eq ((pullValues_comp rfl).trans
      (congrArg (fun f => mapHo (pullValues f)) ht)) h)

end SatakeTheory.MainEquivalence

end
