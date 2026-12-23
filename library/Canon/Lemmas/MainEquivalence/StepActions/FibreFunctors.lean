import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.LabelledActions

/-!
# Functors to the objects over one object

Functors to the objects over one object of the base factor through each equivalence to these
objects, uniquely up to isomorphism.

## Main results

* `SatakeTheory.IsFibreEquivalence.exists_comp_iso`: they factor.
* `SatakeTheory.IsFibreEquivalence.exists_iso_of_comp`: the factorisations are isomorphic.
* `SatakeTheory.IsFibreEquivalence.comp_equivalence`: equivalences after equivalences.
-/

open CategoryTheory

namespace SatakeTheory.IsFibreEquivalence

variable {𝒦 ℰ 𝒴 𝒮 : Type*} [Category* 𝒦] [Category* ℰ] [Category* 𝒴] [Category* 𝒮] {P : 𝒴 ⥤ 𝒮}
  {X : 𝒮} {Λ : ℰ ⥤ 𝒴} (h : IsFibreEquivalence P X Λ)

include h

/-- Functors to the objects over one object factor through each equivalence to these objects. -/
theorem exists_comp_iso {N : 𝒦 ⥤ 𝒴} (hN : ∀ {a b} (f : a ⟶ b), P.IsHomLift (𝟙 X) (N.map f)) :
    ∃ (S : 𝒦 ⥤ ℰ) (e : N ≅ S ⋙ Λ), ∀ a, P.IsHomLift (𝟙 X) (e.hom.app a) := by
  choose S e he using fun a => h.exists_iso (v := N.obj a)
    (@IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _ (hN (𝟙 a)))
  have he' (a) : P.IsHomLift (𝟙 X) (e a).inv := @IsHomLift.lift_id_inv _ _ _ _ P _ _ _ (e a) (he a)
  have hf {a b} (f : a ⟶ b) : P.IsHomLift (𝟙 X) ((e a).hom ≫ N.map f ≫ (e b).inv) := by
    have := he a
    have := hN f
    have := he' b
    infer_instance
  choose m hm hm' using fun a b (f : a ⟶ b) => h.existsUnique (hf f)
  let F : 𝒦 ⥤ ℰ := {
    obj := S
    map f := m _ _ f
    map_id a := (hm' a a (𝟙 a) (𝟙 _) (by simp)).symm
    map_comp f g := (hm' _ _ (f ≫ g) _ (by simp [hm])).symm }
  exact ⟨F, NatIso.ofComponents (fun a => (e a).symm) fun {a b} f =>
    (Iso.eq_inv_comp (e a)).2 (hm a b f).symm, he'⟩

/-- Functors are isomorphic if their objects over `X` are. -/
theorem exists_iso_of_comp {S S' : 𝒦 ⥤ ℰ} (e : S ⋙ Λ ≅ S' ⋙ Λ)
    (he : ∀ a, P.IsHomLift (𝟙 X) (e.hom.app a)) :
    ∃ γ : S ≅ S', ∀ a, Λ.map (γ.hom.app a) = e.hom.app a := by
  obtain ⟨γ, hγ⟩ := h.exists_iso_of_isStronglyCocartesian (f := 𝟙 X) (ω := 𝟙 (S ⋙ Λ)) (χ := e.hom)
    (fun a => by
      have h₁ : P.IsHomLift (𝟙 X) ((𝟙 (S ⋙ Λ) :).app a) := IsHomLift.id
        (@IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _ (he a))
      exact .of_isIso P (𝟙 X) _) fun a => by
      have h₁ := he a
      exact .of_isIso P (𝟙 X) _
  exact ⟨γ, fun a => (Category.id_comp _).symm.trans (hγ a)⟩

/-- Composites with equivalences are equivalences to the objects over one object. -/
theorem comp_equivalence {E : 𝒦 ⥤ ℰ} (_ : E.IsEquivalence) : IsFibreEquivalence P X (E ⋙ Λ) where
  isHomLift_map f := h.isHomLift_map (E.map f)
  existsUnique hφ := by
    obtain ⟨f, hf, hf'⟩ := h.existsUnique hφ
    exact ⟨E.preimage f, (congrArg Λ.map (E.map_preimage f)).trans hf, fun g hg =>
      E.map_injective ((hf' _ hg).trans (E.map_preimage f).symm)⟩
  exists_iso hv := by
    obtain ⟨a, e, he⟩ := h.exists_iso hv
    have := h.isHomLift_map (E.objObjPreimageIso a).hom
    exact ⟨_, Λ.mapIso (E.objObjPreimageIso a) ≪≫ e, by
      rw [Iso.trans_hom, Functor.mapIso_hom]
      infer_instance⟩

end SatakeTheory.IsFibreEquivalence
