import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.MainEquivalence.DegreeParts.EquivariantMaps

/-!
# Actions along equivalences with a fibre

A functor is an equivalence with a fibre of another functor, and both respect functors that a group
indexes.  Then objects of the fibre with an action are images of objects with an action.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Shinder, Group actions on categories and Elagin's theorem revisited, arXiv:1706.01714,
Lemma 3.5 and Corollary 3.15.

## Main results

* `SatakeTheory.MainEquivalence.ActedObject.exists_map_iso`
-/

open CategoryTheory

namespace SatakeTheory.MainEquivalence.ActedObject

variable {B C S H : Type*} [Category* B] [Category* C] [Category* S] [Group H] {P : H → C ⥤ C}
  {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} {Q : H → B ⥤ B} {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)}
  (e : C ⥤ B) [e.Faithful] (he : ∀ σ, P σ ⋙ e = e ⋙ Q σ) {p : B ⥤ S} (hp : ∀ σ, Q σ ⋙ p = p)
  {s : S}

include hp in
/-- **Objects with an action are images** of such. -/
theorem exists_map_iso (b : ActedObject Q hQ) (hb : ∀ σ, p.IsHomLift (𝟙 s) (b.move σ).hom)
    {c : C} (i : e.obj c ≅ b.obj) (hi : p.IsHomLift (𝟙 s) i.hom)
    (hv : ∀ {c c' : C} (g : e.obj c ⟶ e.obj c'), p.IsHomLift (𝟙 s) g → ∃ f, e.map f = g) :
    ∃ (c : ActedObject P hP) (i : e.obj c.obj ≅ b.obj), p.IsHomLift (𝟙 s) i.hom ∧
      IsEquivariant (c.map e he) b i.hom := by
  have key (σ : H) : ∃ m : c ≅ (P σ).obj c, e.map m.hom = i.hom ≫ (b.move σ).hom ≫
      (Q σ).map i.inv ≫ eqToHom (Functor.congr_obj (he σ) c).symm := by
    let w := i ≪≫ b.move σ ≪≫ (Q σ).mapIso i.symm ≪≫ eqToIso (Functor.congr_obj (he σ) c).symm
    have hw : p.IsHomLift (𝟙 s) w.hom := by
      have h₁ : p.IsHomLift (𝟙 s) ((Q σ).map i.inv) := by
        have : (Q σ ⋙ p).IsHomLift (𝟙 s) i.inv := (hp σ).symm ▸ IsHomLift.lift_id_inv p s i
        exact InfinityCat.isHomLift_map_of_comp (Q σ) p (𝟙 s) i.inv
      have h₂ := hb σ
      have h₃ : p.IsHomLift (𝟙 s ≫ 𝟙 s ≫ 𝟙 s) (i.hom ≫ (b.move σ).hom ≫ (Q σ).map i.inv ≫
        eqToHom (Functor.congr_obj (he σ) c).symm) := inferInstance
      simp only [Category.comp_id] at h₃
      exact h₃
    obtain ⟨f, hf⟩ := hv w.hom hw
    obtain ⟨f', hf'⟩ := hv w.inv (IsHomLift.lift_id_inv p s w)
    exact ⟨⟨f, f', e.map_injective (by rw [e.map_comp, hf, hf', w.hom_inv_id, e.map_id]),
      e.map_injective (((e.map_comp _ _).trans (congrArg₂ (· ≫ ·) hf' hf)).trans
        (w.inv_hom_id.trans (e.map_id _).symm))⟩, hf⟩
  choose m hm using key
  refine ⟨⟨_, m, fun σ τ => e.map_injective ?_⟩, i, hi, fun σ => ?_⟩
  · have h₁ := Functor.congr_hom (he σ) (m τ).hom
    have h₂ := Functor.congr_hom (hQ σ τ) i.inv
    simp only [Functor.comp_map] at h₁ h₂
    rw [hm, b.move_mul]
    simp only [restrictArrow, Functor.map_comp, eqToHom_map, hm, h₁, Category.assoc]
    have h₃ : (Q σ).map i.inv ≫ (Q σ).map i.hom = 𝟙 _ := by simp [← Functor.map_comp]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, reassoc_of% h₃, h₂,
      Category.assoc, eqToHom_trans]
  · simp [ActedObject.map, hm]

end SatakeTheory.MainEquivalence.ActedObject
