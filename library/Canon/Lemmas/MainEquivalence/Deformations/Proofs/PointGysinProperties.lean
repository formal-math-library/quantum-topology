import Canon.Lemmas.MainEquivalence.Deformations.PointGysinSquares
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PointClassMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedCouniversal

/-!
# Sections and inverse images of Gysin maps at a point

Maps out of products with the class of a point are seen at the point.  So a section followed by the
Gysin map is its value at the point, times the class of the point.  Gysin maps change base.

## Main results

* `SatakeTheory.MainEquivalence.IsPointGysin.comp_section`: sections.
* `SatakeTheory.MainEquivalence.IsPointGysin.baseChange`: base change.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack AlgebraicGeometry
  LanglandsSpectral LanglandsStatement SatakeTheory.Tori Functor.LaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {z : point k ⟶ tuplesDeRham X PUnit.{u + 1}} {G : sheafColours (tuplesDeRham X PUnit.{u + 1})}
  {ℓ : sheafColours (point k)} {τ : 𝟙_ _ ⟶ G} {χ : G ⟶ (constantColour _).obj ℓ}
  {Y Y' : Prestack k} (f : Y' ⟶ Y)

/-- A section, followed by the Gysin map, is its value at the point, times the class of the
point. -/
theorem IsPointGysin.comp_section [IsProper X.hom] (h : IsPointClass z τ χ)
    {E : sheafColours (prod Y (tuplesDeRham X PUnit.{u + 1}))}
    {γ : E ⟶ (colourPullback (prod.fst Y _)).obj (pointCoefficients z ℓ E)}
    (hγ : IsPointGysin z τ χ γ) (s : 𝟙_ _ ⟶ E) :
    s ≫ γ = (ε _ ≫ (colourPullback (prod.snd Y _)).map (τ ≫ χ)) ≫
      eqToHom ((colourPullback_constantColour _ ℓ).trans (colourPullback_constantColour _ ℓ).symm) ≫
        (colourPullback (prod.fst Y _)).map ((λ_ _).inv ≫
          (ε _ ≫ (colourPullback (pointSection Y z)).map s) ▷ _) := by
  obtain ⟨g, rfl, hg⟩ := hγ
  obtain ⟨r, -, hr⟩ := exists_colourPullback_id (pointSection_fst Y z)
  let x := (colourPullback (prod.snd Y _)).map χ ≫
    eqToHom ((colourPullback_constantColour _ ℓ).trans
      (colourPullback_constantColour (prod.fst Y _) ℓ).symm)
  have hx : μ (colourPullback (pointSection Y z)) _ _ ≫ (colourPullback (pointSection Y z)).map g ≫
      r.hom.app _ = _ ◁ ((colourPullback (pointSection Y z)).map x ≫ r.hom.app _) := by
    rw [hr, hr, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans]
    exact hg
  refine (section_comp_eq r hx (h.map_bijective _ _).1 s).trans ?_
  simp only [x, (colourPullback (prod.snd Y _)).map_comp τ χ, Category.assoc]

/-- **Gysin maps change base.** -/
theorem IsPointGysin.baseChange {E : sheafColours (prod Y (tuplesDeRham X PUnit.{u + 1}))}
    {γ : E ⟶ (colourPullback (prod.fst Y _)).obj (pointCoefficients z ℓ E)}
    (hγ : IsPointGysin z τ χ γ) : IsPointGysin z τ χ ((colourPullback (prod.map f (𝟙 _))).map γ ≫
      eqToHom ((colourPullback_obj_comp (prod.map_fst f (𝟙 _)) _).trans
        (colourPullback_obj_comp rfl _).symm) ≫
          (colourPullback (prod.fst Y' _)).map (pointCoefficientsIso z ℓ f E).hom) := by
  obtain ⟨g, rfl, hg⟩ := hγ
  let F := prod.map f (𝟙 (tuplesDeRham X PUnit.{u + 1}))
  obtain ⟨e, -, he⟩ := exists_colourPullback_square (φ := F) (φ' := prod.fst Y' _)
    (prod.map_fst f (𝟙 _))
  obtain ⟨a, _, ha⟩ := exists_colourPullback_square (φ' := f) (comp_pointSection f z).symm
  obtain ⟨r, -, hr⟩ := exists_colourPullback_id (pointSection_fst Y z)
  obtain ⟨r', -, hr'⟩ := exists_colourPullback_id (pointSection_fst Y' z)
  obtain ⟨m, _, hm⟩ : ∃ m : colourPullback (prod.snd Y (tuplesDeRham X PUnit.{u + 1})) ⋙
      colourPullback F ≅ colourPullback (prod.snd Y' _),
        NatTrans.IsMonoidal m.hom ∧ ∀ A, ∃ h, m.hom.app A = eqToHom h := by
    rw [show prod.snd Y' (tuplesDeRham X PUnit.{u + 1}) = F ≫ prod.snd Y _ from
      ((prod.map_snd f (𝟙 _)).trans (Category.comp_id _)).symm]
    exact CoarseFunctor.exists_colourPullback_comp F (prod.snd Y _)
  have ha' : a.inv.app E = eqToHom (colourPullback_obj_eq (comp_pointSection f z).symm E).symm := by
    rw [← cancel_epi (a.hom.app E), a.hom_inv_id_app, ha, eqToHom_trans, eqToHom_refl]
  have hs (M) : (colourPullback (pointSection Y' z)).map (e.hom.app M) ≫ r'.hom.app _ =
      a.hom.app _ ≫ (colourPullback f).map (r.hom.app M) := by
    rw [he, hr', ha, hr, eqToHom_map, eqToHom_map]
    exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
  have hy : a.hom.app _ ≫ (colourPullback f).map (eqToHom ((congrArg _
      (colourPullback_constantColour _ ℓ)).trans (colourPullback_constantColour _ ℓ))) ≫
        eqToHom (colourPullback_constantColour f ℓ) =
      (colourPullback (pointSection Y' z)).map (m.hom.app _) ≫ eqToHom ((congrArg _
        (colourPullback_constantColour _ ℓ)).trans (colourPullback_constantColour _ ℓ)) := by
    obtain ⟨p, hp⟩ := hm ((constantColour _).obj ℓ)
    rw [ha, hp, eqToHom_map, eqToHom_map, eqToHom_trans, eqToHom_trans, eqToHom_trans]
  have hg' := hg
  rw [← hr] at hg'
  obtain ⟨g', h₁, h₂⟩ := exists_baseChange (τ := τ) hs hy hg'
  have ho : (pointCoefficientsIso z ℓ f E).hom = Functor.OplaxMonoidal.δ (colourPullback f) _ _ ≫
      (a.inv.app E ⊗ₘ eqToHom (colourPullback_constantColour f ℓ)) := by
    rw [ha']
    rfl
  rw [he, ← ho] at h₁
  rw [hr'] at h₂
  exact ⟨g', h₁, h₂⟩

end SatakeTheory.MainEquivalence
