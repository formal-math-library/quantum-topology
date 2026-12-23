import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PointClassMaps

/-!
# Gysin maps at a point of a curve exist and are natural

The Gysin map of a sheaf on a product with a proper curve is a map that is given at a point of the
curve. So it exists, and it commutes with the maps of sheaves.

## Main definition and results

* `SatakeTheory.MainEquivalence.pointCoefficientsMap`: the map of the coefficients at the point.
* `SatakeTheory.MainEquivalence.IsPointClass.exists_isPointGysin`: Gysin maps exist.
* `SatakeTheory.MainEquivalence.IsPointGysin.comp_eq`: they are natural.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack AlgebraicGeometry
  LanglandsSpectral LanglandsStatement SatakeTheory.Tori Functor.LaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {z : point k ⟶ tuplesDeRham X PUnit.{u + 1}} {G : sheafColours (tuplesDeRham X PUnit.{u + 1})}
  {ℓ : sheafColours (point k)} {τ : 𝟙_ _ ⟶ G} {χ : G ⟶ (constantColour _).obj ℓ} {Y : Prestack k}

variable (ℓ) in
/-- The map of the values at a point, with coefficients, that a map of sheaves gives. -/
def pointCoefficientsMap (z : point k ⟶ tuplesDeRham X PUnit.{u + 1})
    {E E' : sheafColours (prod Y (tuplesDeRham X PUnit.{u + 1}))} (f : E ⟶ E') :
    pointCoefficients z ℓ E ⟶ pointCoefficients z ℓ E' :=
  (colourPullback (pointSection Y z)).map f ▷ _

variable [IsProper X.hom]

/-- **Gysin maps exist.** -/
theorem IsPointClass.exists_isPointGysin (h : IsPointClass z τ χ)
    (E : sheafColours (prod Y (tuplesDeRham X PUnit.{u + 1}))) :
    ∃ γ : E ⟶ (colourPullback (prod.fst Y _)).obj (pointCoefficients z ℓ E),
      IsPointGysin z τ χ γ := by
  obtain ⟨g, hg⟩ := (h.map_bijective E _).2 (inv (μ (colourPullback (pointSection Y z)) _ _) ≫
    _ ◁ ((colourPullback (pointSection Y z)).map ((colourPullback (prod.snd Y _)).map χ) ≫
      eqToHom ((congrArg _ (colourPullback_constantColour _ ℓ)).trans
        (colourPullback_constantColour _ ℓ))) ≫
          eqToHom (colourPullback_obj_eq_self (pointSection_fst Y z) _).symm)
  refine ⟨_, g, rfl, ?_⟩
  rw [hg, Category.assoc, IsIso.hom_inv_id_assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

/-- **Gysin maps are natural.** -/
theorem IsPointGysin.comp_eq (h : IsPointClass z τ χ)
    {E E' : sheafColours (prod Y (tuplesDeRham X PUnit.{u + 1}))}
    {γ : E ⟶ (colourPullback (prod.fst Y _)).obj (pointCoefficients z ℓ E)}
    (hγ : IsPointGysin z τ χ γ)
    {γ' : E' ⟶ (colourPullback (prod.fst Y _)).obj (pointCoefficients z ℓ E')}
    (hγ' : IsPointGysin z τ χ γ') (f : E ⟶ E') :
    f ≫ γ' = γ ≫ (colourPullback (prod.fst Y _)).map (pointCoefficientsMap ℓ z f) := by
  obtain ⟨g, rfl, hg⟩ := hγ
  obtain ⟨g', rfl, hg'⟩ := hγ'
  obtain ⟨e, -, he⟩ := exists_colourPullback_id (pointSection_fst Y z)
  have hm := e.hom.naturality (pointCoefficientsMap ℓ z f)
  rw [he, he] at hm
  have key : f ▷ _ ≫ g' = g ≫ (colourPullback (prod.fst Y _)).map (pointCoefficientsMap ℓ z f) := by
    refine (h.map_bijective _ _).1 ((cancel_epi (μ (colourPullback (pointSection Y z)) _ _)).1
      ((cancel_mono (eqToHom (colourPullback_obj_eq_self (pointSection_fst Y z) _))).1 ?_))
    rw [Functor.map_comp, Functor.map_comp, ← reassoc_of% μ_natural_left]
    simp only [Category.assoc]
    refine (congrArg (_ ≫ ·) hg').trans ((whisker_exchange _ _).symm.trans
      ((congrArg (· ≫ _) hg.symm).trans ?_))
    rw [Category.assoc, Category.assoc]
    exact congrArg (fun t => μ _ _ _ ≫ (colourPullback (pointSection Y z)).map g ≫ t) hm.symm
  simp only [Category.assoc]
  rw [← key, rightUnitor_inv_naturality_assoc, whisker_exchange_assoc]

end SatakeTheory.MainEquivalence
