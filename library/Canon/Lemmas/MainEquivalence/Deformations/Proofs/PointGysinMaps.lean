import Canon.Lemmas.MainEquivalence.Commutators.Proofs.GysinOperators

/-!
# Gysin maps at a point of a curve

The class of a point of a curve is a map from the unit to a crystal `G` whose maps are seen at the
point.  So the value at the point of a sheaf on a product with the curve receives a map with
coefficients, its Gysin map.

## Main definitions

* `SatakeTheory.MainEquivalence.IsPointClass`: the class of a point.
* `SatakeTheory.MainEquivalence.IsPointGysin`: Gysin maps.
* `SatakeTheory.MainEquivalence.pointCoefficientsIso`: base change of their coefficients.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack AlgebraicGeometry
  LanglandsSpectral LanglandsStatement SatakeTheory.Tori Functor.LaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A point of the curve, as a section over a prestack. -/
abbrev pointSection (Y : Prestack k) (z : point k ⟶ tuplesDeRham X PUnit.{u + 1}) :
    Y ⟶ prod Y (tuplesDeRham X PUnit.{u + 1}) :=
  prod.lift (𝟙 Y) (toPoint Y ≫ z)

theorem pointSection_snd (Y : Prestack k) (z : point k ⟶ tuplesDeRham X PUnit.{u + 1}) :
    pointSection Y z ≫ prod.snd _ _ = toPoint Y ≫ z :=
  prod.lift_snd _ _

theorem pointSection_fst (Y : Prestack k) (z : point k ⟶ tuplesDeRham X PUnit.{u + 1}) :
    pointSection Y z ≫ prod.fst _ _ = 𝟙 Y :=
  prod.lift_fst _ _

theorem comp_pointSection {Y Y' : Prestack k} (f : Y' ⟶ Y)
    (z : point k ⟶ tuplesDeRham X PUnit.{u + 1}) :
    f ≫ pointSection Y z = pointSection Y' z ≫ prod.map f (𝟙 _) := by
  have h₁ : (f ≫ pointSection Y z) ≫ prod.fst _ _ =
      (pointSection Y' z ≫ prod.map f (𝟙 _)) ≫ prod.fst _ _ := by
    rw [Category.assoc, pointSection_fst, Category.assoc, prod.map_fst, ← Category.assoc,
      pointSection_fst, Category.comp_id, Category.id_comp]
  have h₂ : (f ≫ pointSection Y z) ≫ prod.snd _ _ =
      (pointSection Y' z ≫ prod.map f (𝟙 _)) ≫ prod.snd _ _ := by
    rw [Category.assoc, pointSection_snd, Category.assoc, prod.map_snd, ← Category.assoc,
      ← Category.assoc, pointSection_snd, Category.comp_id,
      toPoint_ext (f ≫ toPoint Y) (toPoint Y')]
  exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.hom_ext
    (congrArg Hom.points h₁) (congrArg Hom.points h₂)))

end

attribute [local instance] additiveColours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (z : point k ⟶ tuplesDeRham X PUnit.{u + 1})
  {G : sheafColours (tuplesDeRham X PUnit.{u + 1})} {ℓ : sheafColours (point k)} (τ : 𝟙_ _ ⟶ G)
  (χ : G ⟶ (constantColour _).obj ℓ)

/-- **The class of a point** is a map `τ` from the unit to a crystal whose maps are seen at the
point.  There `χ` is an isomorphism to a crystal `ℓ` from the base, and the class is not zero. -/
structure IsPointClass : Prop where
  isUniversalArrowTo_id : (colourPullback z).IsUniversalArrowTo (𝟙 ((colourPullback z).obj G))
  isIso_atPoint : IsIso ((colourPullback z).map χ)
  ne_zero : τ ≫ χ ≠ 0

variable {Y : Prestack k}

/-- The value at a point of a sheaf on a product with the curve, with the coefficients `ℓ`. -/
abbrev pointCoefficients (ℓ : sheafColours (point k))
    (E : sheafColours (prod Y (tuplesDeRham X PUnit.{u + 1}))) : sheafColours Y :=
  (colourPullback (pointSection Y z)).obj E ⊗ (constantColour Y).obj ℓ

/-- **Gysin maps**: the map comes from a map `g` through the class of the point, and `g` is the
identity at the point. -/
def IsPointGysin {E : sheafColours (prod Y (tuplesDeRham X PUnit.{u + 1}))}
    (γ : E ⟶ (colourPullback (prod.fst Y _)).obj (pointCoefficients z ℓ E)) : Prop :=
  ∃ g : E ⊗ (colourPullback (prod.snd Y _)).obj G ⟶
      (colourPullback (prod.fst Y _)).obj (pointCoefficients z ℓ E),
    (ρ_ E).inv ≫ E ◁ (ε _ ≫ (colourPullback (prod.snd Y _)).map τ) ≫ g = γ ∧
      μ (colourPullback (pointSection Y z)) _ _ ≫ (colourPullback (pointSection Y z)).map g ≫
        eqToHom (colourPullback_obj_eq_self (pointSection_fst Y z) _) =
          _ ◁ ((colourPullback (pointSection Y z)).map ((colourPullback (prod.snd Y _)).map χ) ≫
            eqToHom ((congrArg _ (colourPullback_constantColour _ ℓ)).trans
              (colourPullback_constantColour _ ℓ)))

variable {Y' : Prestack k} (f : Y' ⟶ Y)

variable (ℓ) in
/-- The value at a point changes base. -/
def pointCoefficientsIso (E : sheafColours (prod Y (tuplesDeRham X PUnit.{u + 1}))) :
    (colourPullback f).obj (pointCoefficients z ℓ E) ≅
      pointCoefficients z ℓ ((colourPullback (prod.map f (𝟙 _))).obj E) :=
  (Functor.Monoidal.μIso (colourPullback f) _ _).symm ≪≫
    (eqToIso ((colourPullback_obj_comp (comp_pointSection f z) E).trans
      (colourPullback_obj_comp rfl E).symm) ⊗ᵢ eqToIso (colourPullback_constantColour f ℓ))

end SatakeTheory.MainEquivalence

end
