import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelIntegrals

/-!
# The integral of a label is universal

The value in a label maps to the pullback of its integral, and this arrow is universal.

## Main results

* `SatakeTheory.MainEquivalence.isUniversalArrowTo_integralUnit`: the arrow is universal.
* `SatakeTheory.MainEquivalence.insertSheaf_map_comp`: the value at a point, after a map of sheaves.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory SatakeTheory.CoarseFunctor Functor.LaxMonoidal
  _root_.MainEquivalence

open SatakeTheory.Tori (universalMap)

namespace SatakeTheory.MainEquivalence

private theorem isUniversalArrowTo_iso_comp {𝒞 𝒬 : Type*} [Category* 𝒞] [Category* 𝒬] {G : 𝒞 ⥤ 𝒬}
    {A B : 𝒬} {C : 𝒞} (i : A ≅ B) {η : B ⟶ G.obj C} (h : G.IsUniversalArrowTo η) :
    G.IsUniversalArrowTo (i.hom ≫ η) := fun N => by
  simp only [Category.assoc]
  exact i.symm.homFromEquiv.bijective.comp (h N)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}

/-- A sheaf at `x` in the integral, after a map of sheaves. -/
theorem insertSheaf_map_comp (x : point k ⟶ schemeDeRham X) {N N' : sheafColours B}
    {C : sheafColours (localSystems X B)} (g : N ⟶ N')
    (η : (colourPullback (universalMap X B)).obj N' ⟶ (colourPullback (prod.fst _ _)).obj C) :
    insertSheaf x ((colourPullback (universalMap X B)).map g ≫ η) =
      (colourPullback (evaluationAt x B)).map g ≫ insertSheaf x η := by
  have w : (colourPullback (universalMap X B)).map g ≫ η =
      ((colourPullback (universalMap X B)).map g ≫ η) ≫
        (colourPullback (prod.fst _ (schemeDeRham X))).map (𝟙 C) := by
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact ((map_comp_insertSheaf (x := x) w).trans (Category.comp_id _)).symm

variable [IsProper X.hom]

/-- The map of the value in a label to its integral is universal. -/
theorem isUniversalArrowTo_integralUnit {𝒱 𝒲 : Type*} [Category* 𝒱] [Category* 𝒲]
    (V : 𝒱 ⥤ sheafColours B) (E : 𝒲 ⥤ 𝒱) (W : 𝒲) :
    (colourPullback (prod.fst (localSystems X B) (schemeDeRham X))).IsUniversalArrowTo
      ((integralUnit X V E).app W) := by
  let P := colourPullback (prod.snd (localSystems X B) (schemeDeRham X))
  let Y := (colourPullback (universalMap X B)).obj (V.obj (E.obj W))
  let i : Y ≅ Y ⊗ P.obj (𝟙_ _) := (ρ_ Y).symm ≪≫ whiskerLeftIso Y (Functor.Monoidal.εIso P)
  exact (congrArg (colourPullback (prod.fst (localSystems X B)
    (schemeDeRham X))).IsUniversalArrowTo (Category.assoc (ρ_ Y).inv (Y ◁ ε P) _)).mp
      (isUniversalArrowTo_iso_comp i ((integrateCurveAdjunction X
        (localSystems X B)).isUniversalArrowTo_unit (Y ⊗ P.obj (𝟙_ _))))

end SatakeTheory.MainEquivalence

end
