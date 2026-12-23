import Canon.Lemmas.MainEquivalence.Transformations.Crystals

/-!
# Crystals and triangles of morphisms of prestacks

A transformation from a composite of morphisms of prestacks to a third morphism gives a map from the
crystals pulled back twice to the crystals pulled back once.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.comparison`: the map.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_map_comparison_comp`: composites.
* `DerivedGeometry.ClassicalPrestack.exists_comparison_centre`: elements of the centre.
-/

noncomputable section

universe u

open CategoryTheory SSet

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {W X Y Z : ClassicalPrestack k}
  {K : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {G : X.toBasedCategory ⥤ᵇ Z.toBasedCategory} (τ : K.comp F ⟶ G)
  (M : hoFunctor.obj (Prestack.QCoh (deRham Z) : SSet.{u + 1}))

/-- **The map of a triangle of morphisms** on crystals. -/
def comparison : ((crystalFunctor X Y).obj K).obj (((crystalFunctor Y Z).obj F).obj M) ⟶
    ((crystalFunctor X Z).obj G).obj M :=
  ((crystalFunctor X Z).map τ).app M

instance [IsIso τ] : IsIso (comparison τ M) :=
  inferInstanceAs (IsIso (((crystalFunctor X Z).map τ).app M))

/-- Maps of triangles compose. -/
theorem exists_map_comparison_comp {L : W.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {H : W.toBasedCategory ⥤ᵇ Z.toBasedCategory} (σ : L.comp G ⟶ H)
    {K' : W.toBasedCategory ⥤ᵇ Y.toBasedCategory} (e : L.comp K = K') {ρ : K'.comp F ⟶ H}
    (h : BasedCategory.whiskerLeft L τ ≫ σ ≍ ρ) :
    ∃ p, ((crystalFunctor W X).obj L).map (comparison τ M) ≫ comparison σ M =
      eqToHom p ≫ comparison ρ M := by
  subst e
  obtain rfl := eq_of_heq h
  refine ⟨rfl, Eq.trans ?_ (Category.id_comp _).symm⟩
  refine Eq.trans ?_ (congrArg (fun t => NatTrans.app t M)
    ((crystalFunctor W Z).map_comp (BasedCategory.whiskerLeft L τ) σ)).symm
  exact congrArg (· ≫ _) (crystalFunctor_map_whiskerLeft L τ M).symm

/-- **The map of an element of the centre** is its action. -/
theorem exists_comparison_centre [Quasicategory (Prestack.QCoh (deRham Z) : SSet.{u + 1})]
    {K : Y.toBasedCategory ⥤ᵇ Y.toBasedCategory} (e : K = BasedFunctor.id _) (γ : Z.baseCenter)
    {τ : K.comp F ⟶ F} (h : τ ≍ centreEndomorphism F γ) :
    ∃ p, comparison τ M = eqToHom p ≫ ((crystalFunctor Y Z).obj F).map ((Z.hoCentre γ).app M) := by
  subst e
  obtain rfl := eq_of_heq h
  exact ⟨rfl, (crystalFunctor_map_centre F γ M).trans (Category.id_comp _).symm⟩

end DerivedGeometry.ClassicalPrestack

end
