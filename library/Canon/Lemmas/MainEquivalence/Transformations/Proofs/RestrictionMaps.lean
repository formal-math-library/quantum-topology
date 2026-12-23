import Canon.Lemmas.MainEquivalence.Transformations.Comparisons
import Canon.Lemmas.MainEquivalence.Transformations.Proofs.PointMaps

/-!
# Restrictions of crystals along maps of points

For a map of points of a prestack in groupoids, the restriction of a crystal to the second point is
the inverse image of its restriction to the first one.  These isomorphisms are compatible with
composites, and for an element of the centre they are its action.

## Main definitions

* `SatakeTheory.CoarseFunctor.Frame.restrictionMap`: the isomorphism.

## Main results

* `SatakeTheory.CoarseFunctor.Frame.exists_map_restrictionMap_comp`: composites.
* `SatakeTheory.CoarseFunctor.Frame.exists_restrictionMap_centre`: elements of the centre.
* `SatakeTheory.CoarseFunctor.Frame.exists_map_restrictionMap_of_centre`: maps that agree up to these.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite
open DerivedGeometry.ReductionPoint (schemePointsPrestack)

namespace CategoryTheory

/-- Identifications can be moved to the front of a composite. -/
theorem exists_eqToHom_comp_map {C D : Type*} [Category* C] [Category* D] (I : C ⥤ D) {W Y Y' : C}
    {V V' Z : D} {f : W ⟶ Y'} {g : Y ⟶ Y'} {h : I.obj Y' ⟶ Z} {r : V' ⟶ Z} {s : V ⟶ Z}
    (h₁ : ∃ p, f = eqToHom p ≫ g) (h₂ : ∃ p, I.map f ≫ h = eqToHom p ≫ r)
    (h₃ : ∃ p, s = eqToHom p ≫ r) : ∃ p, s = eqToHom p ≫ I.map g ≫ h := by
  obtain ⟨p, rfl⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  obtain ⟨p', rfl⟩ := h₃
  subst p q p'
  refine ⟨rfl, ?_⟩
  simpa using hq.symm

end CategoryTheory

namespace SatakeTheory.CoarseFunctor.Frame

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {a b c : X.obj}

/-- Morphisms of affine schemes compose. -/
theorem schemeMorphism_comp (m : a ⟶ b) (l : b ⟶ c) :
    (schemeMorphism l).comp (schemeMorphism m) = schemeMorphism (m ≫ l) := by
  have h : (Scheme.schemePoints (CommRingCat.of k)).map
      ((algSpec (CommRingCat.of k)).map (X.p.map l).op) ≫
        (Scheme.schemePoints (CommRingCat.of k)).map
          ((algSpec (CommRingCat.of k)).map (X.p.map m).op) =
      (Scheme.schemePoints (CommRingCat.of k)).map
        ((algSpec (CommRingCat.of k)).map (X.p.map (m ≫ l)).op) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← X.p.map_comp]
  rw [schemeMorphism, schemeMorphism, schemeMorphism, ← h]
  rfl

/-- The morphism of affine schemes of an element of the centre. -/
theorem schemeMorphism_centre (γ : X.baseCenter) (a : X.obj) :
    schemeMorphism (γ.1.app a) = BasedFunctor.id _ := by
  have h : (Scheme.schemePoints (CommRingCat.of k)).map
      ((algSpec (CommRingCat.of k)).map (X.p.map (γ.1.app a)).op) = 𝟙 _ := by
    rw [γ.2 a, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rw [schemeMorphism, h]
  rfl

/-- The transformation of a map of points depends only on this map. -/
theorem pointTransformation_heq {m : a ⟶ b} {G G' : (schemePointsPrestack
      (pointSpec b)).toBasedCategory ⥤ᵇ (schemePointsPrestack (pointSpec a)).toBasedCategory}
    (hG : IsUnder m G) (hG' : IsUnder m G') (h : G = G') :
    pointTransformation hG ≍ pointTransformation hG' := by
  subst h
  rfl

/-- Transformations of maps of points are isomorphisms. -/
instance isIso_pointTransformation {m : a ⟶ b} {G : (schemePointsPrestack
      (pointSpec b)).toBasedCategory ⥤ᵇ (schemePointsPrestack (pointSpec a)).toBasedCategory}
    (hG : IsUnder m G) : IsIso (pointTransformation hG) := by
  have h (z) : IsIso (component hG z) := by
    have : IsIso (X.p.map (component hG z)) := by
      rw [map_component]
      infer_instance
    have := X.isStronglyCocartesian (component hG z)
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso X.p (X.p.map (component hG z)) _
  have : IsIso (X := (G.comp (pointMorphism a)).toFunctor) (pointTransformation hG).toNatTrans :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ h
  exact BasedNatIso.isIso_of_toNatTrans_isIso _

variable [CharZero k] (M : SSet.hoFunctor.obj (Prestack.QCoh X.deRham : SSet.{u + 1}))

/-- **Restriction of a crystal along a map of points.** -/
def restrictionMap (m : a ⟶ b) :
    ((crystalFunctor (schemePointsPrestack (pointSpec b)) (schemePointsPrestack (pointSpec a))).obj
      (schemeMorphism m)).obj (((crystalFunctor (schemePointsPrestack (pointSpec a)) X).obj
        (pointMorphism a)).obj M) ⟶
      ((crystalFunctor (schemePointsPrestack (pointSpec b)) X).obj (pointMorphism b)).obj M :=
  comparison (pointTransformation (isUnder_schemeMorphism m)) M

instance isIso_restrictionMap (m : a ⟶ b) : IsIso (restrictionMap M m) :=
  inferInstanceAs (IsIso (comparison (pointTransformation (isUnder_schemeMorphism m)) M))

/-- **Restrictions along composites.** -/
theorem exists_map_restrictionMap_comp {m : a ⟶ b} {l : b ⟶ c} {m' : a ⟶ c} (h : m ≫ l = m') :
    ∃ p, ((crystalFunctor (schemePointsPrestack (pointSpec c))
        (schemePointsPrestack (pointSpec b))).obj (schemeMorphism l)).map (restrictionMap M m) ≫
      restrictionMap M l = eqToHom p ≫ restrictionMap M m' := by
  subst h
  exact exists_map_comparison_comp _ M _ (schemeMorphism_comp m l)
    ((heq_of_eq (pointTransformation_comp _ _)).trans (pointTransformation_heq _ _
      (schemeMorphism_comp m l)))

/-- **Restriction along an element of the centre** is its action. -/
theorem exists_restrictionMap_centre
    [SSet.Quasicategory (Prestack.QCoh (deRham X) : SSet.{u + 1})] (γ : X.baseCenter) (a : X.obj) :
    ∃ p, restrictionMap M (γ.1.app a) = eqToHom p ≫
      ((crystalFunctor (schemePointsPrestack (pointSpec a)) X).obj (pointMorphism a)).map
        ((X.hoCentre γ).app M) :=
  exists_comparison_centre M (schemeMorphism_centre γ a) γ
    ((pointTransformation_heq _ (isUnder_centre γ a) (schemeMorphism_centre γ a)).trans
      (heq_of_eq (pointTransformation_centre γ a)))

/-- **Restrictions along maps that agree up to the centre.** -/
theorem exists_map_restrictionMap_of_centre
    [SSet.Quasicategory (Prestack.QCoh (deRham X) : SSet.{u + 1})] {γ : X.baseCenter}
    {m : a ⟶ b} {l : b ⟶ c} {m' : a ⟶ c} (h : m ≫ l = γ.1.app a ≫ m') :
    ∃ p, ((crystalFunctor (schemePointsPrestack (pointSpec c))
        (schemePointsPrestack (pointSpec b))).obj (schemeMorphism l)).map (restrictionMap M m) ≫
      restrictionMap M l = eqToHom p ≫ ((crystalFunctor (schemePointsPrestack (pointSpec c))
        (schemePointsPrestack (pointSpec a))).obj (schemeMorphism m')).map
          (((crystalFunctor (schemePointsPrestack (pointSpec a)) X).obj (pointMorphism a)).map
            ((X.hoCentre γ).app M)) ≫ restrictionMap M m' :=
  exists_eqToHom_comp_map _ (exists_restrictionMap_centre M γ a)
    (exists_map_restrictionMap_comp M rfl)
    (exists_map_restrictionMap_comp M h)

end SatakeTheory.CoarseFunctor.Frame

end
