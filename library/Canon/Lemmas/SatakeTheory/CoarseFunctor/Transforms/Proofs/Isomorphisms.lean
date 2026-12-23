import Canon.Lemmas.LanglandsTheory.HalfTwist.NegatedSection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ActionIsomorphisms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.RelativeLifting

/-!
# Crystals along isomorphisms of prestacks

Along an isomorphism of prestacks the inverse image functor is an equivalence, so a crystal is the
inverse image of its direct image.

## Main results

* `SatakeTheory.Transforms.Crystals.isEquivalence_pull`
* `SatakeTheory.Transforms.IsPushed.actionIso_pull`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] {X Y : ClassicalPrestack k}
  (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) [IsIso (pointsMap f)]

/-- Maps of prestacks that are bijective on points have an inverse. -/
theorem exists_inverse : ∃ g : Y.toBasedCategory ⥤ᵇ X.toBasedCategory,
    f.comp g = BasedFunctor.id _ ∧ g.comp f = BasedFunctor.id _ := by
  obtain ⟨g, hg⟩ := exists_pointsMap_eq (φ := inv (pointsMap f))
    ((IsIso.inv_comp_eq _).2 (pointsMap_pointsProjection f).symm)
  exact ⟨g, eq_of_pointsMap_eq ((congrArg (pointsMap f ≫ ·) hg).trans (IsIso.hom_inv_id _)),
    eq_of_pointsMap_eq ((congrArg (· ≫ pointsMap f) hg).trans (IsIso.inv_hom_id _))⟩

/-- Isomorphisms lift points along thickenings. -/
theorem isFormallySmooth_of_isIso : IsFormallySmooth f := by
  obtain ⟨g, h, h'⟩ := exists_inverse f
  intro w₀ x p _
  have hx : f.obj (g.obj x) = x := Functor.congr_obj (congrArg BasedFunctor.toFunctor h') x
  have hw : g.obj (f.obj w₀) = w₀ := Functor.congr_obj (congrArg BasedFunctor.toFunctor h) w₀
  refine ⟨g.obj x, g.map p ≫ eqToHom hw, eqToIso hx, ?_⟩
  have hp : f.map (g.map p) = eqToHom hx ≫ p ≫ eqToHom (congrArg f.obj hw).symm :=
    Functor.congr_hom (congrArg BasedFunctor.toFunctor h') p
  rw [Functor.map_comp, hp, eqToHom_map, Category.assoc, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]
  rfl

variable [CharZero k]

/-- **Inverse images along an isomorphism** of prestacks are an equivalence. -/
theorem Crystals.isEquivalence_pull : (pull f).IsEquivalence := by
  obtain ⟨g, h, h'⟩ := exists_inverse f
  have w {X Y : ClassicalPrestack k} {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
      {g : Y.toBasedCategory ⥤ᵇ X.toBasedCategory} (h : f.comp g = BasedFunctor.id _) :
      deRhamMap f ≫ deRhamMap g = 𝟙 _ :=
    (LanglandsTheory.deRhamMap_comp_eq f g).trans ((congrArg deRhamMap h).trans
      (LanglandsTheory.deRhamMap_basedId _))
  obtain ⟨e, -⟩ := LanglandsSpectral.exists_colourPullback_id (w h)
  obtain ⟨e', -⟩ := LanglandsSpectral.exists_colourPullback_id (w h')
  exact .mk' (pull g) e'.symm e

variable {f} {A : Type u} [CommRing A] [Algebra k A] {M : Crystals X} {α : A →ₐ[k] End M}
  {V : Crystals Y} {β : A →ₐ[k] End V}

/-- A crystal is the inverse image of its direct image along an isomorphism of prestacks. -/
theorem IsPushed.actionIso_pull (h : IsPushed f α β) :
    ActionIso α (mapAction (Crystals.pull f) β) := by
  have := Crystals.isEquivalence_pull f
  obtain ⟨η, hη, h⟩ := h
  have := hη.isIso
  exact ⟨asIso η, h⟩

end SatakeTheory.Transforms

end
