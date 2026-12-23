import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointRestrictions

/-!
# Crystals with the same inverse image

Crystals on two prestacks whose inverse images on a third one are isomorphic vanish at the same
points, and have isomorphic inverse images along all maps to the third prestack.

## Main results

* `SatakeTheory.Transforms.isZero_pull_of_hom`: a crystal that vanishes at a point vanishes at its
  images.
* `SatakeTheory.Transforms.isZero_atPoint_of_iso`: crystals with the same inverse image.
* `SatakeTheory.Transforms.exists_iso_pull`: their inverse images, with actions.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] {W E E' : ClassicalPrestack k}
  {l : W.toBasedCategory ⥤ᵇ E.toBasedCategory} {q : W.toBasedCategory ⥤ᵇ E'.toBasedCategory}
  {M : Crystals E} {M' : Crystals E'} {w : W.obj}

/-- **A crystal that vanishes at a point** vanishes at its images. -/
theorem isZero_pull_of_hom (h : IsZero ((atPoint q w).obj M')) {C : CommAlgCat.{u} k}
    (F : (affinePoints C).toBasedCategory ⥤ᵇ E'.toBasedCategory)
    (m : q.obj w ⟶ F.obj (universalPoint C)) : IsZero ((Crystals.pull F).obj M') := by
  obtain ⟨e⟩ := nonempty_pull_iso_atPoint F q m (φ := eqToHom (q.w_obj w).symm ≫ imageMap F m)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ imageMap F m) (eqToHom_trans _ _)).trans
      (Category.id_comp _))).symm
  exact ((Crystals.pull (affineMap _)).map_isZero h).of_iso (e.app M')

/-- **Crystals with the same inverse image** vanish at the same points. -/
theorem isZero_atPoint_of_iso (i : (Crystals.pull l).obj M ≅ (Crystals.pull q).obj M')
    (h : IsZero ((atPoint (BasedFunctor.id _) (l.obj w)).obj M)) :
    IsZero ((atPoint q w).obj M') := by
  obtain ⟨n, -⟩ := exists_hom_pointPrestack w (universalPoint (W.p.obj w))
  have h₁ : IsZero ((atPoint l w).obj M) :=
    isZero_pull_of_hom h ((pointPrestack w).comp l) (l.map n)
  rw [atPoint, Crystals.pull_comp] at h₁ ⊢
  exact h₁.of_iso ((Crystals.pull (pointPrestack w)).mapIso i.symm)

variable {A : Type u} [CommRing A] [Algebra k A] {α : A →ₐ[k] End M} {α' : A →ₐ[k] End M'}

/-- Isomorphisms of inverse images of crystals with actions pull back. -/
theorem exists_iso_pull {W' : ClassicalPrestack k} (τ : W'.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (h : ∃ i : (Crystals.pull l).obj M ≅ (Crystals.pull q).obj M',
      ∀ a, mapAction (Crystals.pull l) α a ≫ i.hom = i.hom ≫ mapAction (Crystals.pull q) α' a) :
    ∃ i : (Crystals.pull (τ.comp l)).obj M ≅ (Crystals.pull (τ.comp q)).obj M', ∀ a,
      (Crystals.pull (τ.comp l)).map (α a) ≫ i.hom =
        i.hom ≫ (Crystals.pull (τ.comp q)).map (α' a) := by
  obtain ⟨i, hi⟩ := h
  rw [Crystals.pull_comp, Crystals.pull_comp]
  exact ⟨(Crystals.pull τ).mapIso i, fun a => ((Crystals.pull τ).map_comp _ _).symm.trans
    ((congrArg (Crystals.pull τ).map (hi a)).trans ((Crystals.pull τ).map_comp _ _))⟩

end SatakeTheory.Transforms

end
