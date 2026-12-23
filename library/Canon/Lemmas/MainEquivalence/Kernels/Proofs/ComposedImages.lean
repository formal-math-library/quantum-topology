import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductPushforward
import Canon.Lemmas.MainEquivalence.Kernels.DualImages
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelTensor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ProductArrows

/-!
# Direct images along composites

Direct images of direct images are direct images along the composite.  Sheaves on a product with a
perfect stack have direct images.

## Main results

* `SatakeTheory.MainEquivalence.exists_isDirectImage`: direct images along perfect stacks.
* `SatakeTheory.MainEquivalence.IsDirectImage.comp`: direct images along composites.
* `SatakeTheory.MainEquivalence.IsDirectImage.exists_eq_comp`: they factor.
* `SatakeTheory.MainEquivalence.map_comp_pullImage`: restrictions along composed squares.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  InfinityCat.Operators

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y Z X' Y' Z' : Prestack k}

/-- Sheaves on a product with a perfect stack have direct images. -/
theorem exists_isDirectImage {L : Prestack k} (hL : IsPerfectArtinStack L) (C : Prestack k)
    (R : sheafColours (prod L C)) :
    ∃ (M : sheafColours C) (a : (colourPullback (prod.snd L C)).obj M ⟶ R),
      IsDirectImage (prod.snd L C) a := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨G, adj, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hL C
  have := isLeftAdjoint_colourFunctor (isSymmetricMonoidalFunctor_pullback (prod.snd L C)) adj
  let adj' := Adjunction.ofIsLeftAdjoint (colourPullback (prod.snd L C))
  exact ⟨_, adj'.counit.app R, fun N => (adj'.homEquiv N R).symm.bijective⟩

/-- **Direct images along composites.** -/
theorem IsDirectImage.comp {u : X ⟶ Y} {p : Y ⟶ Z} {M : sheafColours Z} {R : sheafColours Y}
    {S : sheafColours X} {a : (colourPullback p).obj M ⟶ R} (ha : IsDirectImage p a)
    {b : (colourPullback u).obj R ⟶ S} (hb : IsDirectImage u b) :
    IsDirectImage (u ≫ p) (restrictImage rfl a ≫ b) := fun N => by
  refine Eq.mp (congrArg Function.Bijective (funext fun φ => ?_))
    ((eqToIso (colourPullback_obj_of_comp rfl N).symm).homFromEquiv.bijective.comp
      ((hb _).comp (ha N)))
  have h := Functor.congr_hom (colourPullback_comp (rfl : u ≫ p = _)) φ
  simp [restrictImage, h]

/-- Direct images along a composite factor through those along the first map. -/
theorem IsDirectImage.exists_eq_comp {u : X ⟶ Y} {p : Y ⟶ Z} {M : sheafColours Z}
    {R : sheafColours Y} {S : sheafColours X} {b : (colourPullback u).obj R ⟶ S}
    (hb : IsDirectImage u b) {c : (colourPullback (u ≫ p)).obj M ⟶ S}
    (hc : IsDirectImage (u ≫ p) c) :
    ∃ a : (colourPullback p).obj M ⟶ R, IsDirectImage p a ∧ restrictImage rfl a ≫ b = c := by
  obtain ⟨a, ha⟩ := (hb _).2 (eqToHom (colourPullback_obj_of_comp rfl M).symm ≫ c)
  have h : restrictImage rfl a ≫ b = c := by
    simp only [restrictImage, Category.assoc]
    exact (congrArg (_ ≫ ·) ha).trans (by simp)
  refine ⟨a, fun N => (Function.Bijective.of_comp_iff'
    ((eqToIso (colourPullback_obj_of_comp rfl N).symm).homFromEquiv.bijective.comp (hb _))
      fun φ : N ⟶ M => (colourPullback p).map φ ≫ a).1
        (Eq.mp (congrArg Function.Bijective (funext fun φ => ?_)) (hc N)), h⟩
  have := Functor.congr_hom (colourPullback_comp (rfl : u ≫ p = _)) φ
  simp [← h, restrictImage, this]

/-- **Restrictions along composed squares.** -/
theorem map_comp_pullImage {x : X' ⟶ X} {y : Y' ⟶ Y} {z : Z' ⟶ Z} {p : X ⟶ Y} {q : Y ⟶ Z}
    {p' : X' ⟶ Y'} {q' : Y' ⟶ Z'} (w : x ≫ p = p' ≫ y) (w' : y ≫ q = q' ≫ z)
    (w'' : x ≫ p ≫ q = (p' ≫ q') ≫ z) {M : sheafColours Z} {R : sheafColours Y}
    {S : sheafColours X} (a : (colourPullback q).obj M ⟶ R) (b : (colourPullback p).obj R ⟶ S)
    {N : sheafColours Z'} (t : N ⟶ (colourPullback z).obj M) :
    (colourPullback (p' ≫ q')).map t ≫ pullImage w'' (restrictImage rfl a ≫ b) =
      restrictImage rfl ((colourPullback q').map t ≫ pullImage w' a) ≫ pullImage w b := by
  have h := Functor.congr_hom (colourPullback_comp (rfl : p' ≫ q' = _)) t
  have h' := Functor.congr_hom ((colourPullback_comp (rfl : x ≫ p = _)).symm.trans
    ((congrArg colourPullback w).trans (colourPullback_comp (rfl : p' ≫ y = _)))) a
  simp only [Functor.comp_map] at h h'
  simp [pullImage, restrictImage, h, h', eqToHom_map]

end SatakeTheory.MainEquivalence

end
