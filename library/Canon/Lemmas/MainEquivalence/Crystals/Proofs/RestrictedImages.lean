import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.InverseAtPoints
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SchemePoints

/-!
# Restrictions of inverse images to points

## Main results

* `SatakeTheory.CoarseFunctor.Joint.nonempty_hoPull_chartRestriction_iso`: the restriction of an inverse
  image to a point, by a point over its image.
* `SatakeTheory.MainEquivalence.hoPull_testHom_id`: inverse images along the identity.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement DerivedGeometry Opposite InfinityCat SSet
open DerivedGeometry.ClassicalPrestack (deRhamMap pointSpec pointFunctor)
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k] {X Y : ClassicalPrestack k}
  (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {x : X.obj} {y : Y.obj} (g : y ⟶ F.obj x)
  {φ : Y.p.obj y ⟶ X.p.obj x} [hφ : Y.p.IsHomLift φ g]

include hφ in
/-- **The restriction of an inverse image** to a point is the inverse image of that to a point over
its image. -/
theorem nonempty_hoPull_chartRestriction_iso :
    Nonempty (hoPull (deRhamMap F) ⋙ chartRestriction x ≅ chartRestriction y ⋙
      hoPull (schemeDeRhamMap ((algSpec (CommRingCat.of k)).map φ.op))) := by
  let e' : (algSpec (CommRingCat.of k)).obj (op (Y.p.obj (F.obj x))) ⟶ pointSpec x :=
    (algSpec (CommRingCat.of k)).map (eqToHom (F.w_obj x).symm).op
  have : IsIso e' := inferInstance
  let r : (Prestack.QCoh Y.deRham : SSet.{u + 1}) ⟶
      Prestack.QCoh (LanglandsStatement.schemeDeRham (pointSpec x)) :=
    underlyingPullback (deRhamMap (pointFunctor Y e'))
  let f : (Prestack.QCoh (LanglandsStatement.schemeDeRham (pointSpec y)) : SSet.{u + 1}) ⟶
      Prestack.QCoh (LanglandsStatement.schemeDeRham (pointSpec x)) :=
    underlyingPullback (schemeDeRhamMap ((algSpec (CommRingCat.of k)).map φ.op))
  have a₁ : AreNaturallyEquivalent (Frame.pointRestriction Y y ≫ f) r :=
    Frame.areNaturallyEquivalent_pointFunctor g (𝟙 (pointSpec y)) e' _ (by
      rw [Category.comp_id, ← Functor.map_comp, ← op_comp, IsHomLift.fac' Y.p φ g]
      simp)
  have a₂ : AreNaturallyEquivalent
      (underlyingPullback (deRhamMap F) ≫ Frame.pointRestriction X x) r :=
    Frame.areNaturallyEquivalent_pointFunctor_comp F (𝟙 (pointSpec x)) e' (by
      rw [← Functor.map_comp, ← op_comp]
      simp)
  have h₁ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh Y.deRham)
    (hD := isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec x))) a₁
  have h₂ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh Y.deRham)
    (hD := isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec x))) a₂
  rw [StableHomotopy.map_comp
    (hD := isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec y)))] at h₁
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh X.deRham)] at h₂
  obtain ⟨i⟩ := h₁
  obtain ⟨j⟩ := h₂
  exact ⟨j ≪≫ i.symm⟩

end SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

open SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- Inverse images along the identity. -/
theorem hoPull_testHom_id (A : CommAlgCat.{u} k) :
    hoPull (schemeDeRhamMap (testHom (𝟙 A))) = 𝟭 _ := by
  have h : schemeDeRhamMap (testHom (𝟙 A)) = 𝟙 _ := by
    have h₁ : testHom (𝟙 A) = 𝟙 _ := (algSpec (CommRingCat.of k)).map_id (op A)
    rw [schemeDeRhamMap, h₁]
    exact (congrArg deRhamOfFunctor.map (CategoryTheory.Functor.map_id _ _)).trans
      (CategoryTheory.Functor.map_id _ _)
  rw [h, hoPull, Prestack.underlyingPullback_id]
  exact congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)

/-- Restrictions along the identity. -/
theorem nonempty_comp_hoPull_iso {C : CommAlgCat.{u} k} {D : Type*} [Category* D]
    (T : D ⥤ StableHomotopy (isStableCategory_qcoh (LanglandsStatement.schemeDeRham (testScheme C)))) :
    Nonempty (T ⋙ hoPull (schemeDeRhamMap (testHom (𝟙 C))) ≅ T) :=
  ⟨Functor.isoWhiskerLeft _ (eqToIso (hoPull_testHom_id C)) ≪≫ Functor.rightUnitor _⟩

end SatakeTheory.MainEquivalence

end
