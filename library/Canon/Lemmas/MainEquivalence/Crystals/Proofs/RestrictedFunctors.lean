import Canon.Lemmas.MainEquivalence.Crystals.Proofs.InverseAtPoints
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.OpenPoints
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ShiftClasses

/-!
# Inverse images and shifts of functors to sheaves

A functor to sheaves that is an inverse image tensored with a fixed sheaf keeps this form after
shifts and inverse images. For the inverse image from the first factor of a product at a point of
the product, the fixed sheaf comes from the chart of the first factor.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_comp_shift_hoPull_iso`: shifts and inverse images.
* `SatakeTheory.CoarseFunctor.pullbackClass_bundlePart`: inverse images from the first factor.
-/

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- A functor that factors through two functors, followed by two functors that commute with the
second one. -/
def compFactorIso {𝒲 𝒴 𝒵 : Type*} [Category* 𝒲] [Category* 𝒴] [Category* 𝒵] {Φ f : 𝒵 ⥤ 𝒴}
    {c s t d : 𝒴 ⥤ 𝒴} {r : 𝒴 ⥤ 𝒲} {d' : 𝒲 ⥤ 𝒲} {g : 𝒵 ⥤ 𝒲} (α : Φ ≅ f ⋙ c) (i : s ≅ t)
    (j : c ⋙ t ≅ d) (l : d ⋙ r ≅ r ⋙ d') (e : f ⋙ r ≅ g) : Φ ⋙ s ⋙ r ≅ g ⋙ d' :=
  Functor.isoWhiskerRight α (s ⋙ r) ≪≫ Functor.isoWhiskerLeft f
    (Functor.isoWhiskerRight (Functor.isoWhiskerLeft c i ≪≫ j) r ≪≫ l) ≪≫
      Functor.isoWhiskerRight e d'

variable {k : Type u} [Field k] [CharZero k]

/-- Shifts and inverse images of functors that are tensor products with a fixed sheaf. -/
theorem nonempty_comp_shift_hoPull_iso {W Y Z : Prestack k}
    {Φ : StableHomotopy (isStableCategory_qcoh Z) ⥤ StableHomotopy (isStableCategory_qcoh Y)}
    {f : Y ⟶ Z} {c : SheafClasses Y} (α : Φ ≅ hoPull f ⋙ tensorClass c) (r : W ⟶ Y) {n : ℤ}
    {u : SheafClasses (Prestack.point k)} (hu : ∀ Y : Prestack k,
      Nonempty (shiftFunctor (StableHomotopy (isStableCategory_qcoh Y)) n ≅
        tensorClass (pullbackClass (Prestack.toPoint Y) u))) :
    Nonempty (Φ ⋙ shiftFunctor _ n ⋙ hoPull r ≅ hoPull (r ≫ f) ⋙
      tensorClass (pullbackClass r c * pullbackClass (Prestack.toPoint W) u)) := by
  obtain ⟨i⟩ := hu Y
  obtain ⟨j⟩ := nonempty_tensorClass_mul_iso c (pullbackClass (Prestack.toPoint Y) u)
  obtain ⟨l⟩ := nonempty_tensorClass_comp_sheafPullback_iso r
    (c * pullbackClass (Prestack.toPoint Y) u)
  have e : pullbackClass r (c * pullbackClass (Prestack.toPoint Y) u) =
      pullbackClass r c * pullbackClass (Prestack.toPoint W) u := by
    rw [map_mul, pullbackClass_pullbackClass]
    exact congrArg (fun g => _ * pullbackClass g u) (Prestack.comp_toPoint r)
  rw [e] at l
  exact ⟨compFactorIso α i j l (eqToIso (sheafPullback_comp r f).symm)⟩

/-- An inverse image tensored with a sheaf on the point is an inverse image. -/
theorem exists_toSkeleton_eq_mul [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) {Y Z : Prestack k} (g : Z ⟶ Y)
    (c : SheafClasses Y) (v : SheafClasses (Prestack.point k)) :
    ∃ F : StableHomotopy (isStableCategory_qcoh Y),
      toSkeleton ((pullbackColourMap hm g).obj ((toColours hm Y).obj F)) =
        pullbackClass g c * pullbackClass (Prestack.toPoint Z) v := by
  obtain ⟨K, hK⟩ := exists_sheafClass_eq (c * pullbackClass (Prestack.toPoint Y) v)
  refine ⟨hoObj K, ((toSkeleton_colourPullback g ((toColours hm Y).obj (hoObj K))).trans
    (congrArg (pullbackClass g) hK)).trans ((map_mul _ _ _).trans (congrArg (_ * ·) ?_))⟩
  exact (pullbackClass_pullbackClass _ _ _).trans
    (congrArg (fun f => pullbackClass f v) (Prestack.comp_toPoint g))

section Points

open AlgebraicGeometry Opposite DerivedGeometry.ClassicalPrestack
open LanglandsStatement (pointsStack)

variable {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} {B : ClassicalPrestack k}
  {ι : Type u}

/-- The class of an inverse image from the first factor at a point of a product. -/
theorem pullbackClass_bundlePart {P : (B.prod (pointsStack X ι)).obj} {w : B.obj} (m : w ⟶ P.fst)
    (c : SheafClasses B.deRham) :
    pullbackClass (deRhamMap (pointFunctor _ (𝟙 (pointSpec P))))
        (pullbackClass (bundlePart X B ι) c) =
      pullbackClass ((deRhamSpec k).map (B.p.map m).op)
        (pullbackClass (deRhamMap (pointFunctor B (𝟙 (pointSpec w)))) c) := by
  obtain ⟨K, rfl⟩ := exists_sheafClass_eq c
  let q := fiberProductFst B.toFinal (pointsStack X ι).toFinal
  let e : (algSpec (CommRingCat.of k)).obj (op (B.p.obj (q.obj P))) ⟶ pointSpec P := 𝟙 (pointSpec P)
  have : IsIso e := inferInstanceAs (IsIso (𝟙 (pointSpec P)))
  have h₁ : AreNaturallyEquivalent (underlyingPullback (bundlePart X B ι) ≫
      Frame.pointRestriction _ P) (Frame.pointRestriction B P.fst) :=
    Frame.areNaturallyEquivalent_pointFunctor_comp q (𝟙 (pointSpec P)) e
      ((Category.comp_id _).trans ((algSpec (CommRingCat.of k)).map_id _))
  have h₂ := Frame.areNaturallyEquivalent_pointRestriction m
  have := isStableCategory_qcoh B.deRham |>.quasicategory
  have := fun W : Prestack k => (isStableCategory_qcoh W).quasicategory
  obtain ⟨i⟩ := (h₁.trans h₂.symm).nonempty_iso_hoFunctor
  refine (congrArg _ (pullbackClass_sheafClass _ K)).trans ((pullbackClass_sheafClass _ _).trans
    (Eq.trans ?_ ((congrArg _ (pullbackClass_sheafClass _ K)).trans
      (pullbackClass_sheafClass _ _)).symm))
  exact sheafClass_eq_iff.2 ⟨i.app (hoObj K)⟩

end Points

end SatakeTheory.CoarseFunctor

end
