import Canon.ClassicalLanglands.DModule.Dimension
import Canon.DerivedGeometry.SmoothVarieties
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.SchemeRestriction
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfScheme
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredLocus

/-!
# Windows of a prestack in smooth schemes

Let an involution act on the points of a prestack in groupoids.  A window is a part of the points,
cut out by finitely many equations at each point, with a double cover whose points cover a closed
subset of a smooth separated scheme smooth locally and have the same maps as their images.

## Main definitions and results

* `SatakeTheory.SchemeWindow`: windows.
* `SatakeTheory.cutOut_range`: closed subsets of schemes are cut out.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry LanglandsTheory
  LanglandsTheory.CrystalPoint
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι elementsPrestack
  elementsProj)
open LanglandsTheory.Kashiwara (CutOut)

noncomputable section

namespace SatakeTheory

/-- The points over an open part and over its complement are cut out. -/
theorem cutOut_range {k : Type u} [Field k] (W : (smoothSeparatedFiniteType k).FullSubcategory)
    (U : W.obj.left.Opens) : CutOut (schemePrestack W.obj)
      {a | Set.range a.2.left ⊆ (U : Set W.obj.left)ᶜ} {a | Set.range a.2.left ⊆ U} := by
  have := W.property.1
  have := W.property.2.1
  have := W.property.2.2
  exact Kashiwara.cutOut_pointRange (X₀ := W.obj) W.obj.hom U.isOpen

variable {k : Type u} [Field k]

/-- **Windows of a prestack in smooth schemes**: a part of the points, cut out by finitely many
equations at each point, with a double cover whose points cover a closed subset of a smooth scheme
and have the same maps as their images. -/
structure SchemeWindow (P : ClassicalPrestack k) (β : P.baseCenter) where
  /-- The part of the points. -/
  level : ObjectProperty P.obj
  /-- Images of points of the part lie in it. -/
  level_of_hom {a b : P.obj} : (a ⟶ b) → level a → level b
  /-- The points that avoid the part. -/
  off : Set P.obj
  /-- The part is cut out. -/
  cutOut : CutOut P {a | level a} off
  /-- The double cover. -/
  roots : (restrictPoints P level level_of_hom).obj ⥤ Type u
  /-- It is a double cover. -/
  isDoubleCover : IsDoubleCover (restrictCentre level_of_hom β) roots
  /-- The smooth scheme. -/
  scheme : (smoothSeparatedFiniteType k).FullSubcategory
  /-- The complement of the closed subset. -/
  compl : scheme.obj.left.Opens
  /-- The dimension of the scheme at the closed subset. -/
  dim : ℕ
  /-- The scheme has this dimension there. -/
  subset_dimensionLocus :
    (compl : Set scheme.obj.left)ᶜ ⊆ ClassicalLanglands.dimensionLocus scheme.obj dim
  /-- The images of the points. -/
  window : (restrictPoints P level level_of_hom).toBasedCategory ⥤ᵇ
    (schemePrestack scheme.obj).toBasedCategory
  /-- The points cover the closed subset. -/
  coversLocus : CoversLocus window {a | Set.range a.2.left ⊆ (compl : Set scheme.obj.left)ᶜ}
  /-- The points of the double cover have the maps of their images. -/
  bijective_map (a b : (elementsPrestack _ roots).obj) : IsReduced (P.p.obj b.1.obj) →
    Function.Bijective (((elementsProj _ roots).comp window).map : (a ⟶ b) → _)

namespace SchemeWindow

variable {P : ClassicalPrestack k} {β : P.baseCenter} (V : SchemeWindow P β)

/-- The points of the double cover. -/
abbrev source : ClassicalPrestack k :=
  elementsPrestack _ V.roots

/-- The points under those of the double cover. -/
abbrev toPoints : V.source.toBasedCategory ⥤ᵇ P.toBasedCategory :=
  (elementsProj _ V.roots).comp (restrictPointsι P V.level V.level_of_hom)

/-- The images of the points of the double cover. -/
abbrev toScheme : V.source.toBasedCategory ⥤ᵇ (schemePrestack V.scheme.obj).toBasedCategory :=
  (elementsProj _ V.roots).comp V.window

/-- The points of the double cover cover the part. -/
theorem coversLocus_toPoints : CoversLocus V.toPoints {a | V.level a} :=
  (coversLocus_restrictPointsι V.level_of_hom).elementsProj_comp V.isDoubleCover

/-- The points of the double cover cover the closed subset. -/
theorem coversLocus_toScheme :
    CoversLocus V.toScheme {a | Set.range a.2.left ⊆ (V.compl : Set V.scheme.obj.left)ᶜ} :=
  V.coversLocus.elementsProj_comp V.isDoubleCover

variable {b b' : V.source.obj} (hb : Nonempty (V.source.p.obj b ≅ CommAlgCat.of k k))

include hb

/-- Rational points of the double cover with one image in the prestack are isomorphic. -/
theorem nonempty_iso_of_toPoints (h : Nonempty (V.toPoints.obj b ≅ V.toPoints.obj b')) :
    Nonempty (b ≅ b') :=
  V.isDoubleCover.nonempty_iso_of_obj (isField_of_obj_iso (Φ := V.toPoints) hb h)
    (h.map V.level.fullyFaithfulι.preimageIso)

/-- Rational points of the double cover with one image in the scheme are isomorphic. -/
theorem nonempty_iso_of_toScheme (h : Nonempty (V.toScheme.obj b ≅ V.toScheme.obj b')) :
    Nonempty (b ≅ b') :=
  SatakeTheory.nonempty_iso_of_obj hb h V.bijective_map

end SchemeWindow

end SatakeTheory

end
