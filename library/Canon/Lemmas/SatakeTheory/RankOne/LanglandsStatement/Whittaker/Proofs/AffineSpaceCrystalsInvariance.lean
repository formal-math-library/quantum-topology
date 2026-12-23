import Canon.ClassicalLanglands.Hypercohomology
import Canon.Lemmas.Algebra.Homology.ExtEquivalence
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ProperPushforward.UnitClass
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Comparison.Proofs.InverseImageSections
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Whittaker.Proofs.AffineSpaceCrystalsCompact
import Canon.Lemmas.SatakeTheory.RankOne.NerveFunctors

/-!
# De Rham cohomology does not see free coordinates

In characteristic zero the crystals of the inverse images along a projection of affine spaces
are the restrictions of the crystals, and the derived inverse image is bijective on maps out of
the functions.  So pullback of crystals along the projection is bijective on maps out of the
structure sheaf of the de Rham prestack, for every number of forgotten coordinates.
-/

noncomputable section

universe w u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open AlgebraicGeometry
open LanglandsStatement (schemeDeRham)
open SatakeTheory.RankOne.DerivedGeometry.ReductionPoint (schemeDeRhamPrestackMap toSchemeDeRhamPoints
  toSchemeDeRhamPoints_natural)

namespace SatakeTheory.RankOne.InfinityCat

variable {X B K K' K₁ K₂ : SSet.{u}} {q : X ⟶ B} {g : K ⊗ NFin.{u} ⟶ B} {g₁ : K₁ ⊗ NFin.{u} ⟶ B}
  {g₂ : K₂ ⊗ NFin.{u} ⟶ B} {g' : K' ⊗ NFin.{u} ⟶ B}

/-- Restrictions of single sections along a commutative square of indices commute. -/
theorem underlyingMap_restrictTo_square (a : K₁ ⟶ K) (h : a ▷ NFin.{u} ≫ g = g₁)
    (b : K' ⟶ K₁) (h' : b ▷ NFin.{u} ≫ g₁ = g') (c : K₂ ⟶ K) (h'' : c ▷ NFin.{u} ≫ g = g₂)
    (d : K' ⟶ K₂) (h₃ : d ▷ NFin.{u} ≫ g₂ = g') (e : b ≫ a = d ≫ c) :
    underlyingMap (coCartesianSectionsRestrictTo q a h)
        (coCartesianSectionsRestrictTo_proj a h) ≫
      underlyingMap (coCartesianSectionsRestrictTo q b h')
        (coCartesianSectionsRestrictTo_proj b h') =
    underlyingMap (coCartesianSectionsRestrictTo q c h'')
        (coCartesianSectionsRestrictTo_proj c h'') ≫
      underlyingMap (coCartesianSectionsRestrictTo q d h₃)
        (coCartesianSectionsRestrictTo_proj d h₃) := by
  rw [← cancel_mono (underlying (coCartesianSectionsProj q g')).ι]
  simp only [Category.assoc, underlyingMap_ι, underlyingMap_ι_assoc,
    coCartesianSectionsRestrictTo_comp, e]

end SatakeTheory.RankOne.InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

namespace SmoothCrystals.ClassicalPoint

open _root_.DerivedGeometry.SmoothCrystals.ClassicalPoint

variable {k R S : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  (φ : R →ₐ[k] S)

/-- The points of finite type of `S`, as such points of `R`. -/
def comapFiniteType :
    (finiteTypePoints k S).FullSubcategory ⥤ (finiteTypePoints k R).FullSubcategory :=
  ObjectProperty.lift _ ((finiteTypePoints k S).ι ⋙ comap φ) fun z => z.property

variable [CharZero k] {X X' : Over (Spec (CommRingCat.of k))} (f : X' ⟶ X)
  {p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ X}
  {p' : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k S)) ⟶ X'}

omit [CharZero k] in
/-- Points in the reductions are natural in the algebra. -/
theorem toReductionPoint_map
    (h : p' ≫ f = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom φ).op ≫ p) :
    toReductionPoint p' ⋙ ReductionPoint.map f = comapFiniteType φ ⋙ toReductionPoint p := by
  refine CategoryTheory.Functor.ext (fun z => ?_) fun z w g => ?_
  · refine congrArg (Functor.elementsMk _ _) ?_
    show ((algSpec (CommRingCat.of k)).map (reduced z.obj).op ≫ p') ≫ f =
      (algSpec (CommRingCat.of k)).map (reduced ((comap φ).obj z.obj)).op ≫ p
    rw [Category.assoc, h, ← Category.assoc, ← Functor.map_comp, ← op_comp]
    rfl
  · refine (CategoryOfElements.π _).map_injective ?_
    refine Eq.symm ?_
    refine ((CategoryOfElements.π _).map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) (eqToHom_map (CategoryOfElements.π _) _)
        (((CategoryOfElements.π _).map_comp _ _).trans
          (congrArg (_ ≫ ·) (eqToHom_map (CategoryOfElements.π _) _)))).trans ?_)
    have h₁ : ((comapFiniteType φ ⋙ toReductionPoint p).map g).1 =
        ObjectProperty.homMk (CommAlgCat.ofHom g.hom.toAlgHom) := rfl
    have h₂ : ((toReductionPoint p' ⋙ ReductionPoint.map f).map g).1 =
        ObjectProperty.homMk (CommAlgCat.ofHom g.hom.toAlgHom) := rfl
    exact (Category.id_comp _).trans ((Category.comp_id _).trans (h₁.trans h₂.symm))

/-- The dg points of the points of finite type are natural in the algebra. -/
theorem toSchemeDeRhamPoints_comap
    (h : p' ≫ f = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom φ).op ≫ p) :
    (nerveMap (toReductionPoint p') ≫ toSchemeDeRhamPoints X') ≫
        Prestack.dgPointsMap (schemeDeRhamPrestackMap f) =
      nerveMap (comapFiniteType φ) ≫ nerveMap (toReductionPoint p) ≫ toSchemeDeRhamPoints X := by
  rw [Category.assoc, ← toSchemeDeRhamPoints_natural, ← nerveMap_comp_assoc, ← nerveMap_comp_assoc,
    toReductionPoint_map φ f h]

end SmoothCrystals.ClassicalPoint

section

variable {k : Type u} [Field k]

namespace ReductionPoint

/-- Maps of de Rham prestacks of schemes compose. -/
theorem schemeDeRhamPrestackMap_comp {X Y Z : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    schemeDeRhamPrestackMap (f ≫ g) = schemeDeRhamPrestackMap f ≫ schemeDeRhamPrestackMap g := by
  rw [schemeDeRhamPrestackMap, Functor.map_comp]
  rfl

end ReductionPoint

open _root_.DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

end

end SatakeTheory.RankOne.DerivedGeometry

end
