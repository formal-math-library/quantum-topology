import Canon.ClassicalLanglands.Picard.Maps
import Canon.Lemmas.CategoryTheory.GrothendieckOfElements
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.DegreePieceSplit

/-!
# The atlas `W ⟶ W × B𝔾ₘ`

A point of `W` with the trivial line bundle is a point of `W × B𝔾ₘ`.  As line bundles are trivial
near every point of the base, every point of `W × B𝔾ₘ` receives, locally for the Zariski topology,
a morphism from the image of a point of `W`, as descent of D-modules along the atlas asks.

## Main definitions

* `LanglandsStatement.RankOne.schemeToTimesGm W`, the atlas.

## Main results

* `LanglandsStatement.RankOne.exists_smooth_reach_schemeToTimesGm`.
-/

universe u

open CategoryTheory AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry Opposite DerivedGeometry
  ClassicalLanglands Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Bicategory

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

open _root_.DerivedGeometry.ClassicalPrestack

/-- The morphism out of the prestack of a functor classified by an object of a pseudofunctor. -/
def ofElementsMap {k : Type u} [CommRing k] {D : Type (u + 1)} [Category.{u} D]
    (H : CommAlgCat.{u} k ⥤ D) (G : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ R, IsGroupoid ((H.toPseudofunctor.comp G).obj R)) {d₀ : D} (c : G.obj ⟨d₀⟩)
    {P : CommAlgCat.{u} k ⥤ Type u} (ξ : ∀ p : P.Elements, d₀ ⟶ H.obj p.1)
    (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ H.map φ.1 = ξ q) :
    (ofFunctor P).toBasedCategory ⥤ᵇ
      (ofPseudofunctor (H.toPseudofunctor.comp G) hG).toBasedCategory where
  toFunctor := Pseudofunctor.Grothendieck.ofElements H G c ξ hξ
  w := rfl

end SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.RankOne

/-- Isomorphic line bundles are connected by a morphism of the stack of line bundles. -/
theorem AlgebraicGeometry.nonempty_lineBundleStack_hom {C : Type*} [Category* C]
    (F : C ⥤ Scheme.{u}) (c : C) (L M : (lineBundleStack F).obj ⟨op c⟩)
    (e : @Iso (F.obj c).Modules _ L.of.obj M.of.obj) : Nonempty (L ⟶ M) :=
  ⟨⟨ObjectProperty.isoMk _ e⟩⟩

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

variable {k : CommRingCat.{u}}

/-- The universal point of `W` with the trivial line bundle. -/
def trivialUniversalPoint (W : Over (Spec k)) :
    (Pseudofunctor.discreteProd (yoneda.obj W) (classifyingStackGm (Spec k))).obj ⟨op W⟩ :=
  (⟨𝟙 W⟩, ⟨⟨_, (Scheme.LineBundle.trivial W.left).2⟩⟩)

/-- The atlas `W ⟶ W × B𝔾ₘ`: a point with the trivial line bundle. -/
def schemeToTimesGm (W : Over (Spec k)) :
    (schemePrestack W).toBasedCategory ⥤ᵇ (schemeTimesGm W).toBasedCategory :=
  DerivedGeometry.ClassicalPrestack.ofElementsMap (P := (Scheme.schemePoints k).obj W)
    (algSpec k).rightOp
    (Pseudofunctor.discreteProd (yoneda.obj W) (classifyingStackGm (Spec k)))
    (isGroupoid_schemeTimesGmPoints W) (trivialUniversalPoint W) (fun p => Quiver.Hom.op p.2)
    fun φ => congrArg Quiver.Hom.op φ.2

/-- The point of `W` of a point of `W × B𝔾ₘ`. -/
abbrev timesGmPoint {W : Over (Spec k)} (x : (schemeTimesGm W).obj) :
    (algSpec k).obj (op x.base) ⟶ W :=
  x.fiber.1.as

/-- The line bundle of a point of `W × B𝔾ₘ`. -/
abbrev timesGmBundle {W : Over (Spec k)} (x : (schemeTimesGm W).obj) :
    ((algSpec k).obj (op x.base)).left.LineBundle :=
  x.fiber.2.of

/-- Near every point of an affine scheme a line bundle is trivial on a localisation. -/
theorem exists_away_trivial {R : CommAlgCat.{u} k}
    (L : ((algSpec k).obj (op R)).left.LineBundle) (p : PrimeSpectrum R) :
    ∃ t : R, t ∉ p.asIdeal ∧ Nonempty ((Scheme.Modules.pullback ((algSpec k).map
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away t))).op).left).obj L.1 ≅
        SheafOfModules.unit _) := by
  obtain ⟨V, hp, ⟨φ⟩⟩ := L.2 p
  obtain ⟨_, ⟨t, rfl⟩, hpt, hle⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).exists_subset_of_mem_open (a := p)
      (u := (show Set (PrimeSpectrum R) from V.1)) hp V.2
  let g := ((algSpec k).map
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away t))).op).left
  have hrange : Set.range g ⊆ Set.range V.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hle ((PrimeSpectrum.localization_away_comap_range (Localization.Away t) t).le ⟨y, rfl⟩)
  let l := IsOpenImmersion.lift V.ι g hrange
  exact ⟨t, hpt,
    ⟨(Scheme.Modules.pullbackCongr (IsOpenImmersion.lift_fac V.ι g hrange).symm).app L.1
      ≪≫ ((Scheme.Modules.pullbackComp l V.ι).app L.1).symm
      ≪≫ (Scheme.Modules.pullback l).mapIso
          (((Scheme.Modules.restrictFunctorIsoPullback V.ι).app L.1).symm ≪≫ φ)
      ≪≫ Scheme.Modules.pullbackUnitIso l⟩⟩

/-- **Every point of `W × B𝔾ₘ` receives, Zariski locally, a morphism from a point of `W`.** -/
theorem exists_smooth_reach_schemeToTimesGm (W : Over (Spec k)) (x : (schemeTimesGm W).obj)
    (p : PrimeSpectrum ((schemeTimesGm W).p.obj x)) :
    ∃ (z : (schemePrestack W).obj) (b : (schemeTimesGm W).obj) (m : x ⟶ b),
      Nonempty ((schemeToTimesGm W).obj z ⟶ b) ∧
        ((schemeTimesGm W).p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap ((schemeTimesGm W).p.map m).hom.toRingHom) := by
  obtain ⟨t, ht, ⟨e⟩⟩ := exists_away_trivial (timesGmBundle x) (show PrimeSpectrum x.base from p)
  let S : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away t)
  let f : x.base ⟶ S := CommAlgCat.ofHom (IsScalarTower.toAlgHom k x.base (Localization.Away t))
  let b : (schemeTimesGm W).obj :=
    ⟨S, ((schemeTimesGmPoints W).map f.toLoc).toFunctor.obj x.fiber⟩
  let z : (schemePrestack W).obj := ⟨S, (algSpec k).map f.op ≫ timesGmPoint x⟩
  let m : x ⟶ b := { base := f, fiber := 𝟙 _ }
  obtain ⟨ψ⟩ := nonempty_lineBundleStack_hom (Over.forget (Spec k)) ((algSpec k).obj (op S))
    ((schemeToTimesGm W).obj z).fiber.2 b.fiber.2 (Scheme.Modules.pullbackUnitIso _ ≪≫ e.symm)
  let φ : ((schemeToTimesGm W).obj z).fiber ⟶ b.fiber :=
    (Discrete.eqToHom (Category.comp_id ((algSpec k).map f.op ≫ timesGmPoint x)), ψ)
  exact ⟨z, b, m, ⟨(Pseudofunctor.Grothendieck.fibreInclusion (schemeTimesGmPoints W) S).map φ⟩,
    (show (algebraMap x.base (Localization.Away t)).Smooth from
      RingHom.Smooth.holdsForLocalizationAway (Localization.Away t) t),
    (PrimeSpectrum.localization_away_comap_range (Localization.Away t) t).ge ht⟩

end SatakeTheory.RankOne.LanglandsStatement.RankOne

end
