import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.AffineInclusions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.GeneratingMap
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ProjectionDuality

/-!
# Sections of crystals over an affine factor

Let `V` be a crystal on a prestack `Z` and `M` one on the product of `Z` with a smooth affine scheme
`U`, such that maps to `V` are maps to `M` from products with the free module over the operators of
`U`.  Then `V` is the direct image of the sections of `M` over `U`.  Integrals over a proper
prestack of products with certain crystals are of this kind.

## Main definitions

* `SatakeTheory.Transforms.IsDualPair`: duality for crystals on the target of a perfect cover.
* `SatakeTheory.Transforms.IsSectionCrystal`: crystals that give the sections over an affine part.
* `SatakeTheory.Transforms.AreSections`: direct images of sections over an affine factor.
* `SatakeTheory.Transforms.IsOpenCover`: covers by two affine open parts.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.ClassicalPrestack
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint LanglandsSpectral
  SatakeTheory.CoarseFunctor.Vanishing LanglandsSpectral.RankOne
open CategoryTheory.Limits (IsZero)
open DerivedCategory (singleFunctor)
open DerivedGeometry.Prestack (pullbackColourMap Hom.points)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]

/-- Sheaves `N` and `N'` on the target of a perfect cover that are dual to each other: they are
induced from a sheaf with a dual, and from this dual with the inverse dualising twist. -/
def IsDualPair {T : Prestack k} (N N' : sheafColours T) : Prop :=
  haveI := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  ∃ (Y : Prestack k) (q : Y ⟶ T) (Q P P' : ColoursQCoh hm Y)
    (θ : P ⟶ (pullbackColourMap hm q).obj N) (θ' : P' ⊗ Q ⟶ (pullbackColourMap hm q).obj N'),
      IsPerfectCover q ∧ IsInverseDualising Q ∧ Nonempty (ExactPairing P' P) ∧
        (pullbackColourMap hm q).IsUniversalArrowTo θ ∧
          (pullbackColourMap hm q).IsUniversalArrowTo θ'

/-- The charts `w₀` and `w₁` are affine open parts that cover a prestack, and `w` is their
intersection. -/
structure IsOpenCover {Γ : ClassicalPrestack k} {w₀ w₁ w : Γ.obj} (f₀ : w₀ ⟶ w) (f₁ : w₁ ⟶ w) :
    Prop where
  isAffineInclusion₀ : IsAffineInclusion (deRhamMap (pointPrestack w₀))
  isAffineInclusion₁ : IsAffineInclusion (deRhamMap (pointPrestack w₁))
  isAffineInclusion : IsAffineInclusion (deRhamMap (pointPrestack w))
  etale : (Γ.p.map f₀).hom.toRingHom.Etale
  isPullback : IsPullback (Hom.points (deRhamMap (affineMap (Γ.p.map f₀))))
    (Hom.points (deRhamMap (affineMap (Γ.p.map f₁)))) (Hom.points (deRhamMap (pointPrestack w₀)))
      (Hom.points (deRhamMap (pointPrestack w₁)))
  isZero {K : Crystals Γ} (h₀ : IsZero ((Crystals.pull (pointPrestack w₀)).obj K))
    (h₁ : IsZero ((Crystals.pull (pointPrestack w₁)).obj K)) : IsZero K

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The crystal `N` is the tensor product of the functions on an affine open part with the dual of a
crystal that is free there. -/
def IsSectionCrystal {Γ : ClassicalPrestack k} (w : Γ.obj) [Algebra.Smooth k (Γ.p.obj w)]
    (N : Crystals Γ) : Prop :=
  ∃ (P P' J : Crystals Γ) (ε : (Crystals.pull (pointPrestack w)).obj J ⟶ 𝟙_ _),
    IsDualPair P P' ∧ IsAffineInclusion (deRhamMap (pointPrestack w)) ∧
      Nonempty ((Crystals.pull (pointPrestack w)).obj P ≅ freeCrystal (Γ.p.obj w)) ∧
        (∀ Z, Function.Bijective fun f : Z ⟶ J => (Crystals.pull (pointPrestack w)).map f ≫ ε) ∧
          Nonempty (N ≅ J ⊗ P')

variable {B : CommAlgCat.{u} k} [Algebra.Smooth k B]

/-- Right multiplication by a function on the free module over the operators. -/
def freeEnd (r : B) : freeCrystal B ⟶ freeCrystal B :=
  (Crystals.ofStable (affinePoints B)).map ((crystal k B).map ((singleFunctor _ 0).map
    (ModuleCat.ofHom (LinearMap.toSpanSingleton (differentialOperators k B)
      (differentialOperators k B) (mulOperator (k := k) r)))))

/-- The crystal `V` is the direct image of the sections of `M` over the affine scheme. -/
def AreSections {E Z : ClassicalPrestack k} {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {t : E.toBasedCategory ⥤ᵇ (affinePoints B).toBasedCategory} {V : Crystals Z} {M : Crystals E}
    (θ : (Crystals.pull s).obj V ⊗ (Crystals.pull t).obj (freeCrystal B) ⟶ M) : Prop :=
  ∀ G, Function.Bijective fun f : G ⟶ V => (Crystals.pull s).map f ▷ _ ≫ θ

end SatakeTheory.Transforms

end
