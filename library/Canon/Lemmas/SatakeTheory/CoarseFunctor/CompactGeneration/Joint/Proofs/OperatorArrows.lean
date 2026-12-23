import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekGerbe
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Crystals

/-!
# Universal arrows of crystals from those of modules over the operators

Crystals on smooth affine schemes are complexes of modules over the operators, and pullback is the
derived inverse image. So a universal arrow between derived inverse images to a common scheme gives
one between the pullbacks of the crystals.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_isUniversalArrowTo_crystal`: on homotopy categories.
* `SatakeTheory.CoarseFunctor.Joint.exists_isUniversalArrow_pointMap`: for the points of a prestack.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack SSet Simplicial Opposite
open InfinityCat (IsUniversalArrow)
open DerivedGeometry.Prestack (QCoh underlyingPullback)
open LanglandsStatement (schemeDeRham)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Algebras

variable {A B C : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B]
  [Algebra k B] [Algebra.Smooth k B] [CommRing C] [Algebra k C] [Algebra.Smooth k C]

/-- A universal arrow to derived inverse image is one to pullback of crystals. -/
theorem exists_isUniversalArrowTo_crystal {f : A →ₐ[k] C} {g : B →ₐ[k] C}
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    {N : DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
    {η : (derivedPullback f).obj K ⟶ (derivedPullback g).obj N}
    (hη : (derivedPullback g).IsUniversalArrowTo η) :
    ∃ η' : (algHomPullback (deRhamSpec k) f).obj ((crystal k A).obj K) ⟶
        (algHomPullback (deRhamSpec k) g).obj ((crystal k B).obj N),
      (algHomPullback (deRhamSpec k) g).IsUniversalArrowTo η' :=
  ⟨(derivedPullbackCompCrystal f).inv.app K ≫
      (crystal k C).map η ≫ (derivedPullbackCompCrystal g).hom.app N,
    (Functor.IsUniversalArrowTo.precomp_iff _ _).2
      ((Functor.IsUniversalArrowTo.map_equivalence_iff (derivedPullbackCompCrystal g) η).2 hη)⟩

end Algebras

variable {X : ClassicalPrestack k} {a b c : X.obj}

/-- The same for edges of crystals on points of a prestack. -/
theorem exists_isUniversalArrow_pointMap (m₀ : a ⟶ c) (m₁ : b ⟶ c)
    [Algebra.Smooth k (X.p.obj a)] [Algebra.Smooth k (X.p.obj b)] [Algebra.Smooth k (X.p.obj c)]
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj a)))}
    {N : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj b)))}
    {η : (derivedPullback (X.p.map m₀).hom).obj K ⟶ (derivedPullback (X.p.map m₁).hom).obj N}
    (hη : (derivedPullback (X.p.map m₁).hom).IsUniversalArrowTo η)
    {x : (QCoh (schemeDeRham (pointSpec a)) : SSet.{u + 1}) _⦋0⦌}
    (hx : Nonempty ((crystal k (X.p.obj a)).obj K ≅ SSet.hoObj x)) :
    ∃ (B : (QCoh (schemeDeRham (pointSpec b)) : SSet.{u + 1}) _⦋0⦌)
      (u : Edge ((underlyingPullback (pointMap m₀)).app _ x)
        ((underlyingPullback (pointMap m₁)).app _ B)),
      IsUniversalArrow (underlyingPullback (pointMap m₁)) u := by
  obtain ⟨η', hη'⟩ := exists_isUniversalArrowTo_crystal hη
  obtain ⟨e⟩ := hx
  let i := (algHomPullback (deRhamSpec k) (X.p.map m₀).hom).mapIso e.symm
  exact Prestack.exists_isUniversalArrow_of_isUniversalArrowTo (pointMap m₁) _
    ((Functor.IsUniversalArrowTo.precomp_iff i.hom η').2 hη')

end SatakeTheory.CoarseFunctor.Joint

end
