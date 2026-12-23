import Canon.Lemmas.MainEquivalence.Atlas.Proofs.StructureComplex
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ExponentialCharacter
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FreeAtlas
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.DirectImage
import Canon.Lemmas.MainEquivalence.CurveClasses.AffineParts
import Canon.Lemmas.MainEquivalence.Lines.Proofs.LineOperatorLaws
import Canon.Lemmas.MainEquivalence.MovingDivisors.PairsOver
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.UniversalCofibres

/-!
# Classes of degree two on affine spaces over an affine curve

Let `B` be a polynomial algebra over the functions `S` on an affine open part of a curve.  Inverse
image from `S` to `B` is full on complexes over the differential operators, and the functions `S`
have projective dimension at most one.  So the structure sheaf of the de Rham prestack of the
spectrum of `B` has no maps to its shift by two.

## Main results

* `SatakeTheory.MainEquivalence.subsingleton_hom_unitObject_shift_of_isFreeExtension`
* `MainEquivalence.eq_zero_of_isFreeExtension`: maps to the shift by two, for lines.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands DerivedGeometry
open DerivedGeometry.Prestack LanglandsSpectral LanglandsStatement
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open BunUnipotent (IsFreeExtension)

namespace SatakeTheory.MainEquivalence

/-- Objects of small projective dimension have no maps to high shifts. -/
theorem subsingleton_hom_singleFunctor_shift {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {X : C} {n : ℕ} [HasProjectiveDimensionLT X n] (Y : C) :
    Subsingleton ((DerivedCategory.singleFunctor C 0).obj X ⟶
      ((DerivedCategory.singleFunctor C 0).obj Y)⟦(n : ℤ)⟧) := by
  let := HasExt.standard C
  have := HasProjectiveDimensionLT.subsingleton X n n le_rfl Y
  exact (Abelian.Ext.homEquiv (X := X) (Y := Y) (n := n)).symm.subsingleton

variable {k : Type u} [Field k]

section Derived

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The functions, as the inverse image of the free module of the ground field. -/
abbrev functionsObject (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] :
    DerivedCategory (ModuleCat.{u} (differentialOperators k A)) :=
  (derivedPullback (Algebra.ofId k A)).obj (DerivedCategory.freeObject (differentialOperators k k))

/-- Functions of small projective dimension have no maps to high shifts. -/
theorem subsingleton_hom_functionsObject_shift {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] {m : ℕ} [HasProjectiveDimensionLT
      (ModuleCat.of (differentialOperators k A) (transferOperators k k A)) m] :
    Subsingleton (functionsObject k A ⟶ (functionsObject k A)⟦(m : ℤ)⟧) := by
  obtain ⟨e⟩ := nonempty_derivedPullback_freeObject_iso k k A
  have := subsingleton_hom_singleFunctor_shift (n := m)
    (X := ModuleCat.of (differentialOperators k A) (transferOperators k k A))
    (ModuleCat.of (differentialOperators k A) (transferOperators k k A))
  exact (e.homCongr ((shiftFunctor _ (m : ℤ)).mapIso e)).subsingleton

variable [CharZero k] {S B : CommAlgCat.{u} k} [Algebra.Smooth k S] {j : S ⟶ B} {n : ℕ}
  {x : Fin n → B} (hx : IsFreeExtension j x) {m : ℕ} [HasProjectiveDimensionLT
    (ModuleCat.of (differentialOperators k S) (transferOperators k k S)) m]

include hx

/-- The functions on affine spaces have no maps to high shifts if those on the base have none. -/
theorem subsingleton_hom_functionsObject_shift_of_isFreeExtension [Algebra.Smooth k B] :
    Subsingleton (functionsObject k B ⟶ (functionsObject k B)⟦(m : ℤ)⟧) := by
  obtain ⟨_, _⟩ := hx.full_faithful_derivedPullback
  have e : (derivedPullback j.hom).obj (functionsObject k S) ≅ functionsObject k B :=
    (derivedPullbackComp (Algebra.ofId k S) j.hom).app _ ≪≫
      eqToIso (congrArg (fun f => (derivedPullback f).obj _) (Subsingleton.elim _ _))
  have := subsingleton_hom_map_shift (derivedPullback j.hom)
    (subsingleton_hom_functionsObject_shift (k := k) (A := S) (m := m))
  exact (e.symm.homCongr ((shiftFunctor _ (m : ℤ)).mapIso e.symm)).subsingleton

/-- **The structure sheaf of an affine space** has no maps to high shifts if that of the base has
none. -/
theorem subsingleton_hom_unitObject_shift_of_isFreeExtension :
    Subsingleton (unitObject (affineBase B).deRham ⟶
      (unitObject (affineBase B).deRham)⟦(m : ℤ)⟧) := by
  have : Algebra.Smooth k B := hx.smooth_of_smooth
  have : Algebra.Smooth k ((affineBase B).p.obj (basePoint B)) := this
  have := isEquivalence_chartComplex (nonempty_unique_hom B)
  have h := subsingleton_hom_functionsObject_shift_of_isFreeExtension hx (m := m)
  obtain ⟨i⟩ := nonempty_chartComplex_structureSheaf_iso (basePoint B)
  obtain ⟨i'⟩ := nonempty_chartComplex_shift_iso (basePoint B) (unitObject (affineBase B).deRham) m
  have := (i.homCongr (i' ≪≫ (shiftFunctor _ (m : ℤ)).mapIso i)).subsingleton_congr.2 h
  exact (chartComplex (basePoint B)).map_injective.subsingleton

end Derived

end SatakeTheory.MainEquivalence

namespace MainEquivalence

open SatakeTheory.MainEquivalence

attribute [local instance] SatakeTheory.additiveColours RK1.hasShift_hoSheaves quasicategory_dgAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Classes of degree two vanish** on affine spaces over an affine open part of a curve. -/
theorem eq_zero_of_isFreeExtension {S B : CommAlgCat.{u} k}
    (s : (algSpec (.of k)).obj (op S) ⟶ X) [IsOpenImmersion s.left] {j : S ⟶ B} {n : ℕ}
    {x : Fin n → B} (hx : IsFreeExtension j x)
    {ℓ : SSet.hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
    (i : ℓ ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧)
    (f : 𝟙_ (sheafColours (affineBase B).deRham) ⟶
      StackLine.lineTwist ℓ (affineBase B).deRham) : f = 0 := by
  have : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    fun R _ _ => (DerivedCategory.nonempty_hasDerivedCategory _).some
  have := algebra_smooth_of_isOpenImmersion s
  have := hasProjectiveDimensionLT_of_isOpenImmersion s
  have h := subsingleton_hom_unitObject_shift_of_isFreeExtension hx (m := 2)
  obtain ⟨e⟩ := RK1.nonempty_iso_hoPullback_shift (toPoint (affineBase B).deRham) 2
  have h' := (((Iso.refl (unitSheaf (affineBase B).deRham)).homCongr
    ((hoPullback (toPoint (affineBase B).deRham)).mapIso i ≪≫ e)).subsingleton_congr).2 h
  exact (RankOne.colourClass_bijective (isCoCartesianFamily_moduleFamilyProj k)
    (Y := (affineBase B).deRham) (L := ℓ)).2.subsingleton.elim f 0

end MainEquivalence

end
