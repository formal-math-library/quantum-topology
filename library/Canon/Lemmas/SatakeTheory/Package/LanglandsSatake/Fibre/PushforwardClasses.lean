import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GenericTransfer
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProjectionClasses

/-!
# Direct images along closed immersions and classes

On holonomic complexes the pushforward along a closed immersion is the direct image, which is
fully faithful by Kashiwara's equivalence.  So it is bijective on the classes of holonomic modules.

## Main results

* `LanglandsSatake.bijective_mapExactFunctor_pushforward`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory CategoryTheory.Abelian

noncomputable section

namespace SatakePackage.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {X Y : SmoothVariety k} (g : X ⟶ Y) [IsClosedImmersion (toSchemeHom g)]
  [Smooth X.obj.hom] [Smooth Y.obj.hom]
  [PreservesFiniteLimits (pushforwardDModule g.hom)]
  [PreservesFiniteColimits (pushforwardDModule g.hom)]

omit [IsAlgClosed k] in
include I in
/-- **The pushforward along a closed immersion is bijective on classes** of holonomic modules. -/
theorem bijective_mapExactFunctor_pushforward
    {M N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N) (n : ℕ) :
    Function.Bijective fun y : Ext M N n => y.mapExactFunctor (pushforwardDModule g.hom) := by
  obtain ⟨adj, h⟩ := I.closedAdj g ‹_›
  have hff : (P.holPush g).FullyFaithful := adj.fullyFaithfulLOfIsIsoUnit
  obtain ⟨e⟩ := nonempty_pushDerived_iso P g
  let Q := holonomicComplexes.{w} X.obj
  refine bijective_mapExactFunctor_of_bijective_map (pushforwardDModule g.hom) ?_
  let K₀ : Q.FullSubcategory := ⟨_, holonomicComplexes_single _ hM⟩
  let K₁ : Q.FullSubcategory := ⟨((singleFunctor _ 0).obj N)⟦(n : ℤ)⟧,
    ObjectProperty.IsStableUnderShiftBy.le_shift _ (holonomicComplexes_single _ hN)⟩
  exact (((hff.comp (holonomicComplexes.{w} Y.obj).fullyFaithfulι).ofIso e.symm).homEquiv
      (X := K₀) (Y := K₁)).bijective.comp
    (Q.fullyFaithfulι.homEquiv (X := K₀) (Y := K₁)).symm.bijective

end SatakePackage.LanglandsSatake

end
