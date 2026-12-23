import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.BoundedImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.HomologyIn
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Mathlib.CategoryTheory.ObjectProperty.EpiMono

/-!
# Bounded complexes with cohomology in a class

The bounded complexes with cohomology in a class are stable under shifts and contain the members of
a class closed under subobjects.  A fully faithful exact functor reflects them, and is bijective on
their morphisms if it is so on extensions.

## Main results

* `SatakeTheory.boundedHomologyIn_of_mapDerivedCategory`
* `SatakeTheory.bijective_map_of_bounded`
-/

universe w w' t t' v v' u₁ u₂

open CategoryTheory Limits DerivedCategory

namespace SatakeTheory

variable {C : Type u₁} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {D : Type u₂} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{t'} D]

/-- A fully faithful exact functor reflects bounded objects and classes of cohomology. -/
theorem boundedHomologyIn_of_mapDerivedCategory (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {S : ObjectProperty D}
    [S.IsClosedUnderIsomorphisms] {A : DerivedCategory C}
    (hA : boundedHomologyIn S (F.mapDerivedCategory.obj A)) :
    boundedHomologyIn (S.inverseImage F) A := by
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hH⟩ := hA
  refine ⟨⟨⟨a, (isGE_iff _ _).2 fun i hi => ?_⟩, b, (isLE_iff _ _).2 fun i hi => ?_⟩,
    fun i => S.prop_of_iso ((F.mapDerivedHomologyIso i).app A) (hH i)⟩
  · exact IsZero.of_full_of_faithful_of_isZero F _ ((isZero_of_isGE _ a i hi (hX := ha)).of_iso
      ((F.mapDerivedHomologyIso i).app A).symm)
  · exact IsZero.of_full_of_faithful_of_isZero F _ ((isZero_of_isLE _ b i hi (hX := hb)).of_iso
      ((F.mapDerivedHomologyIso i).app A).symm)

/-- An exact functor bijective on extensions is bijective on maps of bounded objects. -/
theorem bijective_map_of_bounded [HasExt.{w} C] [HasExt.{w'} D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ M N n, Function.Bijective (F.mapExtAddHom M N n)) {M N : DerivedCategory C}
    (hM : TStructure.t.bounded M) (hN : TStructure.t.bounded N) :
    Function.Bijective (F.mapDerivedCategory.map : (M ⟶ N) → _) := by
  obtain ⟨_, _⟩ := FurtherTheory.full_and_faithful_bounded F hF
  let M' : DerivedCategory.Bounded C := ⟨M, hM⟩
  let N' : DerivedCategory.Bounded C := ⟨N, hN⟩
  exact (Function.Bijective.of_comp_iff _
    (TStructure.t.bounded.fullyFaithfulι.map_bijective M' N')).1
      ((Functor.FullyFaithful.ofFullyFaithful (Bounded.ι ⋙ F.mapDerivedCategory)).map_bijective
        M' N')

instance {S : ObjectProperty C} [S.IsClosedUnderIsomorphisms] :
    (boundedHomologyIn S).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun _ h => ⟨TStructure.t.bounded.le_shift n _ h.1, fun i =>
    S.prop_of_iso (((homologyFunctor C 0).shiftIso n i (n + i) rfl).app _).symm (h.2 (n + i))⟩⟩

/-- An object of a class closed under subobjects has bounded cohomology in it. -/
theorem boundedHomologyIn_single {S : ObjectProperty C} [S.IsClosedUnderSubobjects] {M : C}
    (hM : S M) (n : ℤ) : boundedHomologyIn S ((singleFunctor C n).obj M) := by
  have h0 {Z : C} (hZ : IsZero Z) : S Z :=
    have := hZ.mono (0 : Z ⟶ M)
    S.prop_of_mono (0 : Z ⟶ M) hM
  refine ⟨⟨⟨n, inferInstance⟩, n, inferInstance⟩, fun i => ?_⟩
  rcases lt_trichotomy i n with hi | rfl | hi
  · exact h0 (isZero_of_isGE _ n i hi)
  · exact S.prop_of_iso ((singleFunctorCompHomologyFunctorIso _ i).app M).symm hM
  · exact h0 (isZero_of_isLE _ n i hi)

end SatakeTheory
