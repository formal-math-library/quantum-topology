import Canon.Lemmas.Subfactor.HilbertEven.Equivalence
import Canon.Subfactor.EvenPartAlgebra.Proofs

/-!
# A subfactor from a fusion category, by bimodules of Hilbert spaces

The theorem `Subfactor.exists_isIrreducible_of_internalEnd` describes the even part of a subfactor
by algebraic bimodules with inner products. Here it is stated for the bimodules of Hilbert spaces
that `L²(R)` generates, with the adjoint operators as the dagger.

## Main results

* `Subfactor.exists_hilbertEvenPart_of_internalEnd`: the theorem.
-/

open scoped ENNReal

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat VonNeumannAlgebra

namespace Subfactor

/-- **The subfactor of a fusion category, a module category and a simple object, by bimodules of
Hilbert spaces.** Let `A` be the algebra of internal endomorphisms of a simple object of a unitary
module category over a unitary fusion category `C`. There is an irreducible subfactor `N ≤ R` of the
hyperfinite factor of type II₁, of finite depth and of index `FPdim A`, such that the fusion
subcategory of `C` that `A` generates, with the dagger of `C`, is unitarily monoidally equivalent to
the category of the `N`-`N`-bimodules that `L²(R)` generates, by an equivalence that takes the
algebra `A` to the algebra `L²(R)`. -/
theorem exists_hilbertEvenPart_of_internalEnd
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
    (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
    [IsSemisimple M] [DaggerCategory M] [IsCStarModuleCategory C M] (X : M) [Simple X]
    (A : InternalEnd C X) :
    ∃ (H : Type w) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N R : VonNeumannAlgebra H) (hNR : N ≤ R), N.IsIIOneFactor ∧ R.IsIIOneFactor ∧
      R.IsHyperfiniteB ∧ IsIrreducible N R ∧
      IsFiniteDepth (Subalgebra.comap R.toSubalgebra.val N.toSubalgebra) ∧
      jonesIndex N R = ENNReal.ofReal (FPdim A.obj) ∧
      ∀ (S : StandardForm N) (T : StandardForm R),
        ∃ (_ : (fusionClosure ℂ (ObjectProperty.singleton A.obj)).IsMonoidal)
          (_ : DaggerCategory (fusionClosure ℂ (ObjectProperty.singleton A.obj)).FullSubcategory)
          (F : (fusionClosure ℂ (ObjectProperty.singleton A.obj)).FullSubcategory ⥤
            HilbertEvenPart hNR S T) (_ : F.Monoidal)
          (a : MonObj (HilbertEvenPart.generator hNR S T)),
          IsDaggerFunctor (fusionClosure ℂ (ObjectProperty.singleton A.obj)).ι ∧
          IsUnitaryMonoidalEquivalence F ∧ IsStandardAlgebra hNR S T a ∧
          ∃ m : Mon (fusionClosure ℂ (ObjectProperty.singleton A.obj)).FullSubcategory,
            Nonempty (F.mapMon.obj m ≅ { X := _, mon := a }) ∧
            Nonempty ((fusionClosure ℂ (ObjectProperty.singleton A.obj)).ι.mapMon.obj m ≅
              ({ X := A.obj, mon := A.monObj } : Mon C)) := by
  obtain ⟨H, _, _, _, N, R, hN, hR, hNR, hfin, h1, h2, h3, -, ⟨-, _, _, L, h4, m, h5, h6⟩, h7⟩ :=
    (exists_isIrreducible_of_internalEnd_proved C M X).2 A
  refine ⟨H, _, _, _, N, R, hNR, hN, hR, h1, h2, h3, h7, fun S T => ?_⟩
  obtain ⟨F, hF, a, h8, h9, h10⟩ :=
    (exists_unitaryMonoidalEquivalence_iff hN hR hNR hfin S T m).1 ⟨L, h5⟩
  exact ⟨_, _, F, hF, a, h4, h8, h9, m, h10, h6⟩

end Subfactor
