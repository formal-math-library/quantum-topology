import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.SatakeSemisimple
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.FromSemisimple

/-!
# Weight functors from convolution on cohomology

Once every realisation and family of fundamental classes has a monoidal structure on the category
by convolution and one on cohomology that adds degrees and weights, with the cups as derivations
and lifts of the exchange, the Satake category is semisimple, so the weight functors of `IC_m`
count components.

## Main results

* `LanglandsSatake.satakeWeightFunctors_of_monoidal`: `dim F_l(IC_m)` from these inputs.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry DirectSum

namespace SatakePackage.LanglandsSatake

open SatakePackage

open LanglandsStatement _root_.LanglandsStatement

attribute [local instance] SheafOfModules.hasExt MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

/-- **Weight functors of `IC_m` count components**, from convolution on cohomology. -/
theorem satakeWeightFunctors_of_monoidal {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.BorelTorus k H X)
    (hmon : ∀ (ρ : MatrixRealisation k H)
      [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
      [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] (d : ℕ → ℕ)
      (γ : ∀ n, Abelian.Ext (DModule.structureSheaf (ρ.latticeAmbient (n + 1) k)).obj
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj
          (DModule.structureSheaf (ρ.latticeAmbient n k)).obj) (d n)),
      (∀ n, IsFundamentalClass (γ n)) →
      ∃ _ : MonoidalCategory (ρ.SatakeCategory P),
        (∃ _ : MonoidalPreadditive (ρ.SatakeCategory P),
          MonoidalLinear k (ρ.SatakeCategory P)) ∧
        ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
        ∃ _ : (ρ.cohomology P γ).Monoidal,
          (ρ.cohomologyGrading P γ).IsMonoidal ∧
          (∀ wt : (ρ.cohomology P γ).Grading (X →+ ℤ),
            (∀ A l, wt.part A l = ρ.closureWeightPart P γ A l) → wt.IsMonoidal) ∧
          (∀ i, (ρ.cohomology P γ).IsMonoidalDerivation
            (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ))) ∧
          ∀ A B : ρ.SatakeCategory P, ∃ s : A ⊗ B ⟶ B ⊗ A,
            Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map s =
              (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
                Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A)
    (ρ : MatrixRealisation k H) (N : ℕ) :
    letI := zariskiTopologyPoints (loopQuotient k H)
    ∀ m : X →+ ℤ, P.IsDominant m → (ρ.schubertPoints P N m).Nonempty →
      (∃ A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)),
        ρ.IsIntersectionCohomology P N m A ∧ ρ.IsSatakeModule P N A) ∧
      ∀ A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)),
        ρ.IsIntersectionCohomology P N m A → ∀ l : X →+ ℤ,
          Finite (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) ∧
          Module.Finite k ((ρ.weightFunctor P N l).obj A) ∧
          Module.finrank k ((ρ.weightFunctor P N l).obj A) =
            Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) :=
  weightFunctors_of_isSemisimpleCategory hG P ρ N
    (isSemisimpleCategory_of_forall_monoidal hG P ρ fun d γ hγ => by
      obtain ⟨M, -, -, μ, -, hwt, hder, hswap⟩ := hmon ρ d γ hγ
      exact ⟨M, μ, hwt, hder, hswap⟩)

end SatakePackage.LanglandsSatake

end
