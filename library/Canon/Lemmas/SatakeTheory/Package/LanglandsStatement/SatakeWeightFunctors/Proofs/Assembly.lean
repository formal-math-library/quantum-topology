import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.SatakeWeightFunctors.Proofs.OfPackage
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.CycleOpenStratum

/-!
# Weight functors with the cycles, from convolution on cohomology

The geometry of semi-infinite orbits in the Schubert varieties needs no input; the cohomological
assertions follow from semisimplicity, which a monoidal structure on cohomology gives.

## Main results

* `SatakeTheory.satakeWeightFunctors_cycles_of_monoidal`: all assertions from that structure.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry DirectSum LanglandsStatement

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] SheafOfModules.hasExt MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

/-- **The whole theorem on weight functors from convolution on cohomology**, the statement on
Mirković–Vilonen cycles included. -/
theorem satakeWeightFunctors_cycles_of_monoidal {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k]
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
    (∀ l m : X →+ ℤ, P.IsDominant m → P.grassmannianPoint l ∈ closure (P.arcOrbit m) →
      (P.semiInfiniteOrbit l ∩ P.arcOrbit m).Nonempty ∧
      ∃ d : ℕ, (2 * d : ℤ) = (l + m) P.twoRho ∧
        ∀ C ∈ irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)),
          pointsDimension (loopQuotient k H) (Subtype.val '' C) = d) ∧
    (∀ A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)),
      ρ.IsSatakeModule P N A →
        (∀ (l : X →+ ℤ) (j : ℤ), j ≠ l P.twoRho →
          Subsingleton ((compactDeRham (ρ.latticeAmbient N k)
            (ρ.isLocallyClosed_semiInfiniteCell P N l) j).obj A)) ∧
        (∀ l : X →+ ℤ, Function.Bijective ((ρ.weightFunctorToClosure P N l).app A).hom) ∧
        ∃ f : ∀ e : ℤ, ((pointPushforward (ρ.latticeAmbient N k) e).obj A) ≃ₗ[k]
            ⨁ l : {l : X →+ ℤ // l P.twoRho = e}, (ρ.weightFunctor P N l.1).obj A,
          ∀ (l : X →+ ℤ) (a : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A),
            ((ρ.weightFunctorToClosure P N l).app A).hom (f (l P.twoRho) a ⟨l, rfl⟩) =
              ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N l)
                (l P.twoRho)).app A).hom a) ∧
    ∀ m : X →+ ℤ, P.IsDominant m → (ρ.schubertPoints P N m).Nonempty →
      (∃ A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)),
        ρ.IsIntersectionCohomology P N m A ∧ ρ.IsSatakeModule P N A) ∧
      ∀ A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)),
        ρ.IsIntersectionCohomology P N m A → ∀ l : X →+ ℤ,
          Finite (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) ∧
          Module.Finite k ((ρ.weightFunctor P N l).obj A) ∧
          Module.finrank k ((ρ.weightFunctor P N l).obj A) =
            Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) :=
  letI := zariskiTopologyPoints (loopQuotient k H)
  ⟨fun _ _ hm hl => semiInfiniteOrbit_inter_closure_arcOrbit_pure hG P hm hl,
    fun _ hA => LanglandsSatake.weightClauses hG ρ P N hA,
    LanglandsSatake.satakeWeightFunctors_of_monoidal hG P hmon ρ N⟩

end SatakePackage.SatakeTheory

end
