import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Convolution.GraphUniversal
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Convolution.MonoidalWitness
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.GraphCohomology
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.GraphFamiliesOfClosure
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.GraphLeftNormalised
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.GraphRealisation

/-!
# Convolution with its monoidal cohomology

The windows on the graphs have universal classes, the delta object is a unit with a normalised step,
and the closed windows give the Satake category a monoidal structure by convolution.  Cohomology is
monoidal for this structure: degrees and weights add, the cups are derivations and the exchange
lifts.

## Main results

* `SatakeTheory.exists_convolution_monoidal_cohomology`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  SatakePackage.LanglandsStatement.MatrixRealisation LanglandsSatake SatakePackage.LanglandsSatake
  LanglandsSatake.PairingWindows

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [_root_.Module.Free ℤ Λ] [_root_.Module.Finite ℤ Λ] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H Λ) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

include hG hγ in
/-- **Convolution makes the Satake category monoidal with monoidal cohomology.** -/
theorem exists_convolution_monoidal_cohomology :
    ∃ _ : MonoidalCategory (ρ.SatakeCategory P),
      (∃ _ : MonoidalPreadditive (ρ.SatakeCategory P),
        MonoidalLinear k (ρ.SatakeCategory P)) ∧
      ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
      ∃ _ : (ρ.cohomology P γ).Monoidal,
        (ρ.cohomologyGrading P γ).IsMonoidal ∧
        (∀ wt : (ρ.cohomology P γ).Grading (Λ →+ ℤ),
          (∀ A l, wt.part A l = ρ.closureWeightPart P γ A l) → wt.IsMonoidal) ∧
        (∀ i, (ρ.cohomology P γ).IsMonoidalDerivation
          (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ))) ∧
        (∀ A B : ρ.SatakeCategory P, ∃ s : A ⊗ B ⟶ B ⊗ A,
          Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map s =
            (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
              Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A) ∧
        ∀ (i : Fin ρ.count) (e : ℕ) (x : Paired.LevelClasses ρ e) η, Paired.IsActionOf ρ γ P x η →
          ∀ A B : ρ.SatakeCategory P,
            let F := ρ.cohomology P γ
            let e' := ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ)
            let t := Functor.LaxMonoidal.μ F A B ≫ η.app (A ⊗ B) ≫ Functor.OplaxMonoidal.δ F A B
            t ≫ (e'.app A ▷ F.obj B) = (e'.app A ▷ F.obj B) ≫ t ∧
              t ≫ (F.obj A ◁ e'.app B) = (F.obj A ◁ e'.app B) ≫ t := by
  obtain ⟨U⟩ := nonempty_universal_graph hG ρ P isPentagon_smoothAssociatorSystem
  obtain ⟨one, hone, hdelta, ⟨β⟩⟩ := exists_delta_unit hG U
  obtain ⟨step, hnat, hstep⟩ :=
    exists_hasNormalisedStep_graph hγ β (hasGraphStep hone hG U hdelta hγ)
  let T := satakeClosure hG ρ P U.product one hone β step hnat
  letI M := T.monoidalCategory
  obtain ⟨hlin, hconv, hunit⟩ := convolution_clauses hG U one hone β step hnat hdelta
  obtain ⟨ψ, psi, hψ, he, hn, ha, hpsi, hfam⟩ := exists_graphFamilies_areFamiliesOfClosure ρ P T
  exact ⟨M, hlin, hconv,
    exists_monoidal_cohomology_of_pairing hG P ρ γ hγ hunit hψ.2.1 he hn ha hpsi
      fun transport unit hu =>
        isLeftNormalisedFamily_graph hG P ρ γ hγ he hn ha T rfl hfam hstep transport unit hu⟩

end SatakePackage.SatakeTheory

end
