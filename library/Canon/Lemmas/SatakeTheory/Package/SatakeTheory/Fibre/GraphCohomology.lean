import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.OfPairing
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.WindowReads
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.Commute.GraphActions

/-!
# Cohomology of a convolution pairing is monoidal

Let the Satake category have a monoidal structure with the delta object as unit and a universal
pairing, spelled by a family of classes on the windows of graphs.  The cohomology of the unit is a
line in degree zero, with which products add degrees.  Pairs have transports, weights restrict and
the exchange lifts.  So cohomology is monoidal, with the cups as derivations and lifts of the
exchange, as soon as the left unit is normalised.

## Main results

* `SatakeTheory.exists_monoidal_cohomology_of_pairing`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  SatakePackage.LanglandsStatement.MatrixRealisation LanglandsSatake SatakePackage.LanglandsSatake
  LanglandsSatake.PairingWindows SatakePackage.LanglandsSatake.PairingWindows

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
  (hγ : ∀ n, IsFundamentalClass (γ n)) [MonoidalCategory (ρ.SatakeCategory P)]
  (hdelta : IsDeltaAtBasePoint ρ P (𝟙_ (ρ.SatakeCategory P)))
  {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
  (hψ : IsUniversalPairing ρ P ψ)
  {psi : PsiFamily (systemMult ρ) (windowObj ρ P)} (he : IsEvenFamily psi)
  (hn : IsNaturalFamily (windowHom ρ P) psi)
  (ha : IsAssociativeFamily (windowHom ρ P) (isAssociativeMult_systemMult ρ) psi)
  (hpsi : ∀ A B : ρ.SatakeCategory P, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
    HEq (psi A B a b c) (ψ A B a b c))

include hG hdelta hψ hpsi in
/-- **Cohomology of a convolution pairing is monoidal**, and the actions of classes on the affine
Grassmannian commute with the cups on either factor, when the left unit is normalised for every
spanning element of the cohomology of the unit. -/
theorem exists_monoidal_cohomology_of_pairing
    (hleft : HasFamilyTransports P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
        (systemBottom P ρ γ hγ) →
      ∀ unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)),
        (Function.Bijective fun r : k => r • unit) →
        IsLeftNormalisedFamily P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
          (systemBottom P ρ γ hγ) unit) :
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
            t ≫ (F.obj A ◁ e'.app B) = (F.obj A ◁ e'.app B) ≫ t :=
  (exists_unit_of_pairing hG P ρ γ hγ hdelta hψ he hn ha hpsi).elim fun unit h =>
    (transports_weights_exchange_of_pairing ρ γ hγ he hn ha hG hψ hpsi).elim fun transport h' =>
      exists_monoidal_cohomology_graph_actions hG P ρ γ hγ hdelta he hn ha unit h.1 transport
        (hleft transport unit h.1) h.2.2 (h' unit h.1 h.2.1).1 (h' unit h.1 h.2.1).2

end SatakePackage.SatakeTheory

end
