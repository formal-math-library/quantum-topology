import Canon.Lemmas.LanglandsSatake.Fibre.PairingFamilies
import Canon.Lemmas.LanglandsSatake.Fibre.WindowKunnethSystem
import Canon.Lemmas.LanglandsSatake.Fibre.WindowPsi
import Canon.Lemmas.LanglandsSatake.Fibre.WindowSystem
import Canon.Lemmas.SatakeTheory.PinningPart2.Commute.CentralData

/-!
# The monoidal structure on cohomology at the windows of graphs

At the windows of graphs the modules of the objects are quasi-coherent, so products of classes out
of the point obey the Künneth formula; cohomology is the classes on the bottom windows, and the
determinant classes make the cups derivations.  So cohomology is monoidal as soon as the pairs
have transports, the left unit is normalised, degrees add, weights restrict and the exchange
lifts.

## Main results

* `SatakeTheory.exists_monoidal_cohomology_graph`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake LanglandsSatake.PairingWindows
open scoped TensorProduct

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [_root_.Module.Free ℤ X] [_root_.Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))
  [MonoidalCategory (ρ.SatakeCategory P)]
  (hdelta : IsDeltaAtBasePoint ρ P (𝟙_ (ρ.SatakeCategory P)))
  {psi : PsiFamily (systemMult ρ) (windowObj ρ P)} (he : IsEvenFamily psi)
  (hn : IsNaturalFamily (windowHom ρ P) psi)
  (ha : IsAssociativeFamily (windowHom ρ P) (isAssociativeMult_systemMult ρ) psi)

include hG hγ hdelta in
set_option linter.unusedSectionVars false in
-- this linter takes minutes on the statement
set_option maxHeartbeats 1600000 in
-- the inputs are read in the spelling of the system
/-- **Cohomology at the windows of graphs is monoidal**, from transports of pairs, the
normalisation of the left unit, degrees, weights and exchange. -/
theorem exists_monoidal_cohomology_graph
    (unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))
    (hunit : Function.Bijective fun r : k => r • unit)
    (transport : HasFamilyTransports P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
      (systemBottom P ρ γ hγ))
    (left_normalised : IsLeftNormalisedFamily P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
      (systemBottom P ρ γ hγ) unit)
    (hdegree : FamilyAddsDegrees P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
      (systemBottom P ρ γ hγ) unit)
    (hres : FamilyRestrictsWeights P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
      (systemBottom P ρ γ hγ) unit)
    (hexchange : FamilyLiftsExchange P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
      (systemBottom P ρ γ hγ) unit) :
    ∃ _ : (ρ.cohomology P γ).Monoidal,
      (ρ.cohomologyGrading P γ).IsMonoidal ∧
      (∀ wt : (ρ.cohomology P γ).Grading (X →+ ℤ),
        (∀ A l, wt.part A l = ρ.closureWeightPart P γ A l) → wt.IsMonoidal) ∧
      (∀ i, (ρ.cohomology P γ).IsMonoidalDerivation
        (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ))) ∧
      ∀ A B : ρ.SatakeCategory P, ∃ s : A ⊗ B ⟶ B ⊗ A,
        Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map s =
          (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
            Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A := by
  have hi : ∀ Q R, IsIso ((systemPoints k).iota Q R) := isIso_systemPoints_iota
  have hV : ∀ a b c e, IsIso ((smoothAssociatorSystem k).assocV (windowSpace ρ c e)
      (windowSpace ρ b c) (windowSpace ρ a b)) := fun _ _ _ _ => isIso_smoothAssocV _ _ _
  have hM : ∀ (A B D : ρ.SatakeCategory P) a b c e,
      IsIso ((smoothAssociatorSystem k).assocM (P := windowSpace ρ c e) (Q := windowSpace ρ b c)
        (R := windowSpace ρ a b) (windowObj ρ P A c e) (windowObj ρ P B b c)
        (windowObj ρ P D a b)) := fun _ _ _ _ _ _ _ => isIso_assocM _ _ _
  have hC : ∀ {Q R S : SmoothSpace k} (g : Q ⟶ R) (f : R ⟶ S) (h : Q ⟶ S) (e : g ≫ f = h)
      (K : S.Modules), IsIso (((smoothPullbackSystem k).compMap g f h e).app K) :=
    fun g f h e K =>
      ((transferPullbackCompareIso g.map f.map (congrArg SmoothSpace.Hom.map e)).app K).isIso_hom
  have hK := KunnethBijective.pointInputs (systemPoints k) rfl HEq.rfl
    kunnethBijective_smoothExternalSystem exists_bound_of_quasicoherentModules
  refine (exists_centralDerivationData ρ (P := P) γ hγ (smoothAssociatorSystem k)
    carriesPairing_smoothAssociatorSystem (systemMult ρ) fun _ _ _ => rfl).elim
    fun c h => h.elim fun c₁ h => h.elim fun c₂ h => ?_
  exact exists_monoidal_cohomology_of_families hG P ρ γ hγ hdelta
    (isAssociativeMult_systemMult ρ) (psi := psi) (by exact he) (by exact hn) (by exact ha)
    (systemBottom P ρ γ hγ) unit quasicoherentModules
    (by exact fun hA hB => quasicoherentModules_ext hA hB) (by exact hK.1) (by exact hK.2)
    (by exact exists_quasicoherentModules_windowObj)
    (by exact fun f => exists_windowBottom_natural ρ γ hγ _ f)
    (by exact fun A => exists_bijective_windowBottom ρ γ hγ _ hG A) hunit
    (by exact transport) (by exact left_normalised) (by exact hdegree) c (by exact h.1) c₁ c₂
    (by with_reducible exact h.2.1) (by exact h.2.2.1) (by exact h.2.2.2.1) (by exact h.2.2.2.2.1)
    (by exact hres) (by exact hexchange)

end SatakeTheory

end
