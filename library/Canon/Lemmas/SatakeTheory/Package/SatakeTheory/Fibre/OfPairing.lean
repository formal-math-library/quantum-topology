import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.UnitLine
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.AddsDegrees

/-!
# The unit and the degrees of a convolution pairing

Let the Satake category have a monoidal structure with the delta object as unit and a universal
pairing, spelled by a family of classes on the windows of graphs. The cohomology of the unit is
then a line in degree zero, and the products add degrees.

## Main results

* `SatakeTheory.exists_unit_of_pairing`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake SatakePackage.LanglandsSatake LanglandsSatake.PairingWindows
  SatakePackage.LanglandsSatake.PairingWindows

namespace SatakePackage.SatakeTheory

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
/-- **The unit and the degrees of a convolution pairing**: a spanning element of degree zero of the
cohomology of the unit, with which the products add degrees. -/
theorem exists_unit_of_pairing :
    ∃ unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)),
      (Function.Bijective fun r : k => r • unit) ∧
      unit ∈ (ρ.cohomologyGrading P γ).part (𝟙_ _) 0 ∧
      FamilyAddsDegrees P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
        (systemBottom P ρ γ hγ) unit := by
  have heven : ∀ A B : ρ.SatakeCategory P, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
      HEq (psi A B a b c) (evenPairing ψ A B a b c) := fun A B => by
    obtain ⟨n, h⟩ := hpsi A B
    obtain ⟨m, h'⟩ := exists_evenPairing_eq hψ A B
    exact ⟨n + m, fun a b c hb hc => (h a b c (by omega) (by omega)).trans
      (heq_of_eq (h' a b c (by omega) (by omega)).symm)⟩
  refine (exists_bijective_smul_cohomology_of_delta ρ P γ hγ hdelta).elim fun unit hunit => ?_
  have hunit₀ : unit ∈ (ρ.cohomologyGrading P γ).part (𝟙_ _) 0 :=
    (cohomologyGrading_zero_of_isDeltaAtBasePoint hG P ρ γ hγ hdelta).ge trivial
  exact ⟨unit, hunit, hunit₀,
    familyAddsDegrees_systemBottom hγ hψ heven (isAssociativeMult_systemMult ρ) he hn ha hunit₀⟩

end SatakePackage.SatakeTheory

end
