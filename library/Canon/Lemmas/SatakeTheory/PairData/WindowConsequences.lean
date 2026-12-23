/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.PairData.Reads
import Canon.Lemmas.SatakeTheory.PairData.WindowExchanges
import Canon.Lemmas.SatakeTheory.PairData.WindowWeights

/-!
# What follows when all pairs are read on the windows of graphs

At the windows of graphs let all pairs with one first object be read along one transport of it.
Then the pairs have transports, weights restrict in products, and the exchange of the factors lifts.

## Main results

* `SatakeTheory.HasFamilyReads.transports_weights_exchange`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake LanglandsSatake.PairingWindows HopfAlgebra
open scoped Polynomial
open Polynomial (X C)

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_line smooth_latticeAmbient_baseOver smooth_prod
  smooth_coordinates smooth_graphAmbient_baseOver quasiCompact_graphAmbient_baseOver
  smooth_smoothVariety smooth_prodObj quasiCompact_prodObj HasFiniteBiproducts.of_hasFiniteProducts
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback
  smooth_prodVariety quasiCompact_prodVariety smooth_ambientPair smooth_baseOver
  preservesFiniteLimits_latticeSlice preservesFiniteColimits_latticeSlice additive_latticeSlice
  linear_latticeSlice preservesFiniteLimits_levelSlice preservesFiniteColimits_levelSlice
  additive_levelSlice linear_levelSlice

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {ρ : MatrixRealisation k H}
  {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ] [_root_.Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  {hγ : ∀ n, IsFundamentalClass (γ n)} [MonoidalCategory (ρ.SatakeCategory P)]
  {psi : PsiFamily (space := windowSpace ρ) (systemMult ρ) (windowObj ρ P)}
  {he : IsEvenFamily psi} {hn : IsNaturalFamily (windowHom ρ P) psi}
  {ha : IsAssociativeFamily (windowHom ρ P) (isAssociativeMult_systemMult ρ) psi}
  {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra k[X] R'] [IsScalarTower k k[X] R']
  [IsLocalization.Away (X : k[X]) R'] [Algebra.Smooth k R']
  {Z : ∀ b, SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
  {κ₀ : ∀ b, Z b ⟶ (modulePullback (graphLattice ρ 0 b)).obj
    (structureModule (ρ.latticeAmbient b k))}
  [∀ b, IsIso (κ₀ b)] (eZ : ∀ b, structureModule (graphAmbient ρ 0 b) ≅ Z b)
  {γ₀ : ∀ b, Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X]))
    ((sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj (Z b)) 1}
  (hγ₀ : ∀ b, γ₀ b = (sliceClass (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).comp
    (Ext.mk₀ ((sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).map (eZ b).hom)) (add_zero 1))

include hG hγ₀ in
/-- **What follows when all pairs are read**, with the functions read in any isomorphic modules: the
pairs have transports, and for every spanning element of the cohomology of the unit in degree zero
weights restrict and the exchange lifts. -/
theorem HasFamilyReads.transports_weights_exchange
    {n : ρ.SatakeCategory P → ρ.SatakeCategory P → ℕ}
    (hread : HasFamilyReads (F := ρ.cohomology P γ) (systemBottom P ρ γ hγ)
      (isAssociativeMult_systemMult ρ) he hn ha n
      fun A B a N t r => PairReads ρ γ hγ R' A B N a (N + a) t (κ₀ (N + a)) (γ₀ (N + a)) r) :
    HasFamilyTransports P ρ γ (isAssociativeMult_systemMult ρ) he hn ha (systemBottom P ρ γ hγ) ∧
      ∀ unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)),
        (Function.Bijective fun r : k => r • unit) →
        unit ∈ (ρ.cohomologyGrading P γ).part (𝟙_ _) 0 →
          FamilyRestrictsWeights P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
            (systemBottom P ρ γ hγ) unit ∧
          FamilyLiftsExchange P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
            (systemBottom P ρ γ hγ) unit :=
  ⟨hread.hasFamilyTransports, fun _ h h₀ =>
    ⟨familyRestrictsWeights_of_pairReads hG eZ hγ₀ h h₀ hread,
      familyLiftsExchange_of_pairReads hG eZ hγ₀ h hread⟩⟩

end SatakeTheory

end
