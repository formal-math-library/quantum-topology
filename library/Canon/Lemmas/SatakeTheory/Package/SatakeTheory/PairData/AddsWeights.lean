import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowPairWeights
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.RestrictsWeights
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.Reads

/-!
# Readings of a pair add degrees and weights

At a point of the line other than the origin an injective reading of a pair adds degrees and, where
the elements have the degree of the sum, weights, if the cohomology of both objects lies in degrees
of one parity.

## Main results

* `SatakeTheory.PairReads.addsWeights`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake SatakePackage.LanglandsSatake HopfAlgebra

open scoped Polynomial TensorProduct

open Polynomial (X C)

namespace SatakePackage.SatakeTheory

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_line smooth_latticeAmbient_baseOver smooth_prod
  smooth_coordinates smooth_graphAmbient_baseOver quasiCompact_graphAmbient_baseOver
  smooth_smoothVariety smooth_prodObj quasiCompact_prodObj HasFiniteBiproducts.of_hasFiniteProducts
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback smooth_prodVariety
  quasiCompact_prodVariety smooth_ambientPair smooth_baseOver preservesFiniteLimits_latticeSlice
  preservesFiniteColimits_latticeSlice additive_latticeSlice linear_latticeSlice
  preservesFiniteLimits_levelSlice preservesFiniteColimits_levelSlice additive_levelSlice
  linear_levelSlice

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hR : IsReductive k H) {ρ : MatrixRealisation k H}
  {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ] [_root_.Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  {hγ : ∀ n, IsFundamentalClass (γ n)} [MonoidalCategory (ρ.SatakeCategory P)]
  {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra k[X] R'] [IsScalarTower k k[X] R']
  [IsLocalization.Away (X : k[X]) R'] [Algebra.Smooth k R']
  {A B : ρ.SatakeCategory P} {N a b : ℕ} {t : k} (ht : t ≠ 0)
  {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
  {κ₀ : Z ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k))}
  [IsIso κ₀] (eZ : structureModule (graphAmbient ρ 0 b) ≅ Z)
  {γ₀ : Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X]))
    ((sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj Z) 1}
  (hγ₀ : γ₀ = (sliceClass (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).comp
    (Ext.mk₀ ((sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).map eZ.hom)) (add_zero 1))
  (hA : HasSatakeLevel ρ P A N) (hB : HasSatakeLevel ρ P B a) (hAB : HasSatakeLevel ρ P (A ⊗ B) b)
  (hparA : ∃ s, ∀ e, (ρ.cohomologyGrading P γ).part A e ≠ ⊥ → Even (e - s))
  (hparB : ∃ s, ∀ e, (ρ.cohomologyGrading P γ).part B e ≠ ⊥ → Even (e - s))

set_option linter.unusedSectionVars false in
-- the linter does not finish on the proof term
include hR ht hγ₀ hA hB hAB hparA hparB in
/-- **Readings of a pair at a point other than the origin add weights.** -/
theorem PairReads.addsWeights {r : (ρ.cohomology P γ).obj (A ⊗ B) →
      (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj B}
    (hr : PairReads ρ γ hγ R' A B N a b t κ₀ γ₀ r) (hinj : Function.Injective r) :
    AddsWeights r := by
  cases hr with
  | intro hb hs hq ψ hψ σ₀ hσ₀ hL hsub hquot θR θ₀ hg₀ hmono hcut θ₁ hg₁ f₀ e he v G hG hdeg κ hκ f₁ =>
  have h := Internal.windowReading_clauses (P := P) ρ γ hγ (bottomTheta ρ) hR hb A B (A ⊗ B) σ₀ hs hq ψ
    hσ₀ ht hL θR hmono θ₁ hg₁ hcut v G hG hdeg κ hκ κ₀ eZ γ₀ hγ₀ hg₀ _
    (θ₀.hom ≫ (sliceImage _ _).map f₀)
    (by rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]) e he f₁ _ hinj (fun _ => rfl)
    (fun n hn => (hA.2 n hn).1) (fun n hn => (hB.2 n hn).1) (fun n hn => (hAB.2 n hn).1) hA.1 hB.1
    hAB.1 (isHolonomicDModule_graphLift ρ (hAB.2 b le_rfl).1.1) hparA hparB
  exact ⟨h.1, h.2⟩

end SatakePackage.SatakeTheory

end
