/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.Fibre.ConvolutionCohomology
import Canon.Lemmas.SatakeTheory.PinningPart2.CohomologyEquivalence
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.TwistedReaches

/-!
# Cocharacters reached by sums with quasi-minuscule ones

For a reductive group with a pinned dual group, the Schubert variety of `θ + μ` is reached whenever
that of `μ` is and `θ` is minimal among the nonzero dominant cocharacters above `0`. The statement
does not mention the monoidal structure by convolution that its proof uses.

## Main results

* `SatakeTheory.reachesSchubert_add_of_isDual`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry LanglandsStatement LanglandsSatake HopfAlgebra

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X} {O : Type u} [CommRing O]
  [HopfAlgebra k O] [ConnectedSpace (PrimeSpectrum O)] {Pd : Pinning k O (Module.Dual ℤ X)}
  {ρ : MatrixRealisation k H} {j : Fin ρ.count}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}

/-- **The Schubert variety of `θ + μ` is reached** if that of `μ` is and `θ` is minimal among the
nonzero dominant cocharacters above `0`. -/
theorem reachesSchubert_add_of_isDual (hG : IsReductive k H) (hGd : IsReductive k O)
    (hdual : P.IsDual Pd) (hj : ρ.IsAdjointRepresentation j) (hγ : ∀ n, IsFundamentalClass (γ n))
    (θ μ : X →+ ℤ) (h0 : θ ≠ 0) (hθ : P.IsDominant θ) (hcone : P.DominanceLE 0 θ)
    (hmin : ∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) (hμ : P.IsDominant μ)
    (hr : ReachesSchubert ρ P.toBorelTorus μ) : ReachesSchubert ρ P.toBorelTorus (θ + μ) := by
  obtain ⟨_, -, hconv, _, -, hwtmon, hder, hswap, -⟩ :=
    exists_convolution_monoidal_cohomology hG P.toBorelTorus ρ γ hγ
  obtain ⟨_, hbr, ⟨S, _, β, hS, hIC⟩, -⟩ := exists_pinnedEquivalence_cohomology hG hGd hdual ρ j
    γ hγ (exists_adjoint_cohomologyCupMap_ne_zero hG P.toBorelTorus ρ hγ hj)
    (hwtmon _ fun _ _ => rfl) hder hswap
  let _ : (ρ.cohomology P.toBorelTorus γ).Braided := { braided := hbr }
  exact reachesSchubert_add_of_reachesSchubert (wt := weightGrading ρ P.toBorelTorus γ hG hγ) hG hGd
    hdual hγ (ρ.commutesWithCup_determinantClass j γ) (fun _ _ => rfl) hS
    hconv.hasConvolutionMembers hIC hθ h0 hcone hmin hμ hr

end SatakeTheory

end
