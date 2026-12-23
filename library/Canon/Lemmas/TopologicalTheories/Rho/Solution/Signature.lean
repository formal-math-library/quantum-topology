/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DehnSurgery.KnotFillingAbelianization
import Canon.Lemmas.TopologicalTheories.Rank.Survival.BoundaryCycle
import Canon.Lemmas.TopologicalTheories.Rho.Seam.Nondegenerate
import Canon.Lemmas.TopologicalTheories.Rho.Solution.BoundaryTorsion
import Canon.Lemmas.TopologicalTheories.Rho.Solution.ZeroSignature

/-!
# The twisted signature of a solution

Let an `H₁`-bordism have dual classes of the levels `n` and `b`, and let its boundary have infinite
cyclic first homology, as a zero surgery has.  Then its twisted signature over a
poly-torsion-free-abelian group with trivial `n`-th derived subgroup is zero.  The boundary of a
relative fundamental cycle generates the local homology of the boundary, so the twisted cup form
there is non-degenerate.

## Main results

* `FarTopology.Rho.exists_isotropic_rowsIndependent`: the isotropic half.
* `FarTopology.Rho.hasPairingSignature_zero_solution`: the signature.
-/

open Supplements CategoryTheory Simplicial AlgebraicTopology SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank TopologicalFour.LTwo
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.Rho

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W] [CompactSpace M]
  {Γ : Type} [Group Γ] [NoZeroDivisors (MonoidAlgebra ℂ Γ)] {n b : ℕ} {i : C(M, W)}
  (hi : IsH1Bordism i) (hL : HasDualClasses n b W) (hG : Group.IsPolyTorsionFreeAbelian Γ)
  (hΓ : derivedSeries Γ n = ⊥) {a : singularCochain W Γ 1} (ha : IsGroupCocycle a)
  {z : singularChain W 4} (hz : IsRelativeFundamentalCycle z)
include hi hL hG hΓ ha hz

/-- **Half of the second homology is isotropic with independent rows**: the twisted cocycles of
the Lagrangian, half as many as the second Betti number. -/
theorem exists_isotropic_rowsIndependent [PathConnectedSpace M] {x₀ : M}
    (E : Abelianization (FundamentalGroup M x₀) ≃* Multiplicative ℤ) :
    ∃ (k : ℕ) (x : Fin k → equivariantCocycles a (boundary 4 W)),
      Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 * k ∧
      (∀ j l, cocyclePairing a z (boundary 4 W) (x j) (x l) = 0) ∧
      RowsIndependent (cocyclePairing a z (boundary 4 W)) x := by
  obtain ⟨k, x, ψ, hk, hiso, hψ, hpair⟩ := exists_isotropicCocycles hi hL hΓ ha hz
  refine ⟨k, x, hk, hiso, ?_⟩
  by_cases h : ∃ (w : W) (γ : Path w w), a (ofPath γ) ≠ 1
  · obtain ⟨w, γ, hγ⟩ := h
    have hW := hi.1.1
    have := hi.1.2.1
    have := hW.t2Space
    have := hW.1
    have : T2Space M := hi.2.2.1.t2Space
    have : SecondCountableTopology M := hi.2.2.1.secondCountableTopology
    obtain ⟨zM, -, hzM, hgen⟩ := Rank.exists_boundaryCycle hW hi.2.2.1 hi.2.2.2.1 hz
    exact rowsIndependent_of_torsion hi hG ha hz (fun l => (hψ l).1) hpair fun y hy =>
      exists_relative_cocycle E hi hG ha hΓ γ hγ hzM
        (isSeamNondegenerate (Rank.exists_chart_of_range_eq_boundary hi.2.2.1 hi.2.2.2.1)
          ⟨hzM, fun y c hc => (hgen y).2 c hc⟩
          (hasFolnerSets_of_isPolyTorsionFreeAbelian hG) (isGroupCocycle_pullCochain ha i)) hy
  · push Not at h
    have := hi.2.1
    obtain ⟨w⟩ : Nonempty W := inferInstance
    exact rowsIndependent_of_trivial hi hG ha (h w) hψ hpair

/-- **The twisted signature of a solution of a zero surgery is zero.** -/
theorem hasPairingSignature_zero_solution [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    (hfill : DehnSurgery.IsKnotFilling T 0 1 M) :
    HasPairingSignature (cocyclePairing a z (boundary 4 W)) 0 := by
  have := hi.1.2.1
  have := hfill.pathConnectedSpace
  obtain ⟨x₀⟩ : Nonempty M := PathConnectedSpace.nonempty
  obtain ⟨E⟩ := hfill.nonempty_abelianization_mulEquiv_zmod x₀
  obtain ⟨k, x, hk, hiso, hx⟩ := exists_isotropic_rowsIndependent hi hL hG hΓ ha hz E
  exact hasPairingSignature_zero_of_isotropic hi.1.1 hG ha hz.1 hk hiso hx

end FarTopology.Rho

end
