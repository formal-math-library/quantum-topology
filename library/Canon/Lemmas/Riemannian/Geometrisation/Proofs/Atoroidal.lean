/-
Manifolds without free abelian subgroups of rank two in the long-time argument.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.Atoroidal
import Canon.Bridge.Proofs.Manifold3.FlatSubgroup
import Canon.Bridge.Proofs.Manifold3.NotCyclic
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.LongTimeArgument
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.TorsionFree

/-!
# Atoroidal manifolds are hyperbolic, given the flow and Haken hyperbolisation

Without `ℤ²` in the fundamental group there is neither a Seifert fibration nor a torus injective
on fundamental groups, so the long-time argument applies.

## Main results

* `Geometrisation.exists_hyperbolic_of_no_flat_subgroup`
-/

open Bundle Set MeasureTheory Filter Function Topology
open scoped Manifold ContDiff
open Manifold3 (IsIrreducible)

noncomputable section

namespace Geometrisation

open Riemannian

/-- **Hyperbolisation without `ℤ²`.**  A closed orientable irreducible 3-manifold with infinite
fundamental group and no free abelian subgroup of rank two in it is hyperbolic, given almost
geometric metrics of every level and the hyperbolisation of Haken manifolds bounded by tori. -/
theorem exists_hyperbolic_of_no_flat_subgroup {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    (hor : Manifold.IsOrientableB (𝓡 3) M) (hirr : IsIrreducible M) (x : M)
    [Infinite (FundamentalGroup M x)]
    (hab : ¬ ∃ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup M x, Injective f)
    {θ rbar : ℕ → ℝ} {K : ℕ → ℕ → ℝ} (hθ : ∀ j, 0 < θ j) (hrbar : ∀ j, 0 < rbar j)
    (hsupply : ∀ g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g₀ x) →
      ∀ k : ℕ, ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g x) ∧
        (Riemannian.volumeMeasure g).real univ ≤
          (Riemannian.volumeMeasure g₀).real univ + 1 / (k + 1) ∧
        IsAlmostGeometric g θ rbar K k)
    (hhyp : ∀ (P : Type) [TopologicalSpace P],
      NormalSurfaces.TorusUniqueness.IsToralPiece P → Manifold3.IsOrientableManifold P →
      Manifold3.IsAtoroidal P → Nonempty (Manifold3.SeifertFibration P) ∨
        ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ, S.volume ≠ ⊤) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x),
      Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine exists_hyperbolic_of_supply hor hirr x ⟨fun S => hab ?_⟩
    (fun c hc => Manifold3.CompressibleTorus.not_injective_map_torus hab _ _) hθ hrbar hsupply hhyp
  exact Manifold3.SeifertFibration.exists_injective_int_prod_of_not_isCyclic hor S x
    (fun _ hg => eq_one_of_isOfFinOrder hor hirr hg)
    (Manifold3.not_isCyclic_fundamentalGroup hor hirr x)

end Geometrisation

end
