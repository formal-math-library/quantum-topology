/-
Hyperbolisation of closed atoroidal manifolds from the flow with surgery and Haken manifolds.
-/
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.AlmostGeometricSupply
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.Atoroidal
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.SmallModel

/-!
# Hyperbolisation from the flow and from Haken manifolds

The thick, cusped and collapsed cases being proved, geometrisation of closed atoroidal manifolds
in every universe follows from two inputs on the manifolds in the first one: almost geometric
metrics of hardly larger volume, with constants of the manifold, and the hyperbolisation of Haken
manifolds bounded by tori.  The first comes from the flow with surgery, whose canonical
neighbourhoods are proved; so the second alone is left.

## Main results

* `Geometrisation.exists_isComplete_hasConstantCurvature_of_inputs`: the reduction.
* `Geometrisation.exists_isComplete_hasConstantCurvature_of_haken`: from Haken manifolds alone.
-/

open Bundle Set MeasureTheory Function
open scoped Manifold ContDiff
open Manifold3 (IsIrreducible)
open Riemannian.Surgery

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Geometrisation

/-- **Hyperbolisation from the inputs.** -/
theorem exists_isComplete_hasConstantCurvature_of_inputs
    (hsupply : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
      [BorelSpace M], Manifold.IsOrientableB (𝓡 3) M → IsIrreducible M → ∀ y : M,
      Infinite (FundamentalGroup M y) →
      (¬ ∃ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup M y, Injective f) →
      ∃ (θ rbar : ℕ → ℝ) (K : ℕ → ℕ → ℝ), (∀ j, 0 < θ j) ∧ (∀ j, 0 < rbar j) ∧
      ∀ g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g₀ x) →
      ∀ k : ℕ, ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g x) ∧
        (Riemannian.volumeMeasure g).real univ ≤
          (Riemannian.volumeMeasure g₀).real univ + 1 / (k + 1) ∧
        IsAlmostGeometric g θ rbar K k)
    (hhyp : ∀ (P : Type) [TopologicalSpace P],
      NormalSurfaces.TorusUniqueness.IsToralPiece P → Manifold3.IsOrientableManifold P →
      Manifold3.IsAtoroidal P → Nonempty (Manifold3.SeifertFibration P) ∨
        ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ, S.volume ≠ ⊤)
    {N : Type u} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (hor : Manifold.IsOrientableB (𝓡 3) N) (hirr : IsIrreducible N) (x : N)
    (hinf : Infinite (FundamentalGroup N x))
    (hab : ¬ ∃ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup N x, Injective f) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun p : N => TangentSpace (𝓡 3) p),
      Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1) := by
  refine exists_hyperbolic_of_smallModel (fun M _ _ _ _ _ _ _ horM hirrM y hinfM habM => ?_)
    hor hirr x hinf hab
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨θ, rbar, K, hθ, hrbar, hs⟩ := hsupply M horM hirrM y hinfM habM
  exact exists_hyperbolic_of_no_flat_subgroup horM hirrM y habM hθ hrbar hs hhyp

/-- **Hyperbolisation from Haken manifolds.**  The metrics come from solutions with surgery to
every horizon, so the hyperbolisation of Haken manifolds bounded by tori is the one input left. -/
theorem exists_isComplete_hasConstantCurvature_of_haken
    (hhyp : ∀ (P : Type) [TopologicalSpace P],
      NormalSurfaces.TorusUniqueness.IsToralPiece P → Manifold3.IsOrientableManifold P →
      Manifold3.IsAtoroidal P → Nonempty (Manifold3.SeifertFibration P) ∨
        ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ, S.volume ≠ ⊤)
    {N : Type u} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (hor : Manifold.IsOrientableB (𝓡 3) N) (hirr : IsIrreducible N) (x : N)
    (hinf : Infinite (FundamentalGroup N x))
    (hab : ¬ ∃ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup N x, Injective f) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun p : N => TangentSpace (𝓡 3) p),
      Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1) := by
  exact exists_isComplete_hasConstantCurvature_of_inputs
    (fun M _ _ _ _ _ _ _ _ horM hirrM y hinfM _ => exists_almostGeometric_supply horM hirrM y hinfM)
    hhyp hor hirr x hinf hab

end Geometrisation

end
