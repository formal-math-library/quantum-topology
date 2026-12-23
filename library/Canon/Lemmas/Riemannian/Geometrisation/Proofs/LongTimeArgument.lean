/-
The long-time argument for closed 3-manifolds.
-/
import Canon.Lemmas.Riemannian.Geometrisation.Assembly
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.SmallBalls
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.CollapseGlue
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.CollapseTube
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.CuspCase
import Canon.Lemmas.Riemannian.Geometrisation.ThickLimit

/-!
# The long-time argument

A closed orientable irreducible 3-manifold with infinite fundamental group that is not Seifert
fibred and has no collared torus injective on fundamental groups is hyperbolic, given almost
geometric metrics of every level from the flow with surgery and the hyperbolisation of Haken
manifolds bounded by tori.

Route: the minimal volume with `R ≥ -6`; a thick sequence gives the hyperbolic metric or less
volume, and collapse does not occur.

## Main results

* `Geometrisation.exists_hyperbolic_of_supply`: the combination.
-/

open Bundle Set MeasureTheory Filter Function Topology
open scoped Manifold ContDiff Topology
open Manifold3 (IsIrreducible)

noncomputable section

namespace Geometrisation

open Riemannian

/-- **The long-time argument.** -/
theorem exists_hyperbolic_of_supply {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    (hor : Manifold.IsOrientableB (𝓡 3) M) (hirr : IsIrreducible M) (x : M)
    [Infinite (FundamentalGroup M x)]
    (hsf : IsEmpty (Manifold3.SeifertFibration M))
    (hnt : ∀ (c : Canon.Torus × ℝ → M) (hc : IsOpenEmbedding c), ¬ Injective (FundamentalGroup.map
      (⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, M)) (1, 1)))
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
  refine exists_hasConstantCurvature_of_almostGeometric hsupply
    (fun g y j φ V hφ hscal hvol hy => ?_) fun g φ V hφ hctrl hthin _ => ?_
  · exact exists_hasConstantCurvature_or_volume_lt g y hφ hvol (fun n => (hy n).2) (hθ j)
      (fun n => (hy n).1) (exists_metric_of_cusped_limit hor hirr hnt g y V hscal hvol)
  · obtain ⟨c₀, hc₀, hsmall⟩ := exists_small_ball_volume (M := M)
    exact false_of_collapse hor hirr x hsf hnt hrbar g
      hφ.tendsto_atTop hctrl hthin
      ⟨c₀, hc₀, fun w hw A => hsmall hrbar g hφ.tendsto_atTop hctrl hw A⟩
      (fun w hw ν hν z s ε hε ha hbad => exists_tube_of_nonnull_anchor hor hirr x
        hnt hrbar
        (fun i => g (ν i)) (hφ.tendsto_atTop.comp hν) (fun i => hctrl (ν i)) hw z hε ha hbad)
      hhyp

end Geometrisation

end
