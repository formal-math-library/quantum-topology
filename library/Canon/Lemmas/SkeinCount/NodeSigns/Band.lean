/-
Lemmas only: the weights of holomorphic curves with a band.
-/
import Canon.Lemmas.BareCurves.SignFacts
import Canon.Lemmas.SkeinCount.NodeSigns.ClosedParts
import Canon.Lemmas.SkeinCount.NodeSigns.NodedParts

/-!
# The weights of holomorphic curves with a band

The weight of a rigid holomorphic curve is its sign times `(-1) ^ (χ / 2)`, where `χ` is the Euler
characteristic of the union of its closed components.  When two points of the boundary of a curve of
the weight `W` pass each other with the sign `k`, the curves with a band at this node, on the side
`ε` of this time, have the weight `-k ε W`: `SkeinsOnBranes.NodeSigns.eventually_sign_band`.  In a
perturbation scheme the weights follow the same rule: `SkeinsOnBranes.NodeSigns.exists_weight_band`.
-/

open AlgebraicTopology BareCurves Filter Manifold Metric FurtherProofs.OoguriVafa Set SkeinCount
open Topology
open scoped ContDiff

noncomputable section

namespace SkeinsOnBranes.NodeSigns

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [ConnectedSpace M] {i : M → X} {o : Manifold.Orientation (𝓡 3) M} {p₀ : OrientedFrameBundle o}
  {𝔰 : SpinStructureB o p₀} {u : BareMap (range i)} {σ k ε : ℤˣ} {J : ℝ → EndoField E X} {t₀ : ℝ}
  {v : ℝ → u.carrier → X} (hJ : IsSmoothFamily J t₀)
  (hη : ∀ᶠ t in 𝓝 t₀, ∃ η : SymplecticForm 𝓘(ℝ, E) X, η.IsTamed (J t) ∧
    η.IsLagrangianEmbedding (𝓡 3) i)
  (hΩ : ∀ᶠ t in 𝓝 t₀, ∃ Ω, IsRealVolumeForm (J t) i Ω) (hu : u.IsHolomorphic fun _ => J t₀)
  (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
  (hσ : HasSign (J t₀) u.toFun i 𝔰 σ) (hv : IsMotion J t₀ u v)

include hJ hη hΩ hu hu' hσ hv

/-- **Weights of curves with a band.**  Two points of the boundary of a curve pass each other with
the sign `k`.  The curves with a band at the node, on the side `ε` of this time, have `-k ε` times
the weight of the curve. -/
theorem eventually_sign_band (hn : IsHyperbolic E t₀ u v) (hk : HasBandSign E i o t₀ u v k)
    (B : Band J i t₀ u) (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J (B.time r))
    (hε : 0 < (ε : ℝ) * deriv B.time 0) :
    ∀ᶠ r in 𝓝[>] 0, ∃ τ, HasSign (J (B.time r)) (B.curve r).toFun i 𝔰 τ ∧
      (-1) ^ (eulerCharacteristic {p | connectedComponent p ⊆
        (𝓡∂ 2).interior (B.curve r).carrier} / 2) * τ =
      -(k * ε) * ((-1) ^ (eulerCharacteristic {p | connectedComponent p ⊆
        (𝓡∂ 2).interior u.carrier} / 2) * σ) := by
  filter_upwards [Supplements.eventually_hasSign_band hJ hη hΩ hu hu' hσ hv hn hk B hB hε,
    Ioo_mem_nhdsGT (pow_pos B.radius_pos 2)] with r h hr
  refine ⟨_, h, ?_⟩
  rw [sign_eq_closedSign, sign_eq_closedSign, closedSign_eq_finprod, closedSign_eq_finprod,
    finprod_closedSign_band B hr]
  simp only [neg_mul, mul_neg]
  congr 1
  ac_rfl

end SkeinsOnBranes.NodeSigns

end
