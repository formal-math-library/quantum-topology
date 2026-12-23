/-
The weights at a hyperbolic crossing and the sign of its frame.
-/
import Canon.Lemmas.SkeinCount.BareTerm
import Canon.Lemmas.SkeinCount.NodeSigns.Frame
import Canon.Lemmas.SkeinCount.Walls.Variation

/-!
# Weights at hyperbolic crossings

At a hyperbolic crossing two boundary points of a curve pass each other, and a family of smoothed
curves branches off.  Let `k` be the sign of the frame of the crossing.  The weights of the smoothed
curves, at times before or after the crossing, are those of the curve times `k` or `-k`.  The signs
of rigid holomorphic curves follow the same rule: `Supplements.eventually_hasSign_band`.

* `SkeinsOnBranes.NodeSigns.exists_weight_band`: the weights of the smoothed curves.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.NodeSigns

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M}
  {P Ω R : Type*} [TopologicalSpace Ω] [Ring R] {time : P → ℝ} {curve : Ω → NodalMap E X}
  {moduli : P → Set Ω} {w : P → Ω → R} {γ : ℝ → P} {t₀ : ℝ} {c : Ω}
  {v : ℝ → (curve c).carrier → X}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N}

/-- **Weights at a hyperbolic node.**  The curves `v t` about `c` move, and at the time `t₀` two
points of the boundary pass each other with the sign `k`.  At a time on the side `ε` of `t₀` the
weight of a smoothed curve is `-k ε` times that of the curve near `c`. -/
theorem exists_weight_band (h : IsHyperbolicCrossing B.toBraneFamily time curve moduli w γ t₀ c)
    (hv : IsFamilyAbout curve moduli γ t₀ c v) (φ : N ≃ₘ^∞⟮𝓡 3, IM⟯ M)
    (ho : o.Preserves B.orientation φ)
    (hL : MapsTo (curve c).toFun ((𝓡∂ 2).boundary (curve c).carrier)
      (range fun x => B.map (time (γ t₀)) (φ x))) (hc : (curve c).IsBare) {k : ℤˣ}
    (hk : BareCurves.HasBandSign E (fun x => B.map (time (γ t₀)) (φ x)) o t₀
      ((curve c).bareMap hL hc) v k) :
    ∃ p ∈ (𝓡∂ 2).boundary (curve c).carrier, ∃ q ∈ (𝓡∂ 2).boundary (curve c).carrier, p ≠ q ∧
      (curve c).toFun p = (curve c).toFun q ∧
      ∃ c₁, (curve c₁).IsomorphicWithNodes (curve c) {s(p, q)} ∧ ∃ O ∈ 𝓝 c, ∃ O₁ ∈ 𝓝 c₁,
        ∀ᶠ t in 𝓝[≠] t₀, ∀ a ∈ O ∩ moduli (γ t), ∀ b ∈ O₁ ∩ moduli (γ t), ∀ ε : ℤˣ,
          0 < (ε : ℝ) * (t - t₀) → w (γ t) b = -(k * ε) • w (γ t) a := by
  obtain ⟨p, hp, q, hq, hpq, n, x, y, z, hnp, hnq, hx, hy, hz, hs⟩ := hk
  obtain ⟨U, Φ, A, hΦ, hU, -, hA, c₁, hc₁, O, hO, O₁, hO₁, hw⟩ :=
    h.exists_frame hv hpq (hnp.symm.trans hnq)
  have hkA : 0 < k * A.det := by
    refine hΦ.mul_det_pos φ ho hs hnp hU (fun i => ?_) hA
    fin_cases i
    exacts [hx, hy, hz]
  refine ⟨p, hp, q, hq, hpq, hnp.symm.trans hnq, c₁, hc₁, O, hO, O₁, hO₁, ?_⟩
  filter_upwards [hw] with t ht a ha b hb ε hε
  exact ht a ha b hb (k * ε) (by push_cast; linarith [mul_pos hkA hε])

end SkeinsOnBranes.NodeSigns

end
