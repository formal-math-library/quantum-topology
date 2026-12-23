/-
The linear part of the equations against the differentials of functions.
-/
import Canon.Lemmas.SeibergWitten.Invariance.Family

/-!
# The linear part against the differentials

The values of the equations at `c` are orthogonal to the orbit direction `(w ψ n, 2 dw)`.  At
`c = r k` the constant has no spinor part, so the coefficient of `r` says that the linear part
`L k` is orthogonal to `dw`.

## Main results

* `SeibergWitten.PathData.inner_lin_exact`: `⟨L k, dw⟩ = 0`.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- The linear coefficient of a cubic polynomial which vanishes identically is zero. -/
theorem linearCoeff_eq_zero {a b c d : ℝ} (h : ∀ r : ℝ, a + r * b + r ^ 2 * c + r ^ 3 * d = 0) :
    b = 0 := by
  linarith [h 0, h 1, h (-1), h 2]

namespace PathData

variable (P : PathData he u)

/-- **The linear part is orthogonal to the differentials.** -/
theorem inner_lin_exact (t : ℝ) (k : Configuration he) (w : ↥(frameSobolevJets ℝ he)) :
    ⟪pairEmbedding (frameVolume e) (P.lin t k),
      pairEmbedding (frameVolume e) (exactPair he w)⟫ = 0 := by
  obtain ⟨v, hv, hlim⟩ := FrameHodge.exists_seq_smoothJet_tendsto he w
  refine tendsto_nhds_unique ((((innerSL ℝ (pairEmbedding (frameVolume e) (P.lin t k))).comp
    ((pairEmbedding (frameVolume e)).comp (exactPair he))).continuous.tendsto w).comp hlim)
    (tendsto_const_nhds.congr fun n => ?_)
  obtain ⟨G, -, hG⟩ := exists_gaugeDirectionLp he P.base_regular (hv n)
  have h2 : G 0 = (2 : ℝ) • exactPair he (FrameHodge.smoothJet he (hv n)) := by
    refine Lp.ext ?_
    filter_upwards [hG 0, Lp.coeFn_smul (2 : ℝ) (exactPair he (FrameHodge.smoothJet he (hv n))),
      coeFn_exactPair he (FrameHodge.smoothJet he (hv n)),
      FrameHodge.coeFn_smoothJet he (hv n),
      Lp.coeFn_zero ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) 2 (frameVolume e)]
      with x h1 h3 h4 h5 h6
    rw [h1, h3, Pi.smul_apply, h4, h5]
    simp only [gaugeDirectionField]
    rw [show ((0 : Configuration he).1 x) = 0 from h6]
    simp
  have hlin : ∀ r : ℝ, G (r • k) = r • (G k - G 0) + G 0 := fun r => by
    refine Lp.ext ?_
    filter_upwards [hG (r • k), hG k, hG 0, Lp.coeFn_add (r • (G k - G 0)) (G 0),
      Lp.coeFn_smul r (G k - G 0), Lp.coeFn_sub (G k) (G 0), Lp.coeFn_smul r k.1,
      Lp.coeFn_zero ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) 2 (frameVolume e)]
      with x h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, h4, Pi.add_apply, h5, Pi.smul_apply, h6, Pi.sub_apply, h2, h3]
    simp only [gaugeDirectionField]
    rw [show ((r • k : Configuration he).1 x) = r • k.1 x from h7,
      show ((0 : Configuration he).1 x) = 0 from h8]
    simp [smul_comm (v n x) r]
  have hconst : ⟪pairEmbedding (frameVolume e) (P.const t),
      pairEmbedding (frameVolume e) (G k - G 0)⟫ = 0 := by
    rw [inner_pairEmbedding]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [P.const_eq t, Lp.coeFn_sub (G k) (G 0), hG k, hG 0] with x h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, h3, h4, inner_tripleEquiv_pairToTriple, seibergWittenAt_zero]
    simp [configurationPairing, gaugeDirectionField]
  have hzero : ∀ r : ℝ, ⟪pairEmbedding (frameVolume e)
      (P.const t + r • P.lin t k + r ^ 2 • P.quad t k k),
      pairEmbedding (frameVolume e) (r • (G k - G 0) + G 0)⟫ = 0 := fun r => by
    have h0 := inner_monopoleValue_gaugeDirection he (P.isFrame t) (P.det_pos t) P.base_regular
      (P.field_regular t) (P.direction_eq t) (P.const_eq t) (P.lin_eq t) (P.quad_eq t) (hv n)
      (r • k) (hG (r • k))
    rw [P.closed t (v n) (hv n), mul_zero, hlin, map_smul (P.lin t), map_smul (P.quad t),
      _root_.smul_apply, map_smul (P.quad t k), smul_smul, ← pow_two] at h0
    exact h0
  have key := linearCoeff_eq_zero
    (a := ⟪pairEmbedding (frameVolume e) (P.const t), pairEmbedding (frameVolume e) (G 0)⟫)
    (b := ⟪pairEmbedding (frameVolume e) (P.lin t k), pairEmbedding (frameVolume e) (G 0)⟫ +
      ⟪pairEmbedding (frameVolume e) (P.const t), pairEmbedding (frameVolume e) (G k - G 0)⟫)
    (c := ⟪pairEmbedding (frameVolume e) (P.quad t k k), pairEmbedding (frameVolume e) (G 0)⟫ +
      ⟪pairEmbedding (frameVolume e) (P.lin t k), pairEmbedding (frameVolume e) (G k - G 0)⟫)
    (d := ⟪pairEmbedding (frameVolume e) (P.quad t k k),
      pairEmbedding (frameVolume e) (G k - G 0)⟫) fun r => by
      have h := hzero r
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right] at h
      linear_combination h
  rw [hconst, add_zero, h2, map_smul, real_inner_smul_right] at key
  exact ((mul_eq_zero.1 key).resolve_left two_ne_zero).symm

end PathData

end SeibergWitten
