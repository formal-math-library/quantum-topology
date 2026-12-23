/-
The flow of a left multiplication is four times the degree.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.DegreeNormalForm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.Excision
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.LeftFlowHomotopy
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.SphereModel

/-!
# The flow of a gauge transformation and its degree

A gauge transformation which through a piece of the three-sphere is homotopic to the identity
quaternion map has flow four, and the degree is characterised by its value on such pieces. So
the flow of the left multiplication is four times the degree.

## Main results

* `FarTopology.InstantonClosed.leftFlow_eq_four_of_piece`: the flow of such a piece.
* `FarTopology.InstantonClosed.leftFlow_eq_mul_gaugeDegree`: the flow is four times the degree.
-/

open Set Manifold
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **A piece of degree one has flow four.** -/
theorem leftFlow_eq_four_of_piece (e e' : OrientedFrame o)
    {As : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ}
    (hs : ∀ a b, IsSmoothFamily fun s x => As s x a b) (hdet : ∀ s x, 0 < (As s x).det)
    (h0 : ∀ x, As 0 x = 1) (he' : ∀ a x, e'.toFun a x = ∑ b, As 1 x a b • e.toFun b x)
    {τ : OpenPartialHomeomorph M RoundThree}
    (hτ : IsFrameIdentification e'.toFun sphereModel.toFun τ)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {h : RoundThree → ℍ[ℝ]}
    (hh : h ∈ gaugeGroup RoundThree) {K : Set M} (hK : IsCompact K) (hKs : K ⊆ τ.source)
    (hgK : ∀ x ∉ K, g x = 1) (hhK : ∀ y ∉ τ '' K, h y = 1)
    (hgh : ∀ x ∈ τ.source, h (τ x) = g x) {Hs : ℝ → RoundThree → ℍ[ℝ]}
    (hH : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × RoundThree => Hs q.1 q.2)
    (hHs : ∀ s, Hs s ∈ gaugeGroup RoundThree) (hH0 : Hs 0 = h) (hH1 : Hs 1 = unitQuaternion) :
    leftFlow e isFrameChange_one hg = 4 := by
  rw [leftFlow_eq_of_piece e e' hs hdet h0 he' hτ hg hh hK hKs hgK hhK hgh,
    leftFlow_congr sphereModel isFrameChange_one hh (hHs 0) (fun x => by rw [hH0]),
    leftFlow_eq_of_homotopy sphereModel isFrameChange_one hH hHs,
    leftFlow_congr sphereModel isFrameChange_one (hHs 1) unitQuaternion_mem_gaugeGroup
      (fun x => by rw [hH1]), leftFlow_unitQuaternion]

/-- **The flow of the left multiplication is four times the degree.** -/
theorem leftFlow_eq_mul_gaugeDegree (e : OrientedFrame o) {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    (leftFlow e isFrameChange_one hg : ℝ) = 4 * gaugeDegree e g := by
  classical
  have h := eq_mul_gaugeDegree_of_pieces e (c := 4)
    (Φ := fun f => if hf : f ∈ gaugeGroup M then (leftFlow e isFrameChange_one hf : ℝ) else 0)
    (fun f hf f' hf' => ?_) (fun Gs hG hGs => ?_) ?_ hg
  · rwa [dif_pos hg] at h
  · rw [dif_pos hf, dif_pos hf', dif_pos (show f * f' ∈ gaugeGroup M from mul_mem_gaugeGroup hf hf')]
    exact_mod_cast leftFlow_mul e isFrameChange_one hf hf'
  · rw [dif_pos (hGs 0), dif_pos (hGs 1)]
    exact_mod_cast leftFlow_eq_of_homotopy e isFrameChange_one hG hGs
  · intro e' As hs hdet h0 he' τ hτ G hG h hh K hK hKs hGK hhK hGh ⟨Hs, hH, hHs, hH0, hH1⟩
    rw [dif_pos hG]
    exact_mod_cast leftFlow_eq_four_of_piece e e' hs hdet h0 he' hτ hG hh hK hKs hGK hhK hGh hH
      hHs hH0 hH1

end FarTopology.InstantonClosed
