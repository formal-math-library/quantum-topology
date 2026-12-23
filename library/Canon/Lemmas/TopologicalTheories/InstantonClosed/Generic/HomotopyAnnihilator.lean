/-
Annihilators of the range and of the coefficient directions along interpolating data.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.HomotopyGaugeRow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.PathAnnihilator

/-!
# Annihilators along interpolating data

Interpolating data are time dependent data with frames constant outside `[0, 1]`, so the form of
an annihilator of the range and of the directions `χ(t) grad_i` of their extra coefficients, `χ`
supported in `(0, 1)`, vanishes at the times in `(0, 1)` where the connection is irreducible.

* `FarTopology.InstantonClosed.homotopy_form_eq_zero_of_orthogonal_gradients`: the vanishing.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set MeasureTheory Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationSpace e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P.toPerturbationFamily π P' π') {α β : Form M} {A : ℝ → Form M}

/-- **The form of an annihilator vanishes at irreducible times of the interpolation.** -/
theorem homotopy_form_eq_zero_of_orthogonal_gradients (hA : H.IsFlowLine α β A)
    {c : PairPath M} (hc : c ∈ sections e)
    (horth : ∀ u ∈ sections e,
      ∫ t, ∫ x, pairInner (H.linearizedOperator A u t) (c t) x
        ∂Manifold.frameVolume e.toFun = 0)
    (hcoeff : ∀ (i : ℕ) (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ Ioo 0 1 →
      ∫ t, χ t * l2Inner e (matForm (fun x => (H.matrix t x).det • (H.matrix t x).transpose⁻¹)
        (P.grad i (matForm (fun x => (H.matrix t x)⁻¹) (A t)))) (c t).2 = 0)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hirr : IsIrreducible (H.frame t) (A t)) :
    (c t).2 = 0 :=
  path_form_eq_zero_of_orthogonal_gradients H.smooth_frame (Cylinder.hasChainRule_baseGradient H)
    (fun _ hg t _ hB => baseGradient_gaugeTransform H hg t hB) zero_le_one
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) hA hc horth isOpen_Ioo hcoeff
    ht hirr

end FarTopology.InstantonClosed

end
