/-
The extended Hessian after a right multiplication is close to a mass.
-/
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Conjugation
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.MassCount
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.SliceTerm

/-!
# The turned Hessian

Right multiplication of the spinors by unit quaternions `h` carries the extended Hessian at a pair
`(α, φ)` to an operator with another term of order zero.  If `h` is nearly parallel and `φ n` is
close to `μ h`, then this term is close to the mass `μ`.

## Main result

* `SeibergWitten.FlowAsymptotics.exists_ae_norm_turned_sub_le`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed FurtherProofs.MonopoleKnot SpectralFlow
  SpectralFlow.CompactResolvent
open SeibergWitten.VortexLine (massTerm)

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem norm_halfDivergence_apply_le {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {K : ℝ} {y : Y}
    (hK : ∀ i j k, |structureFunction he i j k y| ≤ K) (v : SpinorPair) :
    ‖halfDivergence he sliceSymbol (fun _ => 1) y v‖ ≤ 2 * |K| * (∑ k, ‖sliceSymbol k‖) * ‖v‖ :=
  ContinuousLinearMap.le_of_opNorm_le _
    (norm_halfDivergence_le he fun i j k => (hK i j k).trans (le_abs_self K)) v

/-- The part of order zero of the extended Hessian at the pair zero is bounded. -/
theorem exists_ae_norm_zeroPart_le (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ y, u y ≠ 0) →
      (∀ y i j k, |structureFunction he i j k y| ≤ K) →
      (∀ y k, ‖frameDeriv e k (fun z => imQ (direction he u z)) y‖ ≤ K) →
      ∀ (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
        (h0 : IsSmoothField (0 : MonopoleFloer.Field Y))
        {Z : Lp SpinorPair 2 (frameVolume e) →L[ℝ] _},
        IsZeroPart sliceSymbol Z (sliceOperator (he := he) hn isSmoothMap_zero h0) →
      ∀ f : Lp SpinorPair 2 (frameVolume e), ∀ᵐ y ∂frameVolume e,
        ‖(Z f : Y → SpinorPair) y‖ ≤ C * ‖f y‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sliceTerm_zero_le (Y := Y) K
  refine ⟨C + 2 * |K| * ∑ k, ‖sliceSymbol k‖, by positivity,
    fun {e} he {u} hu0 hK hd hn h0 {Z} hZ => hZ.ae_norm_apply_le (X := sliceTerm u 0 he)
      (coe_sliceOperator_zero hn h0) fun y v => ?_⟩
  exact (norm_sub_le _ _).trans ((add_le_add (hC he u y (hK y) (norm_imQ_direction he (hu0 y)).le
    (hd y) v) (norm_halfDivergence_apply_le he (hK y) v)).trans_eq (by ring))

/-- **The turned Hessian is close to a mass.** -/
theorem exists_ae_norm_turned_sub_le (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ y, u y ≠ 0) →
      (∀ y i j k, |structureFunction he i j k y| ≤ K) →
      (∀ y k, ‖frameDeriv e k (fun z => imQ (direction he u z)) y‖ ≤ K) →
      ∀ (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {x : MonopoleFloer.Field Y}
        (hx : IsSmoothField x) {Z : Lp SpinorPair 2 (frameVolume e) →L[ℝ] _},
        IsZeroPart sliceSymbol Z (sliceOperator (he := he) hn isSmoothMap_zero hx) →
      ∀ h ∈ InstantonFloer.Closed.gaugeGroup Y, ∀ {G G' : Y → SpinorPair →L[ℝ] SpinorPair}
        (hG : IsGaugeField (I := 𝓡 3) sliceSymbol G G'), (∀ y v, G y v = rightMul (h y) v) →
      ∀ (μ : Y → ℝ) (f : Lp SpinorPair 2 (frameVolume e)), ∀ᵐ y ∂frameVolume e,
        ‖((gaugeTerm he isFrameChange_one hG + conjOp (gaugeIsometry he hG) Z) f :
            Y → SpinorPair) y - μ y • massTerm 1 (f y)‖ ≤
          (C + ∑ k, ‖twistedDeriv e (fun y => imQ (direction he u y))
              (fun k y => x.1 y k / 2) k h y‖ +
            ‖x.2 y * imQ (direction he u y) - μ y • h y‖) * ‖f y‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sliceTerm_zero_le (Y := Y) K
  refine ⟨C + 2 * |K| * ∑ k, ‖sliceSymbol k‖, by positivity,
    fun {e} he {u} hu0 hK hd hn {x} hx {Z} hZ h hh {G G'} hG hGh μ f => ?_⟩
  refine ae_norm_apply_sub_le (he := he) (B := fun y => μ y • massTerm 1) (fun v => ?_) f
  set w : FrameFields he SpinorPair := .mk he (fun y => G y (v y)) (hG.smooth.clm_apply v.contMDiff)
  have h1 := hZ.gaugeIsometry_perturbed isCliffordSystem_sliceSymbol hG v
  rw [perturbed_apply, jetValue_smoothJet] at h1
  set S := gaugeTerm he isFrameChange_one hG + conjOp (gaugeIsometry he hG) Z
  set d := diracL he sliceSymbol _ isFrameChange_one (smoothJet he ⟨v, v.contMDiff⟩)
  have h2 := coeFn_gaugeIsometry he hG (d + S v.toLp)
  rw [h1] at h2
  filter_upwards [h2, Lp.coeFn_add d (S v.toLp),
    coeFn_toLp (sliceOperator hn isSmoothMap_zero hx w),
    coeFn_diracL_smoothJet (σ := sliceSymbol) he isFrameChange_one ⟨v, v.contMDiff⟩]
    with y h2 h3 h4 h5
  have h6 := norm_systemApply_rightMul_sub_le (he := he) (u := u) x hh v.contMDiff (y := y)
    (hC he u y (hK y) (norm_imQ_direction he (hu0 y)).le (hd y)) (μ y)
  have h7 : d y = ∑ k, sliceSymbol k (frameDeriv e k v y) +
      halfDivergence he sliceSymbol (fun _ => 1) y (v y) := by
    rw [h5]
    simp [diracFun, diracAt_apply, Matrix.one_apply]
  have h8 : G y ((S v.toLp : Y → SpinorPair) y - (μ y • massTerm 1) (v y)) =
      systemApply sliceSymbol (sliceTerm u x he) e (fun z => rightMul (h z) (v z)) y -
        rightMul (h y) (∑ k, sliceSymbol k (frameDeriv e k v y) + μ y • massTerm 1 (v y)) -
          G y (halfDivergence he sliceSymbol (fun _ => 1) y (v y)) := by
    have h9 : G y ((S v.toLp : Y → SpinorPair) y) = systemApply sliceSymbol (sliceTerm u x he) e
        (fun z => rightMul (h z) (v z)) y - G y (d y) := by
      rw [eq_sub_iff_add_eq', ← map_add, ← Pi.add_apply, ← h3, ← h2, h4, coe_sliceOperator_zero]
      simp [w, hGh]
    rw [map_sub, h9, h7, ← hGh]
    simp only [map_add, _root_.smul_apply]
    abel
  rw [← hG.norm_map y, h8]
  refine (norm_sub_le _ _).trans ((add_le_add h6 (hG.norm_map y _).le).trans ?_)
  linarith [norm_halfDivergence_apply_le he (hK y) (v y)]

end SeibergWitten.FlowAsymptotics
