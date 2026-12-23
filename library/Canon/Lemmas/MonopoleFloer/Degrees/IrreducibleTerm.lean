/-
The relative index of irreducible critical points.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.PointTerm
import Canon.Lemmas.MonopoleFloer.Degrees.SymmetricTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PointPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Flow

/-!
# The relative index of irreducible critical points

The operator of an irreducible critical point on the blow-up is joined to the extended Hessian at
the pair below it through operators without imaginary eigenvalues.  So its relative index to a
symmetric term is a spectral flow.

## Main result

* `MonopoleFloer.IsPointTerm.relativeIndex_eq_boundedFlow`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot Module UniformSpace SemilinearFlow
open FarTopology.InstantonClosed
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction jetValue)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)} {c : BlownUp Y}
  {B C : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
  {Q : End ℝ (FrameFields he SpinorPair)}
  {Z Z₀ : Lp SpinorPair 2 (frameVolume e) →L[ℝ] Lp SpinorPair 2 (frameVolume e)}

include hu hu0 hq

/-- **The relative index of an irreducible critical point** to a symmetric term. -/
theorem IsPointTerm.relativeIndex_eq_boundedFlow (hc : IsNondegenerate he u q c)
    (hr : c.radius ≠ 0) (hB : IsPointTerm hn q c B)
    {hT : SolvableOperator (freeOperator (he := he) hn)} (hQ : Q ∈ adjointableTerms hT)
    (hs : Q.IsSymmetric)
    (h0 : Function.Injective (freeOperator hn - Q))
    (hC : ∀ v : FrameFields he SpinorPair, C v = Q v) (hx : IsSmoothField c.blowDown)
    (hZ₀ : IsZeroPart sliceSymbol Z₀ (sliceOperator hn hq.isSmoothMap hx))
    (hZ : IsZeroPart sliceSymbol Z (Q - freeOperator hn)) :
    relativeIndex (freeOperator (he := he) hn) B C = boundedFlow (jetValue he SpinorPair)
      (diracL he sliceSymbol _ isFrameChange_one) Z₀ Z := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have := completeSpace_frameSobolevJets (V := SpinorPair) e.isFrame
  obtain ⟨b, hb, -, -⟩ := exists_isTrajectoryPath hu hu0 hT hq
  obtain ⟨h1, h2, h3⟩ := hb c hc hr
  have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
  obtain ⟨L, hL⟩ := exists_isGradientOf_gradient hu hu0 hq
  have hs₀ := isSymmetric_sliceOperator hn hq.isSmoothMap hx hL
  set Q₀ := sliceOperator hn hq.isSmoothMap hx + freeOperator hn with hQ₀
  have h4 (v : FrameFields e.isFrame SpinorPair) : b c 0 v = Q₀ v := h2.apply_zero v _ (by
    rw [hQ₀, LinearMap.add_apply, add_sub_cancel_right, coe_sliceOperator])
  have h5 : b c 1 = B := by
    obtain ⟨R, -, hR, -, hv⟩ := hB
    exact eq_of_forall_coe fun v => (h2.apply_one v _ (hv v)).trans (hR v).symm
  have h6 := relativeIndex_add hT.toRegularOperator (h3 0) (h3 1)
    (hasGap_of_injective hcore hQ hs h0 hC)
  rw [relativeIndex_eq_zero hT.toRegularOperator h1 h3, zero_add, h5] at h6
  have hZ₀' : IsZeroPart sliceSymbol Z₀ (Q₀ - freeOperator hn) := by rwa [hQ₀, add_sub_cancel_right]
  rw [h6]
  exact MonopoleFloer.relativeIndex_eq_boundedFlow hcore
    (sliceOperator_add_mem_adjointableTerms hu hu0 hn hq hT hx) (hs₀.add hT.isSymmetric)
      (injective_of_hasGap hT.isSymmetric (h3 0) h4) h4 hQ hs h0 hC
      (compactResolvent_diracL isCliffordSystem_sliceSymbol _ isFrameChange_one)
      denseRange_toLpIsometry (fun v => jetValue_smoothJet v)
      (hZ₀.mem_symmOps isCliffordSystem_sliceSymbol hs₀)
      (hZ.mem_symmOps isCliffordSystem_sliceSymbol (hs.sub hT.isSymmetric)) hZ₀' hZ

end MonopoleFloer
