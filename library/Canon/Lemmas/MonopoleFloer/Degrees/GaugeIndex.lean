/-
The relative index of the terms of a critical point and its gauge transforms.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.PointTerm
import Canon.Lemmas.MonopoleFloer.Degrees.SymmetricTerm
import Canon.Lemmas.MonopoleFloer.Height
import Canon.Lemmas.MonopoleFloer.Signs.GaugeTransforms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TurnedPoints

/-!
# The index to a gauge transform

Gauge transformations carry the terms of critical points to each other.  If the determinant line has
a flat connection, the relative index of a critical point and its gauge transform is zero.

## Main results

* `MonopoleFloer.IsNondegenerate.gauge`: gauge transforms of non-degenerate points.
* `MonopoleFloer.IsPointTerm.relativeIndex_gauge`: the relative index.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot Module UniformSpace SemilinearFlow
open FarTopology.InstantonClosed
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)
open FurtherProofs.InstantonKnot (HasGap HasSmoothCore IsBoundedTerm)
open SpectralFlow (CompactResolvent SolvableOperator)
open SeibergWitten (direction jetValue)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

section Turned

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T D D' : End ℝ S}
  {hT : SolvableOperator T} {B B' : Completion S →L[ℝ] Completion S}

/-- The isometry carries the moved operators to each other. -/
private theorem apply_add_smul {U : S ≃ₗᵢ[ℝ] S} (hU : ∀ v, D' (U v) = U (D v)) {s : ℝ} (v : S) :
    (D' + s • 1) (U v) = U ((D + s • 1) v) := by
  rw [LinearMap.add_apply, hU, LinearMap.add_apply, map_add]
  exact congrArg _ (map_smul U s v).symm

/-- The relative index of two terms which an isometry carries to each other is the spectral flow
between symmetric operators which it carries to each other. -/
private theorem exists_relativeIndex_eq (hc : HasSmoothCore hT) (hQ : D + T ∈ adjointableTerms hT)
    (hQ' : D' + T ∈ adjointableTerms hT) (hD : D.IsSymmetric) (hD' : D'.IsSymmetric)
    {U : S ≃ₗᵢ[ℝ] S} (hU : ∀ v, D' (U v) = U (D v)) (hB : HasGap T 0 B) (hB' : HasGap T 0 B')
    (h : ∀ v : S, B' (U v) - T (U v) = completionCongr U (B v - T v)) {Y 𝓗 : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j A : Y →L[ℝ] 𝓗} (hA : CompactResolvent j A)
    {ι : S →ₗᵢ[ℝ] 𝓗} (hι : DenseRange ι) {c : S → Y} (hj : ∀ v, j (c v) = ι v) :
    ∃ s : ℝ, ∀ Z ∈ symmOps 𝓗, ∀ Z' ∈ symmOps 𝓗,
      (∀ v, perturbed j A Z (c v) = ι ((D + s • 1) v)) →
        (∀ v, perturbed j A Z' (c v) = ι ((D' + s • 1) v)) →
          relativeIndex T B B' = boundedFlow j A Z Z' := by
  have hR := hT.toRegularOperator
  obtain ⟨s, h0⟩ : ∃ s : ℝ, ∀ v, (D + s • 1) v = 0 → v = 0 := by
    obtain ⟨_, h, -⟩ := hQ
    obtain ⟨s, hs⟩ := exists_injective_sub (IsBoundedTerm.solvableOperator_sub hc
      ⟨(h 0).1, 0, fun n _ => (h n).1⟩ (hD.add hT.isSymmetric)).toRegularOperator
    refine ⟨s, fun v hv => hs v ?_⟩
    rw [LinearMap.sub_apply, LinearMap.add_apply, sub_add_cancel_right]
    exact neg_eq_of_add_eq_zero_right hv
  have h0' (v) (hv : (D' + s • 1) v = 0) : v = 0 := by
    obtain ⟨v, rfl⟩ := U.surjective v
    rw [apply_add_smul hU, map_eq_zero_iff _ U.injective] at hv
    rw [h0 v hv, map_zero]
  have key {D : End ℝ S} (hQ : D + T ∈ adjointableTerms hT) (hD : D.IsSymmetric)
      (h0 : ∀ v, (D + s • 1) v = 0 → v = 0) : D + s • 1 + T ∈ adjointableTerms hT ∧
        (D + s • 1 + T).IsSymmetric ∧ Function.Injective (T - (D + s • 1 + T) : End ℝ S) ∧
          ∃ C : Completion S →L[ℝ] Completion S, ∀ v : S, C v = ((D + s • 1 + T) v : S) := by
    have h1 : D + s • 1 + T ∈ adjointableTerms hT := by
      rw [add_right_comm]
      exact add_mem hQ (Subalgebra.smul_mem _ (one_mem _) s)
    obtain ⟨C, _, -, hC⟩ := exists_tendsto_extension (ι := Unit) (l := ⊥) (z := ())
      (const_mem_tendingTerms h1)
    refine ⟨h1, (hD.add fun v w => ?_).add hT.isSymmetric, (injective_iff_map_eq_zero _).2
      fun v hv => h0 v ?_, C (), (hC ()).1⟩
    · simp [real_inner_smul_left, real_inner_smul_right]
    · rwa [sub_add_cancel_right, LinearMap.neg_apply, neg_eq_zero] at hv
  obtain ⟨h1, h2, h3, C, hC⟩ := key hQ hD h0
  obtain ⟨h1', h2', h3', C', hC'⟩ := key hQ' hD' h0'
  have h4 : relativeIndex T B' C' = relativeIndex T B C :=
    relativeIndex_congr hT.isSymmetric U h fun v => by
      rw [hC', hC, ← Completion.coe_sub, ← Completion.coe_sub, completionCongr_coe,
        LinearMap.add_apply _ T, LinearMap.add_apply _ T, add_sub_cancel_right,
        add_sub_cancel_right, apply_add_smul hU]
  have gC := hasGap_of_injective hc h1 h2 h3 hC
  have gC' := hasGap_of_injective hc h1' h2' h3' hC'
  have h5 := relativeIndex_add hR hB hB' gC'
  have h6 := relativeIndex_add hR hB gC gC'
  refine ⟨s, fun Z hZ Z' hZ' hv hv' => ?_⟩
  rw [← relativeIndex_eq_boundedFlow hc h1 h2 h3 hC h1' h2' h3' hC' hA hι hj hZ hZ'
    (fun v => by rw [hv, add_sub_cancel_right]) fun v => by rw [hv', add_sub_cancel_right]]
  omega

end Turned

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)} {c : BlownUp Y}
  {B B' : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
  {g : Y → ℂ}

include hu hu0 hq

omit [ConnectedSpace Y] in
/-- The terms of a point and its gauge transform. -/
private theorem IsPointTerm.apply_turnFields (hc : IsConfiguration e c) (hg : g ∈ gaugeGroup Y)
    (hB : IsPointTerm hn q c B) (hB' : IsPointTerm hn q (c.gauge (e := e) he u g) B')
    (v : FrameFields he SpinorPair) :
    B' (turnFields hn hu0 hg v) - freeOperator hn (turnFields hn hu0 hg v) =
      completionCongr (turnFields hn hu0 hg) (B v - freeOperator hn v) := by
  obtain ⟨Q, -, hQ, -, h⟩ := hB
  obtain ⟨Q', -, hQ', -, h'⟩ := hB'
  rw [hQ, hQ', ← Completion.coe_sub, ← Completion.coe_sub, completionCongr_coe]
  refine congrArg _ (FrameFields.ext' ?_)
  rw [← h', coe_turnFields, coe_turnFields, ← h, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply,
    extendedHessian_gauge hu hu0 hq hg hc (isSmoothExtended_symm v.contMDiff).2]

omit [ConnectedSpace Y] in
/-- Gauge transforms of non-degenerate critical points are not degenerate. -/
theorem IsNondegenerate.gauge (hc : IsNondegenerate he u q c) (hg : g ∈ gaugeGroup Y) :
    IsNondegenerate he u q (c.gauge (e := e) he u g) := by
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have hg' := inv_mem_gaugeGroup hg
  have hc' : CriticalClass.IsRepresentedBy he u q (Quot.mk _ ⟨c, hc.1⟩) c := ⟨hc.1, rfl⟩
  refine ⟨(hc'.gauge hu hu0 hq hg).1, fun v hv ⟨f, hf, h⟩ => ?_⟩
  have h1 := turnTangent_inv (he := he) hu0 hg v
  have hw := isSmoothField_turnField hn hg' hv.1
  set w := turnTangent he u (fun y => (g y)⁻¹) v
  have h2 := hessian_gauge hu hu0 hq hg hc.1.1.1 (v := w) hw
  rw [h1, h, ← turnTangent_gaugeDirection hu0] at h2
  have h3 := congrArg (turnTangent he u fun y => (g y)⁻¹) h2
  have h4 (v : Tangent Y) := turnTangent_inv (he := he) hu0 hg' v
  simp only [inv_inv] at h4
  rw [h4, h4] at h3
  have h5 : ∫ y, ⟪c.spinor y, w.2.2 y⟫ ∂frameVolume e = 0 := by
    rw [← hv.2]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have h6 : v.2.2 y = _ := (congrArg (fun v : Tangent Y => v.2.2 y) h1).symm
    dsimp only
    rw [h6]
    exact (inner_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)) (hg.2 y) _
      _).symm
  obtain ⟨f', hf', h'⟩ := hc.2 w ⟨hw, h5⟩ ⟨f, hf, h3.symm⟩
  exact ⟨f', hf', by rw [← h1, h', turnTangent_gaugeDirection hu0]⟩

/-- **The index to a gauge transform** is zero if the determinant line has a flat connection. -/
theorem IsPointTerm.relativeIndex_gauge (hf : HasFlatConnection he u)
    (hc : IsNondegenerate he u q c) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    (hB : IsPointTerm hn q c B) (hB' : IsPointTerm hn q (c.gauge (e := e) he u g) B') :
    relativeIndex (freeOperator hn) B B' = 0 := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have := completeSpace_frameSobolevJets (V := SpinorPair) e.isFrame
  have hT := solvableOperator_freeOperator hu hu0 hn
  obtain ⟨L, hL⟩ := exists_isGradientOf_gradient hu hu0 hq
  have hx : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hx' := isSmoothField_gaugeField hn hg hx
  have hU := turnFields_sliceOperator hn hu0 hg hq hx hx' rfl
  have hD {x : Field Y} (hx : IsSmoothField x) := isSymmetric_sliceOperator hn hq.isSmoothMap hx hL
  obtain ⟨s, hs⟩ := exists_relativeIndex_eq (hasSmoothCore_freeOperator hu hu0 hn hT)
    (sliceOperator_add_mem_adjointableTerms hu hu0 hn hq hT hx)
    (sliceOperator_add_mem_adjointableTerms hu hu0 hn hq hT hx') (hD hx) (hD hx') hU
    (hB.hasGap hu hu0 hq hc) (hB'.hasGap hu hu0 hq (hc.gauge hu hu0 hq hg))
    (IsPointTerm.apply_turnFields hu hu0 hq hc.1.1 hg hB hB')
    (compactResolvent_diracL isCliffordSystem_sliceSymbol _ isFrameChange_one)
    denseRange_toLpIsometry (fun v => jetValue_smoothJet v)
  have hZ {x : Field Y} (hx : IsSmoothField x) :
      ∃ Z, IsZeroPart sliceSymbol Z (sliceOperator hn hq.isSmoothMap hx + s • 1) := by
    obtain ⟨Z, hZ⟩ := exists_isZeroPart_sliceOperator hu hu0 hq hn hq.isSmoothMap hx
    refine ⟨Z + s • .id ℝ _, fun v => ?_⟩
    have h1 := hZ v
    rw [perturbed_apply, jetValue_smoothJet] at h1 ⊢
    rw [_root_.add_apply, ← add_assoc, h1]
    exact (((toLpIsometry SpinorPair e.isFrame).map_add _ _).trans
      (congrArg _ ((toLpIsometry SpinorPair e.isFrame).map_smul s v))).symm
  have hDs {x : Field Y} (hx : IsSmoothField x) :
      (sliceOperator hn hq.isSmoothMap hx + s • 1).IsSymmetric :=
    (hD hx).add fun v w => by simp [real_inner_smul_left, real_inner_smul_right]
  obtain ⟨Z, hZ₀⟩ := hZ hx
  obtain ⟨Z', hZ'⟩ := hZ hx'
  obtain ⟨G, G', hG, hGh, hflow⟩ :=
    exists_isGaugeField_sliceSymbol e (gaugeQuaternion_mem hu0 hn hg)
  rw [hs Z (hZ₀.mem_symmOps isCliffordSystem_sliceSymbol (hDs hx)) Z'
    (hZ'.mem_symmOps isCliffordSystem_sliceSymbol (hDs hx')) hZ₀ hZ',
    hZ₀.boundedFlow_eq_neg_gaugeFlow isCliffordSystem_sliceSymbol hZ' (hDs hx) (hDs hx') hG
      fun v w hvw y => ?_, neg_eq_zero]
  · have h1 := chernSimonsDirac_gaugeField_sub e hu hu0 hg hx
    rw [chernSimonsDirac_gaugeField_of_hasFlatConnection hu hu0 hf hg hx, sub_self, ← hflow] at h1
    exact_mod_cast (mul_eq_zero.1 h1.symm).resolve_left (neg_ne_zero.2 (by positivity))
  · have h1 (v : FrameFields e.isFrame SpinorPair) (y) : G y (v y) = turnFields hn hu0 hg v y := by
      rw [turnFields_apply, spinorSMul_eq_mul_gaugeQuaternion]
      exact hGh y _ _
    obtain rfl : w = turnFields hn hu0 hg v := FrameFields.ext' (funext fun y => by rw [hvw, h1])
    rw [h1, apply_add_smul hU]

end MonopoleFloer
