/-
The parity of the turn defect of the opposite frame.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.FrameScale
import Canon.Lemmas.SeibergWitten.TurnDefect.FrameKernel
import Canon.Lemmas.SeibergWitten.TurnDefect.FieldIndependence
import Canon.Lemmas.SpectralFlow.Conjugation
import Canon.Lemmas.SpectralFlow.Negation
import Canon.Lemmas.SpectralFlow.VaryingSymmetry

/-!
# The parity in the opposite frame

The frame `-e` has the opposite orientation and the volume of `e`.  Its derivatives, structure
functions and spin connection are the negatives of those of `e`, so at the zero configuration the
operators with multiples of the turn defect are carried to the negatives of those of `e`.  The
flow changes its sign up to the kernels at the ends.  With the whole defect the kernel has the
turn, so it is even; without defect its part of spinors has the turn, so it has the parity of the
kernel on forms and functions.

## Main results

* `SeibergWitten.turnParity_neg_frame`: the parity in the opposite frame.
* `SeibergWitten.turnParity_neg_field`: the parity of the opposite field is the same.
-/

open MeasureTheory Set Module Quaternion Manifold Manifold.SobolevEmbedding
  SpectralFlow.CompactResolvent
open SeibergWitten.Cylinder (scaledFrame)
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace Matrix

noncomputable section

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

/-- A family carried to the negative of another has the negative flow, up to the kernels at the
ends. -/
private theorem segmentFlow_of_neg {X X' 𝓗 𝓗' Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] [NormedAddCommGroup 𝓗']
    [InnerProductSpace ℝ 𝓗'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {j : X →L[ℝ] 𝓗} {j' : X' →L[ℝ] 𝓗'} {S : Y → X →L[ℝ] 𝓗} {S' : Y → X' →L[ℝ] 𝓗'}
    (hS : Continuous S) (hcr : ∀ z, SpectralFlow.CompactResolvent j (S z))
    (hj' : Function.Injective j') (L : X ≃L[ℝ] X') (U : 𝓗 ≃L[ℝ] 𝓗')
    (hjL : ∀ a, j' (L a) = U (j a)) (hneg : ∀ z a, S' z (L a) = -U (S z a)) (x y : Y) :
    SpectralFlow.segmentFlow j' S' x y = -SpectralFlow.segmentFlow j S x y +
      (SpectralFlow.eigenCount (toPMap j (S y)) {0} : ℤ) -
        (SpectralFlow.eigenCount (toPMap j (S x)) {0} : ℤ) := by
  have hn := (isSpectralFlow_segmentFlow convex_univ hS.continuousOn (fun z _ => hcr z) (x := x)
    (y := y) trivial trivial).neg_family
  rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at hn
  refine SpectralFlow.segmentFlow_eq (hn.of_eigenspace_eq_map U.toLinearEquiv fun t μ => ?_)
  obtain ⟨T, hT⟩ : ∃ T, T = S (AffineMap.lineMap x y t) := ⟨_, rfl⟩
  rw [eigenspace_toPMap_map (T := -T) (hcr x).injective hj' L.toLinearEquiv
    U.toLinearEquiv.toLinearMap hjL (fun a => ?_) U.injective μ]
  · refine congrArg (Submodule.map _) ?_
    rw [SpectralFlow.eigenspace_neg, eigenspace_toPMap (hcr x).injective,
      eigenspace_toPMap (hcr x).injective, ← hT]
    refine congrArg (Submodule.map _) ?_
    ext a
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.add_apply, ContinuousLinearMap.coe_coe, neg_apply, neg_smul, sub_neg_eq_add]
    constructor <;> intro h <;> linear_combination (norm := module) (-1 : ℝ) • h
  · rw [show L.toLinearEquiv a = L a from rfl, hneg, ← hT]
    exact (map_neg U _).symm

/-- The kernel of a reduced operator is the sum of those off the range and on it. -/
private theorem eigenCount_reduced {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
    {j T : X →L[ℝ] 𝓗} (P : 𝓗 →L[ℝ] 𝓗) (PX : X →L[ℝ] X) (hP : ∀ v, P (P v) = P v)
    (hjP : ∀ a, j (PX a) = P (j a)) (hT : SpectralFlow.CompactResolvent j T)
    (hc : ∀ a, T (PX a) = P (T a)) :
    SpectralFlow.eigenCount (toPMap j T) {0} =
      finrank ℝ ↥((LinearMap.ker (T : X →ₗ[ℝ] 𝓗)).map (j : X →ₗ[ℝ] 𝓗) ⊓
          LinearMap.ker (P : 𝓗 →ₗ[ℝ] 𝓗)) +
        finrank ℝ ↥((LinearMap.ker (T : X →ₗ[ℝ] 𝓗)).map (j : X →ₗ[ℝ] 𝓗) ⊓
          LinearMap.ker (LinearMap.id - (P : 𝓗 →ₗ[ℝ] 𝓗))) := by
  have h := eigenCount_glue P PX hP hjP hT hT hc hc
  rwa [← ContinuousLinearMap.comp_add, sub_add_cancel, ContinuousLinearMap.comp_id] at h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u u' : (x : M) → TangentSpace I x}

/-- The operator at zero in the opposite frame is the negative one. -/
private theorem linearizationSymbol_neg_frame (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ (scaledFrame (-1) e) univ)
    (hdir : direction he' u' = direction he u) (x : M) (v : V₈) (dv : Fin 3 → V₈) :
    linearizationSymbol he' u' x 0 0 (v, fun i => -dv i) =
      -linearizationSymbol he u x 0 0 (v, dv) := by
  have hc : (-1 : ℝ) ≠ 0 := by norm_num
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp [linearizationSymbol, linearizationSpinor, dirac, spinorDeriv, hdir,
      Cylinder.frameDeriv_scaledFrame, Cylinder.spinCoeff_scaledFrame (he := he) hc, spinorSMul,
      clifford, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sub_eq_add_neg, neg_add, neg_neg, mul_add, mul_neg]
  · simp [linearizationSymbol, linearizationForm, quadraticPolar_eq, spinorInner, spinorSMul,
      clifford, Cylinder.structureFunction_scaledFrame (he := he) hc, Finset.sum_neg_distrib]
    ring
  · simp [linearizationSymbol, linearizationFunction, spinorInner, spinorSMul,
      Cylinder.frameDivergence_scaledFrame (he := he) hc, ← neg_add_rev, ← Finset.sum_neg_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The defect in the opposite frame is the negative one. -/
private theorem turnDefect_neg_frame (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ (scaledFrame (-1) e) univ) (q : M → Fin 3 → ℝ) (x : M) (v : V₈) :
    turnDefect he' q x v = -turnDefect he q x v := by
  have hc : (-1 : ℝ) ≠ 0 := by norm_num
  have hB : ∀ w, formBase he' x w = -formBase he x w := fun w => by
    simp [formBase_apply, Cylinder.structureFunction_scaledFrame (he := he) hc,
      Cylinder.frameDivergence_scaledFrame (he := he) hc, Prod.ext_iff, funext_iff,
      Finset.sum_neg_distrib]
  simp only [turnDefect_apply, hB, Cylinder.frameDeriv_scaledFrame, neg_smul, one_smul, map_neg,
    neg_apply, Finset.sum_neg_distrib, smul_add, smul_neg, neg_add]

omit [FiniteDimensional ℝ E] in
/-- The defect of the opposite field is the same. -/
private theorem turnDefect_neg_field (he : IsLocalFrameOn I E ∞ e univ) (q : M → Fin 3 → ℝ) :
    turnDefect he (fun x => -q x) = turnDefect he q := by
  funext x
  refine ContinuousLinearMap.ext fun v => ?_
  have hd : ∀ i, frameDeriv e i (fun y => -q y) x = -frameDeriv e i q x := fun i => by
    rw [show (fun y => -q y) = (-1 : ℝ) • q by funext y; simp,
      Cylinder.frameDeriv_const_smul_of_ne_zero (by norm_num), neg_smul, one_smul]
  simp only [turnDefect_apply, hd, map_neg, neg_apply, neg_neg]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- The operators of the opposite frame are carried to the negatives of those of the frame. -/
private theorem exists_neg_intertwining (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ (scaledFrame (-1) e) univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    (hdir : direction he' u' = direction he u) {q : M → Fin 3 → ℝ}
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) :
    ∃ (Φ : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ]
        Lp TripleSpace 2 (frameVolume (scaledFrame (-1) e)))
      (ΦX : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he')),
      (∀ a, tripleIncl he' (ΦX a) = Φ (tripleIncl he a)) ∧
      ∀ (s : ℝ) (a : ↥(frameSobolevJets V₈ he)),
        defectFamily hE he' hu' hq (0, s) (ΦX a) = -Φ (defectFamily hE he hu hq (0, s) a) := by
  obtain ⟨Φ, ΦX, hΦ, hΦX, hj⟩ := exists_tripleTransport he he'
    (B := fun _ => ContinuousLinearMap.id ℝ V₈) contMDiff_const fun x v w h => h
  have hA : ∀ x i k, frameMatrix he (scaledFrame (-1) e) x i k = if i = k then -1 else 0 :=
    fun x i k => by
    show he.coeff k x ((-1 : ℝ) • e i x) = _
    rw [map_smul, he.coeff_self (mem_univ x) k i, smul_eq_mul]
    split_ifs <;> simp
  have hac := frameVolume_absolutelyContinuous_of_frames he he'
  refine ⟨Φ, ΦX, hj, fun s a => Lp.ext ?_⟩
  filter_upwards [coeFn_defectFamily_zero hE he' hu' hq s (ΦX a), hΦX a,
    Lp.coeFn_neg (Φ (defectFamily hE he hu hq (0, s) a)),
    hΦ (defectFamily hE he hu hq (0, s) a),
    hac.ae_le (coeFn_defectFamily_zero hE he hu hq s a)] with x h1 h2 h3 h4 h5
  have hjet : (ΦX a).1 x = ((a.1 x).1, fun i => -(a.1 x).2 i) := by
    rw [h2]
    simp [jetTransportAt, hA, frameDeriv_fun_const]
  rw [h1, h3, Pi.neg_apply, h4, h5, hjet, linearizationSymbol_neg_frame he he' hdir,
    turnDefect_neg_frame he he', map_neg (scaleFunction 2), map_neg tripleEquiv,
    map_neg tripleEquiv, smul_neg]
  simp only [tripleConj_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.apply_symm_apply, neg_add]

/-- With the whole defect the kernel is even. -/
private theorem even_eigenCount_whole (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1) :
    Even (SpectralFlow.eigenCount
      (toPMap (tripleIncl he) (defectFamily hE he hu hq (0, 1))) {0}) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨Φ, ΦX, hadj, hΦX, hΦj, -⟩ := exists_halving (e := e) he
  obtain ⟨R, RX, hR2, hRj, hR, hRX⟩ := exists_turnTransport he hu hq hq1
  have hcr := compactResolvent_congruence
    (compactResolvent_defectFamily hE he hu hq hq1 (0, 1)) Φ ΦX hΦj
  rw [← eigenCount_congruence_zero Φ ΦX hΦj (injective_tripleIncl he)]
  refine SpectralFlow.even_eigenCount_of_exists ?_
    ⟨R.toLinearEquiv.toLinearMap, hR2, SpectralFlow.map_eigenspace_le_of_commute
      hcr.injective RX hRj
      (congruence_defectFamily_turn hE he hu hq hq1 hadj hΦX hR hRX (isTurned_zero he))⟩
  rw [← Icc_self (0 : ℝ)]
  exact hcr.finiteDimensional_spectralSubspace 0 0

/-- Without defect the kernel off forms and functions is even. -/
private theorem even_finrank_spinorKernel (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1) :
    Even (finrank ℝ ↥((LinearMap.ker (linearizationL hE he hu 0 :
          ↥(frameSobolevJets V₈ he) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))).map
        (tripleIncl he : ↥(frameSobolevJets V₈ he) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e)) ⊓
      LinearMap.ker (tripleProj (frameVolume e) formProj :
        Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e)))) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨PX, hjP, hPX⟩ := exists_jetProj he formProj
  obtain ⟨Φ, ΦX, hadj, hΦX, -, -⟩ := exists_halving (e := e) he
  obtain ⟨R, RX, hR2, hRj, hR, hRX⟩ := exists_turnTransport he hu hq hq1
  have hinj := injective_tripleIncl (I := I) he
  -- on jets without forms and functions the halving is the identity
  have hfix : ∀ b, PX b = 0 → ΦX b = b := fun b hb => Subtype.ext (Lp.ext (by
    filter_upwards [hΦX b, hPX b, Lp.coeFn_zero (V₈ × (Fin 3 → V₈)) 2 (frameVolume e)]
      with x h1 h2 h3
    rw [hb] at h2
    have h4 := h2.symm.trans h3
    simp only [formProj_apply, Prod.ext_iff, funext_iff, Prod.fst_zero, Prod.snd_zero,
      Pi.zero_apply] at h4
    rw [h1]
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) (funext fun i => Prod.ext rfl (Prod.ext ?_ ?_))
    · simp
    · simp [h4.1.2.2]
    · simp
    · simp [(h4.2 i).2.2]))
  have hPR : ∀ a, PX a = 0 → PX (RX a) = 0 := fun a ha => hinj (by
    rw [hjP, hRj, map_zero]
    have h0 : tripleProj (frameVolume e) formProj (tripleIncl he a) = 0 := by
      rw [← hjP, ha, map_zero]
    refine Lp.ext ?_
    filter_upwards [coeFn_tripleProj (frameVolume e) formProj (R (tripleIncl he a)),
      hR (tripleIncl he a), coeFn_tripleProj (frameVolume e) formProj (tripleIncl he a),
      Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x h1 h2 h3 h4
    rw [h0, h4] at h3
    have h5 := tripleEquiv.injective ((map_zero tripleEquiv).trans h3)
    simp only [formProj_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h5
    rw [h1, h2, h4]
    simp [turnPair_apply, ← h5.2.1, ← h5.2.2, Prod.ext_iff])
  have hzero : ∀ b, PX b = 0 →
      (linearizationL hE he hu 0 b = 0 ↔ congruence (defectFamily hE he hu hq (0, 1))
        Φ.toContinuousLinearMap ΦX.toContinuousLinearMap b = 0) := fun b hb => by
    have h := defectFamily_sub_formProj hE he hu hq hPX 1 b
    rw [hb, sub_zero, defectFamily_zero] at h
    rw [← h, show congruence (defectFamily hE he hu hq (0, 1)) Φ.toContinuousLinearMap
      ΦX.toContinuousLinearMap b = ContinuousLinearMap.adjoint Φ.toContinuousLinearMap
        (defectFamily hE he hu hq (0, 1) (ΦX b)) from rfl, hfix b hb]
    exact (map_eq_zero_iff _ (injective_adjoint_of_surjective
      (Φ := Φ.toContinuousLinearMap) Φ.surjective)).symm
  have hfin := (compactResolvent_linearizationL hE he hu 0).finiteDimensional_map_ker
  obtain ⟨K, hK⟩ : ∃ K, K = (LinearMap.ker (linearizationL hE he hu 0 :
          ↥(frameSobolevJets V₈ he) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))).map
        (tripleIncl he : ↥(frameSobolevJets V₈ he) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e)) ⊓
      LinearMap.ker (tripleProj (frameVolume e) formProj :
        Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e)) := ⟨_, rfl⟩
  have : FiniteDimensional ℝ K := hK ▸ Submodule.finiteDimensional_of_le inf_le_left
  rw [← hK]
  have hmap : ∀ v ∈ K, R.toLinearEquiv.toLinearMap v ∈ K := by
    rw [hK]
    rintro _ ⟨⟨a, ha, rfl⟩, hPa⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← hjP] at ha hPa
    have hP0 : PX a = 0 := hinj (hPa.trans (map_zero _).symm)
    refine ⟨⟨RX a, ?_, hRj a⟩, ?_⟩
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      rw [hzero _ (hPR a hP0), congruence_defectFamily_turn hE he hu hq hq1 hadj hΦX hR hRX
        (isTurned_zero he), (hzero a hP0).1 ha, map_zero]
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      show tripleProj (frameVolume e) formProj (R (tripleIncl he a)) = 0
      rw [← hRj, ← hjP, hPR a hP0, map_zero]
  exact SpectralFlow.even_finrank_of_apply_apply_eq_neg
    (R.toLinearEquiv.toLinearMap.restrict hmap) fun v => Subtype.ext (hR2 v.1)

/-- The kernel at zero has the parity of the kernel on forms and functions. -/
private theorem negOnePow_eigenCount_zero (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1) :
    ((SpectralFlow.eigenCount
        (toPMap (tripleIncl he) (linearizationL hE he hu 0)) {0} : ℕ) : ℤ).negOnePow =
      ((finrank ℝ (formKernel hE he hu) : ℕ) : ℤ).negOnePow := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨PX, hjP, hPX⟩ := exists_jetProj he formProj
  obtain ⟨P, hPdef⟩ : ∃ P, P = tripleProj (frameVolume e) formProj := ⟨_, rfl⟩
  have hP : ∀ v, P (P v) = P v := by
    rw [hPdef]
    exact tripleProj_tripleProj _ fun w => by simp
  have hcr := compactResolvent_linearizationL hE he hu 0
  have hc : ∀ a, linearizationL hE he hu 0 (PX a) = P (linearizationL hE he hu 0 a) := fun a => by
    rw [hPdef, ← defectFamily_zero hE he hu hq 0]
    exact defectFamily_formProj hE he hu hu hq hPX 0 a
  rw [← hPdef] at hjP
  rw [eigenCount_reduced P PX hP hjP hcr hc, Nat.cast_add, Int.negOnePow_add, Int.negOnePow_even _
    ((Int.even_coe_nat _).2 (hPdef ▸ even_finrank_spinorKernel hE he hu hq hq1)), one_mul,
    formKernel, hPdef]

/-- **The parity in the opposite frame** differs by the parity of the kernel on forms and
functions. -/
theorem turnParity_neg_frame (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ (scaledFrame (-1) e) univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1) :
    turnParity hE he' hu' hq =
      ((finrank ℝ (formKernel hE he hu) : ℕ) : ℤ).negOnePow * turnParity hE he hu hq := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have := completeSpace_frameSobolevJets (V := V₈) he'
  have hf : ∀ {f : Fin 3 → (x : M) → TangentSpace I x} (h : IsLocalFrameOn I E ∞ f univ),
      ContMDiff I I.tangent ∞ (fun x => (⟨x, f 0 x⟩ : TangentBundle I M)) ∧ ∀ x, f 0 x ≠ 0 :=
    fun h => ⟨contMDiff_totalSpace_of_isLocalFrameOn h 0,
      fun x => (h.linearIndependent (mem_univ x)).ne_zero 0⟩
  rw [turnParity_eq_of_field hE he hu (hf he) hq hq1,
    turnParity_eq_of_field hE he' hu' (hf he') hq hq1,
    finrank_formKernel_eq hE he he hu (hf he)]
  obtain ⟨Φ, ΦX, hj, hneg⟩ := exists_neg_intertwining hE he he' (hf he) (hf he')
    ((direction_frame_eq he' 0).trans (direction_frame_eq he 0).symm) hq
  have hflow := segmentFlow_of_neg (S := fun s : ℝ => defectFamily hE he (hf he) hq (0, s))
    (S' := fun s : ℝ => defectFamily hE he' (hf he') hq (0, s))
    ((continuous_defectFamily hE he (hf he) hq).comp (continuous_const.prodMk continuous_id))
    (fun s => compactResolvent_defectFamily hE he (hf he) hq hq1 (0, s))
    (injective_tripleIncl he') ΦX Φ hj hneg 0 1
  have hseg : ∀ {f : Fin 3 → (x : M) → TangentSpace I x} (h : IsLocalFrameOn I E ∞ f univ),
      turnParity hE h (hf h) hq = (SpectralFlow.segmentFlow (tripleIncl h)
        (fun s : ℝ => defectFamily hE h (hf h) hq (0, s)) 0 1).negOnePow := fun {f} h => by
    refine congrArg Int.negOnePow (SpectralFlow.segmentFlow_congr _ fun t => ?_)
    simp [AffineMap.lineMap_apply_module]
  rw [hseg he, hseg he', hflow, defectFamily_zero, Int.negOnePow_sub, Int.negOnePow_add,
    Int.negOnePow_neg, negOnePow_eigenCount_zero hE he (hf he) hq hq1,
    Int.negOnePow_even _ ((Int.even_coe_nat _).2 (even_eigenCount_whole hE he (hf he) hq hq1)),
    mul_one, mul_comm]

/-- **The opposite field has the same parity.** -/
theorem turnParity_neg_field (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {q q' : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q)
    (hq' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q') (h : ∀ x, q' x = -q x) :
    turnParity hE he hu hq' = turnParity hE he hu hq := by
  obtain rfl : q' = fun x => -q x := funext h
  have hF : defectFamily hE he hu hq' = defectFamily hE he hu hq := funext fun p => by
    have hd : defectField he hq' = defectField he hq := by
      refine ContinuousMap.ext fun x => ?_
      simp only [defectField, turnDefect_neg_field]
    simp only [defectFamily, defectL, hd]
  unfold turnParity
  rw [hF]

end SeibergWitten

end
