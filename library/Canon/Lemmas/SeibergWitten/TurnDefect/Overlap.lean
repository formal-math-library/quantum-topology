/-
Cut off triples carried between two framed manifolds through a common open piece.
-/
import Canon.Lemmas.Manifold.CoordinateMapVolume
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Splitting
import Canon.Lemmas.SeibergWitten.Invariance.Sign.JetTransportSupport
import Canon.Lemmas.SeibergWitten.TurnDefect.Covariance
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Triples on overlapping manifolds

Let a framed manifold `S` be identified with open pieces of two framed manifolds, by two
frames which differ by a rotation at every point.  A cut-off function of compact support on `S`
carries triples of one manifold boundedly to the other: cut off, rotated and extended by
zero.  On square integrable triples the map of the other direction is the adjoint.

## Main definitions

* `SeibergWitten.IsFrameOverlap`: such a piece.

## Main results

* `SeibergWitten.IsFrameOverlap.exists_cutoff`: a function on the piece extended by zero.
* `SeibergWitten.IsFrameOverlap.exists_overlapMap`: the maps.
* `SeibergWitten.IsFrameOverlap.inner_overlapMap`: the adjoint.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology Matrix
open Set Filter Quaternion Manifold MeasureTheory SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [MeasurableSpace S]
  [BorelSpace S] [BoundarylessManifold I S] [T2Space S] [SigmaCompactSpace S]
  {e : Fin 3 → (y : M) → TangentSpace I y} {e' : Fin 3 → (y : N) → TangentSpace I y}
  {f f' : Fin 3 → (x : S) → TangentSpace I x}
  {j : OpenPartialHomeomorph S M} {j' : OpenPartialHomeomorph S N}

/-- A manifold identified with open pieces of two framed manifolds by frames which differ by a
rotation at every point. -/
structure IsFrameOverlap (hf' : IsLocalFrameOn I E ∞ f' univ)
    (f : Fin 3 → (x : S) → TangentSpace I x) (e : Fin 3 → (y : M) → TangentSpace I y)
    (e' : Fin 3 → (y : N) → TangentSpace I y) (j : OpenPartialHomeomorph S M)
    (j' : OpenPartialHomeomorph S N) : Prop where
  identification : IsFrameIdentification f e j
  identification' : IsFrameIdentification f' e' j'
  source_eq : j.source = univ
  source_eq' : j'.source = univ
  orthogonal : ∀ x, frameMatrix hf' f x * (frameMatrix hf' f x)ᵀ = 1
  det_eq_one : ∀ x, (frameMatrix hf' f x).det = 1

variable {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}
  {hf : IsLocalFrameOn I E ∞ f univ} {hf' : IsLocalFrameOn I E ∞ f' univ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ S]
  [MeasurableSpace S] [BorelSpace S] [BoundarylessManifold I S] [T2Space S]
  [SigmaCompactSpace S] in
/-- A smooth multiple of a smooth field is smooth. -/
private theorem contMDiff_smul_field {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {φ : S → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {R : S → W} (hR : ContMDiff I 𝓘(ℝ, W) ∞ R) :
    ContMDiff I 𝓘(ℝ, W) ∞ fun x => φ x • R x :=
  hφ.smul hR

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ S]
  [MeasurableSpace S] [BorelSpace S] [BoundarylessManifold I S] [T2Space S]
  [SigmaCompactSpace S] [ChartedSpace H S] in
/-- A multiple of compact support of a field has compact support. -/
private theorem hasCompactSupport_smul_field {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {φ : S → ℝ} (hφ : HasCompactSupport φ) (R : S → W) :
    HasCompactSupport fun x => φ x • R x :=
  hφ.smul_right

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ S]
  [MeasurableSpace S] [BorelSpace S] [BoundarylessManifold I S] [T2Space S]
  [SigmaCompactSpace S] [ChartedSpace H S] in
/-- A continuous function of compact support is bounded. -/
private theorem exists_norm_le_of_hasCompactSupport {W : Type*} [NormedAddCommGroup W]
    {F : S → W} (hF : Continuous F) (hc : HasCompactSupport F) : ∃ c : ℝ, ∀ x, ‖F x‖ ≤ c :=
  hc.exists_bound_of_continuous hF

/-- A rotation with a factor of compact support, on square integrable triples and on jets. -/
private theorem exists_cutRotation (hf : IsLocalFrameOn I E ∞ f univ)
    (hf' : IsLocalFrameOn I E ∞ f' univ) (hvol : frameVolume f = frameVolume f') {φ : S → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ) :
    ∃ (B : S → V₈ →L[ℝ] V₈)
      (T : Lp TripleSpace 2 (frameVolume f') →L[ℝ] Lp TripleSpace 2 (frameVolume f))
      (TX : ↥(frameSobolevJets V₈ hf') →L[ℝ] ↥(frameSobolevJets V₈ hf)),
      (∀ x, φ =ᶠ[𝓝 x] (fun _ => 1) →
        B =ᶠ[𝓝 x] fun z => tripleRotation (frameMatrix hf' f z)) ∧
      (∀ w, T w =ᵐ[frameVolume f] fun x =>
        φ x • tripleConj (tripleRotation (frameMatrix hf' f x)) (w x)) ∧
      (∀ J, ∀ᵐ x ∂frameVolume f, (TX J).1 x = jetTransportAt hf' f B x (J.1 x)) ∧
      ∀ J, tripleIncl hf (TX J) = T (tripleIncl hf' J) := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact H S
  obtain ⟨B, hB, hBs, hBc⟩ : ∃ B : S → V₈ →L[ℝ] V₈,
      (∀ x v, B x v = φ x • tripleRotation (frameMatrix hf' f x) v) ∧
      ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] V₈) ∞ B ∧ HasCompactSupport B :=
    ⟨_, fun x v => rfl,
      contMDiff_smul_field hφ (contMDiff_tripleRotation hf' hf),
      hasCompactSupport_smul_field hc _⟩
  have hvol' : frameVolume f ≤ (1 : NNReal) • frameVolume f' := by rw [one_smul, hvol]
  have hBt : Continuous fun x => tripleConj (B x) :=
    continuous_const.clm_comp (hBs.continuous.clm_comp continuous_const)
  have hBtc : HasCompactSupport fun x => tripleConj (B x) :=
    HasCompactSupport.intro hBc fun x hx => by
      refine ContinuousLinearMap.ext fun p => ?_
      simp only [tripleConj_apply, image_eq_zero_of_notMem_tsupport hx, _root_.zero_apply,
        map_zero]
  have hF : ∃ c : ℝ, ∀ x, ‖(fun x => tripleConj (B x)) x‖ ≤ c :=
    exists_norm_le_of_hasCompactSupport (W := TripleSpace →L[ℝ] TripleSpace) hBt hBtc
  obtain ⟨c, hc'⟩ := hF
  obtain ⟨TB, hTB⟩ := exists_transportLp_of_norm_le hvol' hBt hc'
  obtain ⟨TBX, hTBX⟩ := exists_jetTransport_of_hasCompactSupport hf' hf hvol' hBs hBc
  refine ⟨B, TB, TBX, fun x hx => ?_, fun w => ?_, hTBX, fun J => Lp.ext ?_⟩
  · filter_upwards [hx] with z hz
    exact ContinuousLinearMap.ext fun v => by rw [hB z v, hz, one_smul]
  · filter_upwards [hTB w] with x hx
    rw [hx]
    simp only [tripleConj_apply, hB, map_smul]
  · filter_upwards [coeFn_tripleIncl hf (TBX J), hTBX J, hTB (tripleIncl hf' J),
      (show ∀ᵐ x ∂frameVolume f, tripleIncl hf' J x = tripleEquiv (J.1 x).1 by
        rw [hvol]; exact coeFn_tripleIncl hf' J)] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    simp [jetTransportAt]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S]
  [BoundarylessManifold I S] [T2Space S] [SigmaCompactSpace S] in
/-- Where the factor is one, the rotated jet of a cut-off jet is the cut-off rotated jet. -/
private theorem jetTransportAt_cut {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {B R : S → V →L[ℝ] W} {χ : S → ℝ} {x : S}
    (hev : B =ᶠ[𝓝 x] R) (J : V × (Fin 3 → V)) :
    jetTransportAt hf' f B x
        (χ x • J.1, fun k => χ x • J.2 k + frameDeriv f' k χ x • J.1) =
      (χ x • (jetTransportAt hf' f R x J).1, fun i => χ x • (jetTransportAt hf' f R x J).2 i +
        frameDeriv f i χ x • (jetTransportAt hf' f R x J).1) := by
  have hBd : ∀ i, frameDeriv f i B x = frameDeriv f i R x := fun i =>
    congrArg (fun L : TangentSpace I x →L[ℝ] (V →L[ℝ] W) => L (f i x)) hev.mfderiv_eq
  simp only [jetTransportAt, hBd, hev.eq_of_nhds, map_smul]
  refine Prod.ext rfl (funext fun i => ?_)
  show R x _ + _ = χ x • _ + frameDeriv f i χ x • _
  rw [frameDeriv_eq_sum_frameMatrix_smul hf' f i χ x]
  simp only [smul_eq_mul, Finset.sum_smul, smul_add, Finset.smul_sum, map_sum, map_add,
    map_smul, Finset.sum_add_distrib, smul_smul, mul_comm (χ x)]
  abel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace S] [BorelSpace S] [BoundarylessManifold I S] [T2Space S]
  [SigmaCompactSpace S] in
/-- Glueing back, by a cut-off which is one near the support, the transport of a cut-off jet. -/
private theorem glue_jetTransportAt_cut {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {B R : S → V →L[ℝ] W} {φ χ : S → ℝ} {φM χM : M → ℝ}
    {δ δ₁ : ℝ} (hj : IsFrameIdentification f e j) (hM : IsSharedCutoff e j δ χ χM)
    (hφM : IsSharedCutoff e j δ₁ φ φM)
    (hnear : ∀ x ∈ tsupport χ, φ x = 1 ∧ φ =ᶠ[𝓝 x] fun _ => 1)
    (hBR : ∀ x, φ =ᶠ[𝓝 x] (fun _ => 1) → B =ᶠ[𝓝 x] R) {y : M} {J : V × (Fin 3 → V)}
    {G : W × (Fin 3 → W)}
    (hG : y ∈ j.target → G = jetTransportAt hf' f B (j.symm y)
      (χ (j.symm y) • J.1,
        fun k => χ (j.symm y) • J.2 k + frameDeriv f' k χ (j.symm y) • J.1)) :
    ((φM y • G.1, fun i => φM y • G.2 i + frameDeriv e i φM y • G.1) : W × (Fin 3 → W)) =
      (χM y • (jetTransportAt hf' f R (j.symm y) J).1,
        fun i => χM y • (jetTransportAt hf' f R (j.symm y) J).2 i +
          frameDeriv e i χM y • (jetTransportAt hf' f R (j.symm y) J).1) := by
  by_cases hyt : y ∈ j.target
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y :=
      ⟨j.symm y, j.map_target hyt, j.right_inv hyt⟩
    rw [hG hyt, j.left_inv hx, hM.apply_eq x hx, hφM.apply_eq x hx]
    have hdχ : ∀ i, frameDeriv e i χM (j x) = frameDeriv f i χ x := fun i =>
      (hM.frameDeriv_eq hj hx i).symm
    have hdφ : ∀ i, frameDeriv e i φM (j x) = frameDeriv f i φ x := fun i =>
      (hφM.frameDeriv_eq hj hx i).symm
    by_cases hxs : x ∈ tsupport χ
    · have hφd : ∀ i, frameDeriv f i φ x = 0 := fun i => by
        unfold frameDeriv
        rw [(hnear x hxs).2.mfderiv_eq, mfderiv_const]
        rfl
      rw [jetTransportAt_cut (hBR x (hnear x hxs).2)]
      simp only [hdχ, hdφ, hφd, (hnear x hxs).1, zero_smul, add_zero, one_smul]
    · have h0 : ∀ i, frameDeriv f' i χ x = 0 := fun i =>
        frameDeriv_eq_zero_of_notMem_tsupport f' i hxs
      have h0' : ∀ i, frameDeriv f i χ x = 0 := fun i =>
        frameDeriv_eq_zero_of_notMem_tsupport f i hxs
      simp [jetTransportAt, hdχ, h0, h0', image_eq_zero_of_notMem_tsupport hxs]
  · have h0 : ∀ i, frameDeriv e i χM y = 0 := fun i =>
      frameDeriv_eq_zero_of_notMem_tsupport e i fun h' => hyt (hM.tsupport_subset' h')
    have h0' : ∀ i, frameDeriv e i φM y = 0 := fun i =>
      frameDeriv_eq_zero_of_notMem_tsupport e i fun h' => hyt (hφM.tsupport_subset' h')
    simp [h0, h0', hM.eq_zero' hyt, hφM.eq_zero' hyt]

namespace IsFrameOverlap

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N] [IsManifold I ∞ N]
  [MeasurableSpace S] [BorelSpace S] [BoundarylessManifold I S] [T2Space S]
  [SigmaCompactSpace S] in
/-- The same piece with the roles exchanged. -/
theorem symm (h : IsFrameOverlap hf' f e e' j j') (hf : IsLocalFrameOn I E ∞ f univ) :
    IsFrameOverlap hf f' e' e j' j where
  identification := h.identification'
  identification' := h.identification
  source_eq := h.source_eq'
  source_eq' := h.source_eq
  orthogonal x := by
    rw [frameMatrix_eq_transpose hf' hf (h.orthogonal x), Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp (h.orthogonal x)
  det_eq_one x := by
    rw [frameMatrix_eq_transpose hf' hf (h.orthogonal x), Matrix.det_transpose, h.det_eq_one x]

omit [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I N] [T2Space N]
  [SigmaCompactSpace N] [IsManifold I ∞ N] [BoundarylessManifold I S] [T2Space S]
  [SigmaCompactSpace S] in
/-- The two frames of the piece have one volume. -/
theorem frameVolume_eq (h : IsFrameOverlap hf' f e e' j j') :
    frameVolume f = frameVolume f' := by
  have hfun : (fun i x => ∑ k, frameMatrix hf' f x i k • f' k x) = f :=
    funext fun i => funext fun x => sum_frameMatrix_smul hf' f i x
  rw [← hfun]
  exact frameVolume_matrix_smul_of_abs_det_eq_one hf' fun x => by rw [h.det_eq_one x, abs_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N] [IsManifold I ∞ N] [SigmaCompactSpace M]
  [BoundarylessManifold I S] [T2Space S] [SigmaCompactSpace S] [BoundarylessManifold I M] in
/-- **A cut-off function on the piece, extended by zero.** -/
theorem exists_cutoff (h : IsFrameOverlap hf' f e e' j j') (he : IsLocalFrameOn I E ∞ e univ)
    {χ : S → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hc : HasCompactSupport χ) (h1 : ∀ x, |χ x| ≤ 1) :
    ∃ (δ : ℝ) (χ' : M → ℝ), IsSharedCutoff e j δ χ χ' := by
  set χ' : M → ℝ := j.target.indicator (χ ∘ j.symm)
  have hK : IsCompact (j '' tsupport χ) :=
    hc.image_of_continuousOn (j.continuousOn.mono (h.source_eq ▸ subset_univ _))
  have h0 : ∀ y ∉ j '' tsupport χ, χ' y = 0 := fun y hy => by
    by_cases hyt : y ∈ j.target
    · rw [show χ' y = χ (j.symm y) from indicator_of_mem hyt _]
      exact image_eq_zero_of_notMem_tsupport fun h' => hy ⟨_, h', j.right_inv hyt⟩
    · exact indicator_of_notMem hyt _
  have hts : tsupport χ' ⊆ j '' tsupport χ :=
    closure_minimal (fun y hy => by_contra fun h' => hy (h0 y h')) hK.isClosed
  have hsub : j '' tsupport χ ⊆ j.target := by
    rintro _ ⟨x, -, rfl⟩
    exact j.map_source (h.source_eq ▸ mem_univ x)
  have hsm : ContMDiff I 𝓘(ℝ) ∞ χ' := fun y => by
    by_cases hy : y ∈ j.target
    · refine (hχ.contMDiffAt.comp y (h.identification.contMDiffOn_symm.contMDiffAt
        (j.open_target.mem_nhds hy))).congr_of_eventuallyEq ?_
      filter_upwards [j.open_target.mem_nhds hy] with z hz
      exact indicator_of_mem hz _
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h' => hy (hsub h')] with z hz
      exact h0 z hz
  have hd : ∀ i, Continuous (frameDeriv e i χ') := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hsm
      (m := ∞) (by exact_mod_cast le_top)
  have hcs : ∀ i, HasCompactSupport (frameDeriv e i χ') := fun i =>
    HasCompactSupport.intro hK fun y hy =>
      frameDeriv_eq_zero_of_notMem_tsupport e i fun h' => hy (hts h')
  choose c hc' using fun i => (hcs i).exists_bound_of_continuous (hd i)
  refine ⟨∑ i, |c i|, χ', hχ, hsm, h.source_eq ▸ subset_univ _, hts.trans hsub, fun x hx => ?_,
    fun y => ?_, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i y => ?_⟩
  · rw [show χ' (j x) = χ (j.symm (j x)) from indicator_of_mem (j.map_source hx) _, j.left_inv hx]
  · by_cases hy : y ∈ j.target
    · rw [show χ' y = χ (j.symm y) from indicator_of_mem hy _]
      exact h1 _
    · rw [show χ' y = 0 from indicator_of_notMem hy _, abs_zero]
      exact zero_le_one
  · exact ((hc' i y).trans (le_abs_self _)).trans
      (Finset.single_le_sum (fun k _ => abs_nonneg (c k)) (Finset.mem_univ i))

/-- **A cut-off function carries triples from one manifold to the other.** -/
theorem exists_overlapMap (h : IsFrameOverlap hf' f e e' j j') (hf : IsLocalFrameOn I E ∞ f univ)
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) {χ : S → ℝ}
    {δ δ' : ℝ} {χM : M → ℝ} {χN : N → ℝ} (hc : HasCompactSupport χ)
    (hM : IsSharedCutoff e j δ χ χM) (hN : IsSharedCutoff e' j' δ' χ χN) :
    ∃ (T : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e))
      (TX : ↥(frameSobolevJets V₈ he') →L[ℝ] ↥(frameSobolevJets V₈ he)),
      (∀ w, T w =ᵐ[frameVolume e] fun y => χM y •
        tripleConj (tripleRotation (frameMatrix hf' f (j.symm y))) (w (j' (j.symm y)))) ∧
      (∀ J, ∀ᵐ y ∂frameVolume e, (TX J).1 y =
        (χM y • (jetTransportAt hf' f (fun x => tripleRotation (frameMatrix hf' f x)) (j.symm y)
            (J.1 (j' (j.symm y)))).1,
          fun i => χM y • (jetTransportAt hf' f (fun x => tripleRotation (frameMatrix hf' f x))
              (j.symm y) (J.1 (j' (j.symm y)))).2 i +
            frameDeriv e i χM y • (jetTransportAt hf' f
              (fun x => tripleRotation (frameMatrix hf' f x)) (j.symm y)
              (J.1 (j' (j.symm y)))).1)) ∧
      ∀ J, tripleIncl he (TX J) = T (tripleIncl he' J) := by
  set R := fun x => tripleRotation (frameMatrix hf' f x)
  -- a cut-off which is one near the support
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace H S
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact H S
  obtain ⟨C, hC, hKC, -⟩ := exists_compact_between hc isOpen_univ (subset_univ _)
  obtain ⟨φ, hφ1, hφ0, hφb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) I
    (isClosed_tsupport χ) hKC
  have hφc : HasCompactSupport φ := HasCompactSupport.intro hC hφ0
  obtain ⟨δ₁, φM, hφM⟩ := h.exists_cutoff he (χ := φ) φ.contMDiff hφc fun x =>
    abs_le.2 ⟨by linarith [(hφb x).1], (hφb x).2⟩
  have hnear : ∀ x ∈ tsupport χ, φ x = 1 ∧ (φ : S → ℝ) =ᶠ[𝓝 x] fun _ => 1 := fun x hx =>
    ⟨hφ1.self_of_nhdsSet x hx, hφ1.filter_mono (nhds_le_nhdsSet hx)⟩
  -- the three steps
  obtain ⟨cut, glue', cutH, glueH', P'⟩ :=
    exists_isCutPair (he := he') (he' := hf') h.identification' hN
  obtain ⟨cut', glue, cutH', glueH, P⟩ :=
    exists_isCutPair (he := he) (he' := hf) h.identification hφM
  obtain ⟨B, TB, TBX, hBev, hTB, hTBX, hTBj⟩ :=
    exists_cutRotation hf hf' h.frameVolume_eq φ.contMDiff hφc
  refine ⟨glueH ∘L TB ∘L cutH, glue ∘L TBX ∘L cut, fun w => ?_, fun J => ?_, fun J => ?_⟩
  · have hS : (TB (cutH w) : S → TripleSpace) =ᵐ[frameVolume f] fun x =>
        φ x • χ x • tripleConj (R x) (w (j' x)) := by
      have hcut : cutH w =ᵐ[frameVolume f] fun x => χ x • w (j' x) := by
        rw [h.frameVolume_eq]
        exact P'.coeFn_cutH w
      filter_upwards [hTB (cutH w), hcut] with x h1 h2
      rw [h1, h2, map_smul]
    simp only [ContinuousLinearMap.comp_apply]
    refine (P.coeFn_glueH _).trans ?_
    filter_upwards [h.identification.symm.ae_eq_comp hS] with y hy
    by_cases hyt : y ∈ j.target
    · rw [hy hyt, ← hM.apply_symm hyt]
      by_cases hx : j.symm y ∈ tsupport χ
      · rw [← hφM.apply_symm hyt, (hnear _ hx).1, one_smul, one_smul]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · rw [hφM.eq_zero' hyt, hM.eq_zero' hyt, zero_smul, zero_smul]
  · have hS : ((TBX (cut J)).1 : S → V₈ × (Fin 3 → V₈)) =ᵐ[frameVolume f] fun x =>
        jetTransportAt hf' f B x (χ x • (J.1 (j' x)).1, fun k => χ x • (J.1 (j' x)).2 k +
          frameDeriv f' k χ x • (J.1 (j' x)).1) := by
      have hcut : ((cut J).1 : S → V₈ × (Fin 3 → V₈)) =ᵐ[frameVolume f] fun x =>
          (χ x • (J.1 (j' x)).1, fun k => χ x • (J.1 (j' x)).2 k +
            frameDeriv f' k χ x • (J.1 (j' x)).1) := by
        rw [h.frameVolume_eq]
        exact P'.coeFn_cut J
      filter_upwards [hTBX (cut J), hcut] with x h1 h2
      exact h1.trans (congrArg (jetTransportAt hf' f B x) h2)
    simp only [ContinuousLinearMap.comp_apply]
    refine ((P.coeFn_glue _).trans ?_)
    have hS' : ∀ᵐ y ∂frameVolume e, y ∈ j.target → ((TBX (cut J)).1 (j.symm y)) =
        jetTransportAt hf' f B (j.symm y) (χ (j.symm y) • (J.1 (j' (j.symm y))).1,
          fun k => χ (j.symm y) • (J.1 (j' (j.symm y))).2 k +
            frameDeriv f' k χ (j.symm y) • (J.1 (j' (j.symm y))).1) :=
      IsFrameIdentification.ae_eq_comp (W := V₈ × (Fin 3 → V₈)) h.identification.symm
        (F := ((TBX (cut J)).1 : S → V₈ × (Fin 3 → V₈)))
        (G := fun x => jetTransportAt hf' f B x (χ x • (J.1 (j' x)).1,
          fun k => χ x • (J.1 (j' x)).2 k + frameDeriv f' k χ x • (J.1 (j' x)).1)) hS
    filter_upwards [hS'] with y hy
    exact glue_jetTransportAt_cut h.identification hM hφM hnear hBev hy
  · simp only [ContinuousLinearMap.comp_apply]
    rw [P.symm.tripleIncl_cut, hTBj, P'.tripleIncl_cut]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I N]
  [T2Space N] [SigmaCompactSpace N] [T2Space S] in
/-- **The map of the other direction is the adjoint.** -/
theorem inner_overlapMap (h : IsFrameOverlap hf' f e e' j j')
    (hf : IsLocalFrameOn I E ∞ f univ) {χ : S → ℝ} {δ δ' : ℝ} {χM : M → ℝ} {χN : N → ℝ}
    (hM : IsSharedCutoff e j δ χ χM) (hN : IsSharedCutoff e' j' δ' χ χN)
    {w Sv : Lp TripleSpace 2 (frameVolume e')} {v Tw : Lp TripleSpace 2 (frameVolume e)}
    (hT : Tw =ᵐ[frameVolume e] fun y => χM y •
      tripleConj (tripleRotation (frameMatrix hf' f (j.symm y))) (w (j' (j.symm y))))
    (hS : Sv =ᵐ[frameVolume e'] fun y => χN y •
      tripleConj (tripleRotation (frameMatrix hf f' (j'.symm y))) (v (j (j'.symm y)))) :
    ⟪Tw, v⟫ = ⟪w, Sv⟫ := by
  obtain ⟨-, hI⟩ := h.identification.integral_indicator_comp (L2.integrable_inner (𝕜 := ℝ) Tw v)
  obtain ⟨-, hI'⟩ := h.identification'.integral_indicator_comp (L2.integrable_inner (𝕜 := ℝ) w Sv)
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero (by
    filter_upwards [hT] with y hy hyt
    simp [hy, hM.eq_zero' hyt])] at hI
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero (by
    filter_upwards [hS] with y hy hyt
    simp [hy, hN.eq_zero' hyt])] at hI'
  rw [L2.inner_def, L2.inner_def, ← hI, ← hI', h.frameVolume_eq]
  refine integral_congr_ae ?_
  have h1 := h.identification.ae_eq_comp hT
  rw [h.frameVolume_eq] at h1
  filter_upwards [h1, h.identification'.ae_eq_comp hS] with x hx hx'
  have hs : x ∈ j.source := h.source_eq ▸ mem_univ x
  have hs' : x ∈ j'.source := h.source_eq' ▸ mem_univ x
  rw [indicator_of_mem hs, indicator_of_mem hs', Function.comp_apply, Function.comp_apply,
    hx hs, hx' hs', j.left_inv hs, j'.left_inv hs', hM.apply_eq x hs, hN.apply_eq x hs',
    real_inner_smul_left, real_inner_smul_right, frameMatrix_eq_transpose hf' hf (h.orthogonal x)]
  simp only [tripleConj_apply]
  obtain ⟨a, ha⟩ := tripleEquiv.surjective (w (j' x))
  obtain ⟨b, hb⟩ := tripleEquiv.surjective (v (j x))
  rw [← ha, ← hb]
  simp only [ContinuousLinearEquiv.symm_apply_apply, inner_tripleRotation]

end IsFrameOverlap

end SeibergWitten

end
