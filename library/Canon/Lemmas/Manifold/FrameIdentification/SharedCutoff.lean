/-
Cut-off functions shared by two identified framed manifolds.
-/
import Canon.Lemmas.Manifold.FrameIdentification.Cut
import Canon.Lemmas.Manifold.WeakFrameLeibniz
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Cutting off and glueing

Let `j` identify open sets of two framed manifolds `N` and `M`.  A cut-off shared by them is a
smooth function `χ` on `N` and one `χ'` on `M` with supports in the source and the target which
correspond under `j`, of absolute value at most one and with derivatives along the frames at most
`δ`.  Multiplying by it and carrying along `j` cuts a square integrable function of `M` off into
one of `N`; with the roles exchanged it glues.  Scalar products of cut-off functions are
integrals over `M` against the product of the cut-offs, cutting off is adjoint to glueing, and
cut-offs with sum of squares one split every jet.

## Main definitions

* `Manifold.IsSharedCutoff`: a shared cut-off.

## Main results

* `Manifold.IsSharedCutoff.inner_cut`: scalar products of cut-off functions.
* `Manifold.IsSharedCutoff.inner_cut_eq`: cutting off is adjoint to glueing.
* `Manifold.IsSharedCutoff.ae_glue_cut`: glueing back a cut-off jet.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace
open MeasureTheory Module Set Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : N) → TangentSpace I x}
  {j : OpenPartialHomeomorph N M}

/-- A cut-off function shared by two manifolds along an identification. -/
structure IsSharedCutoff (e : ι → (x : M) → TangentSpace I x) (j : OpenPartialHomeomorph N M)
    (δ : ℝ) (χ : N → ℝ) (χ' : M → ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ χ
  contMDiff' : ContMDiff I 𝓘(ℝ) ∞ χ'
  tsupport_subset : tsupport χ ⊆ j.source
  tsupport_subset' : tsupport χ' ⊆ j.target
  apply_eq : ∀ x ∈ j.source, χ' (j x) = χ x
  abs_le : ∀ y, |χ' y| ≤ 1
  nonneg : 0 ≤ δ
  abs_frameDeriv_le : ∀ i y, |frameDeriv e i χ' y| ≤ δ

namespace IsSharedCutoff

variable {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
/-- It vanishes off the source. -/
theorem eq_zero (h : IsSharedCutoff e j δ χ χ') {x : N} (hx : x ∉ j.source) : χ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => hx (h.tsupport_subset h')

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
/-- It vanishes off the target. -/
theorem eq_zero' (h : IsSharedCutoff e j δ χ χ') {y : M} (hy : y ∉ j.target) : χ' y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => hy (h.tsupport_subset' h')

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
/-- Its value through the inverse. -/
theorem apply_symm (h : IsSharedCutoff e j δ χ χ') {y : M} (hy : y ∈ j.target) :
    χ (j.symm y) = χ' y := by
  rw [← h.apply_eq _ (j.map_target hy), j.right_inv hy]

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
/-- Its absolute value is at most one on both manifolds. -/
theorem abs_le_left (h : IsSharedCutoff e j δ χ χ') (x : N) : |χ x| ≤ 1 := by
  by_cases hx : x ∈ j.source
  · rw [← h.apply_eq x hx]
    exact h.abs_le _
  · rw [h.eq_zero hx, abs_zero]
    exact zero_le_one

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
/-- The derivatives correspond. -/
theorem frameDeriv_eq (h : IsSharedCutoff e j δ χ χ') (hj : IsFrameIdentification e' e j)
    {x : N} (hx : x ∈ j.source) (i : ι) :
    frameDeriv e' i χ x = frameDeriv e i χ' (j x) := by
  rw [← hj.frameDeriv_comp hx i (h.contMDiff'.mdifferentiableAt (by simp))]
  have hev : χ =ᶠ[𝓝 x] χ' ∘ j := by
    filter_upwards [j.open_source.mem_nhds hx] with z hz
    exact (h.apply_eq z hz).symm
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e' i x))
    (hev.mfderiv_eq (I := I) (I' := 𝓘(ℝ)))

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
/-- The derivatives are bounded by `δ` on both manifolds. -/
theorem abs_frameDeriv_left_le (h : IsSharedCutoff e j δ χ χ')
    (hj : IsFrameIdentification e' e j) (i : ι) (x : N) : |frameDeriv e' i χ x| ≤ δ := by
  by_cases hx : x ∈ j.source
  · rw [h.frameDeriv_eq hj hx i]
    exact h.abs_frameDeriv_le i _
  · rw [frameDeriv_eq_zero_of_notMem_tsupport e' i fun h' => hx (h.tsupport_subset h'), abs_zero]
    exact h.nonneg

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
/-- The same cut-off seen from the other manifold. -/
theorem symm (h : IsSharedCutoff e j δ χ χ') (hj : IsFrameIdentification e' e j) :
    IsSharedCutoff e' j.symm δ χ' χ where
  contMDiff := h.contMDiff'
  contMDiff' := h.contMDiff
  tsupport_subset := h.tsupport_subset'
  tsupport_subset' := h.tsupport_subset
  apply_eq _ hy := h.apply_symm hy
  abs_le := h.abs_le_left
  nonneg := h.nonneg
  abs_frameDeriv_le := h.abs_frameDeriv_left_le hj

section Integral

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I N]
  [SigmaCompactSpace N] [Fintype ι]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Cutting off square integrable functions.** -/
theorem exists_cutLp (h : IsSharedCutoff e j δ χ χ') (hj : IsFrameIdentification e' e j) :
    ∃ C : Lp W 2 (frameVolume e) →L[ℝ] Lp W 2 (frameVolume e'), ‖C‖ ≤ 1 ∧
      ∀ F, C F =ᵐ[frameVolume e'] fun x => χ x • F (j x) := by
  have hind : ∀ (F : M → W) x, χ x • F (j x) = χ x • j.source.indicator (F ∘ j) x := fun F x => by
    by_cases hx : x ∈ j.source
    · rw [indicator_of_mem hx, Function.comp_apply]
    · rw [h.eq_zero hx, zero_smul, zero_smul]
  have hbd : ∀ (F : M → W) x, ‖χ x • F (j x)‖ ≤ 1 * ‖j.source.indicator (F ∘ j) x‖ := fun F x => by
    rw [hind, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h.abs_le_left x) (norm_nonneg _)
  have hmem : ∀ F : Lp W 2 (frameVolume e),
      MemLp (fun x => χ x • F (j x)) 2 (frameVolume e') := fun F => by
    have hP := (hj.memLp_indicator_comp (Lp.memLp F)).1
    refine hP.of_le_mul (c := 1) ?_ (ae_of_all _ (hbd F))
    simp only [hind]
    exact h.contMDiff.continuous.aestronglyMeasurable.smul hP.1
  have hnorm : ∀ F, ‖(hmem F).toLp‖ ≤ 1 * ‖F‖ := fun F => by
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top F)
      ((eLpNorm_mono fun x => ?_).trans (hj.memLp_indicator_comp (Lp.memLp F)).2)
    simpa using hbd F x
  let C : Lp W 2 (frameVolume e) →ₗ[ℝ] Lp W 2 (frameVolume e') :=
    { toFun := fun F => (hmem F).toLp
      map_add' := fun F G => Lp.ext (by
        filter_upwards [(hmem (F + G)).coeFn_toLp, Lp.coeFn_add (hmem F).toLp (hmem G).toLp,
          (hmem F).coeFn_toLp, (hmem G).coeFn_toLp, hj.ae_eq_comp (Lp.coeFn_add F G)]
          with x h1 h2 h3 h4 h5
        rw [h1, h2]
        simp only [Pi.add_apply]
        rw [h3, h4]
        by_cases hx : x ∈ j.source
        · rw [h5 hx, Pi.add_apply, smul_add]
        · simp [h.eq_zero hx])
      map_smul' := fun c F => Lp.ext (by
        filter_upwards [(hmem (c • F)).coeFn_toLp, Lp.coeFn_smul c (hmem F).toLp,
          (hmem F).coeFn_toLp, hj.ae_eq_comp (Lp.coeFn_smul c F)] with x h1 h2 h3 h5
        simp only [RingHom.id_apply]
        rw [h1, h2]
        simp only [Pi.smul_apply]
        rw [h3]
        by_cases hx : x ∈ j.source
        · rw [h5 hx, Pi.smul_apply, smul_comm]
        · simp [h.eq_zero hx]) }
  exact ⟨C.mkContinuous 1 hnorm, C.mkContinuous_norm_le zero_le_one hnorm,
    fun F => (hmem F).coeFn_toLp⟩

end Integral

section Inner

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I N]
  [SigmaCompactSpace N] [Fintype ι]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **Scalar products of cut-off functions.** -/
theorem inner_cut (h : IsSharedCutoff e j δ χ χ') (hj : IsFrameIdentification e' e j) {δ₁ : ℝ}
    {φ : N → ℝ} {φ' : M → ℝ} (h' : IsSharedCutoff e j δ₁ φ φ') {F G : Lp W 2 (frameVolume e)}
    {f g : Lp W 2 (frameVolume e')} (hf : f =ᵐ[frameVolume e'] fun x => χ x • F (j x))
    (hg : g =ᵐ[frameVolume e'] fun x => φ x • G (j x)) :
    ⟪f, g⟫ = ∫ y, χ' y * φ' y * ⟪F y, G y⟫ ∂frameVolume e := by
  set Φ : M → ℝ := fun y => χ' y * φ' y * ⟪F y, G y⟫
  have hΦ : Integrable Φ (frameVolume e) := by
    refine (L2.integrable_inner (𝕜 := ℝ) F G).bdd_mul (c := 1)
      (h.contMDiff'.continuous.mul h'.contMDiff'.continuous).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (h.abs_le y) (abs_nonneg _) (h'.abs_le y)
  obtain ⟨-, hI⟩ := hj.integral_indicator_comp hΦ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    fun y hy => by simp [Φ, h.eq_zero' hy]] at hI
  rw [← hI, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x hx hx'
  rw [hx, hx', real_inner_smul_left, real_inner_smul_right]
  by_cases hxs : x ∈ j.source
  · rw [indicator_of_mem hxs, Function.comp_apply]
    simp only [Φ, h.apply_eq x hxs, h'.apply_eq x hxs]
    ring
  · rw [indicator_of_notMem hxs, h.eq_zero hxs, zero_mul]

/-- **Cutting off is adjoint to glueing.** -/
theorem inner_cut_eq (h : IsSharedCutoff e j δ χ χ') (hj : IsFrameIdentification e' e j)
    {F : Lp W 2 (frameVolume e)} {f g : Lp W 2 (frameVolume e')}
    {G : Lp W 2 (frameVolume e)} (hf : f =ᵐ[frameVolume e'] fun x => χ x • F (j x))
    (hG : G =ᵐ[frameVolume e] fun y => χ' y • g (j.symm y)) : ⟪f, g⟫ = ⟪F, G⟫ := by
  obtain ⟨-, hI⟩ := hj.integral_indicator_comp (L2.integrable_inner (𝕜 := ℝ) F G)
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero (by
    filter_upwards [hG] with y hy hyt
    simp [hy, h.eq_zero' hyt])] at hI
  rw [L2.inner_def, L2.inner_def, ← hI]
  refine integral_congr_ae ?_
  filter_upwards [hf, hj.ae_eq_comp hG] with x hx hx'
  rw [hx]
  by_cases hxs : x ∈ j.source
  · rw [indicator_of_mem hxs, Function.comp_apply, hx' hxs, j.left_inv hxs, h.apply_eq x hxs,
      real_inner_smul_left, real_inner_smul_right]
  · simp [h.eq_zero hxs, indicator_of_notMem hxs]

end Inner

section Jets

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [Fintype ι]
  {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A cut-off function glued back. -/
theorem ae_glue_cut {W : Type*} [AddCommGroup W] [Module ℝ W] (h : IsSharedCutoff e j δ χ χ') (hj : IsFrameIdentification e' e j) {φ' : M → ℝ}
    (hφ' : ∀ y ∉ j.target, φ' y = 0) {F : M → W} {f : N → W}
    (hf : f =ᵐ[frameVolume e'] fun x => χ x • F (j x)) :
    (fun y => φ' y • f (j.symm y)) =ᵐ[frameVolume e] fun y => (φ' y * χ' y) • F y := by
  filter_upwards [hj.symm.ae_eq_comp hf] with y hy
  by_cases hyt : y ∈ j.target
  · rw [hy hyt, j.right_inv hyt, h.apply_symm hyt, smul_smul]
  · rw [hφ' y hyt, zero_smul, zero_mul, zero_smul]

/-- A cut-off jet glued back is the jet multiplied by the product of the cut-offs. -/
theorem ae_glue_cutJet (h : IsSharedCutoff e j δ χ χ') (hj : IsFrameIdentification e' e j)
    {φ' : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ') (hφ' : tsupport φ' ⊆ j.target)
    {F : M → V × (ι → V)} {f : N → V × (ι → V)}
    (hf : f =ᵐ[frameVolume e'] fun x =>
      (χ x • (F (j x)).1, fun i => χ x • (F (j x)).2 i + frameDeriv e' i χ x • (F (j x)).1)) :
    (fun y => (φ' y • (f (j.symm y)).1,
        fun i => φ' y • (f (j.symm y)).2 i + frameDeriv e i φ' y • (f (j.symm y)).1))
      =ᵐ[frameVolume e] fun y => ((φ' y * χ' y) • (F y).1, fun i => (φ' y * χ' y) • (F y).2 i +
        frameDeriv e i (fun z => φ' z * χ' z) y • (F y).1) := by
  filter_upwards [hj.symm.ae_eq_comp hf] with y hy
  have hl : ∀ i, frameDeriv e i (fun z => φ' z * χ' z) y =
      φ' y * frameDeriv e i χ' y + frameDeriv e i φ' y * χ' y := fun i =>
    frameDeriv_mul_of_contMDiff hφ h.contMDiff' i y
  by_cases hyt : y ∈ j.target
  · have hd : ∀ i, frameDeriv e' i χ (j.symm y) = frameDeriv e i χ' y := fun i => by
      rw [h.frameDeriv_eq hj (j.map_target hyt), j.right_inv hyt]
    rw [hy hyt, j.right_inv hyt, h.apply_symm hyt]
    refine Prod.ext (smul_smul _ _ _) (funext fun i => ?_)
    simp only [hd, hl, smul_add, smul_smul, add_smul]
    abel
  · have h0 : φ' y = 0 := image_eq_zero_of_notMem_tsupport fun h' => hyt (hφ' h')
    have h0' : ∀ i, frameDeriv e i φ' y = 0 := fun i =>
      frameDeriv_eq_zero_of_notMem_tsupport e i fun h' => hyt (hφ' h')
    simp [h0, h0', hl]

end Jets

end IsSharedCutoff

end Manifold
