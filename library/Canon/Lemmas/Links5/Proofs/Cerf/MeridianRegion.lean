/-
The meridian region of a tube off a hole.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.SlideWindow
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bend.Slide
import Canon.Lemmas.Links5.Proofs.Cerf.FramedCores

/-!
# Meridian regions

Off the puncture the meridian region of a tube is embedded.

## Main results

* `Links5.Cerf.contMDiffAt_meridianMap`, `Links5.Cerf.injective_mfderiv_meridianMap_of_pos`,
  `Links5.Cerf.eq_of_meridianMap_eq`: off a hole the region is embedded.
* `Links5.Cerf.windowTube`: a tube over an arc in it.
-/

open Set Filter Function HandleCalculus HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

/-- The part of the punctured square in which the arcs run. -/
def arcRegion : Set (ℂ × ℝ) := {p | 9 / 5 < ‖p.1‖ ∧ |p.2| < 1}

theorem isOpen_arcRegion : IsOpen arcRegion :=
  (isOpen_lt continuous_const continuous_fst.norm).inter
    (isOpen_lt continuous_snd.abs continuous_const)

theorem arcRegion_subset_bendRegion : arcRegion ⊆ bendRegion := fun _ hp =>
  ⟨norm_pos_iff.1 (lt_trans (by norm_num) hp.1), hp.2⟩

/-- The two arcs stay off the hole. -/
theorem slideArc_mem_arcRegion {v : ℝ} (hv : v = 0 ∨ v = 1) (t : ℝ) {w : ℂ} (hw : ‖w‖ < 2) :
    slideArc v (t, w) ∈ arcRegion := by
  have hre := abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt hw)
  have him := abs_lt.1 ((Complex.abs_im_le_norm w).trans_lt hw)
  refine ⟨?_, ?_⟩
  · have him' := Complex.abs_im_le_norm (slideArc v (t, w)).1
    rcases hv with rfl | rfl
    · refine lt_of_lt_of_le ?_ him'
      rw [slideArc_im, lt_abs]
      right
      simp only
      linarith
    · rcases le_or_gt 2 |16 * t| with h | h
      · refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm (slideArc 1 (t, w)).1)
        rw [slideArc_re]
        simp only
        linarith
      · refine lt_of_lt_of_le ?_ him'
        rw [slideArc_im, slideGraph, Real.smoothTransition.one_of_one_le
          (by nlinarith [abs_lt.1 h] : 1 ≤ (9 - (16 * t) ^ 2) / 5), lt_abs]
        left
        simp only
        linarith
  · show |w.im / 8| < 1
    rw [abs_lt]
    constructor <;> linarith

/-- A point of the meridian region in the coordinates of the tube. -/
theorem exists_meridianMap_eq {α : Type*} (W : ℝ × ℂ → α) (a ε : ℝ) {c : ℝ} (hc : 0 < c) (μ : ℝ)
    (p : ℂ × ℝ) : ∃ s w, ‖w‖ = c * ‖p.1‖ ∧ meridianMap W a ε c μ p = W (s, w) := by
  refine ⟨_, _, ?_, rfl⟩
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hc.le, norm_norm]

/-- Off the hole the meridian region is the bend. -/
theorem bendMap_eventuallyEq_meridianMap {α : Type*} (W : ℝ × ℂ → α) (a ε : ℝ) (c : ℂ) {p : ℂ × ℝ}
    (hp : p ∈ arcRegion) : bendMap W a ε c 1 1 =ᶠ[𝓝 p] meridianMap W a ε c 1 := by
  filter_upwards [isOpen_arcRegion.mem_nhds hp] with q hq using
    bendMap_eq_meridianMap W a ε c 1 1 hq.1.le

/-- A tube over the arc `slideArc v` of the meridian region, `κ` times as thick as the arc. -/
def windowTube {α : Type*} (W : ℝ × ℂ → α) (a ε : ℝ) (c : ℂ) (v : ℝ) (κ : ℝ → ℝ) (p : ℝ × ℂ) : α :=
  meridianMap W a ε c 1 (slideArc v (p.1, κ p.1 • squeeze p.2))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {S : Set M} {W : ℝ × ℂ → M} (hW : IsTubeSystem S fun _ : Fin 1 => W) {a ε : ℝ}
  (hε : ε = 1 ∨ ε = -1) {c : ℝ} (hc : 0 < c) {p q : ℂ × ℝ}
include hW hc

/-- A point of the meridian region lies in the tube of the radius of its distance only. -/
theorem meridianMap_ne {μ r : ℝ} (h : r < c * ‖p.1‖) {s : ℝ} {w : ℂ} (hw : ‖w‖ ≤ r) :
    meridianMap W a ε c μ p ≠ W (s, w) := by
  obtain ⟨t, z, hz, e⟩ := exists_meridianMap_eq W a ε hc μ p
  rw [e]
  intro e'
  have h1 := (hW.injective 0 0 _ _ _ _ e').2.1
  rw [← hz, h1] at h
  exact hw.not_gt h

include hε

omit hc in
/-- Off the hole the meridian region is smooth. -/
theorem contMDiffAt_meridianMap (hp : p ∈ arcRegion) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ (meridianMap W a ε c 1) p :=
  ((contMDiffOn_bendMap hW hε).contMDiffAt (isOpen_bendRegion.mem_nhds
    (arcRegion_subset_bendRegion hp))).congr_of_eventuallyEq
      (bendMap_eventuallyEq_meridianMap W a ε c hp).symm

/-- Off the hole the meridian region is immersed. -/
theorem injective_mfderiv_meridianMap_of_pos (hp : p ∈ arcRegion) :
    Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) (meridianMap W a ε c 1) p) := by
  rw [← (bendMap_eventuallyEq_meridianMap W a ε c hp).mfderiv_eq]
  exact injective_mfderiv_bendMap hW hε one_pos le_rfl (by simp) one_ne_zero
    (Complex.ofReal_ne_zero.2 hc.ne') (arcRegion_subset_bendRegion hp)

/-- Off the hole the meridian region is embedded. -/
theorem eq_of_meridianMap_eq (hp : |p.2| < 1) (hq : q ∈ arcRegion)
    (e : meridianMap W a ε c 1 p = meridianMap W a ε c 1 q) : p = q := by
  have hn : ‖p.1‖ = ‖q.1‖ := by
    obtain ⟨s, w, hw, e₁⟩ := exists_meridianMap_eq W a ε hc 1 p
    obtain ⟨t, z, hz, e₂⟩ := exists_meridianMap_eq W a ε hc 1 q
    rw [e₁, e₂] at e
    rw [(hW.injective 0 0 _ _ _ _ e).2.1, hz] at hw
    exact (mul_left_cancel₀ hc.ne' hw).symm
  have hp' : p ∈ arcRegion := ⟨hn ▸ hq.1, hp⟩
  refine injOn_bendMap (a := a) hW hε one_pos le_rfl (by simp) one_ne_zero
    (Complex.ofReal_ne_zero.2 hc.ne') (arcRegion_subset_bendRegion hp')
    (arcRegion_subset_bendRegion hq) ?_
  rwa [bendMap_eq_meridianMap W a ε c 1 1 hp'.1.le, bendMap_eq_meridianMap W a ε c 1 1 hq.1.le]

variable {v : ℝ} (hv : v = 0 ∨ v = 1) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
  (hκ0 : ∀ t, κ t ∈ Ioc (0 : ℝ) 1)
include hv hκ0

omit hW hc hε [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
theorem slideArc_squeeze_mem (p : ℝ × ℂ) : slideArc v (p.1, κ p.1 • squeeze p.2) ∈ arcRegion := by
  refine slideArc_mem_arcRegion hv _ ?_
  rw [norm_smul, Real.norm_of_nonneg (hκ0 _).1.le]
  nlinarith [norm_squeeze_lt p.2, norm_nonneg (squeeze p.2), (hκ0 p.1).1, (hκ0 p.1).2]

/-- The tube over the arc is injective. -/
theorem injective_windowTube : Injective (windowTube W a ε c v κ) := fun p q e => by
  have h1 := eq_of_meridianMap_eq hW hε hc (slideArc_squeeze_mem hv hκ0 p).2
    (slideArc_squeeze_mem hv hκ0 q) e
  obtain ⟨K, -, hK⟩ := exists_slideArc_leftInverse v
  have h2 := congrArg K h1
  rw [hK, hK] at h2
  obtain ⟨h3, h4⟩ := Prod.mk.inj h2
  rw [h3] at h4
  exact Prod.ext h3 (injective_squeezeMix le_rfl zero_le_one (by norm_num)
    (smul_right_injective ℂ (hκ0 q.1).1.ne' h4))

include hκ

omit hW hc hε hv hκ0 [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
theorem contDiff_slideArc_squeeze :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => slideArc v (p.1, κ p.1 • squeeze p.2) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => squeeze p.2 := contDiff_squeezeMix.comp
    ((contDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (v, p.1, κ p.1 • squeeze p.2) :=
    contDiff_const.prodMk (contDiff_fst.prodMk ((hκ.comp contDiff_fst).smul h1))
  exact contDiff_slideArc.comp h2

omit hW hc hε hv [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
theorem injective_fderiv_slideArc_squeeze (p : ℝ × ℂ) :
    Injective (fderiv ℝ (fun p : ℝ × ℂ => slideArc v (p.1, κ p.1 • squeeze p.2)) p) := by
  obtain ⟨K, hK, hKv⟩ := exists_slideArc_leftInverse v
  have h1 := (hK.differentiable (by simp) _).hasFDerivAt.comp p
    ((contDiff_slideArc_squeeze (v := v) hκ).differentiable (by simp) p).hasFDerivAt
  rw [show K ∘ (fun p : ℝ × ℂ => slideArc v (p.1, κ p.1 • squeeze p.2)) =
    fun p => (p.1, κ p.1 • squeeze p.2) from funext fun p => hKv _] at h1
  have hs : ContDiff ℝ ∞ squeeze := contDiff_squeezeMix.comp
    ((contDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk contDiff_id)
  have h2 : HasFDerivAt (fun p : ℝ × ℂ => κ p.1) _ p := HasFDerivAt.comp (g := κ) p
    (hκ.differentiable (by simp) p.1).hasFDerivAt hasFDerivAt_fst
  have h3 : HasFDerivAt (fun p : ℝ × ℂ => squeeze p.2) _ p := HasFDerivAt.comp (g := squeeze) p
    (hs.differentiable (by simp) p.2).hasFDerivAt hasFDerivAt_snd
  have h4 := h1.unique (hasFDerivAt_fst.prodMk (h2.smul h3))
  refine Injective.of_comp (f := fderiv ℝ K (slideArc v (p.1, κ p.1 • squeeze p.2))) ?_
  rw [← ContinuousLinearMap.coe_comp, h4]
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  obtain ⟨h5, h6⟩ := Prod.ext_iff.1 hu
  have h7 : u.1 = 0 := h5
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    h7, map_zero, zero_smul, add_zero, Prod.snd_zero, smul_eq_zero, (hκ0 p.1).1.ne', false_or]
    at h6
  exact Prod.ext h7 ((injective_iff_map_eq_zero _).1
    (injective_fderiv_squeezeMix le_rfl zero_le_one (by norm_num) p.2) _ h6)

omit hc in
/-- The tube over the arc is smooth. -/
theorem contMDiff_windowTube :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ (windowTube W a ε c v κ) :=
  contMDiff_prod_iff.2 fun p => ContMDiffAt.comp (g := meridianMap W a ε c 1) p
    (contMDiffAt_meridianMap hW hε (slideArc_squeeze_mem hv hκ0 p))
    (contDiff_slideArc_squeeze hκ).contMDiff.contMDiffAt

omit hc in
/-- The differential of the tube over the arc. -/
theorem mfderiv_windowTube (p : ℝ × ℂ) :
    ⇑(mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (windowTube W a ε c v κ) p) =
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) (meridianMap W a ε c 1) (slideArc v (p.1, κ p.1 • squeeze p.2)) ∘
        fderiv ℝ (fun p : ℝ × ℂ => slideArc v (p.1, κ p.1 • squeeze p.2)) p := by
  have h1 := ((contMDiffAt_meridianMap (a := a) (c := c) hW hε
    (slideArc_squeeze_mem hv hκ0 p)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := ((contDiff_slideArc_squeeze (v := v) hκ).differentiable (by simp)
    p).hasFDerivAt.hasMFDerivAt
  rw [mfderiv_prod_eq]
  exact congrArg _ (HasMFDerivAt.comp p h1 h2).mfderiv

/-- The tube over the arc is immersed. -/
theorem injective_mfderiv_windowTube (p : ℝ × ℂ) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (windowTube W a ε c v κ) p) := by
  rw [mfderiv_windowTube hW hε hv hκ hκ0]
  exact (injective_mfderiv_meridianMap_of_pos hW hε hc (slideArc_squeeze_mem hv hκ0 p)).comp
    (injective_fderiv_slideArc_squeeze hκ hκ0 p)

omit hc in
/-- The tube over the arc pushes its core off in the plane of the square. -/
theorem frameVec_windowTube (t : ℝ) : frameVec (windowTube W a ε c v κ) t =
    (κ t / 8) • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) (meridianMap W a ε c 1) (slideArc v (t, 0))
      (Complex.I, (0 : ℝ)) := by
  have hs0 : squeeze 0 = 0 := squeeze_of_norm_le (by simp)
  have h1 : HasDerivAt (fun s : ℝ => ((t, (s : ℂ)) : ℝ × ℂ)) (0, 1) 0 :=
    (hasDerivAt_const _ _).prodMk (Complex.ofRealCLM.hasDerivAt)
  have h2 := ((contDiff_slideArc_squeeze (v := v) hκ).differentiable (by simp)
    (t, ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt 0 h1
  have h3 : HasDerivAt (fun s : ℝ => slideArc v (t, 0) + (κ t / 8 * s) • (Complex.I, (0 : ℝ)))
      ((κ t / 8) • (Complex.I, (0 : ℝ))) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (κ t / 8)).smul_const
      (Complex.I, (0 : ℝ))).const_add (slideArc v (t, 0))
  have h4 := h2.unique (h3.congr_of_eventuallyEq (by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
    have hs' : ‖(s : ℂ)‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 hs).le
    show slideArc v (t, κ t • squeeze s) = _
    rw [squeeze_of_norm_le hs']
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp [slideArc]
    · simp [slideArc]
      ring
    · simp [slideArc]))
  rw [Complex.ofReal_zero] at h4
  have h5 : slideArc v (t, κ t • squeeze 0) = slideArc v (t, 0) := by rw [hs0, smul_zero]
  let D : ℂ × ℝ → ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    fun q => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) (meridianMap W a ε c 1) q
  exact (congrFun (mfderiv_windowTube hW hε hv hκ hκ0 (t, 0)) (0, 1)).trans
    ((congrArg (D (slideArc v (t, κ t • squeeze 0))) h4).trans (by
      rw [h5]
      exact map_smul (D (slideArc v (t, 0))) _ _))

end Links5.Cerf
