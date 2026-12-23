/-
The band bounded by the Hopf link in the 3-sphere.
-/
import Canon.Lemmas.Knot.GreatCircleDisc
import Canon.Models.Annulus.Manifold
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Mathlib.Topology.Homotopy.Equiv

/-!
# The Hopf band

The map `(θ, s) ↦ (cos (π s / 2) e^{2 π i θ}, sin (π s / 2) e^{-2 π i θ})` embeds the annulus in
the 3-sphere.  It is the band between the great circle and its partner: the product of the two
complex coordinates is real and not negative on it, so turning the second coordinate by a small
positive angle pushes the interior of the band off it.
-/

noncomputable section

namespace SeifertSurface.HopfBand

open Set Module Metric Filter
open scoped Manifold ContDiff InnerProductSpace Topology Canon.Models.Annulus
open SeifertSurface.Hemisphere SeifertSurface.GreatCircleDisc
open Canon.Models.Annulus

local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

local instance : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

/-- The band in coordinates: angle first, height second. -/
def band (p : ℝ × ℝ) : E4 :=
  (Real.cos (Real.pi / 2 * p.2) * Real.cos (2 * Real.pi * p.1)) • e 0 +
    (Real.cos (Real.pi / 2 * p.2) * Real.sin (2 * Real.pi * p.1)) • e 1 +
    (Real.sin (Real.pi / 2 * p.2) * Real.cos (2 * Real.pi * p.1)) • e 2 +
    (-(Real.sin (Real.pi / 2 * p.2) * Real.sin (2 * Real.pi * p.1))) • e 3

theorem band_apply (p : ℝ × ℝ) (i : Fin 4) :
    band p i = ![Real.cos (Real.pi / 2 * p.2) * Real.cos (2 * Real.pi * p.1),
      Real.cos (Real.pi / 2 * p.2) * Real.sin (2 * Real.pi * p.1),
      Real.sin (Real.pi / 2 * p.2) * Real.cos (2 * Real.pi * p.1),
      -(Real.sin (Real.pi / 2 * p.2) * Real.sin (2 * Real.pi * p.1))] i := by
  fin_cases i <;> simp [band, e]

theorem norm_band (p : ℝ × ℝ) : ‖band p‖ = 1 := by
  have h : ‖band p‖ ^ 2 = 1 := by
    rw [norm_sq_E4]
    simp [band_apply]
    linear_combination (Real.cos (Real.pi / 2 * p.2) ^ 2 + Real.sin (Real.pi / 2 * p.2) ^ 2) *
      Real.sin_sq_add_cos_sq (2 * Real.pi * p.1) + Real.sin_sq_add_cos_sq (Real.pi / 2 * p.2)
  nlinarith [norm_nonneg (band p)]

theorem contDiff_band : ContDiff ℝ ∞ band := by
  unfold band
  fun_prop

theorem band_add_one (t s : ℝ) : band (t + 1, s) = band (t, s) := by
  refine E4_ext ?_ ?_ ?_ ?_ <;> simp [band_apply, mul_add]

/-- The velocity of the band along the angle. -/
def velAngle (p : ℝ × ℝ) : E4 :=
  (2 * Real.pi) • ((-(Real.cos (Real.pi / 2 * p.2) * Real.sin (2 * Real.pi * p.1))) • e 0 +
    (Real.cos (Real.pi / 2 * p.2) * Real.cos (2 * Real.pi * p.1)) • e 1 +
    (-(Real.sin (Real.pi / 2 * p.2) * Real.sin (2 * Real.pi * p.1))) • e 2 +
    (-(Real.sin (Real.pi / 2 * p.2) * Real.cos (2 * Real.pi * p.1))) • e 3)

/-- The velocity of the band along the height. -/
def velHeight (p : ℝ × ℝ) : E4 :=
  (Real.pi / 2) • ((-(Real.sin (Real.pi / 2 * p.2) * Real.cos (2 * Real.pi * p.1))) • e 0 +
    (-(Real.sin (Real.pi / 2 * p.2) * Real.sin (2 * Real.pi * p.1))) • e 1 +
    (Real.cos (Real.pi / 2 * p.2) * Real.cos (2 * Real.pi * p.1)) • e 2 +
    (-(Real.cos (Real.pi / 2 * p.2) * Real.sin (2 * Real.pi * p.1))) • e 3)

theorem hasFDerivAt_band (p : ℝ × ℝ) : HasFDerivAt band
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (velAngle p) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (velHeight p)) p := by
  have ht : HasFDerivAt (fun q : ℝ × ℝ => 2 * Real.pi * q.1)
      ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst.const_mul _
  have hs : HasFDerivAt (fun q : ℝ × ℝ => Real.pi / 2 * q.2)
      ((Real.pi / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd.const_mul _
  refine (((((hs.cos.mul ht.cos).smul_const (e 0)).add ((hs.cos.mul ht.sin).smul_const (e 1))).add
    ((hs.sin.mul ht.cos).smul_const (e 2))).add
      ((hs.sin.mul ht.sin).neg.smul_const (e 3))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  refine E4_ext ?_ ?_ ?_ ?_ <;> simp [velAngle, velHeight, e] <;> ring

theorem velocities_injective (p : ℝ × ℝ) {u v : ℝ}
    (h : u • velAngle p + v • velHeight p = 0) : u = 0 ∧ v = 0 := by
  have h0 := congrArg (fun w : E4 => w 0) h
  have h1 := congrArg (fun w : E4 => w 1) h
  have h2 := congrArg (fun w : E4 => w 2) h
  have h3 := congrArg (fun w : E4 => w 3) h
  simp [velAngle, velHeight, e] at h0 h1 h2 h3
  have hp := Real.sin_sq_add_cos_sq (2 * Real.pi * p.1)
  have hq := Real.sin_sq_add_cos_sq (Real.pi / 2 * p.2)
  set c := Real.cos (Real.pi / 2 * p.2)
  set σ := Real.sin (Real.pi / 2 * p.2)
  set C := Real.cos (2 * Real.pi * p.1)
  set S := Real.sin (2 * Real.pi * p.1)
  have hu : u * (2 * Real.pi) = 0 := by
    linear_combination (-(c * S)) * h0 + c * C * h1 + (-(σ * S)) * h2 + (-(σ * C)) * h3 -
      u * (2 * Real.pi) * (σ ^ 2 + c ^ 2) * hp - u * (2 * Real.pi) * hq
  have hv : v * (Real.pi / 2) = 0 := by
    linear_combination (-(σ * C)) * h0 + (-(σ * S)) * h1 + c * C * h2 + (-(c * S)) * h3 -
      v * (Real.pi / 2) * (σ ^ 2 + c ^ 2) * hp - v * (Real.pi / 2) * hq
  exact ⟨(mul_eq_zero.1 hu).resolve_right (by positivity),
    (mul_eq_zero.1 hv).resolve_right (by positivity)⟩

theorem fderiv_band_injective (p : ℝ × ℝ) : Function.Injective (fderiv ℝ band p) := by
  rw [(hasFDerivAt_band p).fderiv]
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  obtain ⟨h1, h2⟩ := velocities_injective p (by simpa using hw)
  exact Prod.ext h1 h2

/-- The Hopf band. -/
def embed (p : Ann) : S3 :=
  ⟨band (L 0 p.1, p.2), mem_sphere_zero_iff_norm.2 (norm_band _)⟩

theorem band_L (r s : ℝ) : band (L 0 (r : Circ), s) = band (r, s) := by
  rw [L_coe_eq]
  refine E4_ext ?_ ?_ ?_ ?_ <;>
    simp [band_apply, mul_sub, mul_comm (2 * Real.pi) (toIcoDiv one_pos 0 r : ℝ)]

theorem embed_coe (r : ℝ) (s : unitInterval) :
    (embed ((r : Circ), s) : E4) = band (r, s) := band_L r s

/-! ### Charts -/

/-- The band in the chart at `x`, extended to the plane. -/
def inChart (x : Ann) (w : E2) : E4 :=
  band (fl (side x) (w 1) - 1 + base x.1, fs (side x) (w 0))

theorem contDiff_inChart (x : Ann) : ContDiff ℝ ∞ (inChart x) := by
  refine contDiff_band.comp ?_
  cases side x <;> simp <;> fun_prop

/-- The sign with which the chart at `x` reads height and angle. -/
def chartSign (x : Ann) : ℝ := if side x then -1 else 1

theorem chartSign_ne (x : Ann) : chartSign x ≠ 0 := by
  unfold chartSign; split_ifs <;> norm_num

/-- The differential of the Hopf band in the chart at `x`. -/
def dEmbed (x : Ann) : E2 →L[ℝ] E4 := fderiv ℝ (inChart x) (extChartAt (𝓡∂ 2) x x)

theorem inChart_self_arg (x : Ann) :
    (fl (side x) (extChartAt (𝓡∂ 2) x x 1) - 1 + base x.1,
      fs (side x) (extChartAt (𝓡∂ 2) x x 0)) = (L (base x.1) x.1, (x.2 : ℝ)) := by
  show (fl (side x) (fl (side x) (L (base x.1) x.1 + 1 - base x.1)) - 1 + base x.1,
    fs (side x) (fs (side x) x.2)) = _
  rw [fl_fl, fs_fs]
  exact Prod.ext (by ring) rfl

theorem band_L_base (x : Ann) : band (L (base x.1) x.1, (x.2 : ℝ)) = embed x := by
  rw [← band_L, coe_L]
  rfl

theorem dEmbed_apply (x : Ann) (v : E2) :
    dEmbed x v = (chartSign x * v 1) • velAngle (L (base x.1) x.1, x.2) +
      (chartSign x * v 0) • velHeight (L (base x.1) x.1, x.2) := by
  let P : Fin 2 → E2 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hA : HasFDerivAt (fun w : E2 => (fl (side x) (w 1) - 1 + base x.1, fs (side x) (w 0)))
      ((chartSign x • P 1).prod (chartSign x • P 0)) (extChartAt (𝓡∂ 2) x x) := by
    unfold chartSign
    cases side x <;> simp
    · exact (((P 1).hasFDerivAt.sub_const 1).add_const _).prodMk (P 0).hasFDerivAt
    · rw [neg_one_smul ℝ (P 1), neg_one_smul ℝ (P 0)]
      exact (((P 1).hasFDerivAt.neg.sub_const 1).add_const _).prodMk
        ((P 0).hasFDerivAt.const_sub 1)
  have h := (hasFDerivAt_band _).comp _ hA
  rw [inChart_self_arg] at h
  rw [dEmbed, show inChart x = band ∘ fun w : E2 =>
    (fl (side x) (w 1) - 1 + base x.1, fs (side x) (w 0)) from rfl, h.fderiv]
  simp [P]

theorem dEmbed_injective (x : Ann) : Function.Injective (dEmbed x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [dEmbed_apply] at hv
  obtain ⟨h1, h0⟩ := velocities_injective _ hv
  exact E2_ext (by simpa using (mul_eq_zero.1 h0).resolve_left (chartSign_ne x))
    (by simpa using (mul_eq_zero.1 h1).resolve_left (chartSign_ne x))

theorem continuous_embed : Continuous embed := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x => ?_) _
  have hL : ContinuousAt (fun p : Ann => L (base x.1) p.1) x :=
    (continuous_subtype_val.continuousAt.comp
      (AddCircle.continuousAt_equivIco 1 _ (ne_base x.1))).comp continuous_fst.continuousAt
  have hs : ContinuousAt (fun p : Ann => (p.2 : ℝ)) x :=
    (continuous_subtype_val.comp continuous_snd).continuousAt
  refine (contDiff_band.continuous.continuousAt.comp (hL.prodMk hs)).congr
    (Eventually.of_forall fun p => ?_)
  show band (L (base x.1) p.1, (p.2 : ℝ)) = band (L 0 p.1, (p.2 : ℝ))
  rw [← band_L, coe_L]

theorem embed_chart_symm (x : Ann) {w : E2} (hw : w ∈ (extChartAt (𝓡∂ 2) x).target) :
    (embed ((extChartAt (𝓡∂ 2) x).symm w) : E4) = inChart x w := by
  have hr := extChartAt_target_subset_range (I := 𝓡∂ 2) x hw
  rw [range_eq_halfSpace] at hr
  have h1 : w 0 < 1 := by
    have h := hw.1
    have h' : ((𝓡∂ 2).symm w) ∈ (achart (base x.1) (side x)).target := hw.2
    rw [← Canon.Models.Annulus.symm_val hr]
    exact h'.1
  show (embed ((achart (base x.1) (side x)).symm ((𝓡∂ 2).symm w)) : E4) = _
  show (embed ((((fl (side x) (((𝓡∂ 2).symm w).1 1) - 1 + base x.1 : ℝ)) : Circ),
    projIcc 0 1 zero_le_one (fs (side x) (((𝓡∂ 2).symm w).1 0))) : E4) = _
  rw [embed_coe, Canon.Models.Annulus.symm_val hr, projIcc_of_mem _ (fs_mem ⟨hr, h1.le⟩)]
  rfl

theorem hasMFDerivAt_embed (x : Ann) :
    HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, E4) (fun y : Ann => (embed y : E4)) x (dEmbed x) := by
  refine ⟨(continuous_subtype_val.comp continuous_embed).continuousAt, ?_⟩
  refine (((contDiff_inChart x).differentiable (by simp) _).hasFDerivAt.hasFDerivWithinAt
    ).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) x] with w hw
    exact embed_chart_symm x hw
  · exact embed_chart_symm x (mem_extChartAt_target x)

theorem trans_mem_maximalAtlas (y : S3)
    {Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hΘ : ContDiffOn ℝ ∞ Θ Θ.source) (hΘs : ContDiffOn ℝ ∞ Θ.symm Θ.target) :
    (chartAt (EuclideanSpace ℝ (Fin 3)) y).trans Θ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ S3 := by
  have hΘ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Θ Θ.source := contMDiffOn_iff_contDiffOn.2 hΘ
  have hΘs' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Θ.symm Θ.target := contMDiffOn_iff_contDiffOn.2 hΘs
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · rw [OpenPartialHomeomorph.trans_source]
    exact hΘ'.comp ((contMDiffOn_chart (I := 𝓡 3) (x := y)).mono inter_subset_left)
      fun z hz => hz.2
  · rw [OpenPartialHomeomorph.trans_target]
    exact (contMDiffOn_chart_symm (I := 𝓡 3) (x := y)).comp (hΘs'.mono inter_subset_left)
      fun z hz => hz.2

theorem isImmersion_embed : Manifold.IsImmersion (𝓡∂ 2) (𝓡 3) ∞ embed := by
  refine ⟨EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, fun x => ?_⟩
  let a : E2 := extChartAt (𝓡∂ 2) x x
  let F : E2 → S3 := fun w => ⟨inChart x w, mem_sphere_zero_iff_norm.2 (norm_band _)⟩
  have hF : ContMDiff 𝓘(ℝ, E2) (𝓡 3) ∞ F := (contDiff_inChart x).contMDiff.codRestrict_sphere _
  have hFa : F a = embed x := Subtype.ext <| by
    show band _ = _
    rw [inChart_self_arg]
    exact band_L_base x
  let ψ := chartAt (EuclideanSpace ℝ (Fin 3)) (embed x)
  let U : Set E2 := F ⁻¹' ψ.source
  have hU : IsOpen U := ψ.open_source.preimage hF.continuous
  have haU : a ∈ U := by show F a ∈ ψ.source; rw [hFa]; exact mem_chart_source _ _
  let g : E2 → EuclideanSpace ℝ (Fin 3) := ψ ∘ F
  have hg : ContDiffOn ℝ ∞ g U := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact contMDiffOn_chart.comp hF.contMDiffOn fun _ hw => hw
  have hginj : Function.Injective (fderiv ℝ g a) := by
    have hFd := (hF a).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have h1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E4) (fun w => (F w : E4)) a =
        (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (F a)).comp (mfderiv 𝓘(ℝ, E2) (𝓡 3) F a) :=
      mfderiv_comp a ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) _) hFd
    have h1' : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E4) (fun w => (F w : E4)) a : E2 →L[ℝ] E4) = dEmbed x :=
      mfderiv_eq_fderiv
    have hinjF : Function.Injective (mfderiv 𝓘(ℝ, E2) (𝓡 3) F a) := fun u v huv => by
      refine dEmbed_injective x ?_
      rw [← h1', h1]
      exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (F a)) huv
    have hψ : ψ.MDifferentiable (𝓡 3) (𝓡 3) := mdifferentiable_chart _
    have h2 : mfderiv 𝓘(ℝ, E2) (𝓡 3) g a =
        (mfderiv (𝓡 3) (𝓡 3) ψ (F a)).comp (mfderiv 𝓘(ℝ, E2) (𝓡 3) F a) :=
      mfderiv_comp a (hψ.mdifferentiableAt haU) hFd
    rw [← mfderiv_eq_fderiv]
    intro u v huv
    rw [h2] at huv
    exact hinjF (hψ.mfderiv_injective haU huv)
  obtain ⟨q, hq, Lq, Θ, V, hVo, haV, hVU, hΘ, hΘs, hV⟩ :=
    Manifold.exists_straightening (by simp) hU haU hg hginj
  let φ₀ := chartAt (EuclideanHalfSpace 2) x
  let s : Set Ann := φ₀.source ∩ φ₀ ⁻¹' (Subtype.val ⁻¹' V)
  have hs : IsOpen s := φ₀.isOpen_inter_preimage (hVo.preimage continuous_subtype_val)
  let φ := φ₀.restr s
  let ψ' := ψ.trans Θ
  have hxφ : x ∈ φ.source := by
    simp only [φ, OpenPartialHomeomorph.restr_source, hs.interior_eq]
    exact ⟨mem_chart_source _ x, mem_chart_source _ x, haV⟩
  have hfx : embed x ∈ ψ'.source := by
    simp only [ψ', OpenPartialHomeomorph.trans_source]
    refine ⟨mem_chart_source _ _, ?_⟩
    show ψ (embed x) ∈ Θ.source
    rw [← hFa]
    exact (hV a haV).1
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ Ann :=
    restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ 2)) (IsManifold.chart_mem_maximalAtlas x) hs
  have hψ' : ψ' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ S3 :=
    trans_mem_maximalAtlas (embed x) hΘ hΘs
  have key : Manifold.IsImmersionAtOfComplement q (𝓡∂ 2) (𝓡 3) ∞ embed x := by
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt continuous_embed.continuousAt
      Lq φ ψ' hxφ hfx hφ hψ' ?_
    intro u hu
    rw [OpenPartialHomeomorph.extend_target] at hu
    have hu0 : 0 ≤ u 0 := by
      have := hu.2
      rwa [range_eq_halfSpace] at this
    have hut : (𝓡∂ 2).symm u ∈ φ.target := hu.1
    have hut₀ : (𝓡∂ 2).symm u ∈ φ₀.target := by
      simp only [φ, OpenPartialHomeomorph.restr_target] at hut
      exact hut.1
    have huV : u ∈ V := by
      have h := φ.map_target hut
      simp only [φ, OpenPartialHomeomorph.restr_source, hs.interior_eq] at h
      have h' : (φ₀ (φ₀.symm ((𝓡∂ 2).symm u))).1 ∈ V := h.2.2
      rwa [φ₀.right_inv hut₀, Canon.Models.Annulus.symm_val hu0] at h'
    have hue : u ∈ (extChartAt (𝓡∂ 2) x).target := by
      rw [extChartAt, OpenPartialHomeomorph.extend_target]
      exact ⟨hut₀, hu.2⟩
    show Θ (ψ (embed ((extChartAt (𝓡∂ 2) x).symm u))) = Lq (u, 0)
    rw [show embed ((extChartAt (𝓡∂ 2) x).symm u) = F u from
      Subtype.ext (embed_chart_symm x hue)]
    exact (hV u huV).2
  have hdim : finrank ℝ q = finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hq
    rw [LinearMap.finrank_range_of_inj hginj] at h1
    simp only [finrank_euclideanSpace_fin] at h1 ⊢
    omega
  exact key.trans_F (ContinuousLinearEquiv.ofFinrankEq hdim)

theorem mfderiv_coe_embed (x : Ann) (v : E2) :
    (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (embed x)
      (mfderiv (𝓡∂ 2) (𝓡 3) embed x v) : E4) = dEmbed x v := by
  have h := mfderiv_comp x ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) (embed x))
    ((isImmersion_embed.contMDiff x).mdifferentiableAt (by simp))
  exact (DFunLike.congr_fun ((hasMFDerivAt_embed x).mfderiv.symm.trans h) v).symm

/-- A curve of the band whose image in the sphere is smooth is smooth. -/
theorem contMDiff_of_embed_comp {C : C(Circle, Ann)}
    (hC : ContMDiff (𝓡 1) (𝓡 3) ∞ fun z => embed (C z)) : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ C :=
  (ContMDiff.iff_comp_isImmersion isImmersion_embed).2 ⟨C.continuous, hC⟩

theorem exists_coe (x : Ann) : ∃ r : ℝ, x = ((r : Circ), x.2) :=
  ⟨L 0 x.1, Prod.ext (coe_L 0 x.1).symm rfl⟩

theorem angle_mem (s : unitInterval) :
    0 ≤ Real.pi / 2 * (s : ℝ) ∧ Real.pi / 2 * (s : ℝ) ≤ Real.pi / 2 :=
  ⟨mul_nonneg (by positivity) s.2.1, mul_le_of_le_one_right (by positivity) s.2.2⟩

theorem injective_embed : Function.Injective embed := by
  intro x y h
  obtain ⟨r, hx⟩ := exists_coe x
  obtain ⟨r', hy⟩ := exists_coe y
  have h' : band (r, x.2) = band (r', y.2) := by
    rw [← embed_coe, ← embed_coe, ← hx, ← hy, h]
  have hp : ∀ i, band (r, (x.2 : ℝ)) i = band (r', (y.2 : ℝ)) i := fun i => by rw [h']
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
  simp [band_apply] at h0 h1 h2 h3
  obtain ⟨hxa, hxb⟩ := angle_mem x.2
  obtain ⟨hya, hyb⟩ := angle_mem y.2
  set a := Real.pi / 2 * (x.2 : ℝ)
  set a' := Real.pi / 2 * (y.2 : ℝ)
  set C := Real.cos (2 * Real.pi * r)
  set S := Real.sin (2 * Real.pi * r)
  set C' := Real.cos (2 * Real.pi * r')
  set S' := Real.sin (2 * Real.pi * r')
  have hCS : C ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hCS' : C' ^ 2 + S' ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hc : Real.cos a = Real.cos a' :=
    (pow_left_inj₀ (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hxb⟩)
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hyb⟩) two_ne_zero).1 (by
        linear_combination (Real.cos a * C + Real.cos a' * C') * h0 +
          (Real.cos a * S + Real.cos a' * S') * h1 - Real.cos a ^ 2 * hCS + Real.cos a' ^ 2 * hCS')
  have ha : a = a' := Real.injOn_cos ⟨hxa, by linarith [Real.pi_pos]⟩
    ⟨hya, by linarith [Real.pi_pos]⟩ hc
  have hss : (x.2 : ℝ) = y.2 := mul_left_cancel₀ (by positivity) ha
  rw [← ha] at h0 h1 h2 h3
  have hone := Real.cos_sq_add_sin_sq a
  have hC : C = C' := by
    linear_combination Real.cos a * h0 + Real.sin a * h2 - (C - C') * hone
  have hS : S = S' := by
    linear_combination Real.cos a * h1 + Real.sin a * h3 - (S - S') * hone
  rw [hx, hy]
  refine Prod.ext (AddCircle.injective_toCircle one_ne_zero ?_) (Subtype.ext hss)
  rw [AddCircle.toCircle_apply_mk, AddCircle.toCircle_apply_mk, div_one]
  apply Circle.ext
  rw [Circle.coe_exp, Circle.coe_exp]
  apply Complex.ext <;>
    simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exacts [hC, hS]

theorem connectedSpace_ann : ConnectedSpace Ann := by
  have : PreconnectedSpace Circ := ⟨isPreconnected_univ_circ⟩
  have : ConnectedSpace Circ := { toNonempty := ⟨0⟩ }
  infer_instance

theorem isSmoothEmbedding_embed : Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ embed :=
  ⟨isImmersion_embed, (continuous_embed.isClosedEmbedding injective_embed).isEmbedding⟩

/-! ### The boundary and the orientation -/

theorem band_zero (r : ℝ) : band (r, 0) = (knot (Circle.exp (2 * Real.pi * r)) : E4) := by
  rw [knot_exp]
  refine E4_ext ?_ ?_ ?_ ?_ <;> simp [band_apply]

theorem band_one (r : ℝ) : band (r, 1) = (partner (Circle.exp (-(2 * Real.pi * r))) : E4) := by
  refine E4_ext ?_ ?_ ?_ ?_ <;>
    simp [band_apply, partner, e, -Circle.exp_neg, Circle.coe_exp, Complex.exp_re, Complex.exp_im]

/-- The boundary of the band is the great circle and its partner. -/
theorem image_boundary_ann : embed '' (𝓡∂ 2).boundary Ann = range knot ∪ range partner := by
  rw [boundary_ann]
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨r, hr⟩ := exists_coe x
    rcases hx with hx | hx
    · refine Or.inl ⟨Circle.exp (2 * Real.pi * r), Subtype.ext ?_⟩
      rw [hr, embed_coe, hx, band_zero]
    · refine Or.inr ⟨Circle.exp (-(2 * Real.pi * r)), Subtype.ext ?_⟩
      rw [hr, embed_coe, hx, band_one]
  · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · refine ⟨(((Complex.arg z / (2 * Real.pi) : ℝ) : Circ), 0), Or.inl rfl, Subtype.ext ?_⟩
      rw [embed_coe, Icc.coe_zero, band_zero, mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
    · refine ⟨(((-(Complex.arg z / (2 * Real.pi)) : ℝ) : Circ), 1), Or.inr rfl, Subtype.ext ?_⟩
      rw [embed_coe, Icc.coe_one, band_one, mul_neg, neg_neg,
        mul_div_cancel₀ _ (by positivity), Circle.exp_arg]

/-- The standard basis of the plane, indexed by its dimension. -/
def planeBasis : Basis (Fin (finrank ℝ E2)) ℝ E2 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)

/-- The orientation of the band: negative in every chart. -/
def bandOrientation : Manifold.Orientation (𝓡∂ 2) Ann where
  toFun _ := -planeBasis.orientation
  locally_const x₀ := by
    filter_upwards [det_tangentCoordChange_ann x₀, chart_source_mem_nhds (EuclideanHalfSpace 2) x₀]
      with y hd hy
    let T : E2 →L[ℝ] E2 := tangentCoordChange (𝓡∂ 2) y x₀ y
    let T' : E2 →L[ℝ] E2 := tangentCoordChange (𝓡∂ 2) x₀ y y
    have hy' : y ∈ (extChartAt (𝓡∂ 2) x₀).source := by rwa [extChartAt_source]
    have hT : (T : E2 →ₗ[ℝ] E2) ∘ₗ (T' : E2 →ₗ[ℝ] E2) = LinearMap.id :=
      LinearMap.ext fun v => (tangentCoordChange_comp
        ⟨⟨hy', mem_extChartAt_source y⟩, hy'⟩).trans (tangentCoordChange_self hy')
    have hdet : LinearMap.det (T : E2 →ₗ[ℝ] E2) = 1 := by
      have h := congrArg LinearMap.det hT
      rwa [LinearMap.det_comp, LinearMap.det_id, show LinearMap.det (T' : E2 →ₗ[ℝ] E2) = 1 from hd,
        mul_one] at h
    refine ⟨(T : E2 →ₗ[ℝ] E2).equivOfDetNeZero (by rw [hdet]; exact one_ne_zero), fun v => rfl, ?_⟩
    show Orientation.map _ _ (-planeBasis.orientation) = -planeBasis.orientation
    refine (_root_.Orientation.map_neg _ _).trans (congrArg Neg.neg ?_)
    exact (_root_.Orientation.map_eq_iff_det_pos _ _ (by simp)).2 (by
      show 0 < LinearMap.det (T : E2 →ₗ[ℝ] E2)
      rw [hdet]; exact one_pos)

/-- An outward vector followed by one that runs along the edge in the positive chart direction is a
positive frame of the band. -/
theorem bandOrientation_eq (x : Ann) (b : Basis (Fin 2) ℝ E2) (h0 : b 0 0 < 0) (h1 : b 1 0 = 0)
    (h2 : 0 < b 1 1) :
    (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation =
      bandOrientation.toFun x := by
  show _ = -planeBasis.orientation
  refine (Basis.orientation_ne_iff_eq_neg planeBasis _).1 fun h => ?_
  have hd := (Basis.orientation_eq_iff_det_pos planeBasis _).1 h.symm
  rw [planeBasis, Basis.det_reindex, Basis.det_apply, Matrix.det_fin_two] at hd
  simp [Basis.toMatrix_apply, h1] at hd
  nlinarith [mul_neg_of_neg_of_pos h0 h2]

/-- Along the edge, a tangent vector that the band sends to `k` times the velocity along the angle
points in the positive chart direction when `chartSign x * k` is positive. -/
theorem coord_of_dEmbed_eq {x : Ann} {v : E2} {k : ℝ} (hk : 0 < chartSign x * k)
    (h : dEmbed x v = k • velAngle (L (base x.1) x.1, x.2)) : v 0 = 0 ∧ 0 < v 1 := by
  rw [dEmbed_apply, ← sub_eq_zero, add_sub_right_comm, ← sub_smul] at h
  obtain ⟨hu, hv⟩ := velocities_injective _ h
  refine ⟨(mul_eq_zero.1 hv).resolve_left (chartSign_ne x), ?_⟩
  rw [← sub_eq_zero.1 hu, ← mul_assoc] at hk
  exact pos_of_mul_pos_right hk (mul_self_nonneg _)

/-- The band induces on its edges the orientations of the great circle and its partner. -/
theorem bandOrientation_boundary {x : Ann} {t : ℝ} (b : Basis (Fin 2) ℝ E2) (h0 : b 0 0 < 0)
    (hx : x ∈ (𝓡∂ 2).boundary Ann) :
    ((embed x : E4) = WithLp.toLp 2 ![Real.cos t, Real.sin t, 0, 0] ∧
        dEmbed x (b 1) = WithLp.toLp 2 ![-Real.sin t, Real.cos t, 0, 0] ∨
      (embed x : E4) = WithLp.toLp 2 ![0, 0, Real.cos t, Real.sin t] ∧
        dEmbed x (b 1) = WithLp.toLp 2 ![0, 0, -Real.sin t, Real.cos t]) →
    (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation =
      bandOrientation.toFun x := by
  rintro (⟨he, hv⟩ | ⟨he, hv⟩) <;> rw [← band_L_base] at he
  · have hc := congrArg (fun w : E4 => w 2) he
    have hs := congrArg (fun w : E4 => w 3) he
    have hC := congrArg (fun w : E4 => w 0) he
    have hS := congrArg (fun w : E4 => w 1) he
    simp [band_apply] at hc hs hC hS
    rw [boundary_ann] at hx
    rcases hx with hx | hx
    · simp [hx] at hC hS
      have hside : side x = false := decide_eq_false (by rw [hx]; norm_num)
      obtain ⟨h1, h2⟩ := coord_of_dEmbed_eq (x := x) (v := b 1) (k := (2 * Real.pi)⁻¹)
        (by rw [chartSign, hside, if_neg Bool.false_ne_true, one_mul]; positivity) (by
          rw [hv, velAngle, hx, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
          refine E4_ext ?_ ?_ ?_ ?_ <;> simp [e, hC, hS])
      exact bandOrientation_eq x b h0 h1 h2
    · simp [hx] at hC hS
      exact absurd (Real.cos_sq_add_sin_sq t) (by rw [← hC, ← hS]; norm_num)
  · have hC := congrArg (fun w : E4 => w 2) he
    have hS := congrArg (fun w : E4 => w 3) he
    simp [band_apply] at hC hS
    rw [boundary_ann] at hx
    rcases hx with hx | hx
    · simp [hx] at hC hS
      exact absurd (Real.cos_sq_add_sin_sq t) (by rw [← hC, ← hS]; norm_num)
    · simp [hx] at hC hS
      have hside : side x = true := decide_eq_true (by rw [hx]; norm_num)
      obtain ⟨h1, h2⟩ := coord_of_dEmbed_eq (x := x) (v := b 1) (k := -(2 * Real.pi)⁻¹)
        (by rw [chartSign, hside, if_pos rfl, neg_one_mul, neg_neg]; positivity) (by
          rw [hv, velAngle, hx, smul_smul, neg_mul, inv_mul_cancel₀ (by positivity)]
          refine E4_ext ?_ ?_ ?_ ?_ <;> simp [e, hC, ← hS])
      exact bandOrientation_eq x b h0 h1 h2

/-! ### Turning the band off itself -/

/-- The turn of the second complex coordinate by the angle `τ`. -/
def turn (τ : ℝ) (p : E4) : E4 :=
  p 0 • e 0 + p 1 • e 1 + (Real.cos τ * p 2 - Real.sin τ * p 3) • e 2 +
    (Real.sin τ * p 2 + Real.cos τ * p 3) • e 3

theorem norm_turn (τ : ℝ) (p : E4) : ‖turn τ p‖ = ‖p‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_E4, norm_sq_E4]
  simp [turn, e]
  linear_combination (p 2 ^ 2 + p 3 ^ 2) * Real.sin_sq_add_cos_sq τ

theorem turn_zero (p : E4) : turn 0 p = p := by
  refine E4_ext ?_ ?_ ?_ ?_ <;> simp [turn, e]

theorem contDiff_turn : ContDiff ℝ ∞ fun w : E4 × ℝ => turn w.2 w.1 := by
  have h : ∀ i, ContDiff ℝ ∞ fun w : E4 × ℝ => w.1 i := fun i =>
    (contDiff_coord4 i).comp contDiff_fst
  have hc : ContDiff ℝ ∞ fun w : E4 × ℝ => Real.cos w.2 := Real.contDiff_cos.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun w : E4 × ℝ => Real.sin w.2 := Real.contDiff_sin.comp contDiff_snd
  exact ((((h 0).smul contDiff_const).add ((h 1).smul contDiff_const)).add
    (((hc.mul (h 2)).sub (hs.mul (h 3))).smul contDiff_const)).add
      (((hs.mul (h 2)).add (hc.mul (h 3))).smul contDiff_const)

/-- A point of the band turned by `τ`. -/
def push (x : Ann) (τ : ℝ) : S3 :=
  ⟨turn τ (embed x), mem_sphere_zero_iff_norm.2
    ((norm_turn _ _).trans (norm_eq_of_mem_sphere (embed x)))⟩

theorem push_zero (x : Ann) : push x 0 = embed x := Subtype.ext (turn_zero _)

theorem continuous_push (τ : ℝ) : Continuous fun x : Ann => push x τ :=
  ((contDiff_turn.continuous.comp (continuous_id.prodMk continuous_const)).comp
    (continuous_subtype_val.comp continuous_embed)).subtype_mk _

/-- The product of the two radii at an interior point is positive. -/
theorem radii_pos {s : unitInterval} (h0 : 0 < (s : ℝ)) (h1 : (s : ℝ) < 1) :
    0 < Real.cos (Real.pi / 2 * s) * Real.sin (Real.pi / 2 * s) := by
  have hlt : Real.pi / 2 * (s : ℝ) < Real.pi / 2 := mul_lt_of_lt_one_right (by positivity) h1
  exact mul_pos (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, (angle_mem s).1], hlt⟩)
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))

/-- A turned interior point is off the band. -/
theorem push_notMem {x : Ann} (h0 : 0 < (x.2 : ℝ)) (h1 : (x.2 : ℝ) < 1) {τ : ℝ}
    (hτ : τ ∈ Ioc (0 : ℝ) 1) : push x τ ∉ range embed := by
  rintro ⟨y, hy⟩
  obtain ⟨r, hx⟩ := exists_coe x
  obtain ⟨r', hy'⟩ := exists_coe y
  have hp : ∀ i, band (r', (y.2 : ℝ)) i = turn τ (band (r, (x.2 : ℝ))) i := fun i => by
    rw [← embed_coe, ← embed_coe, ← hx, ← hy', hy]; rfl
  have q0 := hp 0; have q1 := hp 1; have q2 := hp 2; have q3 := hp 3
  simp [band_apply, turn, e] at q0 q1 q2 q3
  have hsin : 0 < Real.sin τ :=
    Real.sin_pos_of_pos_of_lt_pi hτ.1 (by linarith [hτ.2, Real.two_le_pi])
  set C := Real.cos (2 * Real.pi * r)
  set S := Real.sin (2 * Real.pi * r)
  set c := Real.cos (Real.pi / 2 * (x.2 : ℝ))
  set σ := Real.sin (Real.pi / 2 * (x.2 : ℝ))
  set C' := Real.cos (2 * Real.pi * r')
  set S' := Real.sin (2 * Real.pi * r')
  set c' := Real.cos (Real.pi / 2 * (y.2 : ℝ))
  set σ' := Real.sin (Real.pi / 2 * (y.2 : ℝ))
  have hCS : C ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hz : Real.sin τ * (c * σ) = 0 := by
    linear_combination (σ' * S') * q0 - (σ' * C') * q1 - (c * C) * q3 - (c * S) * q2 -
      Real.sin τ * c * σ * hCS
  exact (mul_pos hsin (radii_pos h0 h1)).ne' hz

/-- The turn leaves the band transversally at an interior point. -/
theorem dEmbed_ne_turn_velocity {x : Ann} (h0 : 0 < (x.2 : ℝ)) (h1 : (x.2 : ℝ) < 1) (v : E2) :
    dEmbed x v ≠ (-((embed x : E4) 3)) • e 2 + (embed x : E4) 2 • e 3 := by
  intro h
  rw [dEmbed_apply, ← band_L_base] at h
  have q0 := congrArg (fun w : E4 => w 0) h
  have q1 := congrArg (fun w : E4 => w 1) h
  have q2 := congrArg (fun w : E4 => w 2) h
  have q3 := congrArg (fun w : E4 => w 3) h
  simp [band_apply, velAngle, velHeight, e] at q0 q1 q2 q3
  set C := Real.cos (2 * Real.pi * L (base x.1) x.1)
  set S := Real.sin (2 * Real.pi * L (base x.1) x.1)
  set c := Real.cos (Real.pi / 2 * (x.2 : ℝ))
  set σ := Real.sin (Real.pi / 2 * (x.2 : ℝ))
  have hCS : C ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  refine (radii_pos h0 h1).ne' ?_
  linear_combination σ * S * q0 - σ * C * q1 - c * S * q2 - c * C * q3 - c * σ * hCS

/-- The velocity of the turn, seen in `ℝ⁴`. -/
theorem mfderiv_coe_push (x : Ann) :
    (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (push x 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun τ => push x τ) 0 (1 : ℝ)) : E4) =
        (-((embed x : E4) 3)) • e 2 + (embed x : E4) 2 • e 3 := by
  have hp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun τ => push x τ :=
    (contDiff_turn.comp (contDiff_const.prodMk contDiff_id)).contMDiff.codRestrict_sphere _
  refine (mfderiv_coe_comp_curve _ 0 ((hp 0).mdifferentiableAt (by simp))).trans ?_
  suffices h : HasDerivAt (fun τ => turn τ (embed x : E4))
      ((-((embed x : E4) 3)) • e 2 + (embed x : E4) 2 • e 3) 0 from h.deriv
  have hc := Real.hasDerivAt_cos 0
  have hs := Real.hasDerivAt_sin 0
  exact (((((hc.mul_const ((embed x : E4) 2)).sub (hs.mul_const ((embed x : E4) 3))).smul_const
    (e 2)).const_add ((embed x : E4) 0 • e 0 + (embed x : E4) 1 • e 1)).add
      (((hs.mul_const ((embed x : E4) 2)).add (hc.mul_const ((embed x : E4) 3))).smul_const
        (e 3))).congr_deriv (by simp)

/-- A curve in the interior of the band, turned by the angle `1`, as a curve off the band. -/
def pushed {Y : Type*} [TopologicalSpace Y] (g : C(Y, Ann))
    (hg : ∀ y, 0 < ((g y).2 : ℝ) ∧ ((g y).2 : ℝ) < 1) : C(Y, ↥(range embed)ᶜ) :=
  ⟨fun y => ⟨push (g y) 1, push_notMem (hg y).1 (hg y).2 ⟨one_pos, le_rfl⟩⟩,
    ((continuous_push 1).comp g.continuous).subtype_mk _⟩

theorem contMDiff_push {C : Circle → Ann} (hC : ContMDiff (𝓡 1) (𝓡 3) ∞ fun z => embed (C z)) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun w : Circle × ℝ => push (C w.1) w.2 := by
  have h : ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ fun z => (embed (C z) : E4) :=
    contMDiff_coe_sphere.comp hC
  exact (contDiff_turn.contMDiff.comp
    ((h.comp contMDiff_fst).prodMk_space contMDiff_snd)).codRestrict_sphere _

theorem isInteriorPoint_of_height {x : Ann} (h0 : 0 < (x.2 : ℝ)) (h1 : (x.2 : ℝ) < 1) :
    (𝓡∂ 2).IsInteriorPoint x := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro h
  have h' : x ∈ (𝓡∂ 2).boundary Ann := h
  rw [boundary_ann] at h'
  rcases h' with h' | h' <;> linarith

/-! ### The core and a small circle -/

/-- The middle height. -/
def mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The core of the band. -/
def core : C(Circle, Ann) :=
  ⟨fun z => ((AddCircle.homeomorphCircle one_ne_zero).symm z, mid), by fun_prop⟩

/-- The angle of a point of the band, on the circle. -/
def angleMap : C(Ann, Circle) :=
  ⟨fun x => AddCircle.homeomorphCircle one_ne_zero x.1, by fun_prop⟩

theorem angleMap_core : angleMap.comp core = ContinuousMap.id Circle :=
  ContinuousMap.ext fun z => (AddCircle.homeomorphCircle _).apply_symm_apply z

/-- The band contracts to its core. -/
def coreHomotopyEquiv : ContinuousMap.HomotopyEquiv Ann Circle where
  toFun := angleMap
  invFun := core
  left_inv := ⟨{
    toFun := fun w => (w.2.1, projIcc 0 1 zero_le_one ((1 - (w.1 : ℝ)) / 2 + w.1 * (w.2.2 : ℝ)))
    continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
      (continuous_projIcc.comp (by fun_prop))
    map_zero_left := fun x => Prod.ext
      ((AddCircle.homeomorphCircle _).symm_apply_apply x.1).symm
      (Subtype.ext (by simp [core, mid, projIcc]; norm_num))
    map_one_left := fun x => Prod.ext rfl (Subtype.ext (by simp)) }⟩
  right_inv := angleMap_core ▸ ContinuousMap.Homotopic.refl _

theorem embed_core (z : Circle) : (embed (core z) : E4) =
    (Real.sqrt 2 / 2) • ((z : ℂ).re • e 0 + (z : ℂ).im • e 1 + (z : ℂ).re • e 2 +
      (-(z : ℂ).im) • e 3) := by
  obtain ⟨r, hr⟩ := exists_coe (core z)
  have hz : z = Circle.exp (2 * Real.pi * r) := by
    have h := congrArg (fun x : Ann => AddCircle.homeomorphCircle one_ne_zero x.1) hr
    simp [core] at h
    rw [h, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  rw [hr, embed_coe, show ((core z).2 : ℝ) = 1 / 2 from rfl]
  have hm : Real.pi / 2 * (1 / 2) = Real.pi / 4 := by ring
  refine E4_ext ?_ ?_ ?_ ?_ <;>
    simp only [band_apply, hm] <;> simp [e, hz, Circle.coe_exp, Complex.exp_re, Complex.exp_im,
      Real.cos_pi_div_four, Real.sin_pi_div_four]

theorem small_height_mem (w : ℂ) :
    1 / 2 + (projIcc (-1) 1 (neg_le_self zero_le_one) w.im : ℝ) / 8 ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
  have h := (projIcc (-1 : ℝ) 1 (neg_le_self zero_le_one) w.im).2
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A map of the plane onto a small disc in the interior of the band. -/
def smallMap : C(ℂ, Ann) :=
  ⟨fun w => (((w.re / 8 : ℝ) : Circ),
      ⟨1 / 2 + (projIcc (-1) 1 (neg_le_self zero_le_one) w.im : ℝ) / 8,
        Icc_subset_Icc (by norm_num) (by norm_num) (small_height_mem w)⟩),
    ((AddCircle.continuous_mk' 1).comp (Complex.continuous_re.div_const 8)).prodMk
      ((continuous_const.add ((continuous_subtype_val.comp
        (continuous_projIcc.comp Complex.continuous_im)).div_const 8)).subtype_mk _)⟩

theorem smallMap_height (w : ℂ) :
    0 < ((smallMap w).2 : ℝ) ∧ ((smallMap w).2 : ℝ) < 1 :=
  ⟨lt_of_lt_of_le (by norm_num) (small_height_mem w).1,
    lt_of_le_of_lt (small_height_mem w).2 (by norm_num)⟩

/-- A small circle in the band. -/
def small : C(Circle, Ann) := smallMap.comp ⟨fun z : Circle => (z : ℂ), continuous_subtype_val⟩

theorem embed_small (z : Circle) :
    (embed (small z) : E4) = band ((z : ℂ).re / 8, 1 / 2 + (z : ℂ).im / 8) := by
  have h1 := Complex.abs_im_le_norm (z : ℂ)
  rw [Circle.norm_coe, abs_le] at h1
  refine (embed_coe _ _).trans ?_
  show band ((z : ℂ).re / 8, 1 / 2 + (projIcc (-1) 1 _ (z : ℂ).im : ℝ) / 8) = _
  rw [projIcc_of_mem _ (show (z : ℂ).im ∈ Icc (-1 : ℝ) 1 from h1)]

/-- The coordinates of the small disc. -/
def smallCoord : ℂ →L[ℝ] ℝ × ℝ :=
  ((1 / 8 : ℝ) • Complex.reCLM).prod ((1 / 8 : ℝ) • Complex.imCLM)

theorem contMDiff_embed_small : ContMDiff (𝓡 1) (𝓡 3) ∞ fun z => embed (small z) := by
  have hd : ContDiff ℝ ∞ fun w : ℂ => band (smallCoord w + (0, 1 / 2)) :=
    contDiff_band.comp (smallCoord.contDiff.add contDiff_const)
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ fun z : Circle => band (smallCoord z + (0, 1 / 2)) :=
    hd.contMDiff.comp (contMDiff_coe_sphere (E := ℂ) (n := 1))
  refine (hc.codRestrict_sphere fun z => mem_sphere_zero_iff_norm.2 (norm_band _)).congr
    fun z => Subtype.ext ?_
  show _ = band (smallCoord z + (0, 1 / 2))
  rw [embed_small]
  simp [smallCoord, div_eq_inv_mul, add_comm]

theorem contMDiff_embed_core : ContMDiff (𝓡 1) (𝓡 3) ∞ fun z => embed (core z) := by
  have hd : ContDiff ℝ ∞ fun w : ℂ => (Real.sqrt 2 / 2) •
      (w.re • e 0 + w.im • e 1 + w.re • e 2 + (-w.im) • e 3) := by
    have hr : ContDiff ℝ ∞ fun w : ℂ => w.re := Complex.reCLM.contDiff
    have hi : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
    exact ((((hr.smul contDiff_const).add (hi.smul contDiff_const)).add
      (hr.smul contDiff_const)).add (hi.neg.smul contDiff_const)).const_smul _
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ fun z : Circle => (embed (core z) : E4) :=
    (hd.contMDiff.comp (contMDiff_coe_sphere (E := ℂ) (n := 1))).congr embed_core
  exact hc.codRestrict_sphere fun z => (embed (core z)).2

theorem mfderiv_injective_of_embed_comp {C : C(Circle, Ann)} (hC : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ C)
    {f : ℂ → E4} (z : Circle) {Df : ℂ →L[ℝ] E4} (hf : HasFDerivAt f Df (z : ℂ))
    (hinj : Function.Injective Df) (h : ∀ w, (embed (C w) : E4) = f w) :
    Function.Injective (mfderiv (𝓡 1) (𝓡∂ 2) C z) := by
  have h1 := (hasMFDerivAt_embed (C z)).comp z
    ((hC z).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 1) 𝓘(ℝ, E4) (fun w : Circle => f w) z
      (Df.comp (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) z)) :=
    hf.hasMFDerivAt.comp z
      (((contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)) z).mdifferentiableAt
        (by simp)).hasMFDerivAt
  rw [show ((fun y : Ann => (embed y : E4)) ∘ C) = fun w : Circle => f w from funext h] at h1
  have h3 := hasMFDerivAt_unique h2 h1
  intro u v huv
  refine mfderiv_coe_sphere_injective (E := ℂ) (n := 1) z (hinj ?_)
  have hu := congrArg (fun D => D u) h3
  have hv := congrArg (fun D => D v) h3
  exact hu.trans ((congrArg (dEmbed (C z)) huv).trans hv.symm)

theorem injective_core : Function.Injective core := fun _ _ h =>
  (AddCircle.homeomorphCircle one_ne_zero).symm.injective (congrArg Prod.fst h)

theorem mfderiv_core_injective (z : Circle) :
    Function.Injective (mfderiv (𝓡 1) (𝓡∂ 2) core z) := by
  let Df : ℂ →L[ℝ] E4 := (Real.sqrt 2 / 2) • (Complex.reCLM.smulRight (e 0) +
    Complex.imCLM.smulRight (e 1) + Complex.reCLM.smulRight (e 2) +
      (-Complex.imCLM).smulRight (e 3))
  refine mfderiv_injective_of_embed_comp (contMDiff_of_embed_comp contMDiff_embed_core) z
    (f := Df) Df.hasFDerivAt (fun u v huv => ?_) fun w => ?_
  · have h0 := congrArg (fun p : E4 => p 0) huv
    have h1 := congrArg (fun p : E4 => p 1) huv
    simp [Df, e] at h0 h1
    exact Complex.ext h0 h1
  · rw [embed_core]; simp [Df]

theorem injective_small : Function.Injective small := by
  intro z w h
  have h1 := Complex.abs_re_le_norm (z : ℂ)
  have h2 := Complex.abs_re_le_norm (w : ℂ)
  have h3 := Complex.abs_im_le_norm (z : ℂ)
  have h4 := Complex.abs_im_le_norm (w : ℂ)
  rw [Circle.norm_coe, abs_le] at h1 h2 h3 h4
  have hr : (((z : ℂ).re / 8 : ℝ) : Circ) = (((w : ℂ).re / 8 : ℝ) : Circ) := congrArg Prod.fst h
  have hi : (1 : ℝ) / 2 + (projIcc (-1 : ℝ) 1 (neg_le_self zero_le_one) (z : ℂ).im : ℝ) / 8 =
      1 / 2 + (projIcc (-1 : ℝ) 1 (neg_le_self zero_le_one) (w : ℂ).im : ℝ) / 8 :=
    congrArg (fun x : Ann => (x.2 : ℝ)) h
  rw [projIcc_of_mem _ (show (z : ℂ).im ∈ Icc (-1 : ℝ) 1 from h3),
    projIcc_of_mem _ (show (w : ℂ).im ∈ Icc (-1 : ℝ) 1 from h4)] at hi
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := -(1 / 2))
    ⟨by linarith [h1.1], by linarith [h1.2]⟩ ⟨by linarith [h2.1], by linarith [h2.2]⟩] at hr
  exact Circle.ext (Complex.ext (by linarith) (by linarith))

theorem mfderiv_small_injective (z : Circle) :
    Function.Injective (mfderiv (𝓡 1) (𝓡∂ 2) small z) := by
  refine mfderiv_injective_of_embed_comp (contMDiff_of_embed_comp contMDiff_embed_small) z
    ((hasFDerivAt_band _).comp (z : ℂ) (smallCoord.hasFDerivAt.add_const ((0 : ℝ), (1 / 2 : ℝ))))
    (fun u v huv => ?_) fun w => ?_
  · have h : Function.Injective (fderiv ℝ band (smallCoord (z : ℂ) + (0, 1 / 2))) :=
      fderiv_band_injective _
    rw [(hasFDerivAt_band _).fderiv] at h
    have h' := h huv
    simp [smallCoord] at h'
    exact Complex.ext h'.1 h'.2
  · rw [embed_small]
    simp [smallCoord, div_eq_inv_mul, add_comm]

/-- The direction from the core to a point of the complement, turned so that the pushed core
winds once. -/
def coreDir (p : E4) : ℂ :=
  ((⟨p 2, -(p 3)⟩ : ℂ) - ⟨p 0, p 1⟩) / (⟨Real.cos 1 - 1, -Real.sin 1⟩ : ℂ)

/-- Off the core, the direction does not vanish. -/
theorem coreDir_ne_zero {p : S3} (hp : p ∉ range (embed ∘ core)) : coreDir p ≠ 0 := by
  have hsin : Real.sin 1 ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])).ne'
  refine div_ne_zero (fun h => hp ?_) fun h => hsin (by simpa using congrArg Complex.im h)
  have h2 : (p : E4) 2 = (p : E4) 0 := by
    have := congrArg Complex.re h; simp at this; linarith
  have h3 : (p : E4) 3 = -(p : E4) 1 := by
    have := congrArg Complex.im h; simp at this; linarith
  have hn := norm_sq_E4 (p : E4)
  rw [norm_eq_of_mem_sphere p, h2, h3] at hn
  have hk : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hz : (⟨Real.sqrt 2 * (p : E4) 0, Real.sqrt 2 * (p : E4) 1⟩ : ℂ) ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    linear_combination ((p : E4) 0 ^ 2 + (p : E4) 1 ^ 2) * hk - hn
  let z : Circle := ⟨_, hz⟩
  refine ⟨z, Subtype.ext ?_⟩
  show (embed (core z) : E4) = p
  rw [embed_core]
  have hk' : ∀ a : ℝ, Real.sqrt 2 / 2 * (Real.sqrt 2 * a) = a := fun a => by
    linear_combination a / 2 * hk
  refine E4_ext ?_ ?_ ?_ ?_ <;> simp [e, z, hk', h2, h3]

/-- At the pushed core the direction is the angle. -/
theorem coreDir_push (z : Circle) :
    coreDir (push (core z) 1) = (Real.sqrt 2 / 2 : ℝ) • (z : ℂ) := by
  have hsin : Real.sin 1 ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])).ne'
  rw [coreDir, div_eq_iff fun h => hsin (by simpa using congrArg Complex.im h)]
  apply Complex.ext <;>
    simp [push, turn, embed_core, e, Complex.mul_re, Complex.mul_im] <;> ring

end SeifertSurface.HopfBand

end
