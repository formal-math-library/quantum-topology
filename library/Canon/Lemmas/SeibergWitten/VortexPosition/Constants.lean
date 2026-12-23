/-
Vortex sections with larger constants, and functions that agree with vortex sections on a set.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.FromSection
import Canon.Lemmas.SeibergWitten.VortexPosition.Basic
import Canon.Lemmas.SeibergWitten.VortexPosition.TestFunctions

/-!
# The constants of vortex sections

The properties of solutions of the Seiberg-Witten equations in boxes hold for larger constants, too,
and they depend only on the values in the box.
-/

open Complex EmbeddedContact MeasureTheory Metric Set Topology
open scoped ContDiff

noncomputable section

variable {J L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K K' r : ℝ} {U : Set (ℂ × ℂ)} {w w' : ℂ × ℂ → ℂ}
  {A A' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}

namespace EmbeddedContact

/-- The curvature depends only on the values near the point. -/
theorem connectionCurvature_congr (hA : A' =ᶠ[𝓝 p] A) :
    connectionCurvature A' p = connectionCurvature A p := by
  funext x y
  rw [connectionCurvature, hA.fderiv_eq, connectionCurvature]

/-- The covariant derivative depends only on the values near the point. -/
theorem covariantDeriv_congr (hw : w' =ᶠ[𝓝 p] w) (hA : A' p = A p) :
    covariantDeriv A' w' p = covariantDeriv A w p := by
  funext x
  rw [covariantDeriv, hw.fderiv_eq, hw.eq_of_nhds, hA, covariantDeriv]

/-- Vortex sections depend only on the values in the open set. -/
theorem IsVortexSection.congr (h : IsVortexSection J K r U w A) (hK : 0 ≤ K) (hU : IsOpen U)
    (hw : EqOn w' w U) (hA : EqOn A' A U) : IsVortexSection J K r U w' A' := by
  have h1 (p) (hp : p ∈ U) : covariantDeriv A' w' p = covariantDeriv A w p :=
    covariantDeriv_congr (hw.eventuallyEq_of_mem (hU.mem_nhds hp)) (hA hp)
  have h2 (p) (hp : p ∈ U) : connectionCurvature A' p = connectionCurvature A p :=
    connectionCurvature_congr (hA.eventuallyEq_of_mem (hU.mem_nhds hp))
  constructor
  · exact h.contDiffOn.congr hw
  · exact h.contDiffOn_form.congr hA
  · exact fun p hp => hw hp ▸ h.norm_le p hp
  · exact fun p hp => h1 p hp ▸ h.norm_covariantDeriv_le p hp
  · exact fun p hp => h1 p hp ▸ h.norm_sub_le p hp
  · exact fun p hp => h2 p hp ▸ h.abs_curvature_le p hp
  · exact fun p hp => h2 p hp ▸ h.curvature_le p hp
  · exact fun p hp => h2 p hp ▸ h.abs_curvature_sub_le p hp
  · exact fun p hp => h2 p hp ▸ hw hp ▸ h.le_neg_curvature p hp
  · intro p hp hwp
    rw [hw (hp (mem_closedBall_self (by positivity)))] at hwp
    obtain ⟨q, hq, hwq⟩ := h.exists_norm_sq_lt p hp hwp
    exact ⟨q, hq, by rwa [hw (hp hq)]⟩

/-- Vortex sections for a larger constant. -/
theorem IsVortexSection.of_le (h : IsVortexSection J K r U w A) (hr : 0 < r) (hK : 2 * |K| ≤ K') :
    IsVortexSection J K' r U w A := by
  have h0 := le_abs_self K
  have h1 : K ≤ K' := by linarith [abs_nonneg K]
  refine ⟨h.contDiffOn, h.contDiffOn_form, h.norm_le, fun p hp x => ?_, fun p hp x => ?_,
    fun p hp x y => ?_, fun p hp x => ?_, fun p hp x y => ?_, fun p hp => ?_, fun p hp hw => ?_⟩
  · exact (h.norm_covariantDeriv_le p hp x).trans (by gcongr)
  · exact (h.norm_sub_le p hp x).trans (by gcongr)
  · exact (h.abs_curvature_le p hp x y).trans (by gcongr)
  · exact (h.curvature_le p hp x).trans (by gcongr)
  · exact (h.abs_curvature_sub_le p hp x y).trans (by gcongr)
  · have hK0 := h.nonneg hr hp
    rw [abs_of_nonneg hK0] at hK
    have h2 := h.curvature_le p hp (1, 0)
    have h3 := h.curvature_le p hp (0, 1)
    simp only [Prod.norm_def, norm_one, norm_zero, zero_le_one, sup_of_le_left, sup_of_le_right,
      one_pow, mul_one] at h2 h3
    have h4 := mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg r)
    have h5 : 0 ≤ (K' - K) * √r := mul_nonneg (by linarith) (Real.sqrt_nonneg r)
    refine (h.le_neg_curvature p hp).trans ?_
    nlinarith [mul_nonneg hK0 h5]
  · have h2 : K / √r ≤ K' / √r := by gcongr
    obtain ⟨q, hq, h3⟩ := h.exists_norm_sq_lt p ((closedBall_subset_closedBall h2).trans hp) hw
    exact ⟨q, closedBall_subset_closedBall h2 hq, h3⟩

end EmbeddedContact

namespace SeibergWitten.VortexPosition

/-- The part of type `(0, 2)` of the curvature depends only on the values in the open set. -/
theorem HasSmallTorsion.congr (h : HasSmallTorsion J K r U w A) (hU : IsOpen U) (hw : EqOn w' w U)
    (hA : EqOn A' A U) : HasSmallTorsion J K r U w' A' := by
  have h2 (p) (hp : p ∈ U) : connectionCurvature A' p = connectionCurvature A p :=
    connectionCurvature_congr (hA.eventuallyEq_of_mem (hU.mem_nhds hp))
  refine ⟨fun p hp => hw hp ▸ h.le_one_sub p hp, fun p s hs hp hwp => ?_,
    fun f hf hc hs x y => ?_⟩
  · have hpU := hp (mem_closedBall_self hs)
    rw [hw hpU, h2 p hpU]
    exact h.le_exp p s hs hp fun q hq => hw (hp hq) ▸ hwp q hq
  · convert h.abs_integral_le f hf hc hs x y using 3 <;> funext p <;> by_cases hp : p ∈ tsupport f
    · rw [h2 p (hs hp)]
    · rw [image_eq_zero_of_notMem_tsupport hp, zero_mul, zero_mul]
    · rw [hw (hs hp)]
    · rw [abs_add_mul_eq_zero hp, abs_add_mul_eq_zero hp]

/-- The part of type `(0, 2)` of the curvature is bounded by larger constants. -/
theorem HasSmallTorsion.of_le (h : HasSmallTorsion J K r U w A) (hw : ContinuousOn w U) (hr : 0 < r)
    (hK : 0 ≤ K) (hK' : K ≤ K') : HasSmallTorsion J K' r U w A := by
  have hK'0 := hK.trans hK'
  have h1 : K / r ≤ K' / r := by gcongr
  refine ⟨fun p hp => (h.le_one_sub p hp).trans (by gcongr), fun p s hs hp hwp => ?_,
    fun f hf hc hs x y => ?_⟩
  · obtain ⟨h2, h3⟩ := h.le_exp p s hs hp hwp
    rcases hK.eq_or_lt with rfl | hK
    · simp only [zero_mul] at h2 h3
      exact ⟨h2.trans (by positivity), fun x y => (h3 x y).trans (by positivity)⟩
    · exact ⟨h2.trans (by gcongr), fun x y => (h3 x y).trans (by gcongr)⟩
  · have hm (c : ℝ) : ContinuousOn (fun q => 1 - ‖w q‖ ^ 2 + c) (tsupport f) :=
      ((continuousOn_const.sub (hw.norm.pow 2)).add continuousOn_const).mono hs
    refine (h.abs_integral_le f hf hc hs x y).trans (mul_le_mul (by gcongr)
      (integral_mono (integrable_add_mul hf hc (hm _)) (integrable_add_mul hf hc (hm _))
        fun p => by gcongr) (integral_nonneg fun p => ?_) (by positivity))
    by_cases hp : p ∈ tsupport f
    · have := h.le_one_sub p (hs hp)
      positivity
    · exact (abs_add_mul_eq_zero hp _).ge

/-- The trace of the curvature depends only on the values in the open set. -/
theorem HasVortexTrace.congr (h : HasVortexTrace L K r U w A) (hU : IsOpen U) (hw : EqOn w' w U)
    (hA : EqOn A' A U) : HasVortexTrace L K r U w' A' := fun p hp => by
  refine ⟨(h p hp).1, fun q hq => ?_⟩
  rw [connectionCurvature_congr (hA.eventuallyEq_of_mem (hU.mem_nhds hq)), hw hq]
  exact (h p hp).2 q hq

/-- The trace of the curvature is bounded by larger constants. -/
theorem HasVortexTrace.of_le (h : HasVortexTrace L K r U w A) (hr : 0 ≤ r) (hK' : K ≤ K') :
    HasVortexTrace L K' r U w A := fun p hp =>
  ⟨fun x => ⟨((h p hp).1 x).1.trans (by gcongr), ((h p hp).1 x).2.trans (by gcongr)⟩,
    fun q hq => ((h p hp).2 q hq).trans (by gcongr)⟩

/-- Changes of coordinates are bounded by larger constants. -/
theorem IsChange.of_le {ψ : ℂ × ℂ → ℂ × ℂ} (h : IsChange ψ K) (hK' : K ≤ K') : IsChange ψ K' := by
  have hK := h.one_le
  exact ⟨h.contDiffOn, h.injOn, fun p hp => (closedBall_subset_closedBall (by gcongr)).trans
    (h.closedBall_subset p hp), fun p hp x => (h.le_norm p hp x).trans (by gcongr),
    fun p hp k hk => (h.norm_iteratedFDeriv_le p hp k hk).trans hK'⟩

end SeibergWitten.VortexPosition
