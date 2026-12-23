/-
The turn of a squeezed section along the graph of a finger.
-/
import Canon.Lemmas.FloerAnalysis.CLS.SectionTurns
import Canon.Lemmas.Sutured.NotTaut.SqueezedSection
import Canon.Lemmas.Topology.CircleLog
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The phase along a finger

A section along a family of circles is a positive multiple of the frame of a disc along verticals
of these circles.  So, after the squeeze, the fourth power of the direction of the graph of the
profile differs from the section along the graph by a positive factor and a phase that vanishes at
both ends of the finger.

## Main results

* `Sutured.exists_discCoefficient_pos`: verticals.
* `Sutured.exists_stripPhase`: the phase.
-/

noncomputable section

namespace Sutured

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.BP (IsDisc discDeriv)
open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- On verticals of circles along which a section is a positive multiple of the fourth power of
the velocity its coefficient is positive. -/
theorem exists_discCoefficient_pos {k : ℕ} {c : Fin k → Circle → S} (hc : IsCurveFamily c)
    (hcs : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) {σ : S → ℂ}
    (hσ : ∀ i t, ∃ r : ℝ, 0 < r ∧ σ (c i t) = r * velocity (c i) t ^ 4) {Φ : ℂ → S} {O : Set ℂ}
    (hΦ : IsDisc Φ O) {L : Set ℝ} (hL : L.Finite)
    (hre : ∀ w ∈ O, Φ w ∈ ⋃ i, range (c i) → w.re ∈ L) {z : ℂ} (hz : z ∈ O)
    (hzc : Φ z ∈ ⋃ i, range (c i)) :
    ∃ ρ : ℝ, 0 < ρ ∧ discCoefficient σ Φ z = ρ := by
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 hzc
  have hgraph : ∀ᶠ w in 𝓝 z, Φ w ∈ range (c i) → w.re = z.re := by
    filter_upwards [hΦ.isOpen.mem_nhds hz, Complex.continuous_re.continuousAt.preimage_mem_nhds
      ((hL.sdiff (t := {z.re})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)]
      with w hw hw' hwc
    by_contra hne
    exact hw' ⟨hre w hw (mem_iUnion.2 ⟨i, hwc⟩), hne⟩
  obtain ⟨a, ha, hv⟩ := hΦ.exists_velocity_eq_graph (hcs i) hz ht (hc.velocity_ne_zero i t)
    (hasDerivAt_const z.im z.re) hgraph
  obtain ⟨r, hr, he⟩ := hσ i t
  refine ⟨r * a ^ 4, mul_pos hr ((show Even 4 by decide).pow_pos ha), ?_⟩
  rw [discCoefficient, ← ht, he, hv, div_eq_iff (discFrame_ne_zero hΦ hz), discFrame]
  push_cast
  rw [zero_add]
  ring

/-- The slope of the profile vanishes at the ends of a finger. -/
theorem deriv_fingerProfile_of_le {y : ℝ} (hy : 1 / 2 ≤ |y|) : deriv fingerProfile y = 0 :=
  (show IsLocalMin fingerProfile y from Eventually.of_forall fun u => by
    rw [fingerProfile_of_le hy]; exact fingerProfile_nonneg u).deriv_eq_zero

/-- The slope of the profile is continuous. -/
theorem continuous_deriv_fingerProfile : Continuous (deriv fingerProfile) :=
  contDiff_fingerProfile.continuous_deriv (by simp)

/-- **The phase along a finger.** -/
theorem exists_stripPhase {Φ : ℂ → S} (hΦ : IsDisc Φ squeezeBox) {κ : ℂ → ℂ}
    (hκc : ContinuousOn κ squeezeBox) (hκ0 : ∀ z ∈ squeezeCore, κ z ≠ 0)
    (hκpos : ∀ z ∈ squeezeBox, z.re = 0 → ∃ ρ : ℝ, 0 < ρ ∧ κ z = ρ) :
    ∃ χ : ℝ → ℝ, Continuous χ ∧ (∀ y, 1 / 2 ≤ |y| → χ y = 0) ∧
      ∀ y, |y| ≤ 1 / 2 → ∃ ρ : ℝ, 0 < ρ ∧
        discDeriv Φ ⟨fingerProfile y, y⟩ (((deriv fingerProfile y : ℝ) : ℂ) + Complex.I) ^ 4 =
          ρ * Complex.exp (χ y * Complex.I) *
            (κ ⟨fingerProfile y, y⟩ * discFrame Φ ⟨fingerProfile y, y⟩) := by
  have hh : (-(1 / 2) : ℝ) ≤ 1 / 2 := by norm_num
  set P : ℝ → ℝ := fun y => (projIcc (-(1 / 2) : ℝ) (1 / 2) hh y : ℝ)
  set R : ℝ → ℝ := fun x => (projIcc (0 : ℝ) 2 zero_le_two x : ℝ)
  have hP : ∀ y, P y ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := fun y => (projIcc _ _ hh y).2
  have hR : ∀ x, R x ∈ Icc (0 : ℝ) 2 := fun x => (projIcc _ _ zero_le_two x).2
  have hPc : Continuous P := continuous_subtype_val.comp continuous_projIcc
  have hRc : Continuous R := continuous_subtype_val.comp continuous_projIcc
  have hmk : ∀ {u v : ℝ → ℝ}, Continuous u → Continuous v →
      Continuous fun y => (⟨u y, v y⟩ : ℂ) := fun hu hv =>
    Complex.equivRealProdCLM.symm.continuous.comp (hu.prodMk hv)
  set r : ℂ → ℂ := fun z => ⟨R z.re, P z.im⟩
  have hr : ∀ z, r z ∈ squeezeCore := fun z => ⟨hR z.re, hP z.im⟩
  have hrid : ∀ z ∈ squeezeCore, r z = z := fun z hz =>
    Complex.ext (congrArg Subtype.val (projIcc_of_mem zero_le_two hz.1))
      (congrArg Subtype.val (projIcc_of_mem hh hz.2))
  have hrc : Continuous r := Complex.equivRealProdCLM.symm.continuous.comp
    ((hRc.comp Complex.continuous_re).prodMk (hPc.comp Complex.continuous_im))
  obtain ⟨l, hl, hle⟩ := CircleLog.exists_continuous_log (fun z => κ (r z))
    (hκc.comp_continuous hrc fun z => squeezeCore_subset (hr z)) fun z => hκ0 _ (hr z)
  have hlκ : ∀ z ∈ squeezeCore, κ z = ‖κ z‖ * Complex.exp ((l z).im * Complex.I) := by
    intro z hz
    have e := hle z
    simp only [hrid z hz] at e
    rw [← e, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  -- on the axis the logarithm has one imaginary part
  set c₀ : ℝ := (l ⟨0, -(1 / 2)⟩).im
  have haxis : ∀ y ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      Complex.exp ((l ⟨0, y⟩).im * Complex.I) = 1 := by
    intro y hy
    have hmem : (⟨0, y⟩ : ℂ) ∈ squeezeCore := ⟨⟨le_rfl, zero_le_two⟩, hy⟩
    obtain ⟨ρ, hρ, he⟩ := hκpos _ (squeezeCore_subset hmem) rfl
    have e := hlκ _ hmem
    rw [he, Complex.norm_real, Real.norm_of_nonneg hρ.le] at e
    exact (mul_eq_left₀ (Complex.ofReal_ne_zero.2 hρ.ne')).1 e.symm
  have hconst : ∀ y ∈ Icc (-(1 / 2) : ℝ) (1 / 2), (l ⟨0, y⟩).im = c₀ := fun y hy => by
    have h := ModelDisk.sub_eq_sub_of_exp_eq (ϑ := fun u => (l ⟨0, u⟩).im) (ϑ' := fun _ => 0) hy.1
      (Complex.continuous_im.comp (hl.comp (hmk continuous_const continuous_id))).continuousOn
      continuousOn_const fun u hu => by
        simpa using haxis u ⟨hu.1, hu.2.trans hy.2⟩
    simp only [c₀]
    linarith
  -- the slope
  set e : ℝ → ℂ := fun y => ⟨fingerProfile y, y⟩
  have hec : Continuous e := hmk contDiff_fingerProfile.continuous continuous_id
  have hecore : ∀ y ∈ Icc (-(1 / 2) : ℝ) (1 / 2), e y ∈ squeezeCore := fun y hy =>
    ⟨⟨fingerProfile_nonneg y, (fingerProfile_le y).trans (by norm_num)⟩, hy⟩
  set slope : ℂ → ℂ := fun z =>
    discDeriv Φ z (((deriv fingerProfile z.im : ℝ) : ℂ) + Complex.I) / discDeriv Φ z Complex.I
  have hI : ∀ z ∈ squeezeBox, discDeriv Φ z Complex.I ≠ 0 := fun z hz h =>
    discFrame_ne_zero hΦ hz (by simp [discFrame, h])
  have hslope : ContinuousOn slope squeezeBox := continuousOn_discSlope hΦ
    ((Complex.continuous_ofReal.comp
      (continuous_deriv_fingerProfile.comp Complex.continuous_im)).add
        continuous_const).continuousOn
  have hslit : ∀ z ∈ squeezeBox, slope z ∈ Complex.slitPlane := fun z hz => by
    rw [Complex.mem_slitPlane_iff]
    by_contra hn
    push Not at hn
    obtain ⟨hre, him⟩ := hn
    have hs : slope z = ((slope z).re : ℂ) := Complex.ext rfl (by simp [him])
    have h : discDeriv Φ z (((deriv fingerProfile z.im : ℝ) : ℂ) + Complex.I) =
        discDeriv Φ z ((slope z).re • Complex.I) := by
      rw [map_smul, Complex.real_smul, ← hs, div_mul_cancel₀ _ (hI z hz)]
    have hd : (discDeriv Φ z).det ≠ 0 := (hΦ.det_pos z hz).ne'
    have h' := congrArg Complex.im ((FloerAnalysis.BP.bijective_of_det_ne_zero hd).1 h)
    simp at h'
    linarith
  set χ₀ : ℝ → ℝ := fun y => 4 * Complex.arg (slope (e y)) - ((l (e y)).im - c₀)
  have hχc : Continuous fun y => χ₀ (P y) := by
    refine ((continuous_const.mul (continuous_iff_continuousAt.2 fun y => ?_)).sub
      (((Complex.continuous_im.comp hl).comp (hec.comp hPc)).sub continuous_const))
    have hs : Continuous fun u => slope (e (P u)) := hslope.comp_continuous (hec.comp hPc)
      fun u => squeezeCore_subset (hecore _ (hP u))
    exact ContinuousAt.comp (f := fun u => slope (e (P u)))
      (Complex.continuousAt_arg (hslit _ (squeezeCore_subset (hecore _ (hP y))))) hs.continuousAt
  refine ⟨fun y => χ₀ (P y), hχc, fun y hy => ?_, fun y hy => ?_⟩
  · have hPy : 1 / 2 ≤ |P y| := by
      rcases le_abs.1 hy with h | h
      · rw [show P y = 1 / 2 from congrArg Subtype.val (projIcc_of_right_le hh h),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      · rw [show P y = -(1 / 2) from congrArg Subtype.val (projIcc_of_le_left hh (by linarith)),
          abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have he : e (P y) = ⟨0, P y⟩ := by simp only [e, fingerProfile_of_le hPy]
    show 4 * Complex.arg (slope (e (P y))) - ((l (e (P y))).im - c₀) = 0
    have hone : slope (e (P y)) = 1 := by
      simp only [slope, e, deriv_fingerProfile_of_le hPy, Complex.ofReal_zero, zero_add]
      exact div_self (hI _ (squeezeCore_subset (hecore _ (hP y))))
    rw [hone, Complex.arg_one, he, hconst _ (hP y)]
    ring
  · have hyI : y ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := abs_le.1 hy
    have hPy : P y = y := congrArg Subtype.val (projIcc_of_mem hh hyI)
    show ∃ ρ : ℝ, 0 < ρ ∧ discDeriv Φ (e y) _ ^ 4 =
      (ρ : ℂ) * Complex.exp ((χ₀ (P y) : ℝ) * Complex.I) * (κ (e y) * discFrame Φ (e y))
    rw [hPy]
    have hz := hecore y hyI
    have hs0 : slope (e y) ≠ 0 := Complex.slitPlane_ne_zero (hslit _ (squeezeCore_subset hz))
    refine ⟨‖slope (e y)‖ ^ 4 / ‖κ (e y)‖,
      div_pos (pow_pos (norm_pos_iff.2 hs0) 4) (norm_pos_iff.2 (hκ0 _ hz)), ?_⟩
    have h1 : discDeriv Φ (e y) (((deriv fingerProfile y : ℝ) : ℂ) + Complex.I) =
        slope (e y) * discDeriv Φ (e y) Complex.I :=
      (div_mul_cancel₀ _ (hI _ (squeezeCore_subset hz))).symm
    have h2 : Complex.exp ((χ₀ y : ℂ) * Complex.I) * Complex.exp ((l (e y)).im * Complex.I) =
        Complex.exp (Complex.arg (slope (e y)) * Complex.I) ^ 4 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      rw [show ((χ₀ y : ℂ) * Complex.I + (l (e y)).im * Complex.I) =
          (4 : ℕ) * (Complex.arg (slope (e y)) * Complex.I) + (c₀ : ℂ) * Complex.I by
        simp only [χ₀]; push_cast; ring, Complex.exp_add,
        show Complex.exp ((c₀ : ℂ) * Complex.I) = 1 from haxis _ ⟨le_rfl, hh⟩, mul_one]
    have hκe := hlκ _ hz
    have hκn := norm_ne_zero_iff.2 (hκ0 _ hz)
    generalize hN : ‖κ (e y)‖ = N at hκe hκn ⊢
    rw [h1, discFrame, hκe]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (slope (e y))]
    push_cast
    rw [mul_pow, mul_pow, ← h2]
    field_simp [Complex.ofReal_ne_zero.2 hκn]

end Sutured

end
