/-
Hyperbolic deck matrices: simple axes, essential curves, primitive matrices.
-/
import Canon.Lemmas.Surface.CurveGraph.CurveAxis.Disc
import Canon.Lemmas.Surface.CurveGraph.CurveAxis.Ends
import Canon.Lemmas.Surface.CurveGraph.CurveAxis.Thick
import Canon.Lemmas.Surface.CurveGraph.CurveAxis.Winding
import Canon.Surface.Peripheral
import Canon.Surface.CurveGraph
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Simple closed curves with hyperbolic deck matrix

A hyperbolic deck matrix of a simple closed curve has a simple axis and is primitive, and the
curve is essential: the loops parallel to a puncture leave the thick part of the surface.

* `Surface.IsCurveLift.isSimpleHyperbolic`, `Surface.IsCurveLift.natAbs_eq_one_of_eq_zpow`.
* `Surface.IsCurveLift.not_isPeripheralLoop`, `Surface.IsCurveLift.isEssentialCurve`.
-/

open scoped MatrixGroups UpperHalfPlane
open Topology Set

namespace Surface

variable {Γ : Subgroup SL(2, ℤ)} {S : Type*} [TopologicalSpace S] {p : ℍ → S} {C : Set S}
  {G : ℝ → ℍ} {k : SL(2, ℤ)}

/-- A hyperbolic matrix is neither `1` nor `-1`. -/
theorem ne_one_of_hyperbolic (hk : 2 < |k 0 0 + k 1 1|) : k ≠ 1 ∧ k ≠ -1 := by
  constructor <;> rintro rfl <;> simp at hk

namespace IsCurveLift

/-- **The axis of a simple closed curve is simple.** -/
theorem isSimpleHyperbolic (h : IsCurveLift Γ p C G k) (hp : IsModularUniformization Γ p)
    (hk : 2 < |k 0 0 + k 1 1|) : IsSimpleHyperbolic Γ k := by
  refine ⟨h.mem, hk, fun j hj hx => ?_⟩
  have hk' : 2 < |(j * k * j⁻¹) 0 0 + (j * k * j⁻¹) 1 1| := by rwa [trace_conj]
  obtain ⟨t, t', e⟩ := exists_eq_of_axesCross hk hk' hx h.continuous
    (h.translate hp hj).continuous h.map_add_one (h.translate hp hj).map_add_one
  obtain ⟨n, -, hn⟩ := h.eq_zpow_of_smul_eq hp hj e.symm
  have hc : j * k * j⁻¹ = k := by
    rcases hn with rfl | rfl
    · rw [((Commute.refl k).zpow_left n).eq, mul_inv_cancel_right]
    · rw [((Commute.refl k).zpow_left n).neg_left.eq, mul_inv_cancel_right]
  rw [hc] at hx
  exact not_axesCross_of_commute hk (Commute.refl k) hx

/-- **A hyperbolic deck matrix is primitive.** -/
theorem natAbs_eq_one_of_eq_zpow (h : IsCurveLift Γ p C G k) (hp : IsModularUniformization Γ p)
    (hk : 2 < |k 0 0 + k 1 1|) {k₀ : SL(2, ℤ)} (hk₀ : k₀ ∈ Γ)
    (hk₀' : 2 < |k₀ 0 0 + k₀ 1 1|) {d : ℤ} (hd : k = k₀ ^ d ∨ k = -k₀ ^ d) : d.natAbs = 1 := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zpow_zero] at hd
    exact hd.elim (ne_one_of_hyperbolic hk).1 (ne_one_of_hyperbolic hk).2
  obtain ⟨a, b, μ, hab, hμ0, hμ1, -, -, hz⟩ := exists_axisEnds hk₀'
  set u : ℍ → ℂ := fun z => ((z : ℂ) - a) / ((z : ℂ) - b) with hu
  have hne : ∀ (z : ℍ) (r : ℝ), (z : ℂ) - r ≠ 0 := coe_sub_ofReal_ne_zero
  have hu0 : ∀ z, u z ≠ 0 := fun z => div_ne_zero (hne z a) (hne z b)
  have hstep : ∀ z, u (k₀ • z) = μ * u z := fun z => by
    simp only [hu]
    rw [← mul_div_assoc, div_eq_div_iff (hne _ b) (hne _ b), hz]
  have hpow : ∀ (n : ℤ) z, u (k₀ ^ n • z) = (μ : ℂ) ^ n * u z := fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro z
      rw [zpow_add_one, mul_smul, ih, hstep, zpow_add_one₀ (by exact_mod_cast hμ0.ne')]
      ring
    | pred n ih =>
      intro z
      have hinv : u (k₀⁻¹ • z) = (μ : ℂ)⁻¹ * u z := by
        have e := hstep (k₀⁻¹ • z)
        rw [smul_inv_smul] at e
        rw [e, inv_mul_cancel_left₀ (by exact_mod_cast hμ0.ne')]
      rw [zpow_sub_one, mul_smul, ih, hinv, zpow_sub_one₀ (by exact_mod_cast hμ0.ne')]
      ring
  have huim : ∀ z, (u z).im ≠ 0 := fun z => by
    have e : ((z : ℂ) - a).im * ((z : ℂ) - b).re - ((z : ℂ) - a).re * ((z : ℂ) - b).im =
        z.im * (a - b) := by
      simp
      ring
    simp only [hu, Complex.div_im, ← sub_div]
    rw [e]
    exact div_ne_zero (mul_ne_zero z.im_pos.ne' (sub_ne_zero.2 hab))
      (Complex.normSq_pos.2 (hne z b)).ne'
  have hlog : (Real.log μ : ℂ) ≠ 0 := by exact_mod_cast (Real.log_neg hμ0 hμ1).ne
  have hlogpow : ∀ (n : ℤ) z,
      Complex.log (u (k₀ ^ n • z)) = n * (Real.log μ : ℂ) + Complex.log (u z) := fun n z => by
    rw [hpow, ← Complex.ofReal_zpow, Complex.log_ofReal_mul (zpow_pos hμ0 n) (hu0 z),
      Real.log_zpow]
    push_cast
    ring
  set θ : ℝ → ℂ := fun t => Complex.log (u (G t)) / (Real.log μ : ℂ) with hθ
  have hθc : Continuous θ := (Continuous.clog
    (((UpperHalfPlane.continuous_coe.comp h.continuous).sub continuous_const).div
      ((UpperHalfPlane.continuous_coe.comp h.continuous).sub continuous_const) fun t => hne _ b)
    fun t => Complex.mem_slitPlane_iff.2 (Or.inr (huim _))).div_const _
  have hshift : ∀ t, G (t + 1) = k₀ ^ d • G t := fun t => by
    rcases hd with e | e <;> rw [h.map_add_one, e]
    rw [neg_modular_smul]
  have hθd : ∀ t, θ (t + 1) = θ t + d := fun t => by
    simp only [hθ]
    rw [hshift, hlogpow, add_div, mul_div_cancel_right₀ _ hlog, add_comm]
  have hinj : ∀ t t' (n : ℤ), θ t' = θ t + n → ∃ l : ℤ, t' = t + l := fun t t' n e => by
    simp only [hθ] at e
    rw [div_add' _ _ _ hlog, div_left_inj' hlog, add_comm, ← hlogpow n] at e
    have e' : u (G t') = u (k₀ ^ n • G t) := by
      rw [← Complex.exp_log (hu0 (G t')), e, Complex.exp_log (hu0 _)]
    simp only [hu] at e'
    rw [div_eq_div_iff (hne _ b) (hne _ b)] at e'
    have hG : k₀ ^ n • G t = G t' := UpperHalfPlane.ext (by
      refine (mul_left_cancel₀ (sub_ne_zero.2 (Complex.ofReal_injective.ne hab)) ?_)
      linear_combination -e')
    obtain ⟨l, hl, -⟩ := h.eq_zpow_of_smul_eq hp (zpow_mem hk₀ n) hG
    exact ⟨l, hl⟩
  have := natAbs_le_one_of_exp_loop hθc hθd hinj
  omega

/-- **A curve with hyperbolic deck matrix is not peripheral.** -/
theorem not_isPeripheralLoop (h : IsCurveLift Γ p C G k) (hp : IsModularUniformization Γ p)
    (hk : 2 < |k 0 0 + k 1 1|) : ¬ IsPeripheralLoop C := by
  rintro ⟨f, hf, hfC⟩
  obtain ⟨K, hK, hmeet⟩ := hp.exists_isCompact_meets
  obtain ⟨r, hr0, hr1, hrK⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ z, f z ∈ K → r < ‖(z : ℂ)‖ := by
    rcases (f ⁻¹' K).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, le_rfl, fun z hz => absurd (he.subset hz) (notMem_empty z)⟩
    obtain ⟨z₀, hz₀, hmin⟩ := (hf.isCompact_preimage hK).exists_isMinOn hne
      (continuous_norm.comp continuous_subtype_val).continuousOn
    have hpos : 0 < ‖(z₀ : ℂ)‖ := norm_pos_iff.2 fun h0 => z₀.2.2 h0
    refine ⟨‖(z₀ : ℂ)‖ / 2, half_pos hpos, ?_, fun z hz =>
      (half_lt_self hpos).trans_le (hmin hz)⟩
    linarith [mem_closedBall_zero_iff.1 z₀.2.1]
  have hmem : ∀ t, p (G t) ∈ range f := fun t => by
    have : p (G t) ∈ C := h.range_eq ▸ ⟨t, rfl⟩
    rw [← hfC] at this
    exact image_subset_range _ _ this
  set x := fun t => hf.isEmbedding.toHomeomorph.symm ⟨p (G t), hmem t⟩
  have hxc : Continuous x := hf.isEmbedding.toHomeomorph.symm.continuous.comp
    ((hp.isCoveringMap.continuous.comp h.continuous).subtype_mk hmem)
  have hfx : ∀ t, f (x t) = p (G t) := fun t =>
    congrArg Subtype.val (hf.isEmbedding.toHomeomorph.apply_symm_apply ⟨p (G t), hmem t⟩)
  have hxn : ∀ t, ‖(x t : ℂ)‖ = 1 := fun t => by
    have : p (G t) ∈ C := h.range_eq ▸ ⟨t, rfl⟩
    rw [← hfC] at this
    obtain ⟨w, hw, he⟩ := this
    rwa [← hf.injective ((hfx t).trans he.symm)] at hw
  set c : ℝ → ℝ := fun v => max r (min 1 (1 - v * (1 - r))) with hc
  have hc0 : ∀ v, 0 < c v := fun v => hr0.trans_le (le_max_left _ _)
  have hmemc : ∀ v (t : ℝ), (c v : ℂ) * (x t : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 \ {0} :=
    fun v t => by
    refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 (hc0 v).ne') fun h0 => (x t).2.2 h0⟩
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 v).le,
      hxn, mul_one]
    exact max_le hr1 (min_le_left _ _)
  set H : ℝ × ℝ → S := fun y => f ⟨(c y.1 : ℂ) * (x y.2 : ℂ), hmemc y.1 y.2⟩ with hH
  have hHc : Continuous H := hf.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  have hper : ∀ v t, H (v, t + 1) = H (v, t) := fun v t => by
    have : x (t + 1) = x t := hf.injective (by rw [hfx, hfx, h.periodic hp])
    simp only [hH, this]
  obtain ⟨L, hLc, hLp, -, hLk⟩ := hp.exists_homotopy_lift hHc hper h.continuous h.mem
    h.map_add_one fun t => by
      rw [← hfx]
      exact congrArg f (Subtype.ext (by simp [hc, hr1]))
  obtain ⟨t, ht⟩ := hmeet k hk (fun t => L (1, t))
    (hLc.comp (continuous_const.prodMk continuous_id)) fun t => hLk 1 t
  rw [hLp] at ht
  have hlt := hrK _ ht
  simp only [hc, norm_mul, Complex.norm_real, hxn, mul_one, one_mul, sub_sub_cancel] at hlt
  rw [Real.norm_of_nonneg (hr0.le.trans (le_max_left _ _)), min_eq_right hr1, max_self] at hlt
  exact lt_irrefl r hlt

/-- **A curve with hyperbolic deck matrix is essential.** -/
theorem isEssentialCurve (h : IsCurveLift Γ p C G k) (hp : IsModularUniformization Γ p)
    (hk : 2 < |k 0 0 + k 1 1|) (hC : IsSimpleClosedCurve C) : IsEssentialCurve C := by
  refine ⟨hC, fun hd => ?_, h.not_isPeripheralLoop hp hk⟩
  rcases h.eq_one_or_neg_one_of_boundsDisk hp hd with e | e
  exacts [(ne_one_of_hyperbolic hk).1 e, (ne_one_of_hyperbolic hk).2 e]

end IsCurveLift

end Surface
