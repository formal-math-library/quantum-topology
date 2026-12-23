/-
The new core of a slide over the upper arc of a circle about the other core.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.ArcInterval
import Canon.Lemmas.Links5.Proofs.Cerf.MeridianPlane

/-!
# The upper arc

In the meridian plane of the wide tube of a slide chart the new core runs over the upper arc of the
circle of radius `20`.  Its abscissa is a smooth parameter, which grows for one of the two
directions of the plane.

## Main results

* `Links5.Cerf.exists_top_coordinate`.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

/-- The point of the upper half of the circle of radius `20` over `x`. -/
def arcPoint (x : ℝ) : ℂ := ⟨x, √(400 - x ^ 2)⟩

theorem arcPoint_im {x : ℝ} (hx : x ∈ Icc (-14 : ℝ) 14) : 71 / 5 < (arcPoint x).im := by
  refine Real.lt_sqrt_of_sq_lt ?_
  nlinarith [hx.1, hx.2]

theorem norm_arcPoint {x : ℝ} (hx : x ∈ Icc (-14 : ℝ) 14) : ‖arcPoint x‖ = 20 := by
  have h : 0 ≤ 400 - x ^ 2 := by nlinarith [hx.1, hx.2]
  rw [Complex.norm_eq_sqrt_sq_add_sq, arcPoint, Real.sq_sqrt h,
    show x ^ 2 + (400 - x ^ 2) = 20 ^ 2 by ring]
  exact Real.sqrt_sq (by norm_num)

theorem continuous_arcPoint : Continuous arcPoint :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_id.prodMk (by fun_prop : Continuous fun x : ℝ => √(400 - x ^ 2)))

theorem arcPoint_mem {x : ℝ} (hx : x ∈ Icc (-14 : ℝ) 14) : (arcPoint x, (0 : ℝ)) ∈ arcRegion := by
  refine ⟨?_, by simp⟩
  rw [norm_arcPoint hx]
  norm_num

variable {M : Type*}

/-- The plane read in the other direction is reflected. -/
theorem meridianMap_neg {W : ℝ × ℂ → M} (hW : ∀ t w, W (t + 2 * π, w) = W (t, w)) {x : ℝ}
    (hx : x ∈ Icc (-14 : ℝ) 14) : meridianMap W (-1 * (π / 2)) (-1) 1 1 (arcPoint x, 0) =
      meridianMap W (1 * (π / 2)) 1 1 1 (arcPoint (-x), 0) := by
  have him : 0 < (arcPoint x).im := lt_trans (by norm_num) (arcPoint_im hx)
  have hz : arcPoint (-x) = -(starRingEnd ℂ) (arcPoint x) := by
    refine Complex.ext rfl ?_
    simp [arcPoint]
  have hn : ‖arcPoint (-x)‖ = ‖arcPoint x‖ := by
    rw [hz, norm_neg, RCLike.norm_conj]
  have ha : (arcPoint (-x)).arg = π - (arcPoint x).arg := by
    rw [hz, Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simpa using him), Complex.arg_conj, if_neg]
    · ring
    · intro h
      exact him.ne' (Complex.arg_eq_pi_iff.1 h).2
  simp only [meridianMap, hn, ha]
  rw [← hW]
  congr 2
  ring

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {h : M → ℝ} {m : ℕ}

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- The points of the circle of radius `20` outside the chart belong to the upper arc. -/
theorem IsWide.exists_arcPoint {T V : ℝ × ℂ → M} {β : ℝ × ℝ × ℝ → M} {δ ζ : ℝ} {φ p : ℝ → ℝ} {η : ℝ}
    (hW : IsWide h T V β δ ζ φ p η) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {s : ℝ}
    (hs : Real.cos s < -(77 / 100)) : ∃ y ∈ Ioo (-14 : ℝ) 14, T (φ s, ((5 / 6 : ℝ) : ℂ)) =
      meridianMap (wideTube T φ p η) (ε * (π / 2)) ε 1 1 (arcPoint y, 0) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hcos : Real.cos (ε * s) = Real.cos s := by
    rcases hε with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, Real.cos_neg]
  have h1 := Real.sin_sq_add_cos_sq (ε * s)
  rw [hcos] at h1
  have hy : 20 * Real.sin (ε * s) ∈ Ioo (-14 : ℝ) 14 := abs_lt.1 (abs_lt_of_sq_lt_sq (by nlinarith)
    (by norm_num))
  have hz : arcPoint (20 * Real.sin (ε * s)) =
      20 * Complex.exp ((ε * s - π / 2 : ℝ) * Complex.I) := by
    have hre : ∀ w : ℂ, (20 * w).re = 20 * w.re := fun w => by simp
    have him : ∀ w : ℂ, (20 * w).im = 20 * w.im := fun w => by simp
    refine Complex.ext ?_ ?_
    · rw [hre, Complex.exp_ofReal_mul_I_re, Real.cos_sub_pi_div_two]
      rfl
    · rw [him, Complex.exp_ofReal_mul_I_im, Real.sin_sub_pi_div_two, hcos]
      show √(400 - (20 * Real.sin (ε * s)) ^ 2) = _
      rw [show 400 - (20 * Real.sin (ε * s)) ^ 2 = (-(20 * Real.cos s)) ^ 2 by
        linear_combination -400 * h1, Real.sqrt_sq (by linarith)]
      ring
  refine ⟨_, hy, ?_⟩
  have hyI := Ioo_subset_Icc_self hy
  have hexp : Circle.exp (arcPoint (20 * Real.sin (ε * s))).arg = Circle.exp (ε * s - π / 2) := by
    refine Circle.ext ?_
    rw [circleExp_arg (norm_pos_iff.1 (by rw [norm_arcPoint hyI]; norm_num)), norm_arcPoint hyI, hz,
      Circle.coe_exp]
    push_cast
    field_simp
  have h3 := apply_add_sign_mul (hW.isTubeSystem.periodic 0) hε (a := ε * (π / 2)) (w := 20) hexp
  rw [show ε * (π / 2) + ε * (ε * s - π / 2) = s by linear_combination s * hε2] at h3
  have h4 : ∀ t, wideTube T φ p η (t, 20) = T (φ t, ((5 / 6 : ℝ) : ℂ)) := fun t => by
    rw [← hW.dist_twenty]
    exact congrArg (fun w : ℂ => T (φ t, w)) (Complex.ext rfl (by simp))
  rw [h4, h4] at h3
  rw [meridianMap_wideTube, norm_arcPoint hyI, hW.dist_twenty, h3]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The new core runs over the upper arc in the direction of growing abscissae of one of the two
planes. -/
theorem exists_top_parameter {T V : ℝ × ℂ → M} (hV : IsTubeSystem {x | h x = 0} fun _ : Fin 1 => V)
    {β : ℝ × ℝ × ℝ → M} {δ ζ : ℝ} {φ p : ℝ → ℝ} {η : ℝ} (hW : IsWide h T V β δ ζ φ p η) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ F : ℝ → ℝ, Continuous F ∧ StrictMonoOn F (Icc (-14) 14) ∧
      F 14 < F (-14) + 2 * π ∧ ∀ x ∈ Icc (-14 : ℝ) 14,
        V (F x, 0) = meridianMap (wideTube T φ p η) (ε * (π / 2)) ε 1 1 (arcPoint x, 0) := by
  set W := wideTube T φ p η
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := .inl rfl
  let σ : ℝ → M := fun x => meridianMap W (1 * (π / 2)) 1 1 1 (arcPoint x, 0)
  have hσc : ContinuousOn σ (Icc (-14) 14) :=
    (contMDiffOn_meridianMap hW.isTubeSystem h1).continuousOn.comp
      (continuous_arcPoint.prodMk continuous_const).continuousOn fun x hx => arcPoint_mem hx
  have hσi : InjOn σ (Icc (-14) 14) := fun x hx y hy e => congrArg (fun q : ℂ × ℝ => q.1.re)
    (injOn_meridianMap hW.isTubeSystem h1 (arcPoint_mem hx) (arcPoint_mem hy) e)
  have hσV : ∀ x ∈ Icc (-14 : ℝ) 14, σ x ∈ range fun t : ℝ => V (t, 0) := by
    intro x hx
    obtain ⟨t, ht⟩ := hW.high (1 * (π / 2) + 1 * (arcPoint x).arg) (by
      rw [cos_meridian h1, norm_arcPoint hx]
      linarith [arcPoint_im hx])
    refine ⟨t, ht.trans ?_⟩
    rw [← hW.dist_twenty, ← norm_arcPoint hx]
    exact (meridianMap_wideTube _).symm
  obtain ⟨F, hFc, hF, hmono, hlt⟩ := exists_arc_parameter
    ((hV.contMDiff 0).continuous.comp (continuous_id.prodMk continuous_const))
    (fun t => hV.periodic 0 t 0) (fun s t e => (hV.injective 0 0 s t 0 0 e).2.2)
    (by norm_num : (-14 : ℝ) < 14) hσc hσi hσV
  rcases hmono with hm | hm
  · exact ⟨1, h1, F, hFc, hm, by linarith [le_abs_self (F 14 - F (-14))], hF⟩
  · have hneg : ∀ x ∈ Icc (-14 : ℝ) 14, -x ∈ Icc (-14 : ℝ) 14 := fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    refine ⟨-1, .inr rfl, fun x => F (-x), hFc.comp continuous_neg,
      fun x hx y hy hxy => hm (hneg y hy) (hneg x hx) (neg_lt_neg hxy), ?_, fun x hx => ?_⟩
    · simp only [neg_neg]
      linarith [neg_abs_le (F 14 - F (-14))]
    · exact (hF _ (hneg x hx)).trans (meridianMap_neg (hW.isTubeSystem.periodic 0) hx).symm

/-- The upward direction at a point of the circle, from the radial one and that along the circle. -/
theorem I_eq_arcPoint {x : ℝ} (hx : x ∈ Icc (-14 : ℝ) 14) :
    Complex.I = ((arcPoint x).im / 400) • arcPoint x -
      (x / 400 * (arcPoint x).im) • (⟨1, -x / (arcPoint x).im⟩ : ℂ) := by
  have h1 : (0 : ℝ) < (arcPoint x).im := lt_trans (by norm_num) (arcPoint_im hx)
  have h2 : (arcPoint x).im ^ 2 = 400 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
  refine Complex.ext ?_ ?_
  · simp only [Complex.I_re, Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul]
    show 0 = (arcPoint x).im / 400 * x - x / 400 * (arcPoint x).im * 1
    ring
  · simp only [Complex.I_im, Complex.sub_im, Complex.real_smul, Complex.im_ofReal_mul]
    field_simp
    linear_combination -h2

/-- **The new core over the upper arc, in the smooth parameter of the abscissa.** -/
theorem exists_top_coordinate (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {T : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem {x | h x = 0} T) {i j : Fin m} {V : ℝ × ℂ → M}
    (hV : IsTubeSystem {x | h x = 0} fun _ : Fin 1 => V) {β : ℝ × ℝ × ℝ → M} {δ ζ : ℝ}
    (hS : IsSlideChart h T i j V β δ) {φ p : ℝ → ℝ} {η : ℝ} (hW : IsWide h (T j) V β δ ζ φ p η) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ (a b : ℝ) (x : ℝ → ℝ), a < b ∧ b < a + 2 * π ∧
      ContDiffOn ℝ ∞ x (Ioo a b) ∧ (∀ t ∈ Ioo a b, 0 < deriv x t) ∧ x '' Ioo a b = Ioo (-14) 14 ∧
      ∀ t ∈ Ioo a b,
        V (t, 0) = meridianMap (wideTube (T j) φ p η) (ε * (π / 2)) ε 1 1 (arcPoint (x t), 0) ∧
        IsFramed V t (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4)
          (meridianMap (wideTube (T j) φ p η) (ε * (π / 2)) ε 1 1) (arcPoint (x t), 0)
          (Complex.I, (0 : ℝ))) := by
  obtain ⟨ε, hε, F, hFc, hFm, hF2, hF⟩ := exists_top_parameter hV hW
  set W := wideTube (T j) φ p η
  set Ξ := meridianMap W (ε * (π / 2)) ε 1 1
  have hlt : F (-14) < F 14 := hFm (by norm_num) (by norm_num) (by norm_num)
  have hE : Module.finrank ℝ (ℂ × ℝ) = 3 := by simp [Module.finrank_prod]
  have hFs : ∀ t ∈ Ioo (F (-14)) (F 14), ∃ x ∈ Ioo (-14 : ℝ) 14, F x = t := fun t ht =>
    intermediate_value_Ioo (by norm_num) hFc.continuousOn ht
  have hΞi := injOn_meridianMap (a := ε * (π / 2)) hW.isTubeSystem hε
  obtain ⟨c, f, hcf⟩ := exists_core_coordinates hh hreg hE isOpen_arcRegion
    (contMDiffOn_meridianMap (a := ε * (π / 2)) hW.isTubeSystem hε) hΞi
    (fun q => injective_mfderiv_meridianMap hW.isTubeSystem hε)
    (fun q _ => hW.isTubeSystem.mem 0 _) (hV.contMDiff 0) (hV.mem 0) (J := Ioo (F (-14)) (F 14))
    fun t ht => by
      obtain ⟨x, hx, rfl⟩ := hFs t ht
      exact ⟨_, arcPoint_mem (Ioo_subset_Icc_self hx), (hF x (Ioo_subset_Icc_self hx)).symm⟩
  have hc : ∀ x ∈ Ioo (-14 : ℝ) 14, F x ∈ Ioo (F (-14)) (F 14) ∧ c (F x) = (arcPoint x, 0) := by
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    have hm : F x ∈ Ioo (F (-14)) (F 14) :=
      ⟨hFm (by norm_num) hx' hx.1, hFm hx' (by norm_num) hx.2⟩
    obtain ⟨-, -, hO, e, -⟩ := hcf _ hm
    exact ⟨hm, hΞi hO (arcPoint_mem hx') (e.symm.trans (hF x hx'))⟩
  let x : ℝ → ℝ := fun t => (c t).1.re
  have hx : ∀ t ∈ Ioo (F (-14)) (F 14), x t ∈ Ioo (-14 : ℝ) 14 ∧ F (x t) = t ∧
      c t = (arcPoint (x t), 0) := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := hFs t ht
    have e : x (F y) = y := by
      show (c (F y)).1.re = y
      rw [(hc y hy).2]
      rfl
    rw [e]
    exact ⟨hy, rfl, (hc y hy).2⟩
  have hxs : ∀ t ∈ Ioo (F (-14)) (F 14), ContDiffAt ℝ ∞ x t := fun t ht =>
    Complex.reCLM.contDiff.contDiffAt.comp t (contDiffAt_fst.comp t (hcf t ht).1)
  have hxm : StrictMonoOn x (Ioo (F (-14)) (F 14)) := by
    intro t ht t' ht' htt'
    rw [← hFm.lt_iff_lt (Ioo_subset_Icc_self (hx t ht).1) (Ioo_subset_Icc_self (hx t' ht').1),
      (hx t ht).2.1, (hx t' ht').2.1]
    exact htt'
  -- the velocity
  have hd : ∀ t ∈ Ioo (F (-14)) (F 14), deriv (F := ℂ × ℝ) c t =
      deriv x t • ((⟨1, -x t / (arcPoint (x t)).im⟩ : ℂ), (0 : ℝ)) := by
    intro t ht
    have hpos : 0 < 400 - x t ^ 2 := by nlinarith [(hx t ht).1.1, (hx t ht).1.2]
    have h1 := ((hxs t ht).differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt (fun τ => √(400 - x τ ^ 2)) (deriv x t * (-x t / √(400 - x t ^ 2))) t := by
      refine (((h1.fun_pow 2).const_sub 400).sqrt hpos.ne').congr_deriv ?_
      field_simp
      push_cast
      ring
    have h3 : HasDerivAt (fun τ => ((x τ : ℂ) + (√(400 - x τ ^ 2) : ℝ) * Complex.I, (0 : ℝ)))
        (((deriv x t : ℝ) : ℂ) +
          ((deriv x t * (-x t / √(400 - x t ^ 2)) : ℝ) : ℂ) * Complex.I, 0) t :=
      (h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)).prodMk (hasDerivAt_const _ _)
    have he : c =ᶠ[𝓝 t] fun τ => ((x τ : ℂ) + (√(400 - x τ ^ 2) : ℝ) * Complex.I, (0 : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
      rw [(hx τ hτ).2.2]
      exact Prod.ext (Complex.ext (by simp [arcPoint]) (by simp [arcPoint])) rfl
    rw [(h3.congr_of_eventuallyEq he).deriv]
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp
    · simp [arcPoint]
    · simp
  have hx0 : ∀ t ∈ Ioo (F (-14)) (F 14), 0 < deriv x t := by
    intro t ht
    refine lt_of_le_of_ne ?_ fun h0 => ?_
    · rw [← derivWithin_of_isOpen isOpen_Ioo ht]
      exact hxm.monotoneOn.derivWithin_nonneg
    · obtain ⟨-, -, -, -, h1, h2⟩ := hcf t ht
      refine one_ne_zero (eq_zero_of_chart (hV.mfderiv_injective 0 (t, 0)) h1 h2
        (a := 1) (b := 0) ?_).1
      rw [hd t ht, ← h0]
      simp
  refine ⟨ε, hε, F (-14), F 14, x, hlt, hF2, fun t ht => (hxs t ht).contDiffWithinAt, hx0, ?_,
    fun t ht => ?_⟩
  · refine Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact (hx t ht).1) fun y hy =>
      ⟨F y, (hc y hy).1, ?_⟩
    show (c (F y)).1.re = y
    rw [(hc y hy).2]
    rfl
  have hxI := Ioo_subset_Icc_self (hx t ht).1
  have hy0 : (0 : ℝ) < (arcPoint (x t)).im := lt_trans (by norm_num) (arcPoint_im hxI)
  obtain ⟨-, -, hO, e, h1, h2⟩ := hcf t ht
  have hct := (hx t ht).2.2
  rw [hct] at e h1 h2 hO
  refine ⟨e, ?_⟩
  have hcos : Real.cos (ε * (π / 2) + ε * (arcPoint (x t)).arg) ≤ -(71 / 100) := by
    rw [cos_meridian hε, norm_arcPoint hxI]
    linarith [arcPoint_im hxI]
  have eT : V (t, 0) = T j (φ (ε * (π / 2) + ε * (arcPoint (x t)).arg), ((5 / 6 : ℝ) : ℂ)) := by
    rw [← hW.dist_twenty, ← norm_arcPoint hxI]
    exact e.trans (meridianMap_wideTube _)
  have hfr := hS.framed_right t _ eT fun y hy => eT ▸ hW.high_ne _ hcos y hy
  have hrad := mfderiv_meridianMap_self (a := ε * (π / 2)) hW.isTubeSystem hε (hT.contMDiff j)
    hW.contDiff_dist (z := arcPoint (x t)) hO.1
  rw [norm_arcPoint hxI, hW.dist_twenty] at hrad
  have hfr' := hfr.smul (r := 20 * deriv p 20) (mul_pos (by norm_num) (hW.deriv_dist_pos 20))
  replace hfr' := (congrArg (IsFramed V t) hrad).mpr hfr'
  have hinj := injective_mfderiv_meridianMap (a := ε * (π / 2)) hW.isTubeSystem hε hO
  obtain ⟨A, B, hA, hAB⟩ := (isFramed_chart_iff hinj h1 h2).1 hfr'
  refine (isFramed_chart_iff hinj h1 h2).2 ⟨(arcPoint (x t)).im / 400 * A,
    (arcPoint (x t)).im / 400 * B - x t / 400 * (arcPoint (x t)).im / deriv x t,
    mul_pos (by positivity) hA, ?_⟩
  have hI : ((Complex.I, (0 : ℝ)) : ℂ × ℝ) =
      ((arcPoint (x t)).im / 400) • (arcPoint (x t), (0 : ℝ)) -
      (x t / 400 * (arcPoint (x t)).im / deriv x t) • deriv (F := ℂ × ℝ) c t := by
    have := I_eq_arcPoint hxI
    rw [hd t ht, smul_smul, div_mul_cancel₀ _ (hx0 t ht).ne']
    exact Prod.ext this (by simp)
  rw [hI, hAB]
  module

end Links5.Cerf
