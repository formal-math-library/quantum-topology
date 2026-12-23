import Canon.Other.Proofs.Lemmas.Analysis.PlaneStraightening
import Canon.Other.Proofs.Lemmas.Analysis.SmoothLog
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Displacement
import Canon.Other.Proofs.Lemmas.Topology.ContinuousLog
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Compactly supported diffeomorphisms of the plane are isotopic to the identity

A diffeomorphism of the plane that is the identity outside a compact set ends a smooth family of
diffeomorphisms that starts at the identity and moves no point outside one compact set (Smale).
The family straightens the images of horizontal lines; what it does far to the right is undone by
two shears.

## Main results

* `Canon.exists_isotopy_to_compactlySupported`: the isotopy.
-/

noncomputable section

open Complex Set Filter Function
open scoped ContDiff Topology

namespace Canon

/-- A function continuous on the line that is a translation far left and far right takes every
value. -/
lemma surjective_of_eq_add {f : ℝ → ℝ} (hf : Continuous f) {a b c d : ℝ}
    (hlo : ∀ x ≤ a, f x = x + c) (hhi : ∀ x, b ≤ x → f x = x + d) : Surjective f := fun y =>
  mem_range_of_exists_le_of_exists_ge hf
    ⟨min a (y - c), by rw [hlo _ (min_le_left _ _)]; linarith [min_le_right a (y - c)]⟩
    ⟨max b (y - d), by rw [hhi _ (le_max_left _ _)]; linarith [le_max_right b (y - d)]⟩

/-- The right end of a straightening, as a displacement `D` and a monotone height `h`, is
realised by a smooth family of diffeomorphisms equal to the identity on the left. -/
theorem exists_endShear {D h : ℝ → ℝ → ℝ} (hD : ContDiff ℝ ∞ fun p : ℝ × ℝ => D p.1 p.2)
    (hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2) {Q B : ℝ} (hB : ∀ s y, |D s y| ≤ B)
    (hh' : ∀ s y, 0 < deriv (h s) y) (hout : ∀ s y, Q ≤ |y| → D s y = 0 ∧ h s y = y) (N : ℝ) :
    ∃ (C : ℝ → ℂ → ℂ) (M : ℝ), N ≤ M ∧ ContDiff ℝ ∞ (fun p : ℝ × ℂ => C p.1 p.2) ∧
      (∀ s, Bijective (C s)) ∧ (∀ s z, Injective (fderiv ℝ (C s) z)) ∧
      (∀ s (z : ℂ), z.re ≤ N → C s z = z) ∧
      (∀ s (z : ℂ), M ≤ z.re → C s z = (z.re + D s z.im : ℝ) + (h s z.im : ℝ) * I) ∧
      ∀ s (z : ℂ), D s z.im = 0 → h s z.im = z.im → C s z = z := by
  -- the bound on the slope of the transition
  obtain ⟨c₁, hc₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff.continuous_deriv (n := ∞) (by simp)).continuousOn)
  have hc : ∀ x, |deriv Real.smoothTransition x| ≤ max c₁ 0 := fun x => by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (hc₁ x hx).trans (le_max_left _ _)
    · refine le_of_eq_of_le ?_ (le_max_right _ _)
      rcases not_and_or.1 hx with hx | hx
      · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds (not_le.1 hx)] with u hu using
            Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
        simp [this.deriv_eq]
      · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds (not_le.1 hx)] with u hu using
            Real.smoothTransition.one_of_one_le (le_of_lt hu)
        simp [this.deriv_eq]
  set Λ := max c₁ 0 * B + 1
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hΛ : 0 < Λ := by positivity
  let α : ℝ → ℝ := fun x => Real.smoothTransition ((x - (N + 2)) / Λ)
  let β : ℝ → ℝ := fun x => Real.smoothTransition (x - N)
  have hα : ContDiff ℝ ∞ α :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hα0 : ∀ x ≤ N + 2, α x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hΛ.le)
  have hα1 : ∀ x, N + 2 + Λ ≤ x → α x = 1 := fun x hx => Real.smoothTransition.one_of_one_le
    ((one_le_div hΛ).2 (by linarith))
  have hβ0 : ∀ x ≤ N, β x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hβ1 : ∀ x, N + 1 ≤ x → β x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by linarith)
  -- the two shears
  have hslope : ∀ s y x, 0 < 1 + deriv α x * D s y := fun s y x => by
    have hd : deriv α x = deriv Real.smoothTransition ((x - (N + 2)) / Λ) / Λ := by
      have := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp
        x (((hasDerivAt_id x).sub_const (N + 2)).div_const Λ)
      simpa [α, Function.comp_def, div_eq_mul_inv] using this.deriv
    have : |deriv Real.smoothTransition ((x - (N + 2)) / Λ) * D s y| < Λ := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul (hc _) (hB s y) (abs_nonneg _) (le_max_right _ _))
        (lt_add_one _)
    rw [hd, div_mul_eq_mul_div, one_add_div hΛ.ne']
    exact div_pos (by linarith [(abs_lt.1 this).1]) hΛ
  have hmonoX : ∀ s y, StrictMono fun x => x + α x * D s y := fun s y =>
    strictMono_of_deriv_pos fun x => by
      rw [((hasDerivAt_id' x).fun_add
        (((hα.differentiable (by simp) x).hasDerivAt).mul_const (D s y))).deriv]
      exact hslope s y x
  have hhd : ∀ s y, HasDerivAt (h s) (deriv (h s) y) y := fun s y =>
    ((hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y).hasDerivAt
  have hmid : ∀ x s y, 0 < 1 + β x * (deriv (h s) y - 1) := fun x s y => by
    rcases eq_or_lt_of_le (Real.smoothTransition.le_one (x - N)) with h1 | h1
    · rw [show β x = 1 from h1]
      linarith [hh' s y]
    · linarith [mul_nonneg (Real.smoothTransition.nonneg (x - N)) (hh' s y).le,
        show β x * (deriv (h s) y - 1) = β x * deriv (h s) y - β x by ring]
  have hmonoY : ∀ x s, StrictMono fun y => y + β x * (h s y - y) := fun x s =>
    strictMono_of_deriv_pos fun y => by
      rw [((hasDerivAt_id' y).fun_add
        ((((hhd s y).fun_sub (hasDerivAt_id' y))).const_mul (β x))).deriv]
      exact hmid x s y
  let C : ℝ → ℂ → ℂ := fun s z => ((z.re + α z.re * D s z.im : ℝ) : ℂ) +
    ((z.im + β z.re * (h s z.im - z.im) : ℝ) : ℂ) * I
  have hCre : ∀ s z, (C s z).re = z.re + α z.re * D s z.im := fun s z => by simp [C]
  have hCim : ∀ s z, (C s z).im = z.im + β z.re * (h s z.im - z.im) := fun s z => by simp [C]
  have hCsm : ContDiff ℝ ∞ fun p : ℝ × ℂ => C p.1 p.2 := by
    have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := reCLM.contDiff.comp contDiff_snd
    have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := imCLM.contDiff.comp contDiff_snd
    exact (ofRealCLM.contDiff.comp (hre.add ((hα.comp hre).mul
      (hD.comp (contDiff_fst.prodMk him))))).add ((ofRealCLM.contDiff.comp (him.add
        ((hβ.comp hre).mul ((hh.comp (contDiff_fst.prodMk him)).sub him)))).mul contDiff_const)
  refine ⟨C, N + 2 + Λ, by linarith, hCsm, fun s => ⟨fun z w e => ?_, fun w => ?_⟩,
    fun s z => ?_, fun s z hz => ?_, fun s z hz => ?_, fun s z hD0 hh0 => ?_⟩
  · have e₁ : z.re + α z.re * D s z.im = w.re + α w.re * D s w.im := by
      simpa [hCre] using congrArg Complex.re e
    have e₂ : z.im + β z.re * (h s z.im - z.im) = w.im + β w.re * (h s w.im - w.im) := by
      simpa [hCim] using congrArg Complex.im e
    have hgt : ∀ x y, N + 2 < x → N + 2 < x + α x * D s y := fun x y hx => by
      simpa [hα0 _ le_rfl] using hmonoX s y hx
    have hle : ∀ x y, x ≤ N + 2 → x + α x * D s y = x := fun x y hx => by simp [hα0 x hx]
    rcases le_or_gt z.re (N + 2) with hz | hz
    · rcases le_or_gt w.re (N + 2) with hw | hw
      · rw [hle _ _ hz, hle _ _ hw] at e₁
        rw [← e₁] at e₂
        exact Complex.ext e₁ ((hmonoY _ s).injective e₂)
      · linarith [hgt _ w.im hw, hle _ z.im hz]
    · rcases le_or_gt w.re (N + 2) with hw | hw
      · linarith [hgt _ z.im hz, hle _ w.im hw]
      · have e₃ : z.im = w.im := by
          refine (hmonoY (N + 2) s).injective ?_
          rw [hβ1 z.re (by linarith), hβ1 w.re (by linarith)] at e₂
          simpa [hβ1 (N + 2) (by linarith)] using e₂
        rw [e₃] at e₁
        exact Complex.ext ((hmonoX s w.im).injective e₁) e₃
  · have hY : ∀ x, Surjective fun y => y + β x * (h s y - y) := fun x => by
      refine surjective_of_eq_add (a := -|Q|) (b := |Q|) (c := 0) (d := 0) ?_ (fun y hy => ?_)
        fun y hy => ?_
      · exact continuous_id.add (continuous_const.mul
          ((hh.comp (contDiff_const.prodMk contDiff_id)).continuous.sub continuous_id))
      · simp [(hout s y (by rw [le_abs]; right; linarith [le_abs_self Q])).2]
      · simp [(hout s y (by rw [le_abs]; left; linarith [le_abs_self Q])).2]
    obtain ⟨x, y, hxy⟩ : ∃ x y, x + α x * D s y = w.re ∧ y + β x * (h s y - y) = w.im := by
      rcases le_or_gt w.re (N + 2) with hw | hw
      · obtain ⟨y, hy⟩ := hY w.re w.im
        exact ⟨w.re, y, by simp [hα0 _ hw], hy⟩
      · obtain ⟨y, hy⟩ := hY (N + 2) w.im
        obtain ⟨x, hx⟩ := surjective_of_eq_add (f := fun x => x + α x * D s y) (a := N + 2)
          (b := N + 2 + Λ) (c := 0) (d := D s y)
          (continuous_id.add (hα.continuous.mul continuous_const))
          (fun x hx => by simp [hα0 x hx]) (fun x hx => by simp [hα1 x hx]) w.re
        have : N + 2 < x := by
          by_contra hle
          simp [hα0 x (not_lt.1 hle)] at hx
          linarith
        refine ⟨x, y, hx, ?_⟩
        rw [hβ1 x (by linarith), ← hβ1 (N + 2) (by linarith)]
        exact hy
    exact ⟨x + y * I, Complex.ext (by simp [hCre, hxy.1]) (by simp [hCim, hxy.2])⟩
  · -- the differential is triangular
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hDd : HasDerivAt (D s) (deriv (D s) z.im) z.im :=
      ((hD.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _).hasDerivAt
    have hre := reCLM.hasFDerivAt (x := z)
    have him := imCLM.hasFDerivAt (x := z)
    have hX := hre.add (((hα.differentiable (by simp) z.re).hasDerivAt.comp_hasFDerivAt z hre).mul
      (hDd.comp_hasFDerivAt z him))
    have hY := him.add (((hβ.differentiable (by simp) z.re).hasDerivAt.comp_hasFDerivAt z hre).mul
      (((hhd s z.im).comp_hasFDerivAt z him).sub him))
    have hC : HasFDerivAt (C s) _ z :=
      (ofRealCLM.hasFDerivAt.comp z hX).add ((ofRealCLM.hasFDerivAt.comp z hY).mul_const I)
    rw [hC.fderiv] at hv
    have h₁ := congrArg Complex.re hv
    have h₂ := congrArg Complex.im hv
    simp at h₁ h₂
    rcases le_or_gt z.re (N + 1) with hz | hz
    · have : α =ᶠ[𝓝 z.re] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (show z.re < N + 2 by linarith)] with u hu using
          hα0 u (le_of_lt hu)
      rw [this.deriv_eq, deriv_const, this.eq_of_nhds] at h₁
      have hr : v.re = 0 := by simpa using h₁
      rw [hr] at h₂
      refine Complex.ext hr ((mul_eq_zero.1
        (?_ : (1 + β z.re * (deriv (h s) z.im - 1)) * v.im = 0)).resolve_left (hmid _ _ _).ne')
      linear_combination h₂
    · have : β =ᶠ[𝓝 z.re] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hz] with u hu using hβ1 u (le_of_lt hu)
      rw [this.deriv_eq, deriv_const, this.eq_of_nhds] at h₂
      have hi : v.im = 0 := (mul_eq_zero.1 (show deriv (h s) z.im * v.im = 0 by
        linear_combination h₂)).resolve_left (hh' s z.im).ne'
      rw [hi] at h₁
      refine Complex.ext ((mul_eq_zero.1
        (?_ : (1 + deriv α z.re * D s z.im) * v.re = 0)).resolve_left (hslope _ _ _).ne') hi
      linear_combination h₁
  · apply Complex.ext <;> simp [C, hβ0 _ hz, hα0 z.re (by linarith)]
  · apply Complex.ext <;> simp [C, hα1 _ hz, hβ1 z.re (by linarith)]
  · apply Complex.ext <;> simp [C, hD0, hh0]

/-- **Smale's theorem.** A diffeomorphism of the plane equal to the identity outside a compact
set, given with a smooth left inverse, is joined to the identity by a smooth family of
diffeomorphisms with one compact support. -/
theorem exists_isotopy_to_compactlySupported {f fi : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfi : ContDiff ℝ ∞ fi) (hl : LeftInverse fi f) {K : Set ℂ}
    (hK : IsCompact K) (hfK : ∀ z ∉ K, f z = z) :
    ∃ G Gi : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℂ => G p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => Gi p.1 p.2) ∧ (∀ t z, Gi t (G t z) = z) ∧
      (∀ t z, G t (Gi t z) = z) ∧ (∀ z, G 0 z = z) ∧ G 1 = f ∧
      ∃ L, IsCompact L ∧ ∀ t, ∀ z ∉ L, G t z = z := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  set R := max R₀ 0 + 1
  have hR : 1 ≤ R := by linarith [le_max_right R₀ 0]
  have hfar : ∀ z : ℂ, max R₀ 0 < ‖z‖ → f z = z ∧ fi z = z := fun z hz => by
    have hn : z ∉ K := fun h => by
      have := hR₀ h
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith [le_max_left R₀ 0]
    exact ⟨hfK z hn, by conv_lhs => rw [← hfK z hn]; exact hl z⟩
  have hbox : ∀ z : ℂ, R ≤ |z.re| ∨ R ≤ |z.im| → max R₀ 0 < ‖z‖ := fun z hz => by
    rcases hz with hz | hz
    · linarith [abs_re_le_norm z]
    · linarith [abs_im_le_norm z]
  -- the velocity of the images of horizontal lines
  let v : ℂ → ℂ := fun z => fderiv ℝ f (fi z) 1
  have hfd : ∀ z, HasFDerivAt f (fderiv ℝ f z) z := fun z =>
    (hf.differentiable (by simp) z).hasFDerivAt
  have hv0 : ∀ z, v z ≠ 0 := fun z e => by
    have := ((hfi.differentiable (by simp) (f (fi z))).hasFDerivAt.comp (fi z)
      (hfd (fi z))).unique (hl.comp_eq_id ▸ hasFDerivAt_id (fi z))
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) this
    simp [v] at this e
    simp [e] at this
  have hvsm : ContDiff ℝ ∞ v :=
    ((hf.fderiv_right (m := ∞) (by simp)).comp hfi).clm_apply contDiff_const
  have hv1 : ∀ z : ℂ, max R₀ 0 < ‖z‖ → v z = 1 := fun z hz => by
    have : f =ᶠ[𝓝 z] id := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw using
        (hfar w hw).1
    show fderiv ℝ f (fi z) 1 = 1
    rw [(hfar z hz).2, this.fderiv_eq, fderiv_id]
    rfl
  obtain ⟨θ₀, hθ₀, hexp₀⟩ := exists_continuous_log hvsm.continuous hv0
  let θ : ℂ → ℂ := fun z => θ₀ z - θ₀ R
  have hRn : max R₀ 0 < ‖(R : ℂ)‖ := hbox _ (.inl (by simp [le_abs_self]))
  have hexp : ∀ z, exp (θ z) = v z := fun z => by
    rw [exp_sub, hexp₀, hexp₀, hv1 _ hRn, div_one]
  have hθsm : ContDiff ℝ ∞ θ := contDiff_of_exp_eq (hθ₀.sub continuous_const) hvsm hexp
  have hθ0 : ∀ z : ℂ, R ≤ |z.re| ∨ R ≤ |z.im| → θ z = 0 := fun z hz => by
    have hS : IsPreconnected ((fun q : ℝ × ℝ => (q.1 : ℂ) * exp (q.2 * I)) ''
        Ioi (max R₀ 0) ×ˢ univ) :=
      (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)
    have hmem : ∀ w : ℂ, max R₀ 0 < ‖w‖ → w ∈ (fun q : ℝ × ℝ => (q.1 : ℂ) * exp (q.2 * I)) ''
        Ioi (max R₀ 0) ×ˢ univ := fun w hw =>
      ⟨(‖w‖, arg w), ⟨hw, mem_univ _⟩, norm_mul_exp_arg_mul_I w⟩
    have hint : ∀ q ∈ (fun q : ℝ × ℝ => (q.1 : ℂ) * exp (q.2 * I)) '' Ioi (max R₀ 0) ×ˢ univ,
        ∃ n : ℤ, θ q = n * (2 * Real.pi * I) := by
      rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
      refine exp_eq_one_iff.1 ((hexp _).trans (hv1 _ ?_))
      simpa [norm_exp_ofReal_mul_I] using lt_of_lt_of_le hq (le_abs_self q.1)
    have h0 : θ R = 0 := sub_self _
    obtain ⟨n, hn⟩ := hint z (hmem z (hbox z hz))
    suffices n = 0 by simp [hn, this]
    by_contra hne
    have hcont : ContinuousOn (fun w => (θ w).im)
        ((fun q : ℝ × ℝ => (q.1 : ℂ) * exp (q.2 * I)) '' Ioi (max R₀ 0) ×ˢ univ) :=
      (continuous_im.comp hθsm.continuous).continuousOn
    have him : (θ z).im = n * (2 * Real.pi) := by simp [hn]
    have hodd : ∀ {k m : ℤ}, (k : ℝ) * Real.pi = m * (2 * Real.pi) → Odd k → False :=
      fun {k m} e ho => by
        have : (k : ℝ) = ((2 * m : ℤ) : ℝ) := by
          push_cast
          exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
        rw [Int.cast_inj.1 this] at ho
        exact (Int.not_odd_iff_even.2 (even_two_mul m)) ho
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      obtain ⟨w, hw, e⟩ := hS.intermediate_value (hmem z (hbox z hz)) (hmem _ hRn) hcont
        (show -Real.pi ∈ Icc ((θ z).im) ((θ R).im) by
          rw [h0, him, zero_im]
          constructor <;> nlinarith [Real.pi_pos])
      obtain ⟨m, hm⟩ := hint w hw
      refine hodd (k := -1) (m := m) ?_ (by decide)
      simp only [hm] at e
      simp at e
      push_cast
      linarith
    · have hle : (1 : ℝ) ≤ n := by exact_mod_cast hlt
      obtain ⟨w, hw, e⟩ := hS.intermediate_value (hmem _ hRn) (hmem z (hbox z hz)) hcont
        (show Real.pi ∈ Icc ((θ R).im) ((θ z).im) by
          rw [h0, him, zero_im]
          constructor <;> nlinarith [Real.pi_pos])
      obtain ⟨m, hm⟩ := hint w hw
      refine hodd (k := 1) (m := m) ?_ odd_one
      simp only [hm] at e
      simp at e
      push_cast
      linarith
  obtain ⟨g, k, Q₀, N₀, hg, hk, hkg, hgk, hg0, hgtriv, hgfix, hgright, hgd⟩ :=
    exists_planeField_straightening hθsm hθ0
  set Q := max Q₀ R
  set N := max N₀ (Q + 1)
  have hQ : R ≤ Q := le_max_right _ _
  have hfix : ∀ s (z : ℂ), z.re ≤ -Q ∨ Q ≤ |z.im| → g s z = z := fun s z hz =>
    hgfix s z (hz.imp (fun h => by linarith [le_max_left Q₀ R])
      (fun h => by linarith [le_max_left Q₀ R]))
  -- the straightening ends at the given map
  have hg1 : ∀ z, g 1 z = f z := fun z => by
    have hb : ∀ u : ℝ, HasDerivAt (fun x : ℝ => f (z + x)) (exp (θ (f (z + u)))) u := fun u => by
      rw [hexp]
      have := (hfd (z + u)).comp_hasDerivAt u
        ((ofRealCLM.hasDerivAt (x := u)).const_add z)
      simpa [v, hl (z + u), Function.comp_def] using this
    obtain ⟨κ, hκ⟩ : ∃ κ, LipschitzWith κ fun w => exp (θ w) := by
      obtain ⟨κ, hκ⟩ := ((contDiff_exp.comp hθsm).sub (contDiff_const (c := (1 : ℂ))))
        |>.lipschitzWith_of_hasCompactSupport (HasCompactSupport.intro
          ((isCompact_Icc (a := -R) (b := R)).reProdIm (isCompact_Icc (a := -R) (b := R)))
          fun w hw => by
            rw [mem_reProdIm, not_and_or, mem_Icc, mem_Icc, ← abs_le, ← abs_le, not_le,
              not_le] at hw
            simp [hθ0 w (hw.imp le_of_lt le_of_lt)]) (by simp)
      exact ⟨κ, LipschitzWith.of_dist_le_mul fun p q => by
        simpa [dist_eq_norm] using hκ.dist_le_mul p q⟩
    have := congrFun (integralCurve_unique hκ (hgd z) hb (t₀ := -|z.re| - Q) (by
      have hre : (z + ((-|z.re| - Q : ℝ) : ℂ)).re ≤ -Q := by
        simp
        linarith [le_abs_self z.re]
      rw [hfix _ _ (.inl hre),
        (hfar _ (hbox _ (.inl (by rw [le_abs]; right; linarith)))).1])) 0
    simpa using this
  -- the right end
  let pt : ℝ → ℂ := fun y => (N : ℝ) + (y : ℂ) * I
  let D : ℝ → ℝ → ℝ := fun s y => (g s (pt y)).re - N
  let h : ℝ → ℝ → ℝ := fun s y => (g s (pt y)).im
  have hpt : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 (pt p.2) :=
    hg.comp (contDiff_fst.prodMk (contDiff_const.add
      ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))
  have hD : ContDiff ℝ ∞ fun p : ℝ × ℝ => D p.1 p.2 :=
    (reCLM.contDiff.comp hpt).sub contDiff_const
  have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2 := imCLM.contDiff.comp hpt
  have hout : ∀ s y, Q ≤ |y| → D s y = 0 ∧ h s y = y := fun s y hy => by
    simp [D, h, hfix s (pt y) (.inr (by simpa [pt] using hy)), pt]
  have hright : ∀ s (z : ℂ), N ≤ z.re →
      g s z = ((z.re + D s z.im : ℝ) : ℂ) + (h s z.im : ℝ) * I := fun s z hz => by
    have e := hgright s (pt z.im) (by simp [pt, N]) (z.re - N) (by linarith)
    rw [show pt z.im + ((z.re - N : ℝ) : ℂ) = z by apply Complex.ext <;> simp [pt]] at e
    rw [e]
    apply Complex.ext <;> simp [D, h]
    ring
  have hendpt : ∀ s, (∀ z : ℂ, Q ≤ z.re → g s z = z) → ∀ y, D s y = 0 ∧ h s y = y :=
    fun s hs y => by
      simp [D, h, hs (pt y) (by simp [pt]; linarith [le_max_right N₀ (Q + 1)]), pt]
  obtain ⟨B, hB⟩ : ∃ B, ∀ s y, |D s y| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 3)).prod
      (isCompact_Icc (a := -Q) (b := Q)) |>.exists_bound_of_continuousOn hD.continuous.continuousOn
    refine ⟨max B 0, fun s y => ?_⟩
    by_cases hp : (s, y) ∈ Icc (-2 : ℝ) 3 ×ˢ Icc (-Q) Q
    · exact (hB _ hp).trans (le_max_left _ _)
    · refine le_of_eq_of_le ?_ (le_max_right _ _)
      rw [mem_prod, not_and_or] at hp
      rcases hp with hp | hp
      · simp [(hendpt s (fun z _ => hgtriv s hp z) y).1]
      · rw [mem_Icc, ← abs_le, not_le] at hp
        simp [(hout s y hp.le).1]
  have hhd : ∀ s y, HasDerivAt (h s) (deriv (h s) y) y := fun s y =>
    ((hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y).hasDerivAt
  have hh0 : ∀ s y, deriv (h s) y ≠ 0 := by
    intro s y₀ e
    set u := |D s y₀| + 1
    let r : ℝ → ℝ := fun η => (k s (((N + u : ℝ) : ℂ) + (η : ℂ) * I)).im
    have hrsm : ContDiff ℝ ∞ r :=
      imCLM.contDiff.comp (hk.comp (contDiff_const.prodMk (contDiff_const.add
        (ofRealCLM.contDiff.mul contDiff_const))))
    have hev : (fun y => r (h s y)) =ᶠ[𝓝 y₀] id := by
      filter_upwards [((hD.comp (contDiff_const.prodMk contDiff_id)).continuous.continuousAt)
        |>.preimage_mem_nhds (Iio_mem_nhds (show D s y₀ < u by linarith [le_abs_self (D s y₀)]))]
        with y hy
      show r (h s y) = y
      set w : ℂ := ((N + u - D s y : ℝ) : ℂ) + (y : ℂ) * I
      have hw : g s w = ((N + u : ℝ) : ℂ) + (h s y : ℂ) * I := by
        rw [hright s w (by simp [w]; linarith [show D s y < u from hy])]
        simp [w]
      show (k s _).im = y
      rw [← hw, hkg]
      simp [w]
    have := ((hrsm.differentiable (by simp) (h s y₀)).hasDerivAt.comp y₀ (hhd s y₀)).unique
      ((hasDerivAt_id y₀).congr_of_eventuallyEq hev)
    simp [e] at this
  have hh' : ∀ s y, 0 < deriv (h s) y := fun s => by
    have hinj : Injective (h s) := fun a b e => by
      set u := max (D s a) (D s b)
      have hval : ∀ y, D s y ≤ u →
          g s (((N + u - D s y : ℝ) : ℂ) + (y : ℂ) * I) = ((N + u : ℝ) : ℂ) + (h s y : ℂ) * I :=
        fun y hy => by
          rw [hright s _ (by simp; linarith)]
          simp
      have := congrArg (k s) ((hval a (le_max_left _ _)).trans
        (e ▸ (hval b (le_max_right _ _)).symm))
      rw [hkg, hkg] at this
      simpa using congrArg Complex.im this
    rcases (hh.comp (contDiff_const.prodMk contDiff_id)).continuous.strictMono_of_inj hinj with
      hm | hm
    · exact fun y => lt_of_le_of_ne hm.monotone.deriv_nonneg (hh0 s y).symm
    · have h₁ : h s (Q + 1) < h s (-(Q + 1)) := hm (show -(Q + 1) < Q + 1 by linarith)
      have h₂ : Q ≤ |-(Q + 1)| := by rw [le_abs]; right; linarith
      have h₃ : Q ≤ |Q + 1| := by rw [le_abs]; left; linarith
      rw [(hout s _ h₂).2, (hout s _ h₃).2] at h₁
      linarith
  obtain ⟨C, M, hNM, hC, hCb, hCd, hCleft, hCright, hCid⟩ := exists_endShear hD hh hB hh' hout N
  obtain ⟨Ci, hCi, hCiC, hCCi⟩ := exists_inverse_family hC hCb hCd
  have hCfix : ∀ s z, C s z = z → Ci s z = z := fun s z e => by
    conv_lhs => rw [← e]
    exact hCiC s z
  refine ⟨fun t z => Ci t (g t z), fun t z => k t (C t z),
    hCi.comp (contDiff_fst.prodMk hg), hk.comp (contDiff_fst.prodMk hC),
    fun t z => (congrArg (k t) (hCCi t _)).trans (hkg t z),
    fun t z => (congrArg (Ci t) (hgk t _)).trans (hCiC t z), fun z => ?_, funext fun z => ?_,
    Icc (-Q) M ×ℂ Icc (-Q) Q, isCompact_Icc.reProdIm isCompact_Icc, fun t z hz => ?_⟩
  · show Ci 0 (g 0 z) = z
    rw [hg0]
    have := hendpt 0 (fun z _ => hg0 z) z.im
    exact hCfix 0 z (hCid 0 z this.1 this.2)
  · show Ci 1 (g 1 z) = f z
    rw [hg1]
    have hfR : ∀ w : ℂ, Q ≤ w.re → g 1 w = w := fun w hw => by
      rw [hg1, (hfar w (hbox w (.inl (by rw [le_abs]; left; linarith)))).1]
    have := hendpt 1 hfR (f z).im
    exact hCfix 1 _ (hCid 1 _ this.1 this.2)
  · rw [mem_reProdIm, not_and_or, mem_Icc, mem_Icc, not_and_or, ← abs_le, not_le, not_le,
      not_le] at hz
    show Ci t (g t z) = z
    rcases hz with (hz | hz) | hz
    · rw [hfix t z (.inl hz.le)]
      exact hCfix t z (hCleft t z (by linarith [le_max_right N₀ (Q + 1)]))
    · rw [hright t z (by linarith), ← hCright t z hz.le, hCiC]
    · rw [hfix t z (.inr hz.le)]
      exact hCfix t z (hCid t z (hout t _ hz.le).1 (hout t _ hz.le).2)

end Canon
