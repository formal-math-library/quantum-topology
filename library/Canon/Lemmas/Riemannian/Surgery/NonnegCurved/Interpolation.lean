/-
Variations of geodesic pieces with given end curves, under a lower curvature bound.
-/
import Canon.Lemmas.Riemannian.Geodesic.SecondVariation

/-!
# Variations of a geodesic piece with prescribed end curves

`Riemannian.IsMetricOn.eventually_exists_curve`: in a chart with sectional curvature at least
`-k`, let `W` be parallel along the geodesic piece `c` on `[a,b]` and let `α`, `β` be curves
through its ends with velocities `a W a`, `b W b`.  Then `α s` and `β s` are joined by curves whose
energy is bounded to second order by `|W|² + k u² (|c'|² |W|² - ⟨c', W⟩²)` and boundary terms in
the accelerations of `α` and `β`: only the part of `W` normal to the piece sees the curvature.  The
boundary terms cancel when the pieces are put together.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace IsMetricOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {y : E}

/-- A lower bound `-k ≤ 0` of the sectional curvature, written without the denominator. -/
theorem neg_mul_le_apply_curvature (h : IsMetricOn g U) (hy : y ∈ U) {k : ℝ} (hk : 0 ≤ k)
    (hK : ∀ u v : E, LinearIndependent ℝ ![u, v] → -k ≤ sectionalCurvature g y u v) (T J : E) :
    -(k * (g y T T * g y J J - g y T J ^ 2)) ≤ g y (curvature g y T J J) T := by
  by_cases hi : LinearIndependent ℝ ![T, J]
  · have := hK T J hi
    rw [sectionalCurvature, le_div_iff₀ (gram_pos _ (h.symm y) (h.pos y hy) hi),
      ← h.apply_curvature_swap hy T J J T] at this
    linarith
  · rcases eq_or_ne T 0 with rfl | hT
    · simp
    · obtain ⟨s, rfl⟩ : ∃ s : ℝ, J = s • T := by
        rw [LinearIndependent.pair_iff' hT, not_forall] at hi
        obtain ⟨s, hs⟩ := hi
        exact ⟨s, (not_not.1 hs).symm⟩
      simp only [h.curvature_eq hy, map_smul, smul_apply, smul_eq_mul]
      simp [-christoffelCLM_apply]
      exact mul_nonneg hk (by ring_nf; rfl)

/-- Non-negative sectional curvature, written without the denominator. -/
theorem apply_curvature_nonneg (h : IsMetricOn g U) (hy : y ∈ U)
    (hK : ∀ u v : E, LinearIndependent ℝ ![u, v] → 0 ≤ sectionalCurvature g y u v) (T J : E) :
    0 ≤ g y (curvature g y T J J) T := by
  simpa using h.neg_mul_le_apply_curvature hy le_rfl (k := 0)
    (fun u v huv => by simpa using hK u v huv) T J

/-- **Upper support of the energy of a geodesic piece** under sectional curvature at least `-k`. -/
theorem eventually_exists_curve (h : IsMetricOn g U)
    {k : ℝ} (hk : 0 ≤ k)
    (hK : ∀ z ∈ U, ∀ u v : E, LinearIndependent ℝ ![u, v] → -k ≤ sectionalCurvature g z u v)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) {c T W : ℝ → E}
    (hcU : ∀ u ∈ Icc a b, c u ∈ U)
    (dc : ∀ u ∈ Icc a b, HasDerivAt c (T u) u)
    (dT : ∀ u ∈ Icc a b, HasDerivAt T (-christoffel g (c u) (T u) (T u)) u)
    (dW : ∀ u ∈ Icc a b, HasDerivAt W (-christoffel g (c u) (T u) (W u)) u)
    {α β α₁ β₁ α₂ β₂ : ℝ → E}
    (dα : ∀ s ∈ Icc (-δ) δ, HasDerivAt α (α₁ s) s)
    (dα₁ : ∀ s ∈ Icc (-δ) δ, HasDerivAt α₁ (α₂ s) s) (cα₂ : ContinuousOn α₂ (Icc (-δ) δ))
    (dβ : ∀ s ∈ Icc (-δ) δ, HasDerivAt β (β₁ s) s)
    (dβ₁ : ∀ s ∈ Icc (-δ) δ, HasDerivAt β₁ (β₂ s) s) (cβ₂ : ContinuousOn β₂ (Icc (-δ) δ))
    (hα : α 0 = c a) (hα₁ : α₁ 0 = a • W a) (hβ : β 0 = c b) (hβ₁ : β₁ 0 = b • W b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∃ v v' : ℝ → E, v a = α s ∧ v b = β s ∧
      (∀ u ∈ Icc a b, v u ∈ U) ∧ (∀ u ∈ Icc a b, HasDerivAt v (v' u) u) ∧
      ContinuousOn v' (Icc a b) ∧
      (∫ u in a..b, g (v u) (v' u) (v' u)) ≤ (∫ u in a..b, g (c u) (T u) (T u))
        + 2 * s * (b * g (c b) (W b) (T b) - a * g (c a) (W a) (T a))
        + s ^ 2 * ((∫ u in a..b, g (c u) (W u) (W u) +
              k * (u ^ 2 * (g (c u) (T u) (T u) * g (c u) (W u) (W u) -
                g (c u) (T u) (W u) ^ 2)))
          + (g (c b) (β₂ 0 + christoffel g (c b) (β₁ 0) (β₁ 0)) (T b)
            - g (c a) (α₂ 0 + christoffel g (c a) (α₁ 0) (α₁ 0)) (T a))
          + ε) := by
  -- the field, its derivative, and the corrections at the two ends
  set J : ℝ → E := fun u => u • W u with hJdef
  set J' : ℝ → E := fun u => W u + u • -christoffel g (c u) (T u) (W u) with hJ'def
  have dJ : ∀ u ∈ Icc a b, HasDerivAt J (J' u) u := fun u hu =>
    ((hasDerivAt_id u).smul (dW u hu)).congr_deriv (by simp [hJ'def, add_comm])
  set lam : ℝ → ℝ := fun u => (u - a) / (b - a) with hlam
  set κ : ℝ := 1 / (b - a) with hκ
  have hab' : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have dlam : ∀ u, HasDerivAt lam κ u := fun u => ((hasDerivAt_id u).sub_const a).div_const _
  set A : ℝ → E := fun s => α s - c a - s • J a with hA
  set B : ℝ → E := fun s => β s - c b - s • J b with hB
  have dA : ∀ s ∈ Icc (-δ) δ, HasDerivAt A (α₁ s - J a) s := fun s hs =>
    (((dα s hs).sub_const _).sub ((hasDerivAt_id s).smul_const (J a))).congr_deriv (by simp)
  have dB : ∀ s ∈ Icc (-δ) δ, HasDerivAt B (β₁ s - J b) s := fun s hs =>
    (((dβ s hs).sub_const _).sub ((hasDerivAt_id s).smul_const (J b))).congr_deriv (by simp)
  set V : ℝ → ℝ → E := fun s u => c u + s • J u + A s + lam u • (B s - A s) with hV
  set Vu : ℝ → ℝ → E := fun s u => T u + s • J' u + κ • (B s - A s) with hVu
  set Vs : ℝ → ℝ → E := fun s u =>
    J u + (α₁ s - J a) + lam u • ((β₁ s - J b) - (α₁ s - J a)) with hVs
  set Vsu : ℝ → ℝ → E := fun s u => J' u + κ • ((β₁ s - J b) - (α₁ s - J a)) with hVsu
  set Vss : ℝ → ℝ → E := fun s u => α₂ s + lam u • (β₂ s - α₂ s) with hVss
  set Vssu : ℝ → ℝ → E := fun s _ => κ • (β₂ s - α₂ s) with hVssu
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  -- continuity
  have cc : ContinuousOn c (Icc a b) := fun u hu => (dc u hu).continuousAt.continuousWithinAt
  have cT : ContinuousOn T (Icc a b) := fun u hu => (dT u hu).continuousAt.continuousWithinAt
  have cW : ContinuousOn W (Icc a b) := fun u hu => (dW u hu).continuousAt.continuousWithinAt
  have cJ : ContinuousOn J (Icc a b) := continuousOn_id.smul cW
  have cJ' : ContinuousOn J' (Icc a b) :=
    cW.add (continuousOn_id.smul ((((h.contDiffOn_christoffelCLM.continuousOn.comp cc
      hcU).clm_apply cT).clm_apply cW).neg))
  have cα₁ : ContinuousOn α₁ (Icc (-δ) δ) := fun s hs =>
    (dα₁ s hs).continuousAt.continuousWithinAt
  have cβ₁ : ContinuousOn β₁ (Icc (-δ) δ) := fun s hs =>
    (dβ₁ s hs).continuousAt.continuousWithinAt
  have cA : ContinuousOn A (Icc (-δ) δ) := fun s hs => (dA s hs).continuousAt.continuousWithinAt
  have cB : ContinuousOn B (Icc (-δ) δ) := fun s hs => (dB s hs).continuousAt.continuousWithinAt
  have clam : Continuous lam := by fun_prop
  have m1 : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (Icc (-δ) δ ×ˢ Icc a b) (Icc (-δ) δ) := fun p hp => hp.1
  have m2 : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (Icc (-δ) δ ×ˢ Icc a b) (Icc a b) := fun p hp => hp.2
  have f1 : ∀ {φ : ℝ → E}, ContinuousOn φ (Icc (-δ) δ) →
      ContinuousOn (fun p : ℝ × ℝ => φ p.1) (Icc (-δ) δ ×ˢ Icc a b) :=
    fun hφ => hφ.comp continuousOn_fst m1
  have f2 : ∀ {φ : ℝ → E}, ContinuousOn φ (Icc a b) →
      ContinuousOn (fun p : ℝ × ℝ => φ p.2) (Icc (-δ) δ ×ˢ Icc a b) :=
    fun hφ => hφ.comp continuousOn_snd m2
  have cl : ContinuousOn (fun p : ℝ × ℝ => lam p.2) (Icc (-δ) δ ×ˢ Icc a b) :=
    (clam.comp continuous_snd).continuousOn
  have cV : ContinuousOn (Function.uncurry V) (Icc (-δ) δ ×ˢ Icc a b) :=
    (((f2 cc).add (continuousOn_fst.smul (f2 cJ))).add (f1 cA)).add (cl.smul ((f1 cB).sub (f1 cA)))
  -- near `0` the variation stays inside `U`
  obtain ⟨ρ, hρ, hρδ, hρU⟩ :
      ∃ ρ > 0, ρ ≤ δ ∧ ∀ s ∈ Icc (-ρ) ρ, ∀ u ∈ Icc a b, V s u ∈ U := by
    have hV0 : ∀ u, V 0 u = c u := fun u => by simp [hV, hA, hB, hα, hβ]
    have hev : ∀ u ∈ Icc a b,
        ∀ᶠ p in 𝓝[Icc (-δ) δ ×ˢ Icc a b] ((0 : ℝ), u), V p.1 p.2 ∈ U := fun u hu =>
      (cV ((0 : ℝ), u) ⟨h0, hu⟩).tendsto.eventually (h.isOpen.mem_nhds (by
        simpa [Function.uncurry, hV0 u] using hcU u hu))
    have : ∀ᶠ s in 𝓝[Icc (-δ) δ] (0 : ℝ), ∀ u ∈ Icc a b, V s u ∈ U := by
      have := isCompact_Icc.eventually_forall_of_forall_eventually
        (P := fun s u => s ∈ Icc (-δ) δ → u ∈ Icc a b → V s u ∈ U) (x₀ := (0 : ℝ))
        fun u hu => (eventually_nhdsWithin_iff.1 (hev u hu)).mono fun p hp hs hu' => hp ⟨hs, hu'⟩
      exact eventually_nhdsWithin_iff.2 (this.mono fun s hs hs' u hu => hs u hu hs' hu)
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.1 this
    refine ⟨min (r / 2) δ, lt_min (half_pos hr) hδ, min_le_right _ _, fun s hs u hu => hr' ⟨?_, ?_⟩
      u hu⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (abs_le.2 hs).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))
    · exact ⟨(neg_le_neg (min_le_right _ _)).trans hs.1, hs.2.trans (min_le_right _ _)⟩
  have hsub : Icc (-ρ) ρ ⊆ Icc (-δ) δ := Icc_subset_Icc (neg_le_neg hρδ) hρδ
  have hK' := prod_mono hsub (Subset.refl (Icc a b))
  have cVu : ContinuousOn (Function.uncurry Vu) (Icc (-δ) δ ×ˢ Icc a b) :=
    ((f2 cT).add (continuousOn_fst.smul (f2 cJ'))).add
      (continuousOn_const.smul ((f1 cB).sub (f1 cA)))
  have cd : ContinuousOn (fun p : ℝ × ℝ => (β₁ p.1 - J b) - (α₁ p.1 - J a))
      (Icc (-δ) δ ×ˢ Icc a b) :=
    ((f1 cβ₁).sub continuousOn_const).sub ((f1 cα₁).sub continuousOn_const)
  have hmain := h.eventually_energy_le hab.le hρ (V := V) (Vu := Vu) (Vs := Vs) (Vsu := Vsu)
    (Vss := Vss) (Vssu := Vssu) hρU (cV.mono hK') (cVu.mono hK')
    ((((f2 cJ).add ((f1 cα₁).sub continuousOn_const)).add (cl.smul cd)).mono hK')
    (((f2 cJ').add (continuousOn_const.smul cd)).mono hK')
    (((f1 cα₂).add (cl.smul ((f1 cβ₂).sub (f1 cα₂)))).mono hK')
    ((continuousOn_const.smul ((f1 cβ₂).sub (f1 cα₂))).mono hK')
    (fun s hs u _ => ((((hasDerivAt_id s).smul_const (J u)).const_add (c u)).add
      (dA s (hsub hs))).add (((dB s (hsub hs)).sub (dA s (hsub hs))).const_smul (lam u))
      |>.congr_deriv (by simp [hVs]))
    (fun s hs u _ => (((dα₁ s (hsub hs)).sub_const (J a)).const_add (J u)).add
      ((((dβ₁ s (hsub hs)).sub_const (J b)).sub ((dα₁ s (hsub hs)).sub_const (J a))).const_smul
        (lam u)) |>.congr_deriv (by simp [hVss]))
    (fun s hs u _ => (((hasDerivAt_id s).smul_const (J' u)).const_add (T u)).add
      (((dB s (hsub hs)).sub (dA s (hsub hs))).const_smul κ) |>.congr_deriv (by simp [hVsu]))
    (fun s hs u _ => (((((dβ₁ s (hsub hs)).sub_const (J b)).sub
      ((dα₁ s (hsub hs)).sub_const (J a))).const_smul κ).const_add (J' u))
      |>.congr_deriv (by simp [hVssu]))
    (fun u hu => by simpa [hV, hVu, hA, hB, hα, hβ] using dc u (Ioo_subset_Icc_self hu))
    (fun u hu => by simpa [hV, hVu, hA, hB, hα, hβ] using dT u (Ioo_subset_Icc_self hu))
    (fun u hu => by
      simpa [hVs, hVsu, hJdef, hα₁, hβ₁] using dJ u (Ioo_subset_Icc_self hu))
    (fun u _ => ((dlam u).smul_const (β₂ 0 - α₂ 0)).const_add (α₂ 0))
    hε
  filter_upwards [hmain, Icc_mem_nhds (neg_lt_zero.2 hρ) hρ] with s hs hsI
  have la : lam a = 0 := by simp [hlam]
  have lb : lam b = 1 := by simp [hlam, hab']
  refine ⟨V s, Vu s, by simp [hV, hA, la], by simp [hV, hB, lb], hρU s hsI,
    fun u hu => ?_, continuousOn_slice cVu (hsub hsI), hs.trans ?_⟩
  · exact ((((dc u hu).add ((dJ u hu).const_smul s)).add_const (A s)).add
      ((dlam u).smul_const (B s - A s))).congr_deriv (by simp [hVu])
  -- the index integrand is at most `|W|²`
  have V0 : ∀ u, V 0 u = c u := fun u => by simp [hV, hA, hB, hα, hβ]
  have Vu0 : ∀ u, Vu 0 u = T u := fun u => by simp [hVu, hA, hB, hα, hβ]
  have Vs0 : ∀ u, Vs 0 u = J u := fun u => by simp [hVs, hJdef, hα₁, hβ₁]
  have Vsu0 : ∀ u, Vsu 0 u = J' u := fun u => by simp [hVsu, hJdef, hα₁, hβ₁]
  have eb : Vss 0 b = β₂ 0 := by simp [hVss, lb]
  have ea : Vss 0 a = α₂ 0 := by simp [hVss, la]
  simp only [V0, Vu0, Vs0, Vsu0, ea, eb, hα₁, hβ₁]
  have hJb : g (c b) (J b) (T b) = b * g (c b) (W b) (T b) := by simp [hJdef]
  have hJa : g (c a) (J a) (T a) = a * g (c a) (W a) (T a) := by simp [hJdef]
  rw [hJb, hJa]
  gcongr
  refine intervalIntegral.integral_mono_on hab.le ?_ ?_ fun u hu => ?_
  · refine ContinuousOn.intervalIntegrable_of_Icc hab.le ?_
    have cg : ContinuousOn (fun u => g (c u)) (Icc a b) :=
      h.contDiffOn.continuousOn.comp cc hcU
    have cC : ContinuousOn (fun u => christoffelCLM g (c u)) (Icc a b) :=
      h.contDiffOn_christoffelCLM.continuousOn.comp cc hcU
    have cD : ContinuousOn (fun u => fderiv ℝ (christoffelCLM g) (c u)) (Icc a b) :=
      (h.contDiffOn_christoffelCLM.fderiv_of_isOpen h.isOpen (m := ∞) (by simp)).continuousOn.comp
        cc hcU
    have cR : ContinuousOn (fun u => curvature g (c u) (T u) (J u) (J u)) (Icc a b) :=
      ((((((cD.clm_apply cT).clm_apply cJ).clm_apply cJ).sub
        (((cD.clm_apply cJ).clm_apply cT).clm_apply cJ)).add
        ((cC.clm_apply cT).clm_apply ((cC.clm_apply cJ).clm_apply cJ))).sub
        ((cC.clm_apply cJ).clm_apply ((cC.clm_apply cT).clm_apply cJ))).congr
        fun u hu => h.curvature_eq (hcU u hu) _ _ _
    have cN : ContinuousOn (fun u => J' u + christoffelCLM g (c u) (T u) (J u)) (Icc a b) :=
      cJ'.add ((cC.clm_apply cT).clm_apply cJ)
    exact ((cg.clm_apply cN).clm_apply cN).sub ((cg.clm_apply cR).clm_apply cT)
  · have cg : ContinuousOn (fun u => g (c u)) (Icc a b) :=
      h.contDiffOn.continuousOn.comp cc hcU
    exact (((cg.clm_apply cW).clm_apply cW).add (continuousOn_const.mul
      ((continuousOn_id.pow 2).mul ((((cg.clm_apply cT).clm_apply cT).mul
        ((cg.clm_apply cW).clm_apply cW)).sub
          (((cg.clm_apply cT).clm_apply cW).pow 2))))).intervalIntegrable_of_Icc hab.le
  · have e : J' u + christoffel g (c u) (T u) (J u) = W u := by
      rw [← christoffelCLM_apply g (c u) (T u) (J u)]
      simp [hJ'def, hJdef]
    rw [e]
    have hR := h.neg_mul_le_apply_curvature (hcU u hu) hk (hK _ (hcU u hu)) (T u) (J u)
    have hJJ : g (c u) (J u) (J u) = u ^ 2 * g (c u) (W u) (W u) := by simp [hJdef]; ring
    have hTJ : g (c u) (T u) (J u) = u * g (c u) (T u) (W u) := by simp [hJdef]
    rw [hJJ, hTJ] at hR
    linarith

end IsMetricOn

end Riemannian
