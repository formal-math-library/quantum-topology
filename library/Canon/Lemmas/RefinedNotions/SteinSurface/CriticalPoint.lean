/-
Functions with strictly pseudoconvex levels near a non-degenerate critical point.
-/
import Canon.Lemmas.RefinedNotions.SteinSurface.ConvexLevels
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Strictly pseudoconvex levels near a critical point

Let the levels of a function be strictly pseudoconvex near a non-degenerate critical point, which is
left out.  Then the Levi form at the critical point is not negative, since every complex line is a
limit of complex tangent lines of the levels.  It may be zero on some lines; a small positive
multiple of a function that is strictly plurisubharmonic at the point repairs this without spoiling
the levels nearby.

## Main results

* `RefinedNotions.levi_nonneg_of_eventually`: the Levi form at the critical point.
* `RefinedNotions.eventually_levi_add_mul_pos_of_critical`: the repair.
-/

open Filter Set Topology SeidelSmith Complex Module Asymptotics
open scoped ContDiff

namespace RefinedNotions

section Covector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A real covector other than `0` takes given values on some `δ` and on `i δ`, and `δ` can be
chosen small if the values are small. -/
theorem exists_apply_eq_and_apply_I_smul_eq {α : E →L[ℝ] ℝ} (hα : α ≠ 0) (s t : ℝ) :
    ∃ δ : E, α δ = s ∧ α (I • δ) = t ∧ ‖α‖ * ‖δ‖ ≤ 4 * (|s| + |t|) := by
  have hpos : 0 < ‖α‖ := norm_pos_iff.2 hα
  obtain ⟨u, hu, hru⟩ := α.exists_lt_apply_of_lt_opNorm (half_lt_self hpos)
  rw [Real.norm_eq_abs] at hru
  set p := α u
  set q := α (I • u)
  have hp : 0 < |p| := (half_pos hpos).trans hru
  have hD : 0 < p ^ 2 + q ^ 2 := by
    have := sq_pos_of_pos hp
    rw [sq_abs] at this
    positivity
  have hI : I • I • u = -u := by rw [smul_smul, I_mul_I, neg_one_smul]
  set c := (p * s + q * t) / (p ^ 2 + q ^ 2)
  set d := (q * s - p * t) / (p ^ 2 + q ^ 2)
  refine ⟨c • u + d • I • u, ?_, ?_, ?_⟩
  · simp only [map_add, map_smul, smul_eq_mul]
    change c * p + d * q = s
    simp only [c, d]
    field_simp
    ring
  · rw [smul_add, smul_comm I c, smul_comm I d, hI]
    simp only [map_add, map_smul, map_neg, smul_eq_mul]
    change c * q + d * -p = t
    simp only [c, d]
    field_simp
    ring
  · have h1 : ‖c • u + d • I • u‖ ≤ |c| + |d| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_smul, norm_I, one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_left hu.le (abs_nonneg c)
      have := mul_le_mul_of_nonneg_left hu.le (abs_nonneg d)
      linarith
    have h2 : |p| * (|c| + |d|) ≤ 2 * (|s| + |t|) := by
      have hc : |c| * (p ^ 2 + q ^ 2) ≤ |p| * |s| + |q| * |t| := by
        rw [← abs_of_pos hD, ← abs_mul, div_mul_cancel₀ _ hD.ne']
        exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      have hd : |d| * (p ^ 2 + q ^ 2) ≤ |q| * |s| + |p| * |t| := by
        rw [← abs_of_pos hD, ← abs_mul, div_mul_cancel₀ _ hD.ne']
        exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
      refine le_of_mul_le_mul_right ?_ hD
      have h3 : |p| * (|p| + |q|) ≤ 2 * (p ^ 2 + q ^ 2) := by
        nlinarith [sq_nonneg (|p| - |q|), sq_abs p, sq_abs q]
      calc |p| * (|c| + |d|) * (p ^ 2 + q ^ 2)
          = |p| * (|c| * (p ^ 2 + q ^ 2) + |d| * (p ^ 2 + q ^ 2)) := by ring
        _ ≤ |p| * ((|p| * |s| + |q| * |t|) + (|q| * |s| + |p| * |t|)) := by gcongr
        _ = |p| * (|p| + |q|) * (|s| + |t|) := by ring
        _ ≤ 2 * (p ^ 2 + q ^ 2) * (|s| + |t|) := by gcongr
        _ = 2 * (|s| + |t|) * (p ^ 2 + q ^ 2) := by ring
    calc ‖α‖ * ‖c • u + d • I • u‖ ≤ (2 * |p|) * (|c| + |d|) := by
          gcongr
          linarith
      _ ≤ 4 * (|s| + |t|) := by linarith

/-- For a bilinear form `B` near a form `B₀` whose Levi form is nowhere negative: if the Levi form
of `B` is not negative on `w`, it is only a little negative on the vectors near `w`. -/
theorem le_levi_add {B₀ B : E →L[ℝ] E →L[ℝ] ℝ} (h₀ : ∀ v, 0 ≤ B₀ v v + B₀ (I • v) (I • v)) {η s : ℝ}
    (hη : ‖B - B₀‖ ≤ η) (hs : 0 < s) (hs1 : s ≤ 1) {w δ : E}
    (hw : 0 ≤ B w w + B (I • w) (I • w)) :
    -(2 * s * η * ‖w‖ ^ 2 + 2 * ‖B₀‖ * ‖δ‖ ^ 2 / s + 4 * η * ‖w‖ * ‖δ‖ +
      2 * (‖B₀‖ + η) * ‖δ‖ ^ 2) ≤
      B (w + δ) (w + δ) + B (I • (w + δ)) (I • (w + δ)) := by
  have hb (A : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) : |A u v| ≤ ‖A‖ * ‖u‖ * ‖v‖ := A.le_opNorm₂ u v
  have hI (u : E) : ‖I • u‖ = ‖u‖ := by rw [norm_smul, norm_I, one_mul]
  have hη0 : 0 ≤ η := (norm_nonneg (B - B₀)).trans hη
  -- the mixed term of `B₀`
  have h1 := h₀ (s • w + δ)
  have h2 : -(s * (B₀ w w + B₀ (I • w) (I • w)) + (B₀ δ δ + B₀ (I • δ) (I • δ)) / s) ≤
      B₀ w δ + B₀ δ w + B₀ (I • w) (I • δ) + B₀ (I • δ) (I • w) := by
    refine le_of_mul_le_mul_left ?_ hs
    have h3 : s * ((B₀ δ δ + B₀ (I • δ) (I • δ)) / s) = B₀ δ δ + B₀ (I • δ) (I • δ) := by
      field_simp
    simp only [smul_add, smul_comm I s, map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul] at h1
    rw [mul_neg, mul_add, h3]
    linarith
  have e1 := hb (B - B₀) w w
  have e2 := hb (B - B₀) (I • w) (I • w)
  have e3 := hb (B - B₀) w δ
  have e4 := hb (B - B₀) δ w
  have e5 := hb (B - B₀) (I • w) (I • δ)
  have e6 := hb (B - B₀) (I • δ) (I • w)
  have e7 := hb (B - B₀) δ δ
  have e8 := hb (B - B₀) (I • δ) (I • δ)
  have e9 := hb B₀ δ δ
  have e10 := hb B₀ (I • δ) (I • δ)
  simp only [hI, sub_apply] at e1 e2 e3 e4 e5 e6 e7 e8 e10
  have f1 : ‖B - B₀‖ * ‖w‖ * ‖w‖ ≤ η * ‖w‖ ^ 2 := by
    rw [mul_assoc, ← sq]
    gcongr
  have f2 : ‖B - B₀‖ * ‖w‖ * ‖δ‖ ≤ η * ‖w‖ * ‖δ‖ := by gcongr
  have f3 : ‖B - B₀‖ * ‖δ‖ * ‖w‖ ≤ η * ‖w‖ * ‖δ‖ := by
    rw [mul_right_comm]
    gcongr
  have f4 : ‖B - B₀‖ * ‖δ‖ * ‖δ‖ ≤ η * ‖δ‖ ^ 2 := by
    rw [mul_assoc, ← sq]
    gcongr
  have f5 : ‖B₀‖ * ‖δ‖ * ‖δ‖ = ‖B₀‖ * ‖δ‖ ^ 2 := by ring
  have g1 : (B₀ δ δ + B₀ (I • δ) (I • δ)) / s ≤ 2 * ‖B₀‖ * ‖δ‖ ^ 2 / s := by
    gcongr
    linarith [(abs_le.1 e9).2, (abs_le.1 e10).2]
  have g2 : s * (B₀ w w + B₀ (I • w) (I • w)) ≤
      (B w w + B (I • w) (I • w)) + 2 * s * η * ‖w‖ ^ 2 := by
    have h3 : B₀ w w + B₀ (I • w) (I • w) ≤ B w w + B (I • w) (I • w) + 2 * η * ‖w‖ ^ 2 := by
      linarith [(abs_le.1 e1).1, (abs_le.1 e2).1]
    have h4 := mul_le_mul_of_nonneg_left h3 hs.le
    have h5 := mul_le_mul_of_nonneg_right hs1 hw
    linarith
  simp only [smul_add, map_add, add_apply]
  linarith [(abs_le.1 e3).1, (abs_le.1 e4).1, (abs_le.1 e5).1, (abs_le.1 e6).1, (abs_le.1 e7).1,
    (abs_le.1 e8).1, (abs_le.1 e9).1, (abs_le.1 e10).1]

/-- For a bilinear form near a form `B₀` whose Levi form is nowhere negative: the Levi form is only
a little negative on vectors `v` near which there is a vector where it is not negative. -/
theorem exists_le_levi {B₀ : E →L[ℝ] E →L[ℝ] ℝ} (h₀ : ∀ v, 0 ≤ B₀ v v + B₀ (I • v) (I • v))
    {C m : ℝ} (hC : 0 ≤ C) (hm : 0 < m) :
    ∃ η > 0, ∃ ε₀ > 0, ∀ B : E →L[ℝ] E →L[ℝ] ℝ, ‖B - B₀‖ ≤ η → ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ v δ : E,
      ‖δ‖ ≤ C * ε * ‖v‖ → 0 ≤ B (v - δ) (v - δ) + B (I • (v - δ)) (I • (v - δ)) →
        -(m * ε * ‖v‖ ^ 2) ≤ B v v + B (I • v) (I • v) := by
  set N := ‖B₀‖
  have hN : 0 ≤ N := norm_nonneg B₀
  set κ := 8 * (N + 1) * (C ^ 2 + 1) / m with hκ
  have hκ0 : 0 < κ := by positivity
  have hκm : κ * m = 8 * (N + 1) * (C ^ 2 + 1) := div_mul_cancel₀ _ hm.ne'
  refine ⟨min 1 (m / (32 * (κ + C + 1))), by positivity, min κ⁻¹ (C + 1)⁻¹, by positivity, ?_⟩
  intro B hB ε hε hε₀ v δ hδ hw
  set η := min 1 (m / (32 * (κ + C + 1)))
  have hη : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η * (32 * (κ + C + 1)) ≤ m := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have hs : κ * ε ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ hκ0, one_div]
    exact hε₀.trans (min_le_left _ _)
  have hCε : C * ε ≤ 1 := by
    have h1 : (C + 1) * ε ≤ 1 := by
      rw [mul_comm, ← le_div_iff₀ (by positivity), one_div]
      exact hε₀.trans (min_le_right _ _)
    linarith
  have hδv : ‖δ‖ ≤ ‖v‖ := hδ.trans (mul_le_of_le_one_left (norm_nonneg v) hCε)
  have hwv : ‖v - δ‖ ≤ 2 * ‖v‖ := (norm_sub_le _ _).trans (by linarith)
  have h1 := le_levi_add (δ := δ) h₀ hB (mul_pos hκ0 hε) hs hw
  rw [sub_add_cancel] at h1
  refine (neg_le_neg ?_).trans h1
  have e1 := mul_nonneg hη hκ0.le
  have e2 := mul_nonneg hη hC
  have t0 : 2 * (N + 1) * ‖δ‖ ^ 2 ≤ m / 4 * κ * (ε * ‖v‖) ^ 2 := by
    calc 2 * (N + 1) * ‖δ‖ ^ 2 ≤ 2 * (N + 1) * (C * ε * ‖v‖) ^ 2 := by gcongr
      _ = 2 * (N + 1) * C ^ 2 * (ε * ‖v‖) ^ 2 := by ring
      _ ≤ 2 * (N + 1) * (C ^ 2 + 1) * (ε * ‖v‖) ^ 2 := by gcongr; linarith
      _ = m / 4 * κ * (ε * ‖v‖) ^ 2 := by linear_combination -(ε * ‖v‖) ^ 2 / 4 * hκm
  have t1 : 2 * (κ * ε) * η * ‖v - δ‖ ^ 2 ≤ m / 4 * ε * ‖v‖ ^ 2 := by
    calc 2 * (κ * ε) * η * ‖v - δ‖ ^ 2 ≤ 2 * (κ * ε) * η * (2 * ‖v‖) ^ 2 := by gcongr
      _ = 8 * (η * κ) * ε * ‖v‖ ^ 2 := by ring
      _ ≤ m / 4 * ε * ‖v‖ ^ 2 := by gcongr; linarith
  have t2 : 2 * N * ‖δ‖ ^ 2 / (κ * ε) ≤ m / 4 * ε * ‖v‖ ^ 2 := by
    rw [div_le_iff₀ (mul_pos hκ0 hε)]
    linarith [mul_nonneg zero_le_two (sq_nonneg ‖δ‖)]
  have t3 : 4 * η * ‖v - δ‖ * ‖δ‖ ≤ m / 4 * ε * ‖v‖ ^ 2 := by
    calc 4 * η * ‖v - δ‖ * ‖δ‖ ≤ 4 * η * (2 * ‖v‖) * (C * ε * ‖v‖) := by gcongr
      _ = 8 * (η * C) * ε * ‖v‖ ^ 2 := by ring
      _ ≤ m / 4 * ε * ‖v‖ ^ 2 := by gcongr; linarith
  have t4 : 2 * (N + η) * ‖δ‖ ^ 2 ≤ m / 4 * ε * ‖v‖ ^ 2 := by
    calc 2 * (N + η) * ‖δ‖ ^ 2 ≤ 2 * (N + 1) * ‖δ‖ ^ 2 := by gcongr
      _ ≤ m / 4 * κ * (ε * ‖v‖) ^ 2 := t0
      _ = κ * ε * (m / 4 * ε * ‖v‖ ^ 2) := by ring
      _ ≤ m / 4 * ε * ‖v‖ ^ 2 := mul_le_of_le_one_left (by positivity) hs
  linarith

end Covector

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F h : E → ℝ} {a : E}

/-- If covectors `β t` tend to a covector other than `0` that vanishes on the complex line of `v`,
there are vectors near `v` on whose complex lines the `β t` vanish. -/
theorem exists_tendsto_apply_eq_zero {β : ℝ → E →L[ℝ] ℝ} {l : Filter ℝ} {η : E →L[ℝ] ℝ}
    (hβ : Tendsto β l (𝓝 η)) (hη0 : η ≠ 0) {v : E} (hv : η v = 0) (hv' : η (I • v) = 0) :
    ∃ w : ℝ → E, Tendsto w l (𝓝 v) ∧ ∀ᶠ t in l, β t (w t) = 0 ∧ β t (I • w t) = 0 := by
  choose! δ hδ₁ hδ₂ hδ₃ using fun (α : E →L[ℝ] ℝ) (hα : α ≠ 0) (s t : ℝ) =>
    exists_apply_eq_and_apply_I_smul_eq hα s t
  have hβ0 : ∀ᶠ t in l, β t ≠ 0 := hβ.eventually_ne hη0
  refine ⟨fun t => v - δ (β t) (β t v) (β t (I • v)), ?_, ?_⟩
  · have h2 (w : E) : Tendsto (fun t => |β t w|) l (𝓝 |η w|) :=
      (((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto η).comp hβ).abs
    have h3 : Tendsto (fun t => 4 * (|β t v| + |β t (I • v)|) / ‖β t‖) l
        (𝓝 (4 * (|η v| + |η (I • v)|) / ‖η‖)) :=
      (((h2 v).add (h2 (I • v))).const_mul 4).div hβ.norm (norm_ne_zero_iff.2 hη0)
    rw [hv, hv', abs_zero, add_zero, mul_zero, zero_div] at h3
    have h4 : Tendsto (fun t => δ (β t) (β t v) (β t (I • v))) l (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h3
      filter_upwards [hβ0] with t ht
      rw [le_div_iff₀ (norm_pos_iff.2 ht), mul_comm]
      exact hδ₃ _ ht _ _
    simpa using (tendsto_const_nhds (x := v)).sub h4
  · filter_upwards [hβ0] with t ht
    exact ⟨by rw [map_sub, hδ₁ _ ht, sub_self], by rw [smul_sub, map_sub, hδ₂ _ ht, sub_self]⟩

variable [FiniteDimensional ℂ E]

/-- An injective bilinear form represents all covectors. -/
theorem surjective_of_injective_bilinear {B : E →L[ℝ] E →L[ℝ] ℝ} (h : Function.Injective B) :
    Function.Surjective B := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have h1 : finrank ℝ E = finrank ℝ (E →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (B : E →ₗ[ℝ] E →L[ℝ] ℝ)) h1).1 h

/-- On every complex line of a complex vector space of dimension at least two some real covector
other than `0` vanishes. -/
theorem exists_ne_zero_apply_eq_zero (hE : 1 < finrank ℂ E) (v : E) :
    ∃ η : E →L[ℝ] ℝ, η ≠ 0 ∧ η v = 0 ∧ η (I • v) = 0 := by
  have h1 : Submodule.span ℂ {v} < ⊤ := lt_top_iff_ne_top.2 fun h => by
    have h2 := finrank_span_le_card (R := ℂ) {v}
    rw [h, finrank_top, Set.toFinset_singleton, Finset.card_singleton] at h2
    omega
  obtain ⟨φ, hφ, hv⟩ := Submodule.exists_le_ker_of_lt_top _ h1
  have hv : φ v = 0 := hv (Submodule.mem_span_singleton_self v)
  obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by
    by_contra! h
    exact hφ (LinearMap.ext h)
  refine ⟨reCLM.comp ((LinearMap.toContinuousLinearMap φ).restrictScalars ℝ), fun h => hu ?_,
    ?_, ?_⟩
  · have h2 := DFunLike.congr_fun h ((φ u)⁻¹ • u)
    simp [hu] at h2
  · simp [hv]
  · simp [hv]

/-- **At a non-degenerate critical point the Levi form is not negative** if the levels nearby are
strictly pseudoconvex: every complex line is a limit of complex tangent lines of the levels. -/
theorem levi_nonneg_of_eventually (hE : 1 < finrank ℂ E) (hF : ContDiffAt ℝ 2 F a)
    (h0 : fderiv ℝ F a = 0) (hinj : Function.Injective (fderiv ℝ (fderiv ℝ F) a))
    (h : ∀ᶠ y in 𝓝[≠] a, ∀ v, v ≠ 0 → fderiv ℝ F y v = 0 → fderiv ℝ F y (I • v) = 0 →
      0 < levi F y v) (v : E) : 0 ≤ levi F a v := by
  obtain ⟨η, hη0, hv, hv'⟩ := exists_ne_zero_apply_eq_zero hE v
  obtain ⟨ξ, hξ⟩ := surjective_of_injective_bilinear hinj η
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    exact hη0 (by rw [← hξ, map_zero])
  -- the differentials along the line through `a` in the direction `ξ`
  have hline : HasDerivAt (fun t : ℝ => fderiv ℝ F (a + t • ξ)) η 0 := by
    have h1 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) a) (a + (0 : ℝ) • ξ) := by
      rw [zero_smul, add_zero]
      exact ((hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => a + t • ξ) ξ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add a
    have h3 := h1.comp_hasDerivAt (0 : ℝ) h2
    rwa [hξ] at h3
  have hβ : Tendsto (fun t : ℝ => t⁻¹ • fderiv ℝ F (a + t • ξ)) (𝓝[≠] 0) (𝓝 η) := by
    simpa [h0] using hasDerivAt_iff_tendsto_slope_zero.1 hline
  obtain ⟨w, hw, hw'⟩ := exists_tendsto_apply_eq_zero hβ hη0 hv hv'
  have hpt : Tendsto (fun t : ℝ => a + t • ξ) (𝓝[≠] 0) (𝓝 a) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ => levi F (a + t • ξ) (w t)) (𝓝[≠] 0) (𝓝 (levi F a v)) :=
    (continuousAt_levi (v := v) hF).tendsto.comp (f := fun t => (a + t • ξ, w t))
      (hpt.prodMk_nhds hw)
  have hpt' : Tendsto (fun t : ℝ => a + t • ξ) (𝓝[≠] 0) (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hpt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [hξ0] using ht
  refine ge_of_tendsto hlim ?_
  filter_upwards [hpt'.eventually h, hw', self_mem_nhdsWithin] with t ht ht0 ht1
  rcases eq_or_ne (w t) 0 with h1 | h1
  · simp [h1, levi]
  simp only [smul_apply, smul_eq_zero, inv_eq_zero] at ht0
  exact (ht _ h1 (ht0.1.resolve_left ht1) (ht0.2.resolve_left ht1)).le

/-- A positive Levi form is bounded below, also at the points nearby. -/
theorem exists_eventually_le_levi (hh : ContDiffAt ℝ 2 h a) (hpos : ∀ v, v ≠ 0 → 0 < levi h a v) :
    ∃ m > 0, ∀ᶠ y in 𝓝 a, ∀ v, m * ‖v‖ ^ 2 ≤ levi h y v := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hc (v : E) : ContinuousAt (fun p : E × E => levi h p.1 p.2) (a, v) := continuousAt_levi hh
  obtain ⟨m, hm, hm'⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le' (f := levi h a) (a := 0)
    (fun v _ => ((hc v).comp (f := fun w => (a, w)) (by fun_prop)).continuousWithinAt)
    fun v hv => hpos v (ne_zero_of_mem_unit_sphere ⟨v, hv⟩)
  refine ⟨m / 2, half_pos hm, ?_⟩
  filter_upwards [(isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
    (P := fun y v => m / 2 < levi h y v) fun v hv =>
      (hc v).eventually_const_lt ((half_lt_self hm).trans_le (hm' v hv))] with y hy v
  rcases eq_or_ne v 0 with rfl | hv
  · simp [levi]
  have h1 := hy (‖v‖⁻¹ • v) (by simp [norm_smul, hv])
  rw [levi_smul, inv_pow, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at h1
  exact h1.le

/-- **Repair at a critical point.**  Let `a` be a non-degenerate critical point of `F` near which
the levels of `F` are strictly pseudoconvex.  After adding a small positive multiple of a function
that is strictly plurisubharmonic at `a` and critical there, also the point `a` is in order. -/
theorem eventually_levi_add_mul_pos_of_critical (hE : 1 < finrank ℂ E) (hF : ContDiffAt ℝ 2 F a)
    (h0 : fderiv ℝ F a = 0) (hinj : Function.Injective (fderiv ℝ (fderiv ℝ F) a))
    (hlev : ∀ᶠ y in 𝓝[≠] a, ∀ v, v ≠ 0 → fderiv ℝ F y v = 0 → fderiv ℝ F y (I • v) = 0 →
      0 < levi F y v)
    (hh : ContDiffAt ℝ 2 h a) (hh0 : fderiv ℝ h a = 0) (hpos : ∀ v, v ≠ 0 → 0 < levi h a v) :
    ∀ᶠ p : ℝ × E in 𝓝 (0, a), 0 < p.1 → ∀ v, v ≠ 0 →
      fderiv ℝ (fun x => F x + p.1 * h x) p.2 v = 0 →
        fderiv ℝ (fun x => F x + p.1 * h x) p.2 (I • v) = 0 →
          0 < levi (fun x => F x + p.1 * h x) p.2 v := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hF1 := ((hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hh1 := ((hh.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨K, -, hK⟩ := (fderiv ℝ (fderiv ℝ F) a : E →ₗ[ℝ] E →L[ℝ] ℝ).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hinj)
  have hA : (fun y => y - a) =O[𝓝 a] fun y => fderiv ℝ (fderiv ℝ F) a (y - a) :=
    isBigO_iff.2 ⟨K, Eventually.of_forall fun y => ZeroHomClass.bound_of_antilipschitz _ hK _⟩
  have hO : (fun y => y - a) =O[𝓝 a] fderiv ℝ F := by
    have h1 : (fun y => fderiv ℝ F y - fderiv ℝ F a) ~[𝓝 a]
        fun y => fderiv ℝ (fderiv ℝ F) a (y - a) :=
      hF1.isLittleO.trans_isBigO hA
    simpa [h0] using hA.trans h1.isBigO_symm
  obtain ⟨C, hC, hC'⟩ := ((show fderiv ℝ h =O[𝓝 a] fun y => y - a by
    simpa [hh0] using hh1.isBigO_sub).trans hO).exists_nonneg
  obtain ⟨m, hm, hm'⟩ := exists_eventually_le_levi hh hpos
  have hnonneg := levi_nonneg_of_eventually hE hF h0 hinj hlev
  obtain ⟨η, hη, ε₀, hε₀, hB⟩ :=
    exists_le_levi hnonneg (mul_nonneg (Nat.cast_nonneg 8) hC) (half_pos hm)
  have hnear : ∀ᶠ y in 𝓝 a, ‖fderiv ℝ (fderiv ℝ F) y - fderiv ℝ (fderiv ℝ F) a‖ ≤ η := by
    have h1 := ((hF.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuousAt
    filter_upwards [h1.eventually (Metric.closedBall_mem_nhds _ hη)] with y hy
    exact mem_closedBall_iff_norm.1 hy
  have hy : ∀ᶠ y in 𝓝 a, ‖fderiv ℝ (fderiv ℝ F) y - fderiv ℝ (fderiv ℝ F) a‖ ≤ η ∧
      ‖fderiv ℝ h y‖ ≤ C * ‖fderiv ℝ F y‖ ∧ (∀ v, m * ‖v‖ ^ 2 ≤ levi h y v) ∧
      (ContDiffAt ℝ 2 F y ∧ ContDiffAt ℝ 2 h y) ∧ (fderiv ℝ F y = 0 → y - a = 0) ∧
      (y ≠ a → ∀ v, v ≠ 0 → fderiv ℝ F y v = 0 → fderiv ℝ F y (I • v) = 0 → 0 < levi F y v) := by
    filter_upwards [hnear, hC'.bound, hm', hF.eventually (by simp), hh.eventually (by simp),
      hO.eq_zero_imp, eventually_nhdsWithin_iff.1 hlev] with y h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, ⟨h4, h5⟩, h6, h7⟩
  have hε : ∀ᶠ ε : ℝ in 𝓝 0, ε ≤ ε₀ := eventually_le_nhds hε₀
  filter_upwards [hε.prod_inl_nhds a, hy.prod_inr_nhds (0 : ℝ)]
  rintro ⟨ε, y⟩ hε ⟨h1, h2, h3, ⟨h4, h5⟩, h6, h7⟩ hε0 v hv hv1 hv2
  dsimp only at hε h1 h2 h3 h4 h5 h6 h7 hε0 hv1 hv2 ⊢
  rw [fderiv_add_mul (h4.differentiableAt two_ne_zero) (h5.differentiableAt two_ne_zero), add_apply,
    smul_apply, smul_eq_mul] at hv1 hv2
  rw [levi_add_mul h4 h5]
  have hlow := mul_le_mul_of_nonneg_left (h3 v) hε0.le
  have hpos : 0 < ε * (m * ‖v‖ ^ 2) := by positivity
  rcases eq_or_ne y a with rfl | hya
  · linarith [hnonneg v]
  have hα : fderiv ℝ F y ≠ 0 := fun h => hya (sub_eq_zero.1 (h6 h))
  obtain ⟨δ, hδ1, hδ2, hδ3⟩ :=
    exists_apply_eq_and_apply_I_smul_eq hα (fderiv ℝ F y v) (fderiv ℝ F y (I • v))
  have hsmall (u : E) (hu : ‖u‖ = ‖v‖) (h0 : fderiv ℝ F y u + ε * fderiv ℝ h y u = 0) :
      |fderiv ℝ F y u| ≤ ‖fderiv ℝ F y‖ * (C * ε * ‖v‖) := by
    rw [eq_neg_of_add_eq_zero_left h0, abs_neg, abs_mul, abs_of_pos hε0]
    calc ε * |fderiv ℝ h y u| ≤ ε * (C * ‖fderiv ℝ F y‖ * ‖u‖) := by
          gcongr
          exact ((fderiv ℝ h y).le_opNorm u).trans (by gcongr)
      _ = ‖fderiv ℝ F y‖ * (C * ε * ‖v‖) := by rw [hu]; ring
  have hδ : ‖δ‖ ≤ (8 : ℕ) * C * ε * ‖v‖ := by
    refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 hα)
    have g1 := hsmall v rfl hv1
    have g2 := hsmall (I • v) (by rw [norm_smul, norm_I, one_mul]) hv2
    push_cast
    linarith
  have hw : 0 ≤ levi F y (v - δ) := by
    rcases eq_or_ne (v - δ) 0 with h0 | h0
    · simp [h0, levi]
    · exact (h7 hya _ h0 (by rw [map_sub, hδ1, sub_self])
        (by rw [smul_sub, map_sub, hδ2, sub_self])).le
  have := hB _ h1 ε hε0 hε v δ hδ hw
  rw [← levi] at this
  linarith

end FiniteDimensional

end RefinedNotions
