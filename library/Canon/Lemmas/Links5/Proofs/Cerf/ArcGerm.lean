/-
The germ of a tube prescribed along an arc of its core.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.LevelCoord
import Canon.Lemmas.Links5.Proofs.Cerf.Reframe
import Canon.Lemmas.Links5.Proofs.Cerf.Splice

/-!
# Tubes prescribed along an arc

Along an arc of the core of a tube in a regular level a germ of an embedding with the same framed
core replaces that of the tube.

## Main results

* `Links5.Cerf.exists_core_germ`.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

/-- An injective linear map of the line times the plane which fixes the line and pushes `1` to the
real line of the plane pushes `I` off it. -/
theorem im_ne_zero_of_injective {D : ℝ × ℂ →L[ℝ] ℝ × ℂ} (hD : Injective D) (h1 : D (1, 0) = (1, 0))
    {b : ℝ} (hb : b ≠ 0) (h2 : (D (0, 1)).2 = b) : (D (0, Complex.I)).2.im ≠ 0 := fun h0 => by
  set z := D (0, Complex.I)
  have h3 : D (0, Complex.I) = D ((z.2.re / b) • (0, 1) +
      (z.1 - (z.2.re / b) * (D (0, 1)).1) • (1, 0)) := by
    rw [map_add, map_smul, map_smul, h1]
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · simp [z]
    · simp [z, h2, hb]
    · simpa [h2] using h0
  have h4 := congrArg (fun q : ℝ × ℂ => q.2.im) (hD h3)
  simp at h4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {h : M → ℝ} {m : ℕ}

/-- Near an arc of its core a tube in a regular level is a chart of the level, in which a germ with
the same framed core has triangular differential. -/
theorem exists_arc_coordinates (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {T : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem {x | h x = 0} T) (i : Fin m) {q : ℝ} (hq : q ≤ π) {E : ℝ × ℂ → M}
    (hE : ∀ t, |t| < q → ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ),
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ E p ∧ h (E p) = 0)
    (hE0 : ∀ t, |t| < q → E (t, 0) = T i (t, 0)) :
    ∃ Γ : ℝ × ℂ → ℝ × ℂ, ∀ t, |t| < q → Γ (t, 0) = (t, 0) ∧
      ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ Γ p ∧ T i (Γ p) = E p := by
  have hT' : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ (T i) := contMDiff_prod_iff.1 (hT.contMDiff i)
  have hfin : Module.finrank ℝ (ℝ × ℂ) = 3 := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  set O : Set (ℝ × ℂ) := Ioo (-π) π ×ˢ univ
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hTi : InjOn (T i) O := by
    rintro ⟨s, w⟩ ⟨hs, -⟩ ⟨t, z⟩ ⟨ht, -⟩ e
    obtain ⟨-, rfl, k, hk⟩ := hT.injective i i s t w z e
    have hk0 : k = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hne
      have h2 : |s - t| < 2 * π := abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
      rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at h2
      nlinarith [Real.two_pi_pos]
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    rw [hk]
  have hTd : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) (T i) p) := fun p =>
    mfderiv_prod_eq (T i) p ▸ hT.mfderiv_injective i p
  have hmem : ∀ t, |t| < q → ((t, 0) : ℝ × ℂ) ∈ O := fun t ht =>
    ⟨⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩, mem_univ _⟩
  set Γ : ℝ × ℂ → ℝ × ℂ := fun p => invFunOn (T i) O (E p)
  have hΓ : ∀ t, |t| < q → ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), Γ p ∈ O ∧ T i (Γ p) = E p := fun t ht => by
    obtain ⟨c, hc, hc0, hev⟩ := exists_level_coord hh hreg hfin (β := T i) (q := (t, 0))
      (Eventually.of_forall fun p => ⟨hT' p, hT.mem i p⟩) (hTd _) (hE t ht) (hE0 t ht)
    filter_upwards [hev, hc.continuousAt.preimage_mem_nhds
      (hO.mem_nhds (by rw [hc0]; exact hmem t ht))] with p hp hp'
    exact ⟨invFunOn_mem ⟨_, hp', hp⟩, invFunOn_eq ⟨_, hp', hp⟩⟩
  refine ⟨Γ, fun t ht => ⟨?_, ?_⟩⟩
  · have h1 := (hΓ t ht).self_of_nhds
    exact hTi h1.1 (hmem t ht) (h1.2.trans (hE0 t ht))
  · filter_upwards [(hΓ t ht).eventually_nhds, (hE t ht).eventually_nhds] with p hp hp'
    exact ⟨contDiffAt_of_level_chart hh hreg hfin hO hT'.contMDiffOn hTi (fun p _ => hTd p)
      (fun p _ => hT.mem i p) (hp'.mono fun _ h => h.1) hp, hp.self_of_nhds.2⟩

/-- **Along an arc the germ of a tube may be prescribed.**  A germ of an embedding along an arc of
the framed core of a tube in a regular level extends to a map with the same framed core. -/
theorem exists_core_germ (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {T : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem {x | h x = 0} T) (i : Fin m) {b q : ℝ} (hb0 : 0 ≤ b) (hbq : b < q)
    (hq : q ≤ π) {E : ℝ × ℂ → M}
    (hE : ∀ t, |t| < q → ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ),
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ E p ∧ h (E p) = 0)
    (hE0 : ∀ t, |t| < q → E (t, 0) = T i (t, 0))
    (hEd : ∀ t, |t| < q → Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) E (t, 0)))
    (hEf : ∀ t, |t| < q → IsFramed (T i) t (frameVec E t)) :
    ∃ P : ℝ × ℂ → M, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ P ∧
      (∀ t w, P (t + 2 * π, w) = P (t, w)) ∧ (∀ p, h (P p) = 0) ∧
      (∀ t, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) P (t, 0)) ∧ P (t, 0) = T i (t, 0) ∧
        IsFramed (T i) t (frameVec P t)) ∧
      ∃ r > (0 : ℝ), ∀ t w, |t| ≤ b → ‖w‖ < r → P (t, w) = E (t, w) := by
  obtain ⟨Γ, hΓ⟩ := exists_arc_coordinates hh hreg hT i hq hE hE0
  set D : ℝ → ℝ × ℂ →L[ℝ] ℝ × ℂ := fun t => fderiv ℝ Γ (t, 0)
  have hΓs : ∀ t, |t| < q → ContDiffAt ℝ ∞ Γ (t, 0) := fun t ht => (hΓ t ht).2.self_of_nhds.1
  have hD : ∀ t, |t| < q → HasFDerivAt Γ (D t) (t, 0) := fun t ht =>
    ((hΓs t ht).differentiableAt (by simp)).hasFDerivAt
  have hnear : ∀ t, |t| < q → ∀ᶠ s in 𝓝 t, |s| < q := fun t ht =>
    continuous_abs.continuousAt.eventually_lt continuousAt_const ht
  -- the differential of the coordinates is triangular
  have hTD : ∀ t, |t| < q → ⇑(mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) E (t, 0)) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T i) (t, 0) ∘ D t := fun t ht =>
    mfderiv_eq_comp (hT.contMDiff i) (hD t ht) (hΓ t ht).1 ((hΓ t ht).2.mono fun _ h => h.2.symm)
  have hD1 : ∀ t, |t| < q → D t (1, 0) = (1, 0) := fun t ht => by
    have h1 : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℂ)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ))
    have h2 : HasDerivAt (fun s : ℝ => Γ (s, 0)) (D t (1, 0)) t := (hD t ht).comp_hasDerivAt t h1
    exact h2.unique (h1.congr_of_eventuallyEq ((hnear t ht).mono fun s hs => (hΓ s hs).1))
  have hD2 : ∀ t, |t| < q → ∃ b : ℝ, 0 < b ∧ (D t (0, 1)).2 = b := fun t ht => by
    have h1 : IsFramed (T i) t (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T i) (t, 0)
        (D t (0, 1))) := by
      rw [show mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T i) (t, 0) (D t (0, 1)) =
        frameVec E t from (congrFun (hTD t ht) (0, 1)).symm]
      exact hEf t ht
    have h2 := (isFramed_mfderiv_iff (hT.mfderiv_injective i (t, 0)) _).1 h1
    exact ⟨_, h2.1, Complex.ext rfl h2.2⟩
  have hD3 : ∀ t, |t| < q → (D t (0, Complex.I)).2.im ≠ 0 := fun t ht => by
    obtain ⟨b, hb, e⟩ := hD2 t ht
    exact im_ne_zero_of_injective (Injective.of_comp (hTD t ht ▸ hEd t ht)) (hD1 t ht) hb.ne' e
  -- the sign of the second normal direction is constant
  set σ : Bool := decide ((D 0 (0, Complex.I)).2.im < 0)
  have hσ : ∀ t, |t| < q → 0 < sign σ * (D t (0, Complex.I)).2.im := fun t ht => by
    have hq0 : |(0 : ℝ)| < q := by simpa using hb0.trans_lt hbq
    have h0 : 0 < sign σ * (D 0 (0, Complex.I)).2.im := by
      by_cases h : (D 0 (0, Complex.I)).2.im < 0
      · simp [σ, sign, h]
      · simpa [σ, sign, h] using lt_of_le_of_ne (not_lt.1 h) (hD3 0 hq0).symm
    have hc : ContinuousOn (fun t => sign σ * (D t (0, Complex.I)).2.im) (Ioo (-q) q) := by
      intro s hs
      have h1 : ContinuousAt (fderiv ℝ Γ) (s, 0) :=
        ((hΓs s (abs_lt.2 hs)).fderiv_right (m := 0) (by simp)).continuousAt
      have h2 : ContinuousAt D s :=
        ContinuousAt.comp (g := fderiv ℝ Γ) h1 (continuous_id.prodMk continuous_const).continuousAt
      exact (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp
        (h2.clm_apply continuousAt_const).snd)).continuousWithinAt
    by_contra h
    obtain ⟨y, hy, h'⟩ := isPreconnected_Ioo.intermediate_value (abs_lt.1 ht) (abs_lt.1 hq0) hc
      ⟨not_lt.1 h, h0.le⟩
    exact hD3 y (abs_lt.2 hy) ((mul_eq_zero.1 h').resolve_left (by cases σ <;> simp [sign]))
  clear_value σ
  obtain ⟨c, hbc, d, hcd, hdq⟩ : ∃ c, b < c ∧ ∃ d, c < d ∧ d < q :=
    ⟨(2 * b + q) / 3, by linarith, (b + 2 * q) / 3, by linarith, by linarith⟩
  -- one radius along the arc
  obtain ⟨r, hr, hrΓ⟩ : ∃ r > (0 : ℝ), ∀ t w, |t| ≤ d → ‖w‖ < r →
      ContDiffAt ℝ ∞ Γ (t, w) ∧ T i (Γ (t, w)) = E (t, w) := by
    have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ t ∈ Icc (-d) d,
        ContDiffAt ℝ ∞ Γ (t, w) ∧ T i (Γ (t, w)) = E (t, w) :=
      isCompact_Icc.eventually_forall_of_forall_eventually
        (P := fun w t => ContDiffAt ℝ ∞ Γ (t, w) ∧ T i (Γ (t, w)) = E (t, w)) fun t ht =>
          (continuous_swap.tendsto ((0, t) : ℂ × ℝ)).eventually
            (hΓ t ((abs_le.2 ht).trans_lt hdq)).2
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    exact ⟨r, hr, fun t w ht hw => hball w (mem_ball_zero_iff.2 hw) t (abs_le.1 ht)⟩
  obtain ⟨κ, -, hκ, -, hκr, -, -, hκ1, -⟩ :=
    exists_radialSqueeze (E := ℂ) (half_pos hr).le (half_lt_self hr)
  set χ : ℝ → ℝ := fun t => Real.smoothTransition ((c ^ 2 - t ^ 2) / (c ^ 2 - b ^ 2))
  have hcb : 0 < c ^ 2 - b ^ 2 := by nlinarith
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
  have hχ1 : ∀ t, |t| ≤ b → χ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le
    ((one_le_div hcb).2 (by nlinarith [sq_abs t, abs_nonneg t]))
  have hχ0 : ∀ t, c ≤ |t| → χ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs t, abs_nonneg t]) hcb.le)
  set A : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.id ℝ ℝ).prodMap (reflection σ : ℂ →L[ℝ] ℂ)
  have hA : ∀ t w, A (t, w) = (t, reflection σ w) := fun t w => rfl
  set Ψ : ℝ × ℂ → ℝ × ℂ := fun p => A p + χ p.1 • (Γ p - A p)
  obtain ⟨P, hPp, hPF, hPA, hP⟩ := exists_splice (P := fun p => T i (A (p.1, κ p.2)))
    (F := fun p => T i (Ψ (p.1, κ p.2))) (fun t w => hT.periodic i t _) (hb0.trans hbc.le) hcd
    (hdq.le.trans hq) fun t w ht _ => by simp [Ψ, hχ0 t ht]
  have hT' : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ (T i) := contMDiff_prod_iff.1 (hT.contMDiff i)
  have hκ0 : ∀ᶠ w in 𝓝 (0 : ℂ), κ w = w := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos hr)] with w hw using
      hκ1 w (mem_ball_zero_iff.1 hw).le
  have hκt : ∀ t : ℝ, ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), κ p.2 = p.2 := fun t =>
    (continuous_snd.tendsto ((t, 0) : ℝ × ℂ)).eventually hκ0
  have hcast : ∀ (n : ℤ) (p : ℝ × ℂ), T i (p + (n * (2 * π), 0)) = T i p := fun n p => by
    rw [show p + (n * (2 * π), 0) = (p.1 + n * (2 * π), p.2) from Prod.ext rfl (add_zero _)]
    exact apply_add_int (hT.periodic i) n p.1 p.2
  -- the new map is the tube in other coordinates with triangular differential
  have hloc : ∀ t, ∃ (Ψ' : ℝ × ℂ → ℝ × ℂ) (D' : ℝ × ℂ →L[ℝ] ℝ × ℂ), D' (1, 0) = (1, 0) ∧
      (∃ b : ℝ, 0 < b ∧ (D' (0, 1)).2 = b) ∧ (D' (0, Complex.I)).2.im ≠ 0 ∧
      HasFDerivAt Ψ' D' (t, 0) ∧ Ψ' (t, 0) = (t, 0) ∧ P =ᶠ[𝓝 (t, 0)] T i ∘ Ψ' := fun t => by
    rcases hP (t, 0) with ⟨n, hn, e⟩ | e
    · set s := t - n * (2 * π)
      have hs : |s| < q := lt_trans hn hdq
      have h0 : (Γ - ⇑A) (s, 0) = 0 := by rw [Pi.sub_apply, (hΓ s hs).1, hA, map_zero, sub_self]
      have hΨ : HasFDerivAt Ψ (A + χ s • (D s - A)) (s, 0) := by
        have h1 : HasFDerivAt (fun p : ℝ × ℂ => χ p.1) _ (s, 0) :=
          HasFDerivAt.comp (g := χ) ((s, 0) : ℝ × ℂ) (hχ.differentiable (by simp) s).hasFDerivAt
            hasFDerivAt_fst
        have h2 := A.hasFDerivAt.add (h1.smul ((hD s hs).sub A.hasFDerivAt))
        rw [h0, ContinuousLinearMap.smulRight_zero, add_zero] at h2
        exact h2
      have hΨ' : HasFDerivAt (fun p => Ψ (p - (n * (2 * π), 0)) + (n * (2 * π), 0))
          (A + χ s • (D s - A)) (t, 0) := by
        have h1 := HasFDerivAt.comp (g := Ψ) ((t, 0) : ℝ × ℂ) (f := fun p => p - (n * (2 * π), 0))
          (by simpa using hΨ) ((hasFDerivAt_id _).sub_const _)
        exact h1.add_const _
      obtain ⟨β, hβ, hβ'⟩ := hD2 s hs
      have hχI : χ s ∈ Icc (0 : ℝ) 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      have hpos : ∀ x : ℝ, 0 < x → 0 < 1 + χ s * (x - 1) := fun x hx => by
        rcases hχI.2.eq_or_lt with h | h
        · rw [h]
          linarith
        · nlinarith [mul_nonneg hχI.1 hx.le]
      refine ⟨_, _, ?_, ⟨1 + χ s * (β - 1), hpos β hβ, ?_⟩, ?_, hΨ', ?_, ?_⟩
      · simp [hA, hD1 s hs]
      · simp [hA, hβ', reflection_apply]
      · have e1 : sign σ * sign σ = 1 := by cases σ <;> simp [sign]
        have e2 : (reflection σ Complex.I).im = sign σ := by
          cases σ <;> simp [reflection_apply, sign]
        intro h2
        simp only [add_apply, sub_apply, smul_apply, hA, Prod.snd_add, Prod.smul_snd, Prod.snd_sub,
          Complex.add_im, Complex.smul_im, Complex.sub_im, e2, smul_eq_mul] at h2
        exact (hpos _ (hσ s hs)).ne' (by linear_combination sign σ * h2 + (χ s - 1) * e1)
      · rw [show ((t, 0) : ℝ × ℂ) - (n * (2 * π), 0) = (s, 0) from Prod.ext rfl (sub_zero _)]
        show A (s, 0) + χ s • ((Γ - ⇑A) (s, 0)) + _ = _
        rw [h0, smul_zero, add_zero, hA, map_zero]
        exact Prod.ext (sub_add_cancel _ _) (add_zero _)
      · filter_upwards [e, hκt t] with p hp hp'
        rw [hp, comp_apply, hcast, hp', show p - (n * (2 * π), 0) = (p.1 - n * (2 * π), p.2) from
          Prod.ext rfl (sub_zero _)]
    · refine ⟨A, A, ?_, ⟨1, one_pos, ?_⟩, ?_, A.hasFDerivAt, ?_, ?_⟩
      · simp [hA]
      · cases σ <;> simp [hA, reflection_apply]
      · cases σ <;> simp [hA, reflection_apply]
      · simp [hA]
      · filter_upwards [e, hκt t] with p hp hp'
        rw [hp, hp']
        rfl
  refine ⟨P, contMDiff_prod_iff.2 fun p => ?_, hPp, fun p => ?_, fun t => ?_, r / 2, half_pos hr,
    fun t w ht hw => ?_⟩
  · rcases hP p with ⟨n, hn, e⟩ | e
    · refine ContMDiffAt.congr_of_eventuallyEq (ContMDiffAt.comp (g := T i) p (hT' _)
        (ContDiffAt.contMDiffAt ?_)) e
      have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (q.1 - n * (2 * π), κ q.2)) p :=
        ((contDiff_fst.sub contDiff_const).prodMk (hκ.comp contDiff_snd)).contDiffAt
      have h2 := (hrΓ _ (κ p.2) hn.le (hκr _)).1
      exact (A.contDiff.contDiffAt.comp p h1).add ((hχ.contDiffAt.comp p h1.fst).smul
        ((ContDiffAt.comp (g := Γ) p h2 h1).sub (A.contDiff.contDiffAt.comp p h1)))
    · exact ContMDiffAt.congr_of_eventuallyEq (ContMDiffAt.comp (g := T i) p (hT' _)
        (A.contDiff.comp (contDiff_fst.prodMk (hκ.comp contDiff_snd))).contMDiff.contMDiffAt) e
  · rcases hP p with ⟨n, hn, e⟩ | e <;> rw [e.self_of_nhds] <;> exact hT.mem i _
  · obtain ⟨Ψ', D', h1, ⟨β, hβ, h2⟩, h3, hΨ', h0, he⟩ := hloc t
    have h4 := mfderiv_eq_comp (hT.contMDiff i) hΨ' h0 he
    refine ⟨?_, he.self_of_nhds.trans (congrArg (T i) h0), ?_⟩
    · rw [h4]
      exact (hT.mfderiv_injective i _).comp (injective_of_triangular h1 hβ.ne' h2 h3)
    · rw [show frameVec P t = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T i) (t, 0) (D' (0, 1)) from
        congrFun h4 (0, 1), isFramed_mfderiv_iff (hT.mfderiv_injective i _), h2]
      exact ⟨by simpa using hβ, by simp⟩
  · rw [hPF t w (ht.trans_lt (hbc.trans hcd)), hκ1 w hw.le]
    show T i (A (t, w) + χ t • (Γ (t, w) - A (t, w))) = _
    rw [hχ1 t ht, one_smul, add_sub_cancel]
    exact (hrΓ t w (ht.trans (hbc.trans hcd).le) (hw.trans (half_lt_self hr))).2

end Links5.Cerf
