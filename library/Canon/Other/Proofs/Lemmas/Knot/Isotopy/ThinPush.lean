import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSquare
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Thin pushes of a closed curve

A closed curve moved by `r • U`, for a field `U` that depends continuously on `r` and on a
parameter from a compact set, leaves the curve for small `r ≠ 0` if the field is transverse to it
at `r = 0`, and leaves the square of a band if it is vertical there. The field of a curve carried
by a smooth map, as a function of the length of the step, is continuous at length zero.

## Main results

* `Canon.continuousAt_chordSlope`
* `Canon.IsSimpleLoop.eventually_push_notMem_range`
* `Canon.IsBandChart.eventually_push_notMem_square`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {X : Type*} [TopologicalSpace X]

section ChordSlope

variable {f : E → E} {p v : X → E}

/-- The slope of `f` along the chord from `p x` by `r • v x`, the derivative for `r = 0`. -/
def chordSlope (f : E → E) (p v : X → E) (z : ℝ × X) : E :=
  if z.1 = 0 then fderiv ℝ f (p z.2) (v z.2) else z.1⁻¹ • (f (p z.2 + z.1 • v z.2) - f (p z.2))

omit [TopologicalSpace X] in
lemma chordSlope_zero (x : X) : chordSlope f p v (0, x) = fderiv ℝ f (p x) (v x) := if_pos rfl

omit [TopologicalSpace X] in
lemma add_smul_chordSlope (r : ℝ) (x : X) :
    f (p x) + r • chordSlope f p v (r, x) = f (p x + r • v x) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · simp [chordSlope, hr]

/-- The slope along short chords is continuous at length zero. -/
theorem continuousAt_chordSlope (hf : ContDiff ℝ 1 f) (hp : Continuous p) (hv : Continuous v)
    (x₀ : X) : ContinuousAt (chordSlope f p v) (0, x₀) := by
  set D := fderiv ℝ f (p x₀)
  rw [ContinuousAt, chordSlope_zero, Metric.tendsto_nhds]
  intro ε hε
  set M := ‖v x₀‖ + 1
  have hM : 0 < M := by positivity
  have hs : ∀ᶠ z : E × E in 𝓝 (p x₀, p x₀),
      ‖f z.1 - f z.2 - D (z.1 - z.2)‖ ≤ ε / (4 * M) * ‖z.1 - z.2‖ :=
    ((hf.contDiffAt (x := p x₀)).hasStrictFDerivAt one_ne_zero).isLittleO.bound (by positivity)
  have hpair : Tendsto (fun z : ℝ × X => (p z.2 + z.1 • v z.2, p z.2)) (𝓝 (0, x₀))
      (𝓝 (p x₀, p x₀)) := by
    have : Continuous fun z : ℝ × X => (p z.2 + z.1 • v z.2, p z.2) :=
      ((hp.comp continuous_snd).add (continuous_fst.smul (hv.comp continuous_snd))).prodMk
        (hp.comp continuous_snd)
    exact this.tendsto' _ _ (by simp)
  have hd : ∀ᶠ z : ℝ × X in 𝓝 (0, x₀),
      ‖fderiv ℝ f (p z.2) (v z.2) - D (v x₀)‖ < ε := by
    have hc : Continuous fun z : ℝ × X => fderiv ℝ f (p z.2) (v z.2) :=
      (((hf.continuous_fderiv one_ne_zero).comp hp).clm_apply hv).comp continuous_snd
    simpa [dist_eq_norm] using Metric.tendsto_nhds.1 (hc.tendsto (0, x₀)) ε hε
  have hDv : ∀ᶠ z : ℝ × X in 𝓝 (0, x₀), ‖D (v z.2) - D (v x₀)‖ < ε / 2 := by
    have hc : Continuous fun z : ℝ × X => D (v z.2) := D.continuous.comp (hv.comp continuous_snd)
    simpa [dist_eq_norm] using Metric.tendsto_nhds.1 (hc.tendsto (0, x₀)) (ε / 2) (half_pos hε)
  have hvn : ∀ᶠ z : ℝ × X in 𝓝 (0, x₀), ‖v z.2‖ < M :=
    ((hv.comp continuous_snd).norm.tendsto (0, x₀)).eventually_lt_const (lt_add_one _)
  filter_upwards [hpair.eventually hs, hd, hDv, hvn] with z h₁ h₂ h₃ h₄
  rw [dist_eq_norm]
  by_cases hz : z.1 = 0
  · simpa [chordSlope, hz] using h₂
  · simp only [chordSlope, if_neg hz]
    simp only [add_sub_cancel_left, map_smul] at h₁
    have hsplit : z.1⁻¹ • (f (p z.2 + z.1 • v z.2) - f (p z.2)) - D (v x₀) =
        z.1⁻¹ • (f (p z.2 + z.1 • v z.2) - f (p z.2) - z.1 • D (v z.2)) +
          (D (v z.2) - D (v x₀)) := by
      rw [smul_sub _ (_ - _), inv_smul_smul₀ hz]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans_lt ?_
    have : ‖z.1⁻¹ • (f (p z.2 + z.1 • v z.2) - f (p z.2) - z.1 • D (v z.2))‖ ≤ ε / 4 := by
      rw [norm_smul]
      calc _ ≤ ‖z.1⁻¹‖ * (ε / (4 * M) * ‖z.1 • v z.2‖) :=
            mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)
        _ = ε / (4 * M) * ‖v z.2‖ := by
          rw [norm_smul, norm_inv]
          field_simp
        _ ≤ ε / (4 * M) * M := mul_le_mul_of_nonneg_left h₄.le (by positivity)
        _ = ε / 4 := by field_simp
    linarith

end ChordSlope

variable {γ : ℝ → E} {U : ℝ × X × ℝ → E} {K : Set X}

/-- A short transverse push of a simple closed curve leaves the curve. -/
theorem IsSimpleLoop.eventually_push_notMem_range (hγ : IsSimpleLoop γ) (hd : ContDiff ℝ 1 γ)
    (hK : IsCompact K) (hU : ∀ τ ∈ K, ∀ t, ContinuousAt U (0, τ, t))
    (hper : ∀ r τ t, U (r, τ, t + 1) = U (r, τ, t))
    (hli : ∀ τ ∈ K, ∀ t, LinearIndependent ℝ ![deriv γ t, U (0, τ, t)]) :
    ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → ∀ τ ∈ K, ∀ t, γ t + r • U (r, τ, t) ∉ range γ := by
  have key : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ w ∈ K ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      r ≠ 0 → γ w.2.1 + r • U (r, w.1, w.2.1) ≠ γ w.2.2 := by
    refine (hK.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
      fun w hw => ?_
    obtain ⟨τ₀, t₀, s₀⟩ := w
    have hUz : ContinuousAt (fun z : ℝ × X × ℝ × ℝ => U (z.1, z.2.1, z.2.2.1))
        (0, τ₀, t₀, s₀) :=
      ContinuousAt.comp (g := U) (hU τ₀ hw.1 t₀) (by fun_prop)
    by_cases he : γ t₀ = γ s₀
    swap
    · have hc : ContinuousAt
          (fun z : ℝ × X × ℝ × ℝ => γ z.2.2.1 + z.1 • U (z.1, z.2.1, z.2.2.1) - γ z.2.2.2)
          (0, τ₀, t₀, s₀) :=
        (((hd.continuous.comp (by fun_prop)).continuousAt).add
          (continuousAt_fst.smul hUz)).sub (hd.continuous.comp (by fun_prop)).continuousAt
      filter_upwards [hc.eventually_ne (show γ t₀ + (0 : ℝ) • U (0, τ₀, t₀) - γ s₀ ≠ 0 by
        simpa [sub_eq_zero] using he)] with z hz _ e
      exact hz (sub_eq_zero.2 e)
    obtain ⟨n, hn⟩ := hγ.eq_imp t₀ s₀ he
    set d := deriv γ t₀
    set U₀ := U (0, τ₀, t₀)
    let L : ℝ × ℝ →ₗ[ℝ] E :=
      (LinearMap.fst ℝ ℝ ℝ).smulRight d + (LinearMap.snd ℝ ℝ ℝ).smulRight U₀
    have hL : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot'.2 fun ab h => by
      obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.1 (hli τ₀ hw.1 t₀) ab.1 ab.2 h
      exact Prod.ext h₁ h₂
    obtain ⟨c, hc, hL'⟩ := L.exists_antilipschitzWith hL
    have hbound : ∀ ab : ℝ × ℝ, ‖ab‖ ≤ (c : ℝ) * ‖L ab‖ := fun ab => by
      simpa using hL'.le_mul_dist ab 0
    have hcpos : (0 : ℝ) < c := hc
    have hs : ∀ᶠ z : ℝ × ℝ in 𝓝 (t₀, t₀),
        ‖γ z.1 - γ z.2 - (z.1 - z.2) • d‖ ≤ 1 / (4 * c) * ‖z.1 - z.2‖ := by
      simpa using (((hd.contDiffAt (x := t₀)).hasStrictFDerivAt
        one_ne_zero).hasStrictDerivAt).isLittleO.bound (c := 1 / (4 * (c : ℝ))) (by positivity)
    have hst : Tendsto (fun z : ℝ × X × ℝ × ℝ => (z.2.2.2 - n, z.2.2.1)) (𝓝 (0, τ₀, t₀, s₀))
        (𝓝 (t₀, t₀)) :=
      (by fun_prop : Continuous fun z : ℝ × X × ℝ × ℝ => (z.2.2.2 - (n : ℝ), z.2.2.1)).tendsto'
        _ _ (by simp [hn])
    have hUn : ∀ᶠ z : ℝ × X × ℝ × ℝ in 𝓝 (0, τ₀, t₀, s₀),
        ‖U (z.1, z.2.1, z.2.2.1) - U₀‖ < 1 / (4 * c) := by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.1 hUz (1 / (4 * c)) (by positivity)
    filter_upwards [hst.eventually hs, hUn] with z h₁ h₂ hr e
    obtain ⟨r, τ, t, s⟩ := z
    simp only at h₁ h₂ hr e
    have hs' : γ (s - n) = γ s := by
      simpa using hγ.periodic.sub_int_mul_eq n (x := s)
    rw [hs', ← e] at h₁
    simp only [add_sub_cancel_left, Real.norm_eq_abs] at h₁
    set m := ‖((s - n - t, -r) : ℝ × ℝ)‖
    have hr' : |r| ≤ m := by simp [m, Prod.norm_def]
    have ha : |s - n - t| ≤ m := by simp [m, Prod.norm_def]
    have hval : L (s - n - t, -r) =
        r • (U (r, τ, t) - U₀) - (r • U (r, τ, t) - (s - n - t) • d) := by
      simp [L]
      module
    have hle : ‖L (s - n - t, -r)‖ ≤ m * (1 / (4 * c)) + 1 / (4 * c) * m := by
      rw [hval]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (h₁.trans ?_))
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hr' h₂.le (norm_nonneg _) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_left ha (by positivity)
    have : m ≤ m / 2 := by
      refine (hbound _).trans ((mul_le_mul_of_nonneg_left hle hcpos.le).trans_eq ?_)
      field_simp
      ring
    exact hr (abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg r)))
  filter_upwards [key] with r hr hr0 τ hτ t
  rintro ⟨s, hs⟩
  have hUp : Function.Periodic (fun t => γ t + r • U (r, τ, t)) 1 := fun x => by
    simp [hγ.periodic x, hper]
  obtain ⟨t', ht', et⟩ := hUp.exists_mem_Ico₀ one_pos t
  obtain ⟨s', hs', es⟩ := hγ.periodic.exists_mem_Ico₀ one_pos s
  exact hr (τ, t', s') ⟨hτ, Ico_subset_Icc_self ht', Ico_subset_Icc_self hs'⟩ hr0
    (by rw [← es, hs]; exact et.symm)

/-- A short push of a curve that runs along a side of a band, in a field that is vertical there,
leaves the square of the band. -/
theorem IsBandChart.eventually_push_notMem_square {φ : E → E} (hφ : IsBandChart φ)
    (hγ : IsSimpleLoop γ) (hd : ContDiff ℝ 1 γ) (hne : ∀ t, deriv γ t ≠ 0) {a : ℝ}
    (hpre : φ ⁻¹' range γ ∩ bandCube = bandSide a) (hK : IsCompact K)
    (hU : ∀ τ ∈ K, ∀ t, ContinuousAt U (0, τ, t))
    (hper : ∀ r τ t, U (r, τ, t + 1) = U (r, τ, t))
    (hv : ∀ τ ∈ K, ∀ t, ∀ q ∈ bandSquare, φ q = γ t →
      ∃ b : ℝ, b ≠ 0 ∧ U (0, τ, t) = b • hφ.vertical q) :
    ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → ∀ τ ∈ K, ∀ t, γ t + r • U (r, τ, t) ∉ φ '' bandSquare := by
  have key : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ w ∈ K ×ˢ Icc (0 : ℝ) 1,
      r ≠ 0 → γ w.2 + r • U (r, w.1, w.2) ∉ φ '' bandSquare := by
    refine (hK.prod isCompact_Icc).eventually_forall_of_forall_eventually fun w hw => ?_
    obtain ⟨τ₀, t₀⟩ := w
    have hUz : ContinuousAt U (0, τ₀, t₀) := hU τ₀ hw.1 t₀
    by_cases h : γ t₀ ∈ φ '' bandSquare
    swap
    · have hc : ContinuousAt (fun z : ℝ × X × ℝ => γ z.2.2 + z.1 • U z) (0, τ₀, t₀) :=
        (hd.continuous.comp (by fun_prop)).continuousAt.add (continuousAt_fst.smul hUz)
      filter_upwards [hc.eventually_mem (hφ.isClosed_image.isOpen_compl.mem_nhds
        (show γ t₀ + (0 : ℝ) • U (0, τ₀, t₀) ∈ (φ '' bandSquare)ᶜ by simpa using h))] with z hz _
      exact hz
    obtain ⟨q₀, hq₀, e₀⟩ := h
    obtain ⟨b, hb, hUb⟩ := hv τ₀ hw.1 t₀ q₀ hq₀ e₀
    set l := ‖fderiv ℝ φ q₀ (EuclideanSpace.single 2 1)‖⁻¹
    have hl : 0 < l := inv_pos.2 (norm_pos_iff.2 (hφ.vertical_ne q₀))
    have hf : Tendsto (fun z : ℝ × X × ℝ => (z.2.2, z.1 * b, b⁻¹ • U z)) (𝓝 (0, τ₀, t₀))
        (𝓝 (t₀, 0, hφ.vertical q₀)) := by
      refine Tendsto.prodMk_nhds (Continuous.tendsto' (by fun_prop) _ _ rfl)
        (Tendsto.prodMk_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp)) ?_)
      simpa [hUb, inv_smul_smul₀ hb, Pi.smul_def] using
        (hUz.const_smul b⁻¹ : ContinuousAt (fun z => b⁻¹ • U z) _).tendsto
    have hg : Tendsto (fun z : ℝ × X × ℝ => (γ z.2.2, z.1 * b, b⁻¹ • U z)) (𝓝 (0, τ₀, t₀))
        (𝓝 (φ q₀, 0, hφ.vertical q₀)) := by
      rw [e₀]
      exact ((hd.continuous.prodMap continuous_id).tendsto (t₀, (0 : ℝ), hφ.vertical q₀)).comp hf
    filter_upwards [hf.eventually (hφ.eventually_step_notMem hγ hd hne hpre hq₀ e₀),
      hg.eventually (hφ.eventually_step q₀ (half_pos hl))] with z h₁ h₂ hr hmem
    have hrb : z.1 * b ≠ 0 := mul_ne_zero hr hb
    have hstep : γ z.2.2 + (z.1 * b) • b⁻¹ • U z = γ z.2.2 + z.1 • U z := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hb, mul_one]
    obtain ⟨q, hq, eq⟩ := h₁ hrb (hstep.symm ▸ hmem)
    obtain ⟨q', hq', eq'⟩ := hmem
    have h := h₂ 2
    rw [hstep, ← eq', ← eq] at h
    simp only [leftInverse_invFun hφ.injective _, hq.2.out, hq'.2.out, if_true] at h
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hl] at h
    nlinarith [abs_pos.2 hrb]
  filter_upwards [key] with r hr hr0 τ hτ t
  have hUp : Function.Periodic (fun t => γ t + r • U (r, τ, t)) 1 := fun x => by
    simp [hγ.periodic x, hper]
  obtain ⟨t', ht', et⟩ := hUp.exists_mem_Ico₀ one_pos t
  rw [et]
  exact hr (τ, t') ⟨hτ, Ico_subset_Icc_self ht'⟩ hr0

end Canon

end
