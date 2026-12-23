/-
The zeros near the short orbit, for a limit of solutions for a field of the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TubeZeros
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv

/-!
# Zeros near the short orbit

In the end let the solutions for a field of the plug have `k` zeros in each disc across the short
orbit, and none near the boundary of the tube. If `k` is less than the length of the long orbit, the
zeros of the limit near the short orbit are those of a polynomial of degree `k` whose coefficients
are functions of the exponential of the complex time. This holds in the coordinates outside the plug
as well as in those of the tube.

## Main result

* `SeibergWitten.HeegaardPlug.exists_polynomial_of_tendstoAt`
-/

open Complex EmbeddedContact Filter FloerAnalysis Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A holomorphic function with a simple zero at the centre of a disc that takes no value but zero
twice has no other zeros and no critical points. -/
private theorem ne_zero_and_deriv_ne_zero {η : ℂ → ℂ} {δ : ℝ} (hη : AnalyticOnNhd ℂ η (ball 0 δ))
    (hη0 : η 0 = 0) (hη1 : deriv η 0 ≠ 0)
    (hi : ∀ q ∈ ball 0 δ, ∀ q' ∈ ball 0 δ, η q = η q' → η q ≠ 0 → q = q') {q : ℂ}
    (hq : q ∈ ball 0 δ) (hq0 : q ≠ 0) : η q ≠ 0 ∧ deriv η q ≠ 0 := by
  have h0 : (0 : ℂ) ∈ ball 0 δ := mem_ball_self ((norm_nonneg q).trans_lt (mem_ball_zero_iff.1 hq))
  have hne (q : ℂ) (hq : q ∈ ball 0 δ) (hq0 : q ≠ 0) : η q ≠ 0 := by
    intro h1
    have h3 : ¬∀ᶠ z in 𝓝 0, η z = η 0 := fun h3 => hη1 <| by
      rw [EventuallyEq.deriv_eq (f := fun _ => η 0) h3, deriv_const]
    have h2 : ¬∀ᶠ z in 𝓝 q, η z = η q := fun h2 => h3 <| by
      have h4 := hη.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := η q))
        (convex_ball 0 δ).isPreconnected hq h2
      rw [h4 h0]
      exact eventually_of_mem (isOpen_ball.mem_nhds h0) h4
    have h4 := (hη q hq).eventually_constant_or_nhds_le_map_nhds.resolve_left h2
    have h5 := (hη 0 h0).eventually_constant_or_nhds_le_map_nhds.resolve_left h3
    obtain ⟨U, V, hU, hV, hqU, h0V, hUV⟩ := t2_separation hq0
    have h6 := h4 (image_mem_map (inter_mem (hU.mem_nhds hqU) (isOpen_ball.mem_nhds hq)))
    have h7 := h5 (image_mem_map (inter_mem (hV.mem_nhds h0V) (isOpen_ball.mem_nhds h0)))
    rw [h1] at h6
    rw [hη0] at h7
    obtain ⟨v, ⟨⟨x, hx, hxv⟩, y, hy, hyv⟩, hv⟩ := (NormedField.nhdsNE_neBot (0 : ℂ)).nonempty_of_mem
      (inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem h6 h7)) self_mem_nhdsWithin)
    have h8 := hi x hx.2 y hy.2 (hxv.trans hyv.symm) (hxv ▸ hv)
    exact disjoint_left.1 hUV hx.1 (h8 ▸ hy.1)
  refine ⟨hne q hq hq0, StableMappingClass.Moduli.deriv_ne_zero_of_injOn
    (isOpen_ball.sdiff isClosed_singleton) (hη.differentiableOn.mono sdiff_subset)
    (fun x hx y hy h => hi x hx.1 y hy.1 h (hne x hx.1 hx.2)) ⟨hq, hq0⟩⟩

/-- A logarithm of a holomorphic function near a point where it is not zero. -/
theorem exists_analyticAt_exp_eq {η : ℂ → ℂ} {q₀ : ℂ} (hη : AnalyticAt ℂ η q₀) (hη0 : η q₀ ≠ 0)
    (hη1 : deriv η q₀ ≠ 0) : ∃ L : ℂ → ℂ, AnalyticAt ℂ L q₀ ∧ deriv L q₀ ≠ 0 ∧
      ∀ᶠ q in 𝓝 q₀, exp (-(2 * π * L q)) = η q := by
  have hπ : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h1 : η q₀ / η q₀ ∈ slitPlane := by simp [hη0]
  have h2 : HasDerivAt (fun q => -(log (η q / η q₀) + log (η q₀)) / (2 * π))
      (-(deriv η q₀ / η q₀ / (η q₀ / η q₀)) / (2 * π)) q₀ :=
    ((((hη.differentiableAt.hasDerivAt).div_const _).clog h1).add_const _).neg.div_const _
  refine ⟨fun q => -(log (η q / η q₀) + log (η q₀)) / (2 * π), (((hη.div analyticAt_const hη0).clog
    h1).add analyticAt_const).neg.div analyticAt_const hπ, ?_, ?_⟩
  · exact h2.deriv ▸ by simp [hη0, hη1, Real.pi_ne_zero]
  · filter_upwards [hη.continuousAt.eventually_ne hη0] with q hq
    simp [mul_div_cancel₀ _ hπ, exp_add, exp_log, hη0, hq]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

variable {P : PathSequence o} {D : ℝ}

/-- The order of the limit in the coordinates outside the plug. -/
private theorem exists_eq_analyticOrderAt {F : PlugField o ι a b c thin T L} {N' : ℂ → ℂ → ℕ∞}
    (hN' : ∀ q : ℂ × ℂ, ‖q.2‖ < F.short.radius → P.TendstoAt F.tubeMap N' q)
    {η : ℂ → ℂ} {k₀ : ℂ} {δ : ℝ} (hk₀ : k₀ ≠ 0)
    (hF : ∀ σ Z q : ℂ, σ.im ∈ Ioo (1 / 2) (T + 1 / 2) → q ≠ 0 → ‖q‖ < δ →
      exp (-(2 * π * Z)) = exp (-(2 * π * σ)) * η q →
        ‖k₀ * exp (2 * π * (σ - Z) / T)‖ < F.short.radius / 2 ∧
        F.backMap (2 + I * σ, q⁻¹) = F.tubeMap (I * Z, k₀ * exp (2 * π * (σ - Z) / T)))
    {σ₀ q₀ : ℂ} (hσ₀ : σ₀.im ∈ Ioo (1 / 2) (T + 1 / 2)) (hq₀ : q₀ ≠ 0) (hq₀δ : ‖q₀‖ < δ)
    {L : ℂ → ℂ} (hL : AnalyticAt ℂ L q₀) (hL1 : deriv L q₀ ≠ 0)
    (hLη : ∀ᶠ q in 𝓝 q₀, exp (-(2 * π * L q)) = η q) {N : ℂ → ℂ → ℕ∞}
    (hN : P.TendstoAt F.backMap N (2 + I * σ₀, q₀⁻¹)) :
    let θ (q : ℂ) : ℂ × ℂ := (I * (σ₀ + L q), k₀ * exp (-(2 * π / T) * L q))
    ∃ f : ℂ × ℂ → ℂ, AnalyticAt ℂ f (θ q₀) ∧
      (∀ᶠ x in 𝓝 (θ q₀), N' x.1 x.2 = analyticOrderAt (fun w => f (x.1, w)) x.2) ∧
      N (2 + I * σ₀) q₀⁻¹ = analyticOrderAt (fun q => f (θ q)) q₀ := by
  intro θ
  let Θ (x : ℂ × ℂ) : ℂ × ℂ := (x.1 - 2 + I * L x.2⁻¹, k₀ * exp (-(2 * π / T) * L x.2⁻¹))
  have hΘθ (q : ℂ) : Θ (2 + I * σ₀, q⁻¹) = θ q := by
    simp only [Θ, θ, inv_inv]
    congr 1
    ring
  have hT : T ≠ 0 := by linarith [hσ₀.1.trans hσ₀.2]
  have hLi : AnalyticAt ℂ (fun x : ℂ × ℂ => L x.2⁻¹) (2 + I * σ₀, q₀⁻¹) :=
    (hL.fun_comp_of_eq (analyticAt_snd.inv (inv_ne_zero hq₀)) (inv_inv q₀))
  have hΘ : AnalyticAt ℂ Θ (2 + I * σ₀, q₀⁻¹) :=
    ((analyticAt_fst.sub analyticAt_const).add (analyticAt_const.mul hLi)).prod
      (analyticAt_const.mul (analyticAt_const.mul hLi).cexp)
  have hi : Function.Injective (fderiv ℂ Θ (2 + I * σ₀, q₀⁻¹)) := by
    have h1 : HasDerivAt (fun w => L w⁻¹) (deriv L q₀ * -((q₀⁻¹) ^ 2)⁻¹) q₀⁻¹ :=
      HasDerivAt.comp_of_eq (h₂ := L) q₀⁻¹ hL.differentiableAt.hasDerivAt
        (hasDerivAt_inv (inv_ne_zero hq₀)) (inv_inv q₀).symm
    have h2 : deriv L q₀ * -((q₀⁻¹) ^ 2)⁻¹ ≠ 0 := by simp [hL1, hq₀]
    set m := deriv L q₀ * -((q₀⁻¹) ^ 2)⁻¹
    have h3 : HasFDerivAt (fun x : ℂ × ℂ => L x.2⁻¹) (m • .snd ℂ ℂ ℂ) (2 + I * σ₀, q₀⁻¹) :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun w => L w⁻¹) _ h1 hasFDerivAt_snd
    have h4 : HasFDerivAt Θ _ (2 + I * σ₀, q₀⁻¹) :=
      ((hasFDerivAt_fst.sub_const 2).add (h3.const_mul I)).prodMk
        ((h3.const_mul (-(2 * π / T) : ℂ)).cexp.const_mul k₀)
    rw [h4.fderiv, injective_iff_map_eq_zero]
    rintro ⟨v, v'⟩ hv
    obtain ⟨h5, h6⟩ : v + I * (m * v') = 0 ∧ (k₀ = 0 ∨ T = 0 ∨ m = 0 ∨ v' = 0) := by
      simpa using hv
    obtain rfl : v' = 0 := by tauto
    simpa using h5
  have he : F.backMap =ᶠ[𝓝 (2 + I * σ₀, q₀⁻¹)] F.tubeMap ∘ Θ := by
    have h1 : Tendsto (fun x : ℂ × ℂ => x.2⁻¹) (𝓝 (2 + I * σ₀, q₀⁻¹)) (𝓝 q₀) :=
      ((continuousAt_snd (p := (2 + I * σ₀, q₀⁻¹))).inv₀ (inv_ne_zero hq₀)).trans_eq
        (congrArg 𝓝 (inv_inv q₀))
    have h2 : Tendsto (fun x : ℂ × ℂ => -I * (x.1 - 2)) (𝓝 (2 + I * σ₀, q₀⁻¹)) (𝓝 σ₀) := by
      have h2 : Continuous fun x : ℂ × ℂ => -I * (x.1 - 2) := by fun_prop
      refine h2.tendsto' _ _ ?_
      linear_combination -σ₀ * I_mul_I
    filter_upwards [h1.eventually (hLη.and ((continuous_norm.continuousAt.eventually_lt_const
      hq₀δ).and (eventually_ne_nhds hq₀))), h2.eventually
        (continuous_im.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hσ₀))] with x hx hx'
    have h3 := (hF (-I * (x.1 - 2)) (-I * (x.1 - 2) + L x.2⁻¹) x.2⁻¹ hx' hx.2.2 hx.2.1 (by
      rw [← hx.1, ← exp_add]
      ring_nf)).2
    have h4 : 2 + I * (-I * (x.1 - 2)) = x.1 := by linear_combination (2 - x.1) * I_mul_I
    have h5 : I * (-I * (x.1 - 2) + L x.2⁻¹) = x.1 - 2 + I * L x.2⁻¹ := by
      linear_combination (2 - x.1) * I_mul_I
    have h6 : 2 * π * (-I * (x.1 - 2) - (-I * (x.1 - 2) + L x.2⁻¹)) / T =
        -(2 * π / T) * L x.2⁻¹ := by ring
    rwa [h4, h5, h6, inv_inv] at h3
  have hw : ‖(θ q₀).2‖ < F.short.radius := by
    have h1 := (hF σ₀ (σ₀ + L q₀) q₀ hσ₀ hq₀ hq₀δ (by
      rw [← hLη.self_of_nhds, ← exp_add]
      ring_nf)).1
    rw [show 2 * π * (σ₀ - (σ₀ + L q₀)) / T = -(2 * π / T) * L q₀ by ring] at h1
    exact h1.trans (half_lt_self F.short.radius_pos)
  obtain ⟨f, hf, -, h1, h2⟩ := hN.exists_eventually_eq_comp (hN' (Θ (2 + I * σ₀, q₀⁻¹))
    (by rwa [hΘθ])) hΘ hi he
  rw [hΘθ] at hf h1
  refine ⟨f, hf, h1, h2.self_of_nhds.trans ?_⟩
  have h3 := analyticOrderAt_comp_of_deriv_ne_zero (f := fun w => f (Θ (2 + I * σ₀, w)))
    (analyticAt_inv hq₀) (by simpa using hq₀)
  exact h3.symm.trans (by simp only [Function.comp_def, hΘθ])

/-- **The zeros near the short orbit** are those of a polynomial in the exponential of the complex
time. -/
theorem exists_polynomial_of_tendstoAt [T2Space M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] (F : PlugField o ι a b c thin T L) {η : ℂ → ℂ} {k₀ : ℂ} {δ : ℝ} (hk₀ : k₀ ≠ 0)
    (hδ : δ < 1) (hη : AnalyticOnNhd ℂ η (ball 0 δ)) (hη0 : η 0 = 0) (hη1 : deriv η 0 ≠ 0)
    (hF : ∀ σ Z q : ℂ, σ.im ∈ Ioo (1 / 2) (T + 1 / 2) → q ≠ 0 → ‖q‖ < δ →
      exp (-(2 * π * Z)) = exp (-(2 * π * σ)) * η q →
        ‖k₀ * exp (2 * π * (σ - Z) / T)‖ < F.short.radius / 2 ∧
        F.backMap (2 + I * σ, q⁻¹) = F.tubeMap (I * Z, k₀ * exp (2 * π * (σ - Z) / T)))
    {k : ℕ} (hk : k < T) {N N' : ℂ → ℂ → ℕ∞}
    (hN : ∀ q : ℂ × ℂ, (q.2, 2 - q.1.re) ∈ F.back.source → P.TendstoAt F.backMap N q)
    (hN' : ∀ q : ℂ × ℂ, ‖q.2‖ < F.short.radius → P.TendstoAt F.tubeMap N' q)
    (hD : ∀ x ∈ F.short.image F.short.radius, P.IsSteadyAt D x)
    (h1 : ∀ s₁, ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 s₁, ∀ t w, F.short.radius / 4 ≤ ‖w‖ →
      ‖w‖ ≤ F.short.radius / 2 → (s, F.short (t, w)) ∉ P.smallSet n)
    (h2 : ∀ s₁, ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 s₁, ∫ w in ball 0 1, discDensity (P.form n)
      (fun w => (s, F.short (0, F.short.radius / 2 * w))) w = k) :
    ∃ h : ℂ → Polynomial ℂ, (∀ X ∈ ball 0 1, (h X).Monic ∧ (h X).natDegree = k) ∧
      (∀ j, AnalyticOnNhd ℂ (fun X => (h X).coeff j) (ball 0 1)) ∧
      (∀ σ q : ℂ, σ.im ∈ Ioo (1 / 2) (T + 1 / 2) → q ≠ 0 → ‖q‖ < δ →
        ‖exp (-(2 * π * σ)) * η q‖ < 1 → N (2 + I * σ) q⁻¹ =
          analyticOrderAt (fun q => (h (exp (-(2 * π * σ)) * η q)).eval (exp (2 * π * σ / T))) q) ∧
      ∀ Z w : ℂ, 0 < Z.re → ‖w‖ < F.short.radius / 2 → N' (I * Z) w =
        analyticOrderAt (fun w => (h (exp (-(2 * π * Z)))).eval (exp (2 * π * Z / T) * w / k₀)) w :=
    by
  have hπ : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  obtain ⟨h, hh, hhc, hhN⟩ := exists_polynomial_of_tendstoAt_tubeMap hN' hD h1 h2 hk hk₀
  refine ⟨h, hh, hhc, fun σ₀ q₀ hσ₀ hq₀ hq₀δ hX => ?_, hhN⟩
  have hsource (q : ℂ) (hq : q ≠ 0) (hqδ : ‖q‖ < δ) : (q⁻¹, σ₀.im) ∈ F.back.source := by
    rw [F.back_source]
    exact ⟨hσ₀, fun _ => by
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.2 hq)).2 (hqδ.trans hδ)⟩
  have hinj (q) (hq : q ∈ ball 0 δ) (q') (hq' : q' ∈ ball 0 δ) (h3 : η q = η q') (h4 : η q ≠ 0) :
      q = q' := by
    have hq0 : q ≠ 0 := fun h => h4 (h ▸ hη0)
    have hq0' : q' ≠ 0 := fun h => h4 (h3.trans (h ▸ hη0))
    have h5 : exp (-(2 * π * -(log (exp (-(2 * π * σ₀)) * η q) / (2 * π)))) =
        exp (-(2 * π * σ₀)) * η q := by
      rw [← mul_neg, neg_neg, mul_div_cancel₀ _ hπ, exp_log (mul_ne_zero (exp_ne_zero _) h4)]
    have h6 := (hF σ₀ _ q hσ₀ hq0 (mem_ball_zero_iff.1 hq) h5).2.trans
      (hF σ₀ _ q' hσ₀ hq0' (mem_ball_zero_iff.1 hq') (h5.trans (by rw [h3]))).2.symm
    have h7 := F.back.injOn (by simpa using hsource q hq0 (mem_ball_zero_iff.1 hq))
      (by simpa using hsource q' hq0' (mem_ball_zero_iff.1 hq')) (congrArg Prod.snd h6)
    exact inv_injective (congrArg Prod.fst h7)
  obtain ⟨h3, h4⟩ := ne_zero_and_deriv_ne_zero hη hη0 hη1 hinj (mem_ball_zero_iff.2 hq₀δ) hq₀
  obtain ⟨L, hL, hL1, hLη⟩ := exists_analyticAt_exp_eq (hη q₀ (mem_ball_zero_iff.2 hq₀δ)) h3 h4
  obtain ⟨f, hf, hfN, hfo⟩ := exists_eq_analyticOrderAt hN' hk₀ hF hσ₀ hq₀ hq₀δ hL hL1 hLη
    (hN (2 + I * σ₀, q₀⁻¹) (by simpa using hsource q₀ hq₀ hq₀δ))
  set θ : ℂ → ℂ × ℂ := fun q => (I * (σ₀ + L q), k₀ * exp (-(2 * π / T) * L q))
  have hθ : AnalyticAt ℂ θ q₀ := (analyticAt_const.mul (analyticAt_const.add hL)).prod
    (analyticAt_const.mul (analyticAt_const.mul hL).cexp)
  have hexp : ∀ᶠ q in 𝓝 q₀, exp (-(2 * π * (σ₀ + L q))) = exp (-(2 * π * σ₀)) * η q :=
    hLη.mono fun q hq => by
      rw [← hq, ← exp_add]
      ring_nf
  have hI (ζ : ℂ) : -I * (I * ζ) = ζ := by linear_combination -ζ * I_mul_I
  let X (x : ℂ × ℂ) : ℂ := exp (-(2 * π * (-I * x.1)))
  let Y (x : ℂ × ℂ) : ℂ := exp (2 * π * (-I * x.1) / T) * x.2 / k₀
  have hX0 : X (θ q₀) ∈ ball 0 1 := by
    rw [mem_ball_zero_iff]
    simpa only [X, θ, hI, hexp.self_of_nhds] using hX
  have hZ : AnalyticAt ℂ (fun x : ℂ × ℂ => 2 * π * (-I * x.1)) (θ q₀) :=
    analyticAt_const.mul (analyticAt_const.mul analyticAt_fst)
  have hXa : AnalyticAt ℂ X (θ q₀) := hZ.neg.cexp
  have hYa : AnalyticAt ℂ Y (θ q₀) := (hZ.div_const.cexp.mul analyticAt_snd).div_const
  have hX1 := hXa.continuousAt.eventually_mem (isOpen_ball.mem_nhds hX0)
  have hg : AnalyticAt ℂ (fun x => (h (X x)).eval (Y x)) (θ q₀) := by
    refine AnalyticAt.congr (f := fun x => ∑ i ∈ Finset.range (k + 1), (h (X x)).coeff i * Y x ^ i)
      (Finset.analyticAt_fun_sum _ fun i _ => ((hhc i _ hX0).comp hXa).mul (hYa.pow i))
      (hX1.mono fun x hx => ?_)
    exact (Polynomial.eval_eq_sum_range' ((hh _ hx).2 ▸ Nat.lt_succ_self _) _).symm
  have hw : ‖(θ q₀).2‖ < F.short.radius / 2 := by
    have h5 := (hF σ₀ (σ₀ + L q₀) q₀ hσ₀ hq₀ hq₀δ hexp.self_of_nhds).1
    rwa [show 2 * π * (σ₀ - (σ₀ + L q₀)) / T = -(2 * π / T) * L q₀ by ring] at h5
  obtain ⟨u, hu, hu0, hfu⟩ := exists_eventuallyEq_mul_of_analyticOrderAt_eq hf hg
    (fun h5 => by
      have h6 := (analyticOrderAt_comp_of_deriv_ne_zero (f := fun y => (h (X (θ q₀))).eval y)
        (g := fun w => Y ((θ q₀).1, w)) (z₀ := (θ q₀).2) (by fun_prop) (by simp [Y, hk₀])).trans
          (analyticOrderAt_eval (hh _ hX0).1.ne_zero _)
      exact ENat.top_ne_natCast _
        ((analyticOrderAt_eq_top.2 (h5.mono fun w => not_not.1)).symm.trans h6))
    (by
      filter_upwards [hfN, hX1, continuous_snd.norm.continuousAt.eventually_lt_const hw] with x h5
        h6 h7
      have h8 : 0 < (-I * x.1).re := by
        rw [mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff, neg_re, neg_lt_zero, ← ofReal_ofNat,
          ← ofReal_mul, re_ofReal_mul] at h6
        exact pos_of_mul_pos_right h6 Real.two_pi_pos.le
      have h9 := hhN (-I * x.1) x.2 h8 h7
      rw [show I * (-I * x.1) = x.1 by linear_combination -x.1 * I_mul_I] at h9
      exact h5.symm.trans h9)
  have h5 := (analyticOrderAt_congr (hfu.comp_tendsto hθ.continuousAt)).trans
    (analyticOrderAt_mul (hu.fun_comp hθ) (hg.fun_comp hθ))
  rw [(hu.fun_comp hθ).analyticOrderAt_eq_zero.2 hu0, zero_add] at h5
  refine hfo.trans (h5.trans (analyticOrderAt_congr (hexp.mono fun q hq => ?_)))
  have h6 : X (θ q) = exp (-(2 * π * σ₀)) * η q := by simp only [X, θ, hI, hq]
  have h7 : Y (θ q) = exp (2 * π * σ₀ / T) := by
    simp only [Y, θ, hI]
    rw [mul_left_comm, mul_div_cancel_left₀ _ hk₀, ← exp_add]
    ring_nf
  simp only [h6, h7]

end SeibergWitten.HeegaardPlug
