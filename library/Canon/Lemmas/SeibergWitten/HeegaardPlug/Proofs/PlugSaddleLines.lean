/-
The lines through a plug of exact fields that are different near the zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DisjointBalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SaddlePlanes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SaddleLimits

/-!
# Lines from saddle to saddle

We change the field of a Heegaard plug near its zeros, so that the time of the plug still grows. The
lines that stay in the plug are those of the points in which a lower and an upper curve meet, as
before. The integral of the one-form over such a line changes little.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_forall_mem_range`: the lines that stay in the plug.
-/

open Complex Filter HeegaardFloer Manifold MeasureTheory Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A function that grows where it has the value `l` does not return to smaller values. -/
private theorem le_of_le {θ θ' : ℝ → ℝ} (hθ : ∀ t, HasDerivAt θ (θ' t) t) {l : ℝ}
    (h : ∀ t, θ t = l → 0 < θ' t) {s t : ℝ} (hst : s ≤ t) (hs : l ≤ θ s) : l ≤ θ t :=
  image_le_of_deriv_right_lt_deriv_boundary (f := fun _ => l) (f' := fun _ => 0) continuousOn_const
    (fun _ _ => hasDerivWithinAt_const _ _ _) hs hθ (fun x _ hx => h x hx.symm) ⟨hst, le_rfl⟩

/-- A function that grows where its values lie in an interval passes this interval once. -/
private theorem passes_once {θ θ' : ℝ → ℝ} (hθ : ∀ t, HasDerivAt θ (θ' t) t) {A B t₁ t₂ : ℝ}
    (h : ∀ t, θ t ∈ Ioo A B → 0 < θ' t) (h1 : A < θ t₁) (h12 : θ t₁ < θ t₂) (h2 : θ t₂ < B) :
    t₁ < t₂ ∧ (∀ t ∈ Icc t₁ t₂, θ t ∈ Icc (θ t₁) (θ t₂)) ∧
      ∀ t, θ t ∈ Ioo (θ t₁) (θ t₂) → t ∈ Icc t₁ t₂ := by
  have h3 {l : ℝ} (hl : l ∈ Ioo A B) {s t : ℝ} (hst : s ≤ t) (hs : l ≤ θ s) : l ≤ θ t :=
    le_of_le hθ (fun t ht => h t (ht ▸ hl)) hst hs
  refine ⟨not_le.1 fun h4 => (h3 ⟨h1.trans h12, h2⟩ h4 le_rfl).not_gt h12, fun t ht =>
    ⟨h3 ⟨h1, h12.trans h2⟩ ht.1 le_rfl, not_lt.1 fun h4 => ?_⟩, fun t ht =>
    ⟨not_lt.1 fun h4 => (h3 ⟨h1.trans ht.1, ht.2.trans h2⟩ h4.le le_rfl).not_gt ht.1,
      not_lt.1 fun h4 => (h3 ⟨h1.trans h12, h2⟩ h4.le le_rfl).not_gt ht.2⟩⟩
  obtain ⟨l, hl, hl'⟩ := exists_between (lt_min h4 h2)
  exact (h3 ⟨h1.trans (h12.trans hl), hl'.trans_le (min_le_right _ _)⟩ ht.2
    (hl'.trans_le (min_le_left _ _)).le).not_gt hl

/-- The integral of a nonnegative function that is nearly the sum of `e` and a derivative. -/
private theorem abs_integral_sub_le {d e U U' V V' : ℝ → ℝ} {μ l : ℝ} (hd : Continuous d)
    (hd0 : ∀ t, 0 ≤ d t) (he : Continuous e) (hU : ∀ t, HasDerivAt U (U' t) t)
    (hU' : Continuous U') (hV : ∀ t, HasDerivAt V (V' t) t) (hV' : Continuous V')
    (h : ∀ t, |d t - e t - U' t| ≤ μ * V' t)
    (hel : Tendsto (fun t => ∫ x in (-t)..t, e x) atTop (𝓝 l))
    (hUl : Tendsto (fun t => U t - U (-t)) atTop (𝓝 0))
    (hVl : Tendsto (fun t => V t - V (-t)) atTop (𝓝 1)) : |(∫ t, d t) - l| ≤ μ := by
  have h1 : ∀ᶠ t in atTop, |(∫ x in (-t)..t, d x) - (∫ x in (-t)..t, e x) - (U t - U (-t))| ≤
      μ * (V t - V (-t)) := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h1 : Continuous fun t => d t - e t := hd.sub he
    have h2 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun x => d x - e x - U' x) (g := fun x => μ * V' x) (show -t ≤ t by linarith)
      (.of_forall fun x _ => h x)
      ((continuous_const.mul hV').intervalIntegrable _ _)
    rwa [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hV x)
        (hV'.intervalIntegrable _ _),
      intervalIntegral.integral_sub (h1.intervalIntegrable _ _)
        (hU'.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hd.intervalIntegrable _ _) (he.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hU x)
        (hU'.intervalIntegrable _ _)] at h2
  have h2 : Tendsto (fun t => (∫ x in (-t)..t, e x) + (U t - U (-t)) + μ * (V t - V (-t))) atTop
      (𝓝 (l + 0 + μ * 1)) := (hel.add hUl).add (hVl.const_mul μ)
  have h3 : Integrable d := by
    refine integrable_of_intervalIntegral_norm_bounded (l + 0 + μ * 1 + 1)
      (fun t => (hd.integrableOn_Icc (a := -t) (b := t)).mono_set Ioc_subset_Icc_self)
      tendsto_neg_atTop_atBot tendsto_id ?_
    filter_upwards [h1, h2.eventually_le_const (lt_add_one _)] with t ht ht'
    simp only [Real.norm_of_nonneg (hd0 _)]
    linarith [(abs_le.1 ht).2]
  have h4 := intervalIntegral_tendsto_integral h3 tendsto_neg_atTop_atBot tendsto_id
  have h5 := le_of_tendsto_of_tendsto ((h4.sub hel).sub hUl).abs (hVl.const_mul μ) h1
  rwa [sub_zero, mul_one] at h5

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- Off the small balls the time grows along the line, which has the direction of the field. -/
private theorem timeSpeed_pos [T2Space M] {F : PlugField o ι a b c thin T L} {G : ExactField o}
    {u v : M → ℝ} {r μ : ℝ} (h : F.HasSaddles (Sum.elim F.lower F.upper) G u v r μ)
    (hF : F.HasTime) (hr : r ∈ Ioo 0 (1 / 2)) {x : M}
    (hx : ∀ j, ∀ p ∈ closedBall 0 r, Sum.elim F.lower F.upper j p ≠ x) (hW : F.winding x ≠ 0) :
    0 < F.timeSpeed G x ∧ ∃ k : ℝ, G.vector (G.field x) x = k • F.vector (F.field x) x := by
  obtain ⟨k, hk, h1⟩ := ExactField.exists_vector_eq_smul_vector (h.extDeriv_eq hr.2.le hx)
  refine ⟨?_, k, h1⟩
  have h2 := hF x (fun h0 => ?_) hW
  · have h3 : F.timeSpeed G x = k * F.timeSpeed F.toExactField x := by
      rw [PlugField.timeSpeed, PlugField.timeSpeed, h1, map_smul]
      set y : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding x (F.vector (F.field x) x)
      change T / (2 * π) * (k • y / F.winding x).im = k * (T / (2 * π) * (y / F.winding x).im)
      rw [real_smul, mul_div_assoc, im_ofReal_mul]
      ring
    exact h3 ▸ mul_pos hk h2
  · obtain ⟨i, rfl | rfl⟩ := F.eq_of_field_eq_zero x h0
    exacts [hx (.inl i) 0 (mem_closedBall_self hr.1.le) rfl,
      hx (.inr i) 0 (mem_closedBall_self hr.1.le) rfl]

/-- The integral of the one-form over a line from zero to zero. -/
private theorem tendsto_integral_form {F : PlugField o ι a b c thin T L} {G : ExactField o}
    {γ : ℝ → M} (hγ : G.IsTrajectory γ) {θ : ℝ → ℝ} {t₁ t₂ : ℝ} {p : S} {i j : Fin g}
    (h1 : F.IsEnd G γ (.inl i) t₁ (θ t₁) p) (h2 : F.IsEnd G γ (.inr j) t₂ (θ t₂) p) (ht : t₁ < t₂)
    (hθ : ∀ t ∈ Icc t₁ t₂, DifferentiableAt ℝ θ t ∧ 0 ≤ deriv θ t)
    (hp : ∀ t ∈ Icc t₁ t₂, (p, θ t) ∈ F.page.source ∧ F.page (p, θ t) = γ t) :
    Tendsto (fun t => ∫ x in (-t)..t, F.form (γ x) fun _ => G.vector (G.field (γ x)) (γ x)) atTop
      (𝓝 (F.lineLength p)) := by
  set e : ℝ → ℝ := fun x => F.form (γ x) fun _ => G.vector (G.field (γ x)) (γ x)
  have he : Continuous e := (G.continuous_apply_field F.isSmoothForm).comp hγ.continuous
  have h3 : EqOn e (fun t => (F.lineDensity p ∘ θ) t * deriv θ t) (uIoo t₁ t₂) := fun t ht' => by
    rw [uIoo_of_le ht.le] at ht'
    have h3 := PlugField.form_mfderiv_page (hθ t (Ioo_subset_Icc_self ht')).1
      (hp t (Ioo_subset_Icc_self ht')).1
    have h4 : γ =ᶠ[𝓝 t] fun t => F.page (p, θ t) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht'] with t ht
      exact (hp t (Ioo_subset_Icc_self ht)).2.symm
    have h5 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => F.page (p, θ t)) t := h4.mfderiv_eq
    have h6 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ) = G.vector (G.field (γ t)) (γ t) :=
      (congrArg (fun A => A (1 : ℝ)) (hγ t).mfderiv).trans (one_smul ℝ _)
    refine Eq.trans ?_ (h3.trans (mul_comm _ _))
    refine (congrArg (F.form (γ t)) (funext fun _ => h6.symm)).trans ?_
    exact congrArg₂ (fun (y : M) (A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) =>
      (show EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ from F.form y) fun _ => A 1)
        h4.self_of_nhds h5
  have h0 : uIcc t₁ t₂ = Icc t₁ t₂ := uIcc_of_le ht.le
  have h0' : Ioo (min t₁ t₂) (max t₁ t₂) ⊆ Icc t₁ t₂ := by
    rw [min_eq_left ht.le, max_eq_right ht.le]
    exact Ioo_subset_Icc_self
  have hθc : ContinuousOn θ (uIcc t₁ t₂) :=
    h0 ▸ fun t ht => (hθ t ht).1.continuousAt.continuousWithinAt
  have h4 : IntervalIntegrable (F.lineDensity p) volume (θ t₁) (θ t₂) :=
    (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hθc
      (fun t ht => (hθ t (h0' ht)).1.hasDerivAt) fun t ht => (hθ t (h0' ht)).2).1
        ((he.intervalIntegrable _ _).congr_uIoo h3)
  have h5 : ∫ t in t₁..t₂, e t = F.linePart (θ t₁) (θ t₂) p :=
    (intervalIntegral.integral_congr_uIoo h3).trans
      (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hθc
        (fun t ht => (hθ t (h0' ht)).1.hasDerivAt) fun t ht => (hθ t (h0' ht)).2)
  have e1 := h1.intervalIntegrable
  have e2 := h2.intervalIntegrable
  have e3 := h1.tendsto_integral
  have e4 := h2.tendsto_integral
  norm_num [zeroSign] at e1 e2 e3 e4
  have h6 := intervalIntegral.integral_add_adjacent_intervals e1 h4
  have h7 := intervalIntegral.integral_add_adjacent_intervals
    (show IntervalIntegrable (F.lineDensity p) volume 1 2 from (e1.trans h4).trans e2.symm) e2
  have h8 : F.lineLength p = F.linePart 1 (θ t₁) p + F.linePart (θ t₁) (θ t₂) p -
      F.linePart 2 (θ t₂) p := eq_sub_of_add_eq (h7.trans h6.symm)
  rw [h8, ← h5]
  refine ((e3.add_const _).sub e4).congr fun t => ?_
  have h9 (s t : ℝ) := he.intervalIntegrable (μ := volume) s t
  rw [intervalIntegral.integral_add_adjacent_intervals (h9 _ _) (h9 _ _), sub_eq_iff_eq_add,
    intervalIntegral.integral_add_adjacent_intervals (h9 _ _) (h9 _ _)]

/-- The integral of the one-form over a line from saddle to saddle. -/
private theorem abs_integral_density_sub_le [T2Space M] {F : PlugField o ι a b c thin T L}
    (hF : F.HasTime) {G : ExactField o} {u v : M → ℝ} {r μ : ℝ} (hr : r ∈ Ioo 0 (1 / 2))
    (h : F.HasSaddles (Sum.elim F.lower F.upper) G u v r μ) {γ : ℝ → M} (hγ : G.IsTrajectory γ)
    (hW : ∀ t, F.winding (γ t) ≠ 0) {θ : ℝ → ℝ}
    (hθ : ∀ t, HasDerivAt θ (F.timeSpeed G (γ t)) t) (hθ₁ : Tendsto θ atBot (𝓝 1))
    (hθ₂ : Tendsto θ atTop (𝓝 2)) {i j : Fin g} (hi : Tendsto γ atBot (𝓝 (F.lower i 0)))
    (hj : Tendsto γ atTop (𝓝 (F.upper j 0))) {t₁ t₂ : ℝ} {p : S}
    (h1 : F.IsEnd G γ (.inl i) t₁ (θ t₁) p) (h2 : F.IsEnd G γ (.inr j) t₂ (θ t₂) p) (ht : t₁ < t₂)
    (hb : ∀ t ∈ Icc t₁ t₂, ∀ j, ∀ q ∈ closedBall 0 r, Sum.elim F.lower F.upper j q ≠ γ t)
    (hp : ∀ t ∈ Icc t₁ t₂, (p, θ t) ∈ F.page.source ∧ F.page (p, θ t) = γ t) :
    |(∫ t, G.density (γ t)) - F.lineLength p| ≤ μ := by
  have h3 := tendsto_integral_form hγ h1 h2 ht (fun t ht => ⟨(hθ t).differentiableAt,
    (hθ t).deriv ▸ (timeSpeed_pos h hF hr (hb t ht) (hW t)).1.le⟩) hp
  have h4 {φ : M → ℝ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ)
      (h0 : ∀ j, φ (Sum.elim F.lower F.upper j 0) = 0) :
      Tendsto (fun t => φ (γ t) - φ (γ (-t))) atTop (𝓝 0) := by
    have h5 := ((hφ.continuous.tendsto _).comp hj).sub
      (((hφ.continuous.tendsto _).comp hi).comp tendsto_neg_atTop_atBot)
    have h6 : φ (F.upper j 0) - φ (F.lower i 0) = 0 :=
      (congrArg₂ (· - ·) (h0 (.inr j)) (h0 (.inl i))).trans (sub_zero 0)
    rwa [h6] at h5
  refine abs_integral_sub_le (G.continuous_density.comp hγ.continuous) (fun t => ?_) ?_
    (fun t => hγ.hasDerivAt (h.contMDiff_potential.mdifferentiableAt (by simp)))
    ((G.continuous_mfderiv_vector h.contMDiff_potential).comp hγ.continuous)
    (fun t => (hθ t).add (hγ.hasDerivAt (h.contMDiff_delay.mdifferentiableAt (by simp))))
    ?_ (fun t => ?_) h3 (h4 h.contMDiff_potential fun j => (h.apply_zero j).1) ?_
  · exact h.density_nonneg _
  · exact (G.continuous_apply_field F.isSmoothForm).comp hγ.continuous
  · exact continuous_iff_continuousAt.2 fun t =>
      ((F.continuousAt_timeSpeed G (hW t)).comp hγ.continuous.continuousAt).add
        ((G.continuous_mfderiv_vector h.contMDiff_delay).comp hγ.continuous).continuousAt
  · have h5 (j : Fin g ⊕ Fin g) {t : ℝ} (ht : ∃ q ∈ (Sum.elim F.lower F.upper j).source, q.2 = 0 ∧
        Sum.elim F.lower F.upper j q = γ t) :
        |G.density (γ t) - F.form (γ t) (fun _ => G.vector (G.field (γ t)) (γ t)) -
          G.dirDeriv u (γ t) (G.field (γ t))| ≤
            μ * (F.timeSpeed G (γ t) + G.dirDeriv v (γ t) (G.field (γ t))) := by
      obtain ⟨q, hq, hq0, hqt⟩ := ht
      exact hqt ▸ h.abs_density_sub_le j q hq hq0
    have h0 := mem_closedBall_self (x := (0 : ℂ × ℝ)) hr.1.le
    have hμ : 0 ≤ μ := nonneg_of_mul_nonneg_left
      ((abs_nonneg _).trans (h5 (.inl i) (h1.exists_eq t₁ le_rfl)))
      (h.speed_pos _ (fun l hl => hb t₁ ⟨le_rfl, ht.le⟩ l 0 h0 hl.symm) (hW t₁))
    rcases le_total t t₁ with h6 | h6
    · exact h5 (.inl i) (h1.exists_eq t (by simpa [zeroSign] using h6))
    rcases le_total t₂ t with h7 | h7
    · exact h5 (.inr j) (h2.exists_eq t (by simpa [zeroSign] using h7))
    have h8 := h.form_vector (γ t) (fun l ⟨q, hq, hqt⟩ => hb t ⟨h6, h7⟩ l q hq hqt) (G.field (γ t))
    have h9 : G.density (γ t) - F.form (γ t) (fun _ => G.vector (G.field (γ t)) (γ t)) -
        G.dirDeriv u (γ t) (G.field (γ t)) = 0 := by
      rw [ExactField.density, h8]
      ring
    exact (abs_eq_zero.2 h9).trans_le (mul_nonneg hμ (h.speed_nonneg (hW t)))
  · have h5 := (hθ₂.sub (hθ₁.comp tendsto_neg_atTop_atBot)).add
      (h4 h.contMDiff_delay fun j => (h.apply_zero j).2)
    norm_num at h5
    refine h5.congr fun t => ?_
    simp
    ring

/-- **The lines that stay in the plug** are those of the common points of the curves. -/
theorem PlugField.exists_forall_mem_range [T2Space M] [CompactSpace M] [RiemannSurface S]
    (hD : IsPlugDiagram a b c T) {F : PlugField o ι a b c thin T L} (hF : F.HasTime)
    (hA : F.handles ⊆ interior {x | ‖F.winding x‖ = 1}) : ∃ r > 0, ∀ (G : ExactField o)
      (u v : M → ℝ) (μ : ℝ), F.HasSaddles (Sum.elim F.lower F.upper) G u v r μ → ∀ γ : ℝ → M,
      G.IsTrajectory γ → G.field (γ 0) ≠ 0 → (∀ t, γ t ∉ F.outside) → (∀ t, F.winding (γ t) ≠ 0) →
      ∃ i j, ∃ p ∈ range (a i) ∩ range (b j), F.page (p, 3 / 2) ∈ range γ ∧
        (∀ q ∈ F.page.source, q.2 ∈ Ioo (5 / 4) (7 / 4) → F.page q ∈ range γ → q.1 = p) ∧
        Tendsto γ atBot (𝓝 (F.lower i 0)) ∧ Tendsto γ atTop (𝓝 (F.upper j 0)) ∧
        |(∫ t, G.density (γ t)) - F.lineLength p| ≤ μ := by
  obtain ⟨κ, hκ, r, hr, hrW, H⟩ := F.exists_forall_isEnd hD hF
  refine ⟨r, hr.1, fun G u v μ h γ hγ h0 ho hW => ?_⟩
  obtain ⟨θ, hθ, hθW, hθ₁, hθ₂, i, j, hi, hj⟩ := h.exists_tendsto hD hA hr.2.le hγ h0 ho hW
  have hT : 0 < T := by linarith [hD.lt]
  -- the line is off the small balls at these times
  have h1 (t : ℝ) (ht : θ t ∈ Ioo (1 + κ) (2 - κ)) (l : Fin g ⊕ Fin g) (q : ℂ × ℝ)
      (hq : q ∈ closedBall 0 r) : Sum.elim F.lower F.upper l q ≠ γ t := fun hqt => by
    obtain ⟨s, hs, hsW⟩ := hrW l q hq
    have h2 := (hθW t).2
    rw [← hqt, hsW] at h2
    have hs' := abs_lt.1 hs
    have h3 : zeroSign l = 1 ∨ zeroSign l = -1 := by cases l <;> simp [zeroSign]
    have h4 : s = θ t := eq_of_exp_eq (h := 0) (h' := 0) hT (by
      rw [abs_lt]
      rcases h3 with h3 | h3 <;> rw [h3] at hs' <;> constructor <;>
        linarith [hs'.1, hs'.2, hD.lt, ht.1, ht.2, hκ.2]) (by simpa using h2)
    rcases h3 with h3 | h3 <;> rw [h3] at hs' <;> linarith [hs'.1, hs'.2, ht.1, ht.2]
  have h2 {t : ℝ} {q : S × ℝ} (hq : q ∈ F.page.source) (hqt : F.page q = γ t) : θ t = q.2 := by
    have h3 := F.winding_page _ hq
    rw [hqt, (hθW t).2] at h3
    rw [F.page_source] at hq
    refine eq_of_exp_eq (h := 0) hT ?_ (by simpa using h3)
    rw [abs_lt]
    constructor <;> linarith [hq.2.1.1, hq.2.1.2, (hθW t).1.1, (hθW t).1.2, hD.lt]
  -- the ends
  have h3 : Disjoint (F.lower i).target (F.upper j).target := by
    refine (F.isFlatZero_lower i).disjoint_target (F.isFlatZero_upper j) F.scale_pos one_ne_zero
      fun h3 => ?_
    have h4 := (F.winding_zero hD (.inl i)).symm.trans
      ((congrArg F.winding h3).trans (F.winding_zero hD (.inr j)))
    have h5 := eq_of_exp_eq (h := 0) (h' := 0) (t := (3 - zeroSign (.inl i)) / 2)
      (t' := (3 - zeroSign (.inr j)) / 2) hT (by norm_num [zeroSign]; linarith [hD.lt])
        (by rwa [ofReal_zero, zero_add, zero_add])
    norm_num [zeroSign] at h5
  obtain ⟨t₁, s₁, p₁, e₁, hs₁⟩ := H G u v μ h γ (.inl i) hγ (by simpa [zeroSign] using hi)
    ((hj.eventually ((F.upper j).open_target.mem_nhds ((F.upper j).map_source
      (F.zero_mem_source (.inr j))))).exists.imp fun t ht ht' => disjoint_left.1 h3 ht' ht)
  obtain ⟨t₂, s₂, p₂, e₂, hs₂⟩ := H G u v μ h γ (.inr j) hγ (by simpa [zeroSign] using hj)
    ((hi.eventually ((F.lower i).open_target.mem_nhds ((F.lower i).map_source
      (F.zero_mem_source (.inl i))))).exists.imp fun t ht ht' => disjoint_left.1 h3 ht ht')
  obtain rfl : θ t₁ = s₁ := h2 e₁.mem_source e₁.apply_eq.symm
  obtain rfl : θ t₂ = s₂ := h2 e₂.mem_source e₂.apply_eq.symm
  norm_num [zeroSign] at hs₁ hs₂
  obtain ⟨h4, h5, h6⟩ := passes_once hθ (A := 1 + κ) (B := 2 - κ) (t₁ := t₁) (t₂ := t₂)
    (fun t ht => (timeSpeed_pos h hF hr (h1 t ht) (hW t)).1) (by linarith [hs₁.1])
    (by linarith [hs₁.2, hs₂.2]) (by linarith [hs₂.1])
  have h7 (t : ℝ) (ht : t ∈ Icc t₁ t₂) : θ t ∈ Ioo (1 + κ) (2 - κ) :=
    ⟨by linarith [(h5 t ht).1, hs₁.1], by linarith [(h5 t ht).2, hs₂.1]⟩
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun t => (hθ t).continuousAt
  -- between the ends it runs along the line of one point
  obtain ⟨p, hp⟩ : ∃ p, ∀ t ∈ Icc t₁ t₂, (p, θ t) ∈ F.page.source ∧ F.page (p, θ t) = γ t := by
    have h8 : IsOpen (θ ⁻¹' Ioo (1 + κ) (2 - κ)) := isOpen_Ioo.preimage hθc
    obtain ⟨α, β', hα, h9⟩ :=
      mem_nhds_iff_exists_Ioo_subset.1 (h8.mem_nhds (h7 t₁ ⟨le_rfl, h4.le⟩))
    obtain ⟨α', β, hβ, h10⟩ :=
      mem_nhds_iff_exists_Ioo_subset.1 (h8.mem_nhds (h7 t₂ ⟨h4.le, le_rfl⟩))
    obtain ⟨p, hp⟩ := F.exists_forall_page_eq hD.lt hγ (κ := 0) (θ := θ) (α := α) (β := β)
      fun t ht => by
        have h11 : θ t ∈ Ioo (1 + κ) (2 - κ) := by
          rcases le_total t t₁ with h11 | h11
          · exact h9 ⟨ht.1, h11.trans_lt hα.2⟩
          rcases le_total t₂ t with h12 | h12
          · exact h10 ⟨hβ.1.trans_le h12, ht.2⟩
          · exact h7 t ⟨h11, h12⟩
        exact ⟨⟨by linarith [h11.1, hκ.1], by linarith [h11.2, hκ.1]⟩, by simpa using (hθW t).2,
          (timeSpeed_pos h hF hr (h1 t h11) (hW t)).2⟩
    exact ⟨p, fun t ht => hp t ⟨hα.1.trans_le ht.1, ht.2.trans_lt hβ.2⟩⟩
  have h8 {t : ℝ} {q : S × ℝ} (ht : t ∈ Icc t₁ t₂) (hq : q ∈ F.page.source)
      (hqt : F.page q = γ t) : q.1 = p :=
    congrArg Prod.fst (F.page.injOn hq (hp t ht).1 (hqt.trans (hp t ht).2.symm))
  obtain rfl : p₁ = p := h8 ⟨le_rfl, h4.le⟩ e₁.mem_source e₁.apply_eq.symm
  obtain rfl : p₂ = p₁ := h8 ⟨h4.le, le_rfl⟩ e₂.mem_source e₂.apply_eq.symm
  refine ⟨i, j, p₂, ⟨e₁.mem_range, e₂.mem_range⟩, ?_, fun q hq hq2 ⟨t, ht⟩ => ?_, hi, hj,
    abs_integral_density_sub_le hF hr h hγ hW hθ hθ₁ hθ₂ hi hj e₁ e₂ h4
      (fun t ht => h1 t (h7 t ht)) hp⟩
  · obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc h4.le hθc.continuousOn
      (show (3 / 2 : ℝ) ∈ Icc (θ t₁) (θ t₂) from ⟨by linarith [hs₁.2], by linarith [hs₂.2]⟩)
    exact ⟨t, ht' ▸ (hp t ht).2.symm⟩
  · have h9 := h2 hq ht.symm
    exact h8 (h6 t ⟨by linarith [hs₁.2, hq2.1], by linarith [hs₂.2, hq2.2]⟩) hq ht.symm

end SeibergWitten.HeegaardPlug
