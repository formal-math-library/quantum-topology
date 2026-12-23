import Canon.Other.Proofs.Lemmas.Analysis.SeamBand
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Radial tails of plane curves

A curve that enters a ball about the origin with decreasing norm is continued to the origin by a
curve that, near the origin, runs straight along one radius. All curves treated with the same two
radii are turned by the same change of radius, so curves that had no common point keep none.

## Main declarations

* `Canon.radialClamp`: the change of radius.
* `Canon.RadialTail`, `Canon.exists_radialTail`: the continued curve and its properties.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Canon

/-- A smooth change of radius that is constant below `r₀` and the identity above `r₁`. -/
def radialClamp (r₀ r₁ ρ : ℝ) : ℝ := r₀ + Real.smoothTransition ((ρ - r₀) / (r₁ - r₀)) * (ρ - r₀)

lemma contDiff_radialClamp (r₀ r₁ : ℝ) : ContDiff ℝ ∞ (radialClamp r₀ r₁) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul (contDiff_id.sub contDiff_const))

lemma radialClamp_of_le {r₀ r₁ ρ : ℝ} (h : r₀ < r₁) (hρ : ρ ≤ r₀) : radialClamp r₀ r₁ ρ = r₀ := by
  rw [radialClamp, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hρ) (sub_nonneg.2 h.le)), zero_mul, add_zero]

lemma radialClamp_of_ge {r₀ r₁ ρ : ℝ} (h : r₀ < r₁) (hρ : r₁ ≤ ρ) : radialClamp r₀ r₁ ρ = ρ := by
  rw [radialClamp, Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.2 h)).2 (sub_le_sub_right hρ _)), one_mul, add_sub_cancel]

lemma radialClamp_mem {r₀ r₁ ρ : ℝ} (h : r₀ < r₁) :
    radialClamp r₀ r₁ ρ ∈ Icc r₀ (max r₀ ρ) := by
  rcases le_total ρ r₀ with hρ | hρ
  · simp [radialClamp_of_le h hρ, hρ]
  · rw [max_eq_right hρ]
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 hρ))
    · have := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one ((ρ - r₀) / (r₁ - r₀)))
        (sub_nonneg.2 hρ)
      rw [radialClamp]
      linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A continuation `γ` of the curve `w` on `(α, β)`: it is `w` up to after the time `T` of the
radius `r₂`, from there its norm decreases to zero at the time `1`, each point lies on the ray
through the point of `w` at the changed radius, and at the origin the velocity is radial. -/
structure RadialTail (w : ℝ → E) (α β r₀ r₁ r₂ T : ℝ) (γ : ℝ → E) : Prop where
  mem : T ∈ Ioo α β
  norm_apply : ‖w T‖ = r₂
  eqOn : ∃ T' > T, EqOn γ w (Ioo α T')
  contDiffOn : ContDiffOn ℝ ∞ γ (Ioi α)
  apply_one : γ 1 = 0
  deriv_ne_zero : ∀ t ∈ Ioc α 1, deriv γ t ≠ 0
  strictAntiOn : StrictAntiOn (fun t => ‖γ t‖) (Icc T 1)
  exists_radius : ∀ t ∈ Ico T 1, ∃ τ ∈ Ioo α β, ‖w τ‖ = radialClamp r₀ r₁ ‖γ t‖ ∧
    γ t = (‖γ t‖ / radialClamp r₀ r₁ ‖γ t‖) • w τ
  exists_radial : ∃ c > (0 : ℝ), ∃ τ ∈ Ioo α β, ‖w τ‖ = r₀ ∧ HasDerivAt γ ((-c) • w τ) 1

/-- A curve whose norm decreases with non-zero derivative through the radii `r₀ < r₁ < r₂` has a
radial tail. -/
theorem exists_radialTail {w : ℝ → E} {α β r₀ r₁ r₂ : ℝ} (hw : ContDiffOn ℝ ∞ w (Ioo α β))
    (hβ : β ≤ 1) (hd : ∀ t ∈ Ioo α β, deriv (fun t => ‖w t‖) t < 0)
    (h₀ : 0 < r₀) (h₀₁ : r₀ < r₁) (h₁₂ : r₁ < r₂) (hr₀ : r₀ ∈ (fun t => ‖w t‖) '' Ioo α β)
    (hr₂ : r₂ ∈ (fun t => ‖w t‖) '' Ioo α β) :
    ∃ T γ, RadialTail w α β r₀ r₁ r₂ T γ := by
  set J : Set ℝ := Ioo α β with hJ
  set ρ : ℝ → ℝ := fun t => ‖w t‖ with hρdef
  have hcont : ContinuousOn ρ J := hw.continuousOn.norm
  have hanti : StrictAntiOn ρ J := strictAntiOn_of_deriv_neg (convex_Ioo α β) hcont
    (by rw [interior_Ioo]; exact hd)
  have hinj : InjOn ρ J := hanti.injOn
  have hne : ∀ t ∈ J, w t ≠ 0 := fun t ht h0 => by
    have hev : ∀ᶠ s in 𝓝 t, ρ t ≤ ρ s := Eventually.of_forall fun s => by simp [ρ, h0]
    exact (hd t ht).ne (IsLocalMin.deriv_eq_zero hev)
  have hρs : ∀ t ∈ J, ContDiffAt ℝ ∞ ρ t := fun t ht =>
    (hw.contDiffAt (isOpen_Ioo.mem_nhds ht)).norm ℝ (hne t ht)
  have himg : (ρ '' J).OrdConnected := (isPreconnected_Ioo.image ρ hcont).ordConnected
  set τ : ℝ → ℝ := invFunOn ρ J with hτdef
  have hτ : ∀ x ∈ ρ '' J, τ x ∈ J ∧ ρ (τ x) = x := fun x hx =>
    ⟨invFunOn_mem hx, invFunOn_eq hx⟩
  have hτρ : ∀ t ∈ J, τ (ρ t) = t := fun t ht =>
    hinj (hτ _ (mem_image_of_mem ρ ht)).1 ht (hτ _ (mem_image_of_mem ρ ht)).2
  have hτs : ∀ x ∈ ρ '' J, ContDiffAt ℝ ∞ τ x := by
    rintro _ ⟨t, ht, rfl⟩
    refine (contDiffAt_invFunOn isOpen_Ioo (fun s hs => (hρs s hs).contDiffWithinAt) hinj ht
      ?_).1
    have := ((hρs t ht).differentiableAt (by simp)).hasDerivAt.hasFDerivAt.fderiv
    rw [this]
    simp [ContinuousLinearMap.det, LinearMap.det_ring, (hd t ht).ne]
  have hr₁ : r₁ ∈ ρ '' J := himg.out hr₀ hr₂ ⟨h₀₁.le, h₁₂.le⟩
  -- the times
  set T := τ r₂ with hT
  set T₂ := τ r₁ with hT₂
  obtain ⟨hTJ, hρT⟩ := hτ _ hr₂
  obtain ⟨hT₂J, hρT₂⟩ := hτ _ hr₁
  rw [← hT] at hTJ hρT
  rw [← hT₂] at hT₂J hρT₂
  have hTT₂ : T < T₂ := (hanti.lt_iff_gt hT₂J hTJ).1 (by rw [hρT, hρT₂]; exact h₁₂)
  set T₁ := (T + T₂) / 2 with hT₁
  have h12 : T < T₁ ∧ T₁ < T₂ := ⟨by rw [hT₁]; linarith, by rw [hT₁]; linarith⟩
  have hT₂1 : T₂ < 1 := hT₂J.2.trans_le hβ
  have hT₁J : T₁ ∈ J := ⟨hTJ.1.trans h12.1, h12.2.trans hT₂J.2⟩
  -- the norm of the tail
  set b : ℝ → ℝ := fun t => 1 - Real.smoothTransition ((t - T₁) / (T₂ - T₁)) with hb
  have hbs : ContDiff ℝ ∞ b := contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))
  have hb1 : ∀ t ≤ T₁, b t = 1 := fun t ht => by
    simp [hb, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_nonneg.2 h12.2.le))]
  have hb0 : ∀ t, T₂ ≤ t → b t = 0 := fun t ht => by
    simp [hb, Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.2 h12.2)).2 (sub_le_sub_right ht _))]
  have hbI : ∀ t, b t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hbm : Antitone b := fun x x' h => sub_le_sub_left (Real.smoothTransition.monotone
    ((div_le_div_iff_of_pos_right (sub_pos.2 h12.2)).2 (sub_le_sub_right h _))) 1
  have hα1 : α < 1 := hTJ.1.trans (hTT₂.trans hT₂1)
  set c := r₀ / (1 + (1 - α)) with hc
  have hcpos : 0 < c := div_pos h₀ (by linarith)
  have hcα : c * (1 - α) < r₀ := by
    rw [hc, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  have hcle : ∀ t, α ≤ t → c * (1 - t) < r₀ := fun t ht =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) hcpos.le) hcα
  set R : ℝ → ℝ := fun t => b t * ρ t + (1 - b t) * (c * (1 - t)) with hR
  have hR1 : ∀ t ≤ T₁, R t = ρ t := fun t ht => by simp [hR, hb1 t ht]
  have hR0 : ∀ t, T₂ ≤ t → R t = c * (1 - t) := fun t ht => by simp [hR, hb0 t ht]
  have hρge : ∀ t, α < t → t ≤ T₂ → t ∈ J ∧ r₁ ≤ ρ t := fun t ht ht' =>
    ⟨⟨ht, ht'.trans_lt hT₂J.2⟩,
      hρT₂ ▸ hanti.antitoneOn ⟨ht, ht'.trans_lt hT₂J.2⟩ hT₂J ht'⟩
  have hRs : ∀ t, α < t → ContDiffAt ℝ ∞ R t := fun t ht => by
    rcases lt_or_ge t β with htβ | htβ
    · exact (hbs.contDiffAt.mul (hρs t ⟨ht, htβ⟩)).add
        ((contDiffAt_const.sub hbs.contDiffAt).mul (by fun_prop))
    · refine ContDiffAt.congr_of_eventuallyEq (f := fun s => c * (1 - s)) (by fun_prop) ?_
      filter_upwards [Ioi_mem_nhds (hT₂J.2.trans_le htβ)] with s hs
      exact hR0 s (le_of_lt hs)
  have hRmem : ∀ t, α < t → radialClamp r₀ r₁ (R t) ∈ ρ '' J := fun t ht => by
    have hup : R t ≤ max r₁ (ρ t) ∧ (r₁ < R t → t ≤ T₂) := by
      rcases le_or_gt T₂ t with h | h
      · rw [hR0 t h]
        have := hcle t ht.le
        exact ⟨(by linarith : c * (1 - t) ≤ r₁).trans (le_max_left _ _),
          fun h' => absurd h' (by linarith)⟩
      · refine ⟨le_trans ?_ (le_max_right _ _), fun _ => h.le⟩
        have h1 : c * (1 - t) ≤ ρ t := by linarith [hcle t ht.le, (hρge t ht h.le).2]
        have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (hbI t).2)
        simp only [hR]
        nlinarith
    rcases le_or_gt (R t) r₁ with h | h
    · exact himg.out hr₀ hr₁ ⟨(radialClamp_mem h₀₁).1,
        (radialClamp_mem h₀₁).2.trans (max_le h₀₁.le h)⟩
    · obtain ⟨htJ, hρt⟩ := hρge t ht (hup.2 h)
      rw [radialClamp_of_ge h₀₁ h.le]
      exact himg.out hr₁ (mem_image_of_mem ρ htJ) ⟨h.le, hup.1.trans (max_le hρt le_rfl)⟩
  -- the tail
  set u : ℝ → ℝ := fun t => radialClamp r₀ r₁ (R t) with hu
  set γ : ℝ → E := fun t => (R t / u t) • w (τ (u t)) with hγ
  have hupos : ∀ t, 0 < u t := fun t => h₀.trans_le (radialClamp_mem h₀₁).1
  have hus : ∀ t, α < t → ContDiffAt ℝ ∞ u t := fun t ht =>
    (contDiff_radialClamp r₀ r₁).contDiffAt.comp t (hRs t ht)
  have hγs : ContDiffOn ℝ ∞ γ (Ioi α) := fun t ht => ContDiffAt.contDiffWithinAt <| by
    refine ((hRs t ht).div (hus t ht) (hupos t).ne').smul ?_
    have hτu : ContDiffAt ℝ ∞ (fun t => τ (u t)) t :=
      ContDiffAt.comp (g := τ) (f := u) t (hτs _ (hRmem t ht)) (hus t ht)
    exact (hw.contDiffAt (isOpen_Ioo.mem_nhds (hτ _ (hRmem t ht)).1)).comp t hτu
  have hnorm : ∀ t, α < t → 0 ≤ R t → ‖γ t‖ = R t := fun t ht hR0' => by
    have : ‖w (τ (u t))‖ = u t := (hτ _ (hRmem t ht)).2
    rw [hγ, norm_smul, this, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR0' (hupos t).le),
      div_mul_cancel₀ _ (hupos t).ne']
  have hγw : EqOn γ w (Ioo α T₁) := fun t ht => by
    obtain ⟨htJ, hρt⟩ := hρge t ht.1 (ht.2.le.trans h12.2.le)
    have e : u t = ρ t := by rw [hu]; simp only; rw [hR1 t ht.2.le, radialClamp_of_ge h₀₁ hρt]
    simp only [hγ, hR1 t ht.2.le, e, hτρ t htJ]
    rw [div_self (h₀.trans (h₀₁.trans_le hρt)).ne', one_smul]
  -- its derivative
  have hR' : ∀ t, α < t → deriv R t < 0 := fun t ht => by
    rcases lt_or_ge t β with htβ | htβ
    · have htJ : t ∈ J := ⟨ht, htβ⟩
      have hd1 : HasDerivAt b (deriv b t) t := (hbs.differentiable (by simp) t).hasDerivAt
      have hd2 : HasDerivAt ρ (deriv ρ t) t :=
        ((hρs t htJ).differentiableAt (by simp)).hasDerivAt
      have hd3 : HasDerivAt (fun t => c * (1 - t)) (-c) t := by
        simpa using (((hasDerivAt_id t).const_sub 1).const_mul c)
      have hd4 : HasDerivAt R _ t := (hd1.mul hd2).add ((hd1.const_sub 1).mul hd3)
      rw [hd4.deriv]
      have hb' : deriv b t ≤ 0 := hbm.deriv_nonpos
      rcases le_or_gt t T₂ with h | h
      · have h1 : c * (1 - t) ≤ ρ t := by linarith [hcle t ht.le, (hρge t ht h).2]
        have h2 := mul_nonpos_of_nonpos_of_nonneg hb' (sub_nonneg.2 h1)
        rcases (hbI t).1.eq_or_lt with hb0' | hb0'
        · rw [← hb0'] at *
          nlinarith
        · nlinarith [mul_neg_of_pos_of_neg hb0' (hd t htJ),
            mul_nonneg (sub_nonneg.2 (hbI t).2) hcpos.le]
      · have hb'0 : deriv b t = 0 := by
          have : b =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
            eventually_of_mem (Ioi_mem_nhds h) fun s hs => hb0 s (le_of_lt hs)
          rw [this.deriv_eq, deriv_const]
        rw [hb'0, hb0 t h.le]
        linarith
    · have : R =ᶠ[𝓝 t] fun s => c * (1 - s) :=
        eventually_of_mem (Ioi_mem_nhds (hT₂J.2.trans_le htβ)) fun s hs => hR0 s (le_of_lt hs)
      rw [this.deriv_eq]
      simpa using hcpos
  have hRanti : StrictAntiOn R (Ioi α) := strictAntiOn_of_deriv_neg (convex_Ioi α)
    (fun t ht => (hRs t ht).continuousAt.continuousWithinAt) (by rw [interior_Ioi]; exact hR')
  have hR10 : R 1 = 0 := by simp [hR0 1 hT₂1.le]
  have hRpos : ∀ t, α < t → t ≤ 1 → 0 ≤ R t := fun t ht ht' =>
    hR10 ▸ hRanti.antitoneOn ht hα1 ht'
  have hnear : ∀ᶠ s in 𝓝 (1 : ℝ), γ s = (c * (1 - s) / r₀) • w (τ r₀) := by
    filter_upwards [Ioi_mem_nhds hT₂1, Ioi_mem_nhds hα1] with s hs hs'
    have e : u s = r₀ := by
      rw [hu]; simp only
      rw [radialClamp_of_le h₀₁]
      rw [hR0 s (le_of_lt hs)]
      exact (hcle s (le_of_lt hs')).le
    simp only [hγ, e, hR0 s (le_of_lt hs)]
  have hend : HasDerivAt γ ((-(c / r₀) : ℝ) • w (τ r₀)) 1 := by
    have : HasDerivAt (fun s : ℝ => (c * (1 - s) / r₀) • w (τ r₀)) ((c * (-1) / r₀) • w (τ r₀)) 1 :=
      ((((hasDerivAt_id (1 : ℝ)).const_sub 1).const_mul c).div_const r₀).smul_const _
    rw [show c * (-1) / r₀ = -(c / r₀) by ring] at this
    exact this.congr_of_eventuallyEq hnear
  refine ⟨T, γ, hTJ, hρT, ⟨T₁, h12.1, hγw⟩, hγs, ?_, fun t ht => ?_, ?_, fun t ht => ?_,
    ⟨c / r₀, div_pos hcpos h₀, τ r₀, (hτ _ hr₀).1, (hτ _ hr₀).2, hend⟩⟩
  · simp [hγ, hR10]
  · rcases ht.2.eq_or_lt with rfl | h1
    · rw [hend.deriv]
      exact smul_ne_zero (neg_ne_zero.2 (div_pos hcpos h₀).ne') (hne _ (hτ _ hr₀).1)
    · intro h0
      have hγt : γ t ≠ 0 := fun e => by
        have := hnorm t ht.1 (hRpos t ht.1 h1.le)
        rw [e, norm_zero] at this
        exact (hRanti ht.1 hα1 h1).ne' (this.symm.trans hR10.symm)
      have hγd : HasDerivAt γ 0 t :=
        h0 ▸ ((hγs.contDiffAt (Ioi_mem_nhds ht.1)).differentiableAt (by simp)).hasDerivAt
      have hn : HasDerivAt (fun s => ‖γ s‖) 0 t := by
        have hh := (((contDiffAt_norm ℝ (n := 1) hγt).differentiableAt (by simp)).hasFDerivAt
          ).comp_hasDerivAt t hγd
        simpa [comp_def] using hh
      have he : (fun s => ‖γ s‖) =ᶠ[𝓝 t] R := by
        filter_upwards [Ioo_mem_nhds ht.1 h1] with s hs
        exact hnorm s hs.1 (hRpos s hs.1 hs.2.le)
      exact (hR' t ht.1).ne (by rw [← he.deriv_eq, hn.deriv])
  · intro s hs t ht hst
    simp only
    rw [hnorm s (hTJ.1.trans_le hs.1) (hRpos _ (hTJ.1.trans_le hs.1) hs.2),
      hnorm t (hTJ.1.trans_le ht.1) (hRpos _ (hTJ.1.trans_le ht.1) ht.2)]
    exact hRanti (hTJ.1.trans_le hs.1) (hTJ.1.trans_le ht.1) hst
  · have h := hTJ.1.trans_le ht.1
    have e := hnorm t h (hRpos t h ht.2.le)
    exact ⟨τ (u t), (hτ _ (hRmem t h)).1, by rw [e]; exact (hτ _ (hRmem t h)).2, by rw [e]⟩

end Canon
