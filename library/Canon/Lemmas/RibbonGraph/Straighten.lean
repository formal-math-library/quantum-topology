/-
Straight ends: every coloured ribbon diagram has the figure of a diagram whose ribbons run
straight, at unit speed, near their free ends.
-/
import Canon.RibbonGraph.Diagram
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.RibbonGraph.Witness

/-!
# Diagrams with straight ends

A ribbon of a diagram is vertical near a free end, but its parametrisation there is arbitrary.
Here the ribbons are reparametrised so that near every free end the height is an affine function
of the parameter, with slope `±1`. The figure of the diagram does not change. Diagrams with
straight ends can be stacked: the ribbons of the two diagrams fit together smoothly.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

namespace RibbonGraphB

/-- Gluing of functions that increase near the places of gluing: if `f` has positive derivative
on `[a, a₀]`, `g` has positive derivative on `[b₀, b]` and `f a < g b`, there is a smooth function
that agrees with `f` on `(-∞, a]` and with `g` on `[b, ∞)` and has positive derivative on
`[a, b]`. -/
theorem exists_smooth_glue_of_deriv_pos {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {a a₀ b₀ b : ℝ} (ha : a < a₀) (hb : b₀ < b) (hab : a < b)
    (hf' : ∀ t ∈ Icc a a₀, 0 < deriv f t) (hg' : ∀ t ∈ Icc b₀ b, 0 < deriv g t)
    (hfg : f a < g b) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t ∈ Icc a b, 0 < deriv h t) ∧ (∀ t, t ≤ a → h t = f t) ∧
      ∀ t, b ≤ t → h t = g t := by
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hfmono : StrictMonoOn f (Icc a a₀) :=
    strictMonoOn_of_deriv_pos (convex_Icc a a₀) hfd.continuous.continuousOn
      fun t ht => hf' t (interior_subset ht)
  have hgmono : StrictMonoOn g (Icc b₀ b) :=
    strictMonoOn_of_deriv_pos (convex_Icc b₀ b) hgd.continuous.continuousOn
      fun t ht => hg' t (interior_subset ht)
  set c : ℝ := (f a + g b) / 2 with hc
  set ε : ℝ := (g b - f a) / 4 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨a', ha'1, ha'2, ha'4, ha'3⟩ :
      ∃ a', a < a' ∧ a' < (a + b) / 2 ∧ a' ≤ a₀ ∧ f a' < f a + ε := by
    have hcont : ContinuousAt f a := hfd.continuous.continuousAt
    have h1 : ∀ᶠ s in 𝓝 a, f s < f a + ε := hcont.eventually (Iio_mem_nhds (by linarith))
    have h2 : ∀ᶠ s in 𝓝[>] a, f s < f a + ε := h1.filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ s in 𝓝[>] a, s < (a + b) / 2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : a < (a + b) / 2))
    have h5 : ∀ᶠ s in 𝓝[>] a, s < a₀ := nhdsWithin_le_nhds (Iio_mem_nhds ha)
    have h4 : ∀ᶠ s in 𝓝[>] a, a < s := eventually_mem_nhdsWithin
    obtain ⟨s, hs1, hs2, hs3, hs4⟩ := (h4.and (h3.and (h5.and h2))).exists
    exact ⟨s, hs1, hs2, hs3.le, hs4⟩
  obtain ⟨b', hb'1, hb'2, hb'4, hb'3⟩ :
      ∃ b', (a + b) / 2 < b' ∧ b' < b ∧ b₀ ≤ b' ∧ g b - ε < g b' := by
    have hcont : ContinuousAt g b := hgd.continuous.continuousAt
    have h1 : ∀ᶠ s in 𝓝 b, g b - ε < g s := hcont.eventually (Ioi_mem_nhds (by linarith))
    have h2 : ∀ᶠ s in 𝓝[<] b, g b - ε < g s := h1.filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ s in 𝓝[<] b, (a + b) / 2 < s :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : (a + b) / 2 < b))
    have h5 : ∀ᶠ s in 𝓝[<] b, b₀ < s := nhdsWithin_le_nhds (Ioi_mem_nhds hb)
    have h4 : ∀ᶠ s in 𝓝[<] b, s < b := eventually_mem_nhdsWithin
    obtain ⟨s, hs1, hs2, hs3, hs4⟩ := (h4.and (h3.and (h5.and h2))).exists
    exact ⟨s, hs2, hs1, hs3.le, hs4⟩
  have haa' : a < a' := ha'1
  have ha'b' : a' < b' := by linarith
  have hb'b : b' < b := hb'2
  set η : ℝ := ε / (b - a) with hη
  have hηpos : 0 < η := div_pos hεpos (by linarith)
  set m : ℝ → ℝ := fun t => c + η * (t - (a + b) / 2) with hm
  have hmd : Differentiable ℝ m := by
    rw [hm]; fun_prop
  have hmderiv : ∀ t, deriv m t = η := by
    intro t
    have : HasDerivAt m (η * 1) t := by
      have h1 : HasDerivAt (fun t : ℝ => t - (a + b) / 2) 1 t := (hasDerivAt_id t).sub_const _
      exact (h1.const_mul η).const_add c
    rw [this.deriv, mul_one]
  have hmsm : ContDiff ℝ ∞ m := by
    rw [hm]; fun_prop
  have hmlow : ∀ t, a ≤ t → c - ε ≤ m t := by
    intro t ht
    have h1 : η * (t - (a + b) / 2) ≥ η * (-(b - a) / 2) := by
      apply mul_le_mul_of_nonneg_left _ hηpos.le; linarith
    have h2 : η * (-(b - a) / 2) = -ε / 2 := by
      have hba : b - a ≠ 0 := by linarith
      rw [hη]; field_simp
    simp only [hm]; linarith
  have hmhigh : ∀ t, t ≤ b → m t ≤ c + ε := by
    intro t ht
    have h1 : η * (t - (a + b) / 2) ≤ η * ((b - a) / 2) := by
      apply mul_le_mul_of_nonneg_left _ hηpos.le; linarith
    have h2 : η * ((b - a) / 2) = ε / 2 := by
      have hba : b - a ≠ 0 := by linarith
      rw [hη]; field_simp
    simp only [hm]; linarith
  have hfm : ∀ t, a ≤ t → t ≤ a' → f t ≤ m t := by
    intro t ht1 ht2
    have h1 : f t ≤ f a' :=
      hfmono.monotoneOn ⟨ht1, ht2.trans ha'4⟩ ⟨haa'.le, ha'4⟩ ht2
    have h2 := hmlow t ht1
    have h3 : f a + ε = c - ε := by rw [hc, hε]; ring
    linarith
  have hmg : ∀ t, b' ≤ t → t ≤ b → m t ≤ g t := by
    intro t ht1 ht2
    have h1 : g b' ≤ g t :=
      hgmono.monotoneOn ⟨hb'4, hb'b.le⟩ ⟨hb'4.trans ht1, ht2⟩ ht1
    have h2 := hmhigh t ht2
    have h3 : g b - ε = c + ε := by rw [hc, hε]; ring
    linarith
  set σ₁ : ℝ → ℝ := smoothStep a a' with hσ₁
  set σ₂ : ℝ → ℝ := smoothStep b' b with hσ₂
  have hσ₁sm : ContDiff ℝ ∞ σ₁ := contDiff_smoothStep a a'
  have hσ₂sm : ContDiff ℝ ∞ σ₂ := contDiff_smoothStep b' b
  have hσ₁d : Differentiable ℝ σ₁ := hσ₁sm.differentiable (by simp)
  have hσ₂d : Differentiable ℝ σ₂ := hσ₂sm.differentiable (by simp)
  refine ⟨fun t => f t + σ₁ t * (m t - f t) + σ₂ t * (g t - m t), ?_, ?_, ?_, ?_⟩
  · exact (hf.add (hσ₁sm.mul (hmsm.sub hf))).add (hσ₂sm.mul (hg.sub hmsm))
  · intro t ht
    have hd : HasDerivAt (fun t => f t + σ₁ t * (m t - f t) + σ₂ t * (g t - m t))
        (deriv f t + (deriv σ₁ t * (m t - f t) + σ₁ t * (deriv m t - deriv f t)) +
          (deriv σ₂ t * (g t - m t) + σ₂ t * (deriv g t - deriv m t))) t := by
      have h1 := (hfd t).hasDerivAt
      have h2 := (hσ₁d t).hasDerivAt
      have h3 := (hmd t).hasDerivAt
      have h4 := (hσ₂d t).hasDerivAt
      have h5 := (hgd t).hasDerivAt
      exact (h1.add (h2.mul (h3.sub h1))).add (h4.mul (h5.sub h3))
    rw [hd.deriv, hmderiv]
    have hs1 : 0 ≤ σ₁ t := smoothStep_nonneg _ _ _
    have hs1' : σ₁ t ≤ 1 := smoothStep_le_one _ _ _
    have hs2 : 0 ≤ σ₂ t := smoothStep_nonneg _ _ _
    have hs2' : σ₂ t ≤ 1 := smoothStep_le_one _ _ _
    have hA : 0 ≤ deriv σ₁ t * (m t - f t) := by
      rcases le_or_gt t a' with h' | h'
      · exact mul_nonneg (deriv_smoothStep_nonneg haa' t) (by linarith [hfm t ht.1 h'])
      · rw [hσ₁, deriv_smoothStep_of_gt haa' h']; simp
    have hB : 0 ≤ deriv σ₂ t * (g t - m t) := by
      rcases lt_or_ge t b' with h | h
      · rw [hσ₂, deriv_smoothStep_of_lt hb'b h]; simp
      · exact mul_nonneg (deriv_smoothStep_nonneg hb'b t) (by linarith [hmg t h ht.2])
    have hC : 0 < (1 - σ₁ t) * deriv f t + (σ₁ t - σ₂ t) * η + σ₂ t * deriv g t := by
      rcases le_or_gt t a' with h1 | h1
      · have hfpos := hf' t ⟨ht.1, h1.trans ha'4⟩
        have h2 : σ₂ t = 0 := smoothStep_of_le hb'b (by linarith)
        rw [h2]
        have e4 : (1 - σ₁ t) * min (deriv f t) η + σ₁ t * min (deriv f t) η =
            min (deriv f t) η := by ring
        have hμpos : 0 < min (deriv f t) η := lt_min hfpos hηpos
        have e1 : (1 - σ₁ t) * min (deriv f t) η ≤ (1 - σ₁ t) * deriv f t :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
        have e2 : σ₁ t * min (deriv f t) η ≤ σ₁ t * η :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hs1
        linarith
      · have h2 : σ₁ t = 1 := smoothStep_of_ge haa' h1.le
        rw [h2]
        rcases lt_or_ge t b' with h3 | h3
        · have h4 : σ₂ t = 0 := smoothStep_of_le hb'b h3.le
          rw [h4]; linarith
        · have hgpos := hg' t ⟨hb'4.trans h3, ht.2⟩
          have hμpos : 0 < min η (deriv g t) := lt_min hηpos hgpos
          have e1 : (1 - σ₂ t) * min η (deriv g t) ≤ (1 - σ₂ t) * η :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
          have e2 : σ₂ t * min η (deriv g t) ≤ σ₂ t * deriv g t :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hs2
          have e4 : (1 - σ₂ t) * min η (deriv g t) + σ₂ t * min η (deriv g t) =
            min η (deriv g t) := by ring
          linarith
    nlinarith [hA, hB, hC]
  · intro t ht
    have h1 : σ₁ t = 0 := smoothStep_of_le haa' ht
    have h2 : σ₂ t = 0 := smoothStep_of_le hb'b (by linarith)
    simp [h1, h2]
  · intro t ht
    have h1 : σ₁ t = 1 := smoothStep_of_ge haa' (by linarith)
    have h2 : σ₂ t = 1 := smoothStep_of_ge hb'b ht
    simp [h1, h2]

/-- Straightening of a profile: a smooth function `f` with `f 0 = 0` that increases on
`[-η, 0]` is changed near `0` into a function `h` with `h τ = τ` near `0`, by a change of
parameter `φ` of an interval `[a, 0]`. -/
theorem exists_straight_profile {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0) {η : ℝ}
    (hη : 0 < η) (hf' : ∀ τ ∈ Icc (-η) 0, 0 < deriv f τ) :
    ∃ (h : ℝ → ℝ) (a : ℝ) (φ : ℝ → ℝ), ContDiff ℝ ∞ h ∧ a ∈ Ioo (-η) 0 ∧
      (∀ τ, τ ≤ a → h τ = f τ) ∧ (∀ᶠ τ in 𝓝 (0 : ℝ), h τ = τ) ∧
      (∀ τ ∈ Icc a 0, 0 < deriv h τ) ∧ BijOn φ (Icc a 0) (Icc a 0) ∧ φ a = a ∧ φ 0 = 0 ∧
      ∀ τ ∈ Icc a 0, h τ = f (φ τ) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  set a : ℝ := -η / 2 with ha
  have ha0 : a < 0 := by rw [ha]; linarith
  have haη : -η < a := by rw [ha]; linarith
  have hfmono : StrictMonoOn f (Icc a 0) :=
    strictMonoOn_of_deriv_pos (convex_Icc a 0) hfd.continuous.continuousOn
      fun t ht => hf' t ⟨haη.le.trans (interior_subset ht).1, (interior_subset ht).2⟩
  have hfa : f a < 0 := by
    rw [← hf0]
    exact hfmono ⟨le_refl a, ha0.le⟩ ⟨ha0.le, le_refl 0⟩ ha0
  set b : ℝ := max (a / 2) (f a / 2) with hb
  have hab : a < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hb0 : b < 0 := max_lt (by linarith) (by linarith)
  have hfb : f a < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨h, hh, hh', hhf, hhg⟩ := exists_smooth_glue_of_deriv_pos hf
    (contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ)) (a := a) (a₀ := 0) (b₀ := b - 1) (b := b)
    ha0 (by linarith) hab
    (fun t ht => hf' t ⟨haη.le.trans ht.1, ht.2⟩) (fun t _ => by simp) hfb
  have hhd : Differentiable ℝ h := hh.differentiable (by simp)
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), h τ = τ := by
    filter_upwards [Ioi_mem_nhds hb0] with τ hτ
    exact hhg τ (le_of_lt hτ)
  have hhpos : ∀ τ ∈ Icc a 0, 0 < deriv h τ := by
    intro τ hτ
    rcases le_or_gt τ b with h1 | h1
    · exact hh' τ ⟨hτ.1, h1⟩
    · have : h =ᶠ[𝓝 τ] id := by
        filter_upwards [Ioi_mem_nhds h1] with t ht
        exact hhg t (le_of_lt ht)
      rw [this.deriv_eq]
      simp
  have hhmono : StrictMonoOn h (Icc a 0) :=
    strictMonoOn_of_deriv_pos (convex_Icc a 0) hhd.continuous.continuousOn
      fun t ht => hhpos t (interior_subset ht)
  have hha : h a = f a := hhf a le_rfl
  have hh0 : h 0 = 0 := hhg 0 hb0.le
  have hrange : ∀ τ ∈ Icc a 0, h τ ∈ f '' Icc a 0 := by
    intro τ hτ
    apply intermediate_value_Icc ha0.le hfd.continuous.continuousOn
    rw [← hha, hf0, ← hh0]
    exact ⟨hhmono.monotoneOn ⟨le_rfl, ha0.le⟩ hτ hτ.1,
      hhmono.monotoneOn hτ ⟨ha0.le, le_rfl⟩ hτ.2⟩
  set φ : ℝ → ℝ := fun τ => Function.invFunOn f (Icc a 0) (h τ) with hφ
  have hφmem : ∀ τ ∈ Icc a 0, φ τ ∈ Icc a 0 := fun τ hτ =>
    Function.invFunOn_mem (hrange τ hτ)
  have hφeq : ∀ τ ∈ Icc a 0, f (φ τ) = h τ := fun τ hτ =>
    Function.invFunOn_eq (hrange τ hτ)
  refine ⟨h, a, φ, hh, ⟨haη, ha0⟩, hhf, hev, hhpos, ⟨hφmem, ?_, ?_⟩, ?_, ?_,
    fun τ hτ => (hφeq τ hτ).symm⟩
  · intro τ hτ τ' hτ' hEq
    apply hhmono.injOn hτ hτ'
    rw [← hφeq τ hτ, ← hφeq τ' hτ', hEq]
  · intro u hu
    have : f u ∈ h '' Icc a 0 := by
      apply intermediate_value_Icc ha0.le hhd.continuous.continuousOn
      rw [hha, hh0, ← hf0]
      exact ⟨hfmono.monotoneOn ⟨le_rfl, ha0.le⟩ hu hu.1,
        hfmono.monotoneOn hu ⟨ha0.le, le_rfl⟩ hu.2⟩
    obtain ⟨τ, hτ, hτu⟩ := this
    exact ⟨τ, hτ, hfmono.injOn (hφmem τ hτ) hu (by rw [hφeq τ hτ, hτu])⟩
  · exact hfmono.injOn (hφmem a ⟨le_rfl, ha0.le⟩) ⟨le_rfl, ha0.le⟩
      (by rw [hφeq a ⟨le_rfl, ha0.le⟩, hha])
  · exact hfmono.injOn (hφmem 0 ⟨ha0.le, le_rfl⟩) ⟨ha0.le, le_rfl⟩
      (by rw [hφeq 0 ⟨ha0.le, le_rfl⟩, hh0, hf0])

/-- Two differentiable functions that agree on an interval have the same derivative at its
points, ends included. -/
theorem deriv_eq_of_eqOn_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : ℝ → E} {a b τ : ℝ} (hab : a < b) (h₁ : DifferentiableAt ℝ g₁ τ)
    (h₂ : DifferentiableAt ℝ g₂ τ) (heq : EqOn g₁ g₂ (Icc a b)) (hτ : τ ∈ Icc a b) :
    deriv g₁ τ = deriv g₂ τ := by
  have e1 : HasDerivWithinAt g₁ (deriv g₁ τ) (Icc a b) τ := h₁.hasDerivAt.hasDerivWithinAt
  have e2 : HasDerivWithinAt g₁ (deriv g₂ τ) (Icc a b) τ :=
    h₂.hasDerivAt.hasDerivWithinAt.congr (fun x hx => heq hx) (heq hτ)
  exact (uniqueDiffOn_Icc hab τ hτ).eq_deriv _ e1 e2

/-- The vertical curve over `p` with height `z₀ + σ * h τ`. -/
def vcurve (p : ℝ × ℝ) (z₀ σ : ℝ) (h : ℝ → ℝ) (τ : ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2, z₀ + σ * h τ)

theorem hasDerivAt_vcurve (p : ℝ × ℝ) (z₀ σ : ℝ) {h : ℝ → ℝ} {τ : ℝ}
    (hh : DifferentiableAt ℝ h τ) :
    HasDerivAt (vcurve p z₀ σ h) (0, 0, σ * deriv h τ) τ := by
  have h1 : HasDerivAt (fun τ : ℝ => z₀ + σ * h τ) (σ * deriv h τ) τ :=
    (hh.hasDerivAt.const_mul σ).const_add z₀
  exact (hasDerivAt_const τ p.1).prodMk ((hasDerivAt_const τ p.2).prodMk h1)

theorem contDiff_vcurve (p : ℝ × ℝ) (z₀ σ : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (vcurve p z₀ σ h) := by
  unfold vcurve
  fun_prop

/-- Straightening of the end of a curve, with the end at the parameter `0` and the curve on the
negative parameters: a smooth regular curve `G` that is vertical over the point `p` on
`[-η, 0]`, with constant framing there, is reparametrised near `0` so that its height becomes
`z₀ + σ * τ` near `0`. The change of parameter is `ψ`, a bijection of `[-1, 0]`. -/
theorem exists_straight_end {G N : ℝ → ℝ × ℝ × ℝ} (hG : ContDiff ℝ ∞ G) (hN : ContDiff ℝ ∞ N)
    {p v : ℝ × ℝ} {z₀ σ η : ℝ} (hσ : σ * σ = 1) (hη : 0 < η) (hη' : η ≤ 1 / 2)
    (hx : ∀ τ ∈ Icc (-η) 0, (G τ).1 = p.1) (hy : ∀ τ ∈ Icc (-η) 0, (G τ).2.1 = p.2)
    (hfr : ∀ τ ∈ Icc (-η) 0, N τ = (v.1, v.2, 0)) (hz : (G 0).2.2 = z₀)
    (hin : ∀ τ ∈ Ico (-η) 0, σ * ((G τ).2.2 - z₀) < 0)
    (hreg : ∀ τ ∈ Icc (-η) 0, deriv G τ ≠ 0) :
    ∃ (G' N' : ℝ → ℝ × ℝ × ℝ) (ψ : ℝ → ℝ) (a : ℝ), a ∈ Ioo (-η) 0 ∧ ContDiff ℝ ∞ G' ∧
      ContDiff ℝ ∞ N' ∧ (∀ τ, τ < a → G' τ = G τ ∧ N' τ = N τ) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), G' t = (p.1, p.2, z₀ + σ * t) ∧ N' t = (v.1, v.2, 0)) ∧
      BijOn ψ (Icc (-1) 0) (Icc (-1) 0) ∧ ψ 0 = 0 ∧ ψ (-1) = -1 ∧
      ∀ τ ∈ Icc (-1 : ℝ) 0, G' τ = G (ψ τ) ∧ N' τ = N (ψ τ) ∧
        ∃ c > (0 : ℝ), deriv G' τ = c • deriv G (ψ τ) := by
  have hGd : Differentiable ℝ G := hG.differentiable (by simp)
  set f : ℝ → ℝ := fun τ => σ * ((G τ).2.2 - z₀) with hf
  have hfsm : ContDiff ℝ ∞ f := by
    have h1 : ContDiff ℝ ∞ fun τ => (G τ).2.2 := contDiff_snd.comp (contDiff_snd.comp hG)
    exact contDiff_const.mul (h1.sub contDiff_const)
  have hfd : Differentiable ℝ f := hfsm.differentiable (by simp)
  have hf0 : f 0 = 0 := by simp [hf, hz]
  have hGV : EqOn G (vcurve p z₀ σ f) (Icc (-η) 0) := by
    intro τ hτ
    refine Prod.ext (hx τ hτ) (Prod.ext (hy τ hτ) ?_)
    show (G τ).2.2 = z₀ + σ * (σ * ((G τ).2.2 - z₀))
    rw [← mul_assoc, hσ]; ring
  have hderivG : ∀ τ ∈ Icc (-η) 0, deriv G τ = (0, 0, σ * deriv f τ) := by
    intro τ hτ
    rw [deriv_eq_of_eqOn_Icc (by linarith) (hGd τ)
      (hasDerivAt_vcurve p z₀ σ (hfd τ)).differentiableAt hGV hτ]
    exact (hasDerivAt_vcurve p z₀ σ (hfd τ)).deriv
  have hfne : ∀ τ ∈ Icc (-η) 0, deriv f τ ≠ 0 := by
    intro τ hτ h0
    apply hreg τ hτ
    rw [hderivG τ hτ, h0]
    simp
  have hfpos : ∀ τ ∈ Icc (-η) 0, 0 < deriv f τ := by
    intro τ₁ hτ₁
    by_contra hneg
    have hneg' : deriv f τ₁ < 0 := lt_of_le_of_ne (not_lt.1 hneg) (hfne τ₁ hτ₁)
    obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope f (by linarith : -η < 0)
      hfd.continuous.continuousOn hfd.differentiableOn
    have hcpos : 0 < deriv f c := by
      rw [hcd, hf0]
      have := hin (-η) ⟨le_rfl, by linarith⟩
      apply div_pos <;> linarith
    have hcont : Continuous (deriv f) := hfsm.continuous_deriv (by simp)
    have h0 : (0 : ℝ) ∈ uIcc (deriv f τ₁) (deriv f c) := by
      rw [mem_uIcc]; left; exact ⟨hneg'.le, hcpos.le⟩
    obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_uIcc hcont.continuousOn h0
    have hξmem : ξ ∈ Icc (-η) 0 :=
      uIcc_subset_Icc hτ₁ ⟨hc.1.le, hc.2.le⟩ hξ
    exact hfne ξ hξmem hξ0
  obtain ⟨h, a, ψ₀, hh, ha, hhf, hev, hhpos, hψ₀, hψ₀a, hψ₀0, hhψ⟩ :=
    exists_straight_profile hfsm hf0 hη hfpos
  have hhd : Differentiable ℝ h := hh.differentiable (by simp)
  have ha1 : -1 < a := by linarith [ha.1]
  classical
  set G' : ℝ → ℝ × ℝ × ℝ := fun τ => if τ ≤ a then G τ else vcurve p z₀ σ h τ with hG'
  set N' : ℝ → ℝ × ℝ × ℝ := fun τ => if τ ≤ a then N τ else (v.1, v.2, 0) with hN'
  set ψ : ℝ → ℝ := fun τ => if τ ≤ a then τ else ψ₀ τ with hψ
  have hG'V : ∀ τ, -η < τ → G' τ = vcurve p z₀ σ h τ := by
    intro τ hτ
    simp only [hG']
    split_ifs with h1
    · rw [hGV ⟨hτ.le, h1.trans ha.2.le⟩]
      simp only [vcurve, hhf τ h1]
    · rfl
  have hN'V : ∀ τ, -η < τ → N' τ = (v.1, v.2, 0) := by
    intro τ hτ
    simp only [hN']
    split_ifs with h1
    · exact hfr τ ⟨hτ.le, h1.trans ha.2.le⟩
    · rfl
  have hG'G : ∀ τ, τ < a → G' τ = G τ := fun τ hτ => by simp only [hG', if_pos hτ.le]
  have hN'N : ∀ τ, τ < a → N' τ = N τ := fun τ hτ => by simp only [hN', if_pos hτ.le]
  have hG'evV : ∀ τ, -η < τ → G' =ᶠ[𝓝 τ] vcurve p z₀ σ h := fun τ hτ => by
    filter_upwards [Ioi_mem_nhds hτ] with t ht using hG'V t ht
  have hG'evG : ∀ τ, τ < a → G' =ᶠ[𝓝 τ] G := fun τ hτ => by
    filter_upwards [Iio_mem_nhds hτ] with t ht using hG'G t ht
  have hψmem : ∀ τ ∈ Icc a 0, ψ₀ τ ∈ Icc a 0 := fun τ hτ => hψ₀.mapsTo hτ
  have hψeq : ∀ τ ∈ Icc a 0, ψ τ = ψ₀ τ := by
    intro τ hτ
    simp only [hψ]
    split_ifs with h1
    · have : τ = a := le_antisymm h1 hτ.1
      rw [this, hψ₀a]
    · rfl
  refine ⟨G', N', ψ, a, ha, ?_, ?_, fun τ hτ => ⟨hG'G τ hτ, hN'N τ hτ⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_,
    ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro τ
    rcases lt_or_ge τ a with h1 | h1
    · exact hG.contDiffAt.congr_of_eventuallyEq (hG'evG τ h1)
    · exact (contDiff_vcurve p z₀ σ hh).contDiffAt.congr_of_eventuallyEq
        (hG'evV τ (lt_of_lt_of_le ha.1 h1))
  · rw [contDiff_iff_contDiffAt]
    intro τ
    rcases lt_or_ge τ a with h1 | h1
    · refine hN.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h1] with t ht using hN'N t ht
    · refine (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => ((v.1, v.2, 0) : ℝ × ℝ × ℝ)).contDiffAt
        |>.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (lt_of_lt_of_le ha.1 h1)] with t ht using hN'V t ht
  · filter_upwards [hev, Ioi_mem_nhds ha.2] with t ht hta
    have hta' : -η < t := ha.1.trans hta
    exact ⟨by rw [hG'V t hta']; simp only [vcurve, ht], hN'V t hta'⟩
  · intro τ hτ
    simp only [hψ]
    split_ifs with h1
    · exact hτ
    · have := hψmem τ ⟨(not_le.1 h1).le, hτ.2⟩
      exact ⟨ha1.le.trans this.1, this.2⟩
  · intro τ hτ τ' hτ' hEq
    simp only [hψ] at hEq
    split_ifs at hEq with h1 h2 h2
    · exact hEq
    · exfalso
      have h3 := hψmem τ' ⟨(not_le.1 h2).le, hτ'.2⟩
      have h4 : ψ₀ τ' = a := le_antisymm (hEq ▸ h1) h3.1
      have h5 : τ' = a := hψ₀.injOn ⟨(not_le.1 h2).le, hτ'.2⟩ ⟨le_rfl, ha.2.le⟩
        (by rw [h4, hψ₀a])
      exact h2 h5.le
    · exfalso
      have h3 := hψmem τ ⟨(not_le.1 h1).le, hτ.2⟩
      have h4 : ψ₀ τ = a := le_antisymm (hEq ▸ h2) h3.1
      have h5 : τ = a := hψ₀.injOn ⟨(not_le.1 h1).le, hτ.2⟩ ⟨le_rfl, ha.2.le⟩
        (by rw [h4, hψ₀a])
      exact h1 h5.le
    · exact hψ₀.injOn ⟨(not_le.1 h1).le, hτ.2⟩ ⟨(not_le.1 h2).le, hτ'.2⟩ hEq
  · intro u hu
    rcases le_or_gt u a with h1 | h1
    · exact ⟨u, hu, by simp only [hψ, if_pos h1]⟩
    · obtain ⟨τ, hτ, hτu⟩ := hψ₀.surjOn ⟨h1.le, hu.2⟩
      have hτa : ¬τ ≤ a := by
        intro hle
        have : τ = a := le_antisymm hle hτ.1
        rw [this, hψ₀a] at hτu
        linarith
      exact ⟨τ, ⟨ha1.le.trans hτ.1, hτ.2⟩, by simp only [hψ, if_neg hτa, hτu]⟩
  · simp only [hψ, if_neg (not_le.2 ha.2), hψ₀0]
  · simp only [hψ, if_pos ha1.le]
  · intro τ hτ
    rcases lt_or_ge τ a with h1 | h1
    · have e : ψ τ = τ := by simp only [hψ, if_pos h1.le]
      rw [e]
      exact ⟨hG'G τ h1, hN'N τ h1, 1, one_pos, by rw [(hG'evG τ h1).deriv_eq, one_smul]⟩
    · have hτ' : τ ∈ Icc a 0 := ⟨h1, hτ.2⟩
      have hτη : -η < τ := lt_of_lt_of_le ha.1 h1
      have hm := hψmem τ hτ'
      have hmη : ψ₀ τ ∈ Icc (-η) 0 := ⟨ha.1.le.trans hm.1, hm.2⟩
      rw [hψeq τ hτ']
      refine ⟨?_, ?_, deriv h τ / deriv f (ψ₀ τ), div_pos (hhpos τ hτ') (hfpos _ hmη), ?_⟩
      · rw [hG'V τ hτη, hGV hmη]
        simp only [vcurve, hhψ τ hτ']
      · rw [hN'V τ hτη, hfr _ hmη]
      · rw [(hG'evV τ hτη).deriv_eq, (hasDerivAt_vcurve p z₀ σ (hhd τ)).deriv, hderivG _ hmη]
        have hne := (hfpos _ hmη).ne'
        simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq, true_and]
        field_simp

/-! ### Reparametrisation of the ribbons of a diagram -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- New parametrisations of the ribbons of a diagram: new curves and framings, which are the old
ones after a change of parameter `φ r` of `[0, 1]` that keeps the direction. -/
structure Diagram.Reparam (D : Diagram A B) where
  /-- The new curves. -/
  strand : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ
  /-- The new framings. -/
  framing : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ
  /-- The changes of parameter. -/
  φ : Fin D.graph.ribbons → ℝ → ℝ
  strand_contDiff : ∀ r, ContDiff ℝ ∞ (strand r)
  framing_contDiff : ∀ r, ContDiff ℝ ∞ (framing r)
  bijOn : ∀ r, BijOn (φ r) (Icc 0 1) (Icc 0 1)
  φ_zero : ∀ r, φ r 0 = 0
  φ_one : ∀ r, φ r 1 = 1
  strand_eq : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, strand r s = D.strand r (φ r s)
  framing_eq : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, framing r s = D.framing r (φ r s)
  deriv_eq : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    ∃ c > (0 : ℝ), deriv (strand r) s = c • deriv (D.strand r) (φ r s)
  periodic : ∀ r, D.graph.annular r = true →
    Function.Periodic (strand r) 1 ∧ Function.Periodic (framing r) 1
  vertical : ∀ b, D.graph.IsFree b → ∀ top p v,
    IsVerticalEnd (D.strand b.1) (D.framing b.1) b.2 top p v →
      IsVerticalEnd (strand b.1) (framing b.1) b.2 top p v

namespace Diagram.Reparam

variable {D : Diagram A B} (Q : D.Reparam)

theorem φ_level (r : Fin D.graph.ribbons) (e : Bool) : Q.φ r (level e) = level e := by
  cases e
  · exact Q.φ_zero r
  · exact Q.φ_one r

theorem eq_level_of_φ_eq {r : Fin D.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {e : Bool}
    (h : Q.φ r s = level e) : s = level e :=
  (Q.bijOn r).injOn hs (level_mem_Icc e) (by rw [h, Q.φ_level])

theorem linearIndependent_smul_left {u w : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![u, w]) {c : ℝ}
    (hc : c ≠ 0) : LinearIndependent ℝ ![c • u, w] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  have := h (s * c) t (by rw [mul_smul]; exact hst)
  exact ⟨by simpa [hc] using this.1, this.2⟩

/-- The diagram with the new parametrisations of its ribbons. -/
def diagram : Diagram A B where
  graph := D.graph
  colouring := D.colouring
  strand := Q.strand
  framing := Q.framing
  plaque := D.plaque
  boundary_covered top a ha := by
    obtain ⟨b, hb, hb'⟩ := D.boundary_covered top a ha
    exact ⟨b, hb, by rw [Q.strand_eq b.1 _ (level_mem_Icc b.2), Q.φ_level, hb']⟩
  plaque_upward := D.plaque_upward
  strand_contDiff := Q.strand_contDiff
  framing_contDiff := Q.framing_contDiff
  plaque_contDiff := D.plaque_contDiff
  framing_independent r s hs := by
    obtain ⟨c, hc, hd⟩ := Q.deriv_eq r s hs
    rw [hd, Q.framing_eq r s hs]
    exact linearIndependent_smul_left (D.framing_independent r _ ((Q.bijOn r).mapsTo hs)) hc.ne'
  plaque_immersion := D.plaque_immersion
  annular_periodic := Q.periodic
  strand_injective r r' s s' hs hs' h := by
    rw [Q.strand_eq r s hs, Q.strand_eq r' s' hs'] at h
    have hφs := (Q.bijOn r).mapsTo hs
    have hφs' := (Q.bijOn r').mapsTo hs'
    obtain ⟨rfl, h2⟩ := D.strand_injective r r' _ _ hφs hφs' h
    refine ⟨rfl, ?_⟩
    rcases h2 with h2 | ⟨h2, h3⟩
    · exact Or.inl ((Q.bijOn r).injOn hs hs' h2)
    · right
      refine ⟨h2, ?_⟩
      have h4 : (Q.φ r s = 0 ∧ Q.φ r s' = 1) ∨ (Q.φ r s = 1 ∧ Q.φ r s' = 0) := by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 h3 with h5 | h5
        · right
          exact ⟨by linarith [hφs.2, hφs'.1], by linarith [hφs.2, hφs'.1]⟩
        · left
          exact ⟨by linarith [hφs.1, hφs'.2], by linarith [hφs.1, hφs'.2]⟩
      rcases h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · have e1 : s = level false := Q.eq_level_of_φ_eq hs (by rw [h5]; rfl)
        have e2 : s' = level true := Q.eq_level_of_φ_eq hs' (by rw [h6]; rfl)
        rw [e1, e2]; simp [level]
      · have e1 : s = level true := Q.eq_level_of_φ_eq hs (by rw [h5]; rfl)
        have e2 : s' = level false := Q.eq_level_of_φ_eq hs' (by rw [h6]; rfl)
        rw [e1, e2]; simp [level]
  plaque_injective := D.plaque_injective
  strand_plaque r c s q hs hq h := by
    rw [Q.strand_eq r s hs] at h
    obtain ⟨e, top, h1, h2, h3⟩ := D.strand_plaque r c _ q ((Q.bijOn r).mapsTo hs) hq h
    exact ⟨e, top, h1, Q.eq_level_of_φ_eq hs h2, h3⟩
  legs_attached c top := by
    obtain ⟨xs, hs, hx, hall⟩ := D.legs_attached c top
    refine ⟨xs, hs, hx, hall.imp ?_⟩
    rintro b x ⟨h1, ⟨a, bb, hbb, h2⟩, h3⟩
    obtain ⟨c', hc', hd⟩ := Q.deriv_eq b.1 _ (level_mem_Icc b.2)
    refine ⟨by rw [Q.strand_eq b.1 _ (level_mem_Icc b.2), Q.φ_level, h1],
      ⟨c' * a, c' * bb, mul_pos hc' hbb, ?_⟩,
      by rw [Q.framing_eq b.1 _ (level_mem_Icc b.2), Q.φ_level]; exact h3⟩
    rw [hd, Q.φ_level, smul_comm, h2, smul_add, smul_smul, smul_smul, mul_assoc]
  strand_mem_openCube r s hs h := by
    rw [Q.strand_eq r s hs]
    exact D.strand_mem_openCube r _ ((Q.bijOn r).mapsTo hs)
      fun e he heq => h e he (Q.eq_level_of_φ_eq hs heq)
  plaque_mem_openCube := D.plaque_mem_openCube
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3⟩ := D.free_end b hb
    exact ⟨top, a, ha, h1, h2, Q.vertical b hb top a.1 a.2.1 h3⟩

theorem figure_diagram : Q.diagram.figure = D.figure := by
  refine Prod.ext ?_ rfl
  ext z
  constructor
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    obtain ⟨c', hc', hd⟩ := Q.deriv_eq r s hs
    refine ⟨r, Q.φ r s, (Q.bijOn r).mapsTo hs, a * c', mul_pos ha hc', b, hb, c * c', ?_⟩
    show (Q.strand r s, (a * outward (D.graph.dir r)) • deriv (Q.strand r) s,
      b • Q.framing r s + c • deriv (Q.strand r) s, D.colouring.ribbon r) = _
    rw [hd, Q.strand_eq r s hs, Q.framing_eq r s hs, smul_smul, smul_smul]
    congr 3
    ring
  · rintro ⟨r, u, hu, a, ha, b, hb, c, rfl⟩
    obtain ⟨s, hs, rfl⟩ := (Q.bijOn r).surjOn hu
    obtain ⟨c', hc', hd⟩ := Q.deriv_eq r s hs
    refine ⟨r, s, hs, a / c', div_pos ha hc', b, hb, c / c', ?_⟩
    show _ = (Q.strand r s, (a / c' * outward (D.graph.dir r)) • deriv (Q.strand r) s,
      b • Q.framing r s + (c / c') • deriv (Q.strand r) s, D.colouring.ribbon r)
    rw [hd, Q.strand_eq r s hs, Q.framing_eq r s hs, smul_smul, smul_smul]
    have e1 : a / c' * outward (D.graph.dir r) * c' = a * outward (D.graph.dir r) := by
      field_simp
    have e2 : c / c' * c' = c := by field_simp
    rw [e1, e2]

end Diagram.Reparam

/-! ### Straight ends -/

theorem outward_mul_self (e : Bool) : outward e * outward e = 1 := by
  cases e <;> simp [outward]

/-- The sign of a direction compared with an end, times the sign of the end, is the sign of the
direction. -/
theorem outward_beq_mul_outward (b e : Bool) : outward (b == e) * outward e = outward b := by
  cases b <;> cases e <;> simp [outward]

theorem outward_ne_zero (e : Bool) : outward e ≠ 0 := by
  cases e <;> simp [outward]

theorem level_not (e : Bool) : level (!e) = level e - outward e := by
  cases e <;> simp [level, outward]

/-- The parameter of a ribbon at the signed distance `τ` from its end `e`, counted positively
beyond the end: the parameters of the ribbon are those with `τ ∈ [-1, 0]`. -/
def fromEnd (e : Bool) (τ : ℝ) : ℝ := level e + outward e * τ

/-- The signed distance of the parameter `s` from the end `e` of a ribbon. -/
def toEnd (e : Bool) (s : ℝ) : ℝ := outward e * (s - level e)

theorem toEnd_fromEnd (e : Bool) (τ : ℝ) : toEnd e (fromEnd e τ) = τ := by
  unfold toEnd fromEnd
  rw [add_sub_cancel_left, ← mul_assoc, outward_mul_self, one_mul]

theorem fromEnd_toEnd (e : Bool) (s : ℝ) : fromEnd e (toEnd e s) = s := by
  unfold toEnd fromEnd
  rw [← mul_assoc, outward_mul_self, one_mul]
  ring

theorem fromEnd_mem {e : Bool} {τ : ℝ} (hτ : τ ∈ Icc (-1 : ℝ) 0) : fromEnd e τ ∈ Icc (0 : ℝ) 1 := by
  cases e <;> simp only [fromEnd, level, outward, mem_Icc] at * <;> constructor <;>
    simp <;> linarith [hτ.1, hτ.2]

theorem toEnd_mem {e : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : toEnd e s ∈ Icc (-1 : ℝ) 0 := by
  cases e <;> simp only [toEnd, level, outward, mem_Icc] at * <;> constructor <;>
    simp <;> linarith [hs.1, hs.2]

theorem toEnd_level (e : Bool) : toEnd e (level e) = 0 := by simp [toEnd]

theorem toEnd_level_not (e : Bool) : toEnd e (level (!e)) = -1 := by
  rw [toEnd, level_not]
  have := outward_mul_self e
  linarith

theorem fromEnd_zero (e : Bool) : fromEnd e 0 = level e := by simp [fromEnd]

theorem fromEnd_neg_one (e : Bool) : fromEnd e (-1) = level (!e) := by
  rw [fromEnd, level_not]; ring

theorem continuous_toEnd (e : Bool) : Continuous (toEnd e) := by
  unfold toEnd; fun_prop

theorem continuous_fromEnd (e : Bool) : Continuous (fromEnd e) := by
  unfold fromEnd; fun_prop

theorem contDiff_toEnd (e : Bool) : ContDiff ℝ ∞ (toEnd e) := by
  unfold toEnd; fun_prop

theorem contDiff_fromEnd (e : Bool) : ContDiff ℝ ∞ (fromEnd e) := by
  unfold fromEnd; fun_prop

theorem hasDerivAt_toEnd (e : Bool) (s : ℝ) : HasDerivAt (toEnd e) (outward e) s := by
  unfold toEnd
  simpa using ((hasDerivAt_id s).sub_const (level e)).const_mul (outward e)

theorem hasDerivAt_fromEnd (e : Bool) (τ : ℝ) : HasDerivAt (fromEnd e) (outward e) τ := by
  unfold fromEnd
  simpa using ((hasDerivAt_id τ).const_mul (outward e)).const_add (level e)

/-- The data of a vertical end are determined by the curve and the framing. -/
theorem IsVerticalEnd.unique {γ ν : ℝ → ℝ × ℝ × ℝ} {e top top' : Bool} {p v p' v' : ℝ × ℝ}
    (h : IsVerticalEnd γ ν e top p v) (h' : IsVerticalEnd γ ν e top' p' v') :
    top = top' ∧ p = p' ∧ v = v' := by
  have h1 := h.1.symm.trans h'.1
  have h2 := h.2.1.symm.trans h'.2.1
  simp only [Prod.mk.injEq] at h1 h2
  exact ⟨level_injective h1.2.2, Prod.ext h1.1 h1.2.1, Prod.ext h2.1 h2.2.1⟩

/-- A vertical end stays vertical when the curve and the framing are changed away from it. -/
theorem IsVerticalEnd.congr {γ ν γ' ν' : ℝ → ℝ × ℝ × ℝ} {e top : Bool} {p v : ℝ × ℝ}
    (h : IsVerticalEnd γ ν e top p v) (hγ : ∀ᶠ s in 𝓝 (level e), γ' s = γ s ∧ ν' s = ν s) :
    IsVerticalEnd γ' ν' e top p v := by
  have h0 := hγ.self_of_nhds
  refine ⟨by rw [h0.1, h.1], by rw [h0.2, h.2.1], ?_⟩
  filter_upwards [h.2.2, hγ.filter_mono nhdsWithin_le_nhds] with s hs hs'
  rw [hs'.1, hs'.2, h0.2]
  exact hs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- A ribbon of a diagram is straight at its free end `e`, which lies over the point `p` of the
face `top` with framing `v`: for all parameters near the end, also beyond it, the curve is the
vertical line through the point at unit speed, and the framing is constant. -/
def IsStraightEnd (γ ν : ℝ → ℝ × ℝ × ℝ) (e top : Bool) (p v : ℝ × ℝ) : Prop :=
  ∀ᶠ t in 𝓝 (0 : ℝ), γ (fromEnd e t) = (p.1, p.2, level top + outward top * t) ∧
    ν (fromEnd e t) = (v.1, v.2, 0)

theorem IsStraightEnd.isVerticalEnd {γ ν : ℝ → ℝ × ℝ × ℝ} {e top : Bool} {p v : ℝ × ℝ}
    (h : IsStraightEnd γ ν e top p v) : IsVerticalEnd γ ν e top p v := by
  have h0 := h.self_of_nhds
  rw [fromEnd_zero] at h0
  have ht : Tendsto (toEnd e) (𝓝 (level e)) (𝓝 0) := by
    have := (continuous_toEnd e).continuousAt (x := level e)
    rwa [ContinuousAt, toEnd_level] at this
  refine ⟨by rw [h0.1]; simp, h0.2, ?_⟩
  have h1 := ht.eventually h
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with s hs
  rw [fromEnd_toEnd] at hs
  rw [hs.1, hs.2, h0.2]
  exact ⟨rfl, rfl, rfl⟩

theorem IsStraightEnd.congr {γ ν γ' ν' : ℝ → ℝ × ℝ × ℝ} {e top : Bool} {p v : ℝ × ℝ}
    (h : IsStraightEnd γ ν e top p v) (hγ : ∀ᶠ s in 𝓝 (level e), γ' s = γ s ∧ ν' s = ν s) :
    IsStraightEnd γ' ν' e top p v := by
  have ht : Tendsto (fromEnd e) (𝓝 0) (𝓝 (level e)) := by
    have := (continuous_fromEnd e).continuousAt (x := 0)
    rwa [ContinuousAt, fromEnd_zero] at this
  filter_upwards [h, ht.eventually hγ] with t ht1 ht2
  rw [ht2.1, ht2.2]
  exact ht1

/-- One ribbon of a diagram is reparametrised so as to be straight at its free end `e`. -/
theorem Diagram.exists_straight_ribbon_end (D : Diagram A B) (r : Fin D.graph.ribbons)
    (e : Bool) {top : Bool} {p v : ℝ × ℝ}
    (hv : IsVerticalEnd (D.strand r) (D.framing r) e top p v) :
    ∃ (γ' ν' : ℝ → ℝ × ℝ × ℝ) (φ : ℝ → ℝ), ContDiff ℝ ∞ γ' ∧ ContDiff ℝ ∞ ν' ∧
      BijOn φ (Icc 0 1) (Icc 0 1) ∧ φ (level e) = level e ∧ φ (level (!e)) = level (!e) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, γ' s = D.strand r (φ s) ∧ ν' s = D.framing r (φ s) ∧
        ∃ c > (0 : ℝ), deriv γ' s = c • deriv (D.strand r) (φ s)) ∧
      (∀ᶠ s in 𝓝 (level (!e)), γ' s = D.strand r s ∧ ν' s = D.framing r s) ∧
      IsStraightEnd γ' ν' e top p v := by
  have hγd : Differentiable ℝ (D.strand r) := (D.strand_contDiff r).differentiable (by simp)
  set G : ℝ → ℝ × ℝ × ℝ := fun τ => D.strand r (fromEnd e τ) with hG
  set N : ℝ → ℝ × ℝ × ℝ := fun τ => D.framing r (fromEnd e τ) with hN
  have hGsm : ContDiff ℝ ∞ G := (D.strand_contDiff r).comp (contDiff_fromEnd e)
  have hNsm : ContDiff ℝ ∞ N := (D.framing_contDiff r).comp (contDiff_fromEnd e)
  have hGderiv : ∀ τ, HasDerivAt G (outward e • deriv (D.strand r) (fromEnd e τ)) τ := fun τ =>
    HasDerivAt.scomp τ (hγd _).hasDerivAt (hasDerivAt_fromEnd e τ)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hv.2.2
  set η : ℝ := min (ε / 2) (1 / 2) with hη
  have hηpos : 0 < η := lt_min (by linarith) (by norm_num)
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have hηε : η < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hmemI : ∀ τ ∈ Icc (-η) 0, fromEnd e τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    fromEnd_mem ⟨by linarith [hτ.1], hτ.2⟩
  have hP : ∀ τ ∈ Icc (-η) 0, (G τ).1 = p.1 ∧ (G τ).2.1 = p.2 ∧ N τ = (v.1, v.2, 0) := by
    intro τ hτ
    have h1 : fromEnd e τ ∈ Metric.ball (level e) ε ∩ Icc 0 1 := by
      refine ⟨?_, hmemI τ hτ⟩
      rw [Metric.mem_ball, Real.dist_eq]
      have : fromEnd e τ - level e = outward e * τ := by unfold fromEnd; ring
      rw [this, abs_mul]
      have h2 : |outward e| = 1 := by cases e <;> simp [outward]
      rw [h2, one_mul, abs_lt]
      constructor <;> linarith [hτ.1, hτ.2]
    obtain ⟨h31, h32, h33⟩ := hball h1
    refine ⟨h31, h32, ?_⟩
    show D.framing r (fromEnd e τ) = _
    rw [h33, hv.2.1]
  have hz : (G 0).2.2 = level top := by
    simp only [hG, fromEnd_zero, hv.1]
  have hin : ∀ τ ∈ Ico (-η) 0, outward top * ((G τ).2.2 - level top) < 0 := by
    intro τ hτ
    have hs := hmemI τ ⟨hτ.1, hτ.2.le⟩
    have hne : ∀ e', D.graph.IsFree (r, e') → fromEnd e τ ≠ level e' := by
      intro e' _ heq
      have h1 : toEnd e (fromEnd e τ) = toEnd e (level e') := by rw [heq]
      rw [toEnd_fromEnd] at h1
      by_cases hee : e' = e
      · rw [hee, toEnd_level] at h1
        exact absurd h1 hτ.2.ne
      · have : e' = !e := by cases e <;> cases e' <;> simp_all
        rw [this, toEnd_level_not] at h1
        linarith [hτ.1]
    have hcube := D.strand_mem_openCube r _ hs hne
    have hz' : (G τ).2.2 ∈ Ioo (0 : ℝ) 1 := hcube.2
    cases top <;> simp only [outward, level] <;> simp <;> linarith [hz'.1, hz'.2]
  have hreg : ∀ τ ∈ Icc (-η) 0, deriv G τ ≠ 0 := by
    intro τ hτ
    rw [(hGderiv τ).deriv]
    have h1 : deriv (D.strand r) (fromEnd e τ) ≠ 0 :=
      (D.framing_independent r _ (hmemI τ hτ)).ne_zero 0
    exact smul_ne_zero (outward_ne_zero e) h1
  obtain ⟨G', N', ψ, a, ha, hG'sm, hN'sm, hlow, hstr, hψ, hψ0, hψ1, hrel⟩ :=
    exists_straight_end hGsm hNsm (outward_mul_self top) hηpos hη2 (fun τ hτ => (hP τ hτ).1)
      (fun τ hτ => (hP τ hτ).2.1) (fun τ hτ => (hP τ hτ).2.2) hz hin hreg
  refine ⟨fun s => G' (toEnd e s), fun s => N' (toEnd e s), fun s => fromEnd e (ψ (toEnd e s)),
    hG'sm.comp (contDiff_toEnd e), hN'sm.comp (contDiff_toEnd e), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact fromEnd_mem (hψ.mapsTo (toEnd_mem hs))
  · intro s hs s' hs' hEq
    have h1 : toEnd e (fromEnd e (ψ (toEnd e s))) = toEnd e (fromEnd e (ψ (toEnd e s'))) :=
      congrArg (toEnd e) hEq
    rw [toEnd_fromEnd, toEnd_fromEnd] at h1
    have h2 := hψ.injOn (toEnd_mem hs) (toEnd_mem hs') h1
    have h3 := congrArg (fromEnd e) h2
    rwa [fromEnd_toEnd, fromEnd_toEnd] at h3
  · intro u hu
    obtain ⟨τ, hτ, hτu⟩ := hψ.surjOn (toEnd_mem (e := e) hu)
    refine ⟨fromEnd e τ, fromEnd_mem hτ, ?_⟩
    simp only [toEnd_fromEnd, hτu, fromEnd_toEnd]
  · simp only [toEnd_level, hψ0, fromEnd_zero]
  · simp only [toEnd_level_not, hψ1, fromEnd_neg_one]
  · intro s hs
    obtain ⟨h1, h2, c, hc, h3⟩ := hrel _ (toEnd_mem hs)
    refine ⟨h1, h2, c, hc, ?_⟩
    have hd1 : HasDerivAt (fun s => G' (toEnd e s)) (outward e • deriv G' (toEnd e s)) s :=
      HasDerivAt.scomp s ((hG'sm.differentiable (by simp)) _).hasDerivAt (hasDerivAt_toEnd e s)
    rw [hd1.deriv, h3, (hGderiv _).deriv, smul_smul, smul_smul]
    congr 1
    have := outward_mul_self e
    calc outward e * c * outward e = c * (outward e * outward e) := by ring
      _ = c := by rw [this, mul_one]
  · have ht : Tendsto (toEnd e) (𝓝 (level (!e))) (𝓝 (-1)) := by
      have := (continuous_toEnd e).continuousAt (x := level (!e))
      rwa [ContinuousAt, toEnd_level_not] at this
    have ha1 : (-1 : ℝ) < a := by linarith [ha.1]
    filter_upwards [ht.eventually (Iio_mem_nhds ha1)] with s hs
    have := hlow _ hs
    simp only [hG, hN, fromEnd_toEnd] at this
    exact this
  · filter_upwards [hstr] with t ht
    simp only [toEnd_fromEnd]
    exact ht

/-- All ribbons of a diagram are reparametrised so as to be straight at their free ends `e`;
near their other ends nothing changes. -/
theorem Diagram.exists_reparam_straight (D : Diagram A B) (e : Bool) :
    ∃ Q : D.Reparam,
      (∀ r, D.graph.IsFree (r, e) → ∀ top p v,
        IsVerticalEnd (D.strand r) (D.framing r) e top p v →
          IsStraightEnd (Q.strand r) (Q.framing r) e top p v) ∧
      ∀ r, ∀ᶠ s in 𝓝 (level (!e)), Q.strand r s = D.strand r s ∧ Q.framing r s = D.framing r s := by
  have key : ∀ r : Fin D.graph.ribbons, ∃ (γ' ν' : ℝ → ℝ × ℝ × ℝ) (φ : ℝ → ℝ),
      ContDiff ℝ ∞ γ' ∧ ContDiff ℝ ∞ ν' ∧
      BijOn φ (Icc 0 1) (Icc 0 1) ∧ φ (level e) = level e ∧ φ (level (!e)) = level (!e) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, γ' s = D.strand r (φ s) ∧ ν' s = D.framing r (φ s) ∧
        ∃ c > (0 : ℝ), deriv γ' s = c • deriv (D.strand r) (φ s)) ∧
      (∀ᶠ s in 𝓝 (level (!e)), γ' s = D.strand r s ∧ ν' s = D.framing r s) ∧
      (D.graph.IsFree (r, e) → ∀ top p v, IsVerticalEnd (D.strand r) (D.framing r) e top p v →
        IsStraightEnd γ' ν' e top p v) ∧
      (D.graph.annular r = true → γ' = D.strand r ∧ ν' = D.framing r) := by
    intro r
    by_cases hfree : D.graph.IsFree (r, e)
    · obtain ⟨top, a, _, _, _, hv⟩ := D.free_end (r, e) hfree
      obtain ⟨γ', ν', φ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := D.exists_straight_ribbon_end r e hv
      refine ⟨γ', ν', φ, h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
      · intro _ top' p' v' hv'
        obtain ⟨rfl, rfl, rfl⟩ := hv.unique hv'
        exact h8
      · intro hann
        exact absurd hann (by rw [hfree.1]; simp)
    · exact ⟨D.strand r, D.framing r, id, D.strand_contDiff r, D.framing_contDiff r,
        ⟨fun s hs => hs, fun s _ s' _ h => h, fun u hu => ⟨u, hu, rfl⟩⟩, rfl, rfl,
        fun s _ => ⟨rfl, rfl, 1, one_pos, by rw [one_smul]; rfl⟩,
        Eventually.of_forall fun s => ⟨rfl, rfl⟩, fun h => absurd h hfree, fun _ => ⟨rfl, rfl⟩⟩
  choose γ' ν' φ h1 h2 h3 h4 h5 h6 h7 h8 h9 using key
  have hφ0 : ∀ r, φ r 0 = 0 := by
    intro r
    cases e
    · exact h4 r
    · exact h5 r
  have hφ1 : ∀ r, φ r 1 = 1 := by
    intro r
    cases e
    · exact h5 r
    · exact h4 r
  refine ⟨⟨γ', ν', φ, h1, h2, h3, hφ0, hφ1, fun r s hs => (h6 r s hs).1,
    fun r s hs => (h6 r s hs).2.1, fun r s hs => (h6 r s hs).2.2, ?_, ?_⟩, h8, h7⟩
  · intro r hr
    rw [(h9 r hr).1, (h9 r hr).2]
    exact D.annular_periodic r hr
  · rintro ⟨r, e'⟩ hb top p v hv
    by_cases hee : e' = e
    · subst hee
      exact (h8 r hb top p v hv).isVerticalEnd
    · have : e' = !e := by cases e <;> cases e' <;> simp_all
      subst this
      exact hv.congr (h7 r)

/-- A diagram has straight ends: near each free end, every ribbon is the vertical line through
a point of the boundary, run through at unit speed, with constant framing. -/
def Diagram.IsStraight (D : Diagram A B) : Prop :=
  ∀ b, D.graph.IsFree b → ∃ top, ∃ a ∈ (if top then B else A).pts,
    D.colouring.ribbon b.1 = a.2.2.1 ∧ a.2.2.2 = D.graph.upward b top ∧
      IsStraightEnd (D.strand b.1) (D.framing b.1) b.2 top a.1 a.2.1

/-- Every diagram has the figure of a diagram with straight ends. -/
theorem Diagram.exists_isStraight (D : Diagram A B) :
    ∃ D' : Diagram A B, D'.figure = D.figure ∧ D'.IsStraight := by
  obtain ⟨Q₁, hQ₁, -⟩ := D.exists_reparam_straight false
  obtain ⟨Q₂, hQ₂, hQ₂'⟩ := Q₁.diagram.exists_reparam_straight true
  refine ⟨Q₂.diagram, Q₂.figure_diagram.trans Q₁.figure_diagram, ?_⟩
  rintro ⟨r, e⟩ hb
  obtain ⟨top, a, ha, hcol, hdir, hv⟩ := D.free_end (r, e) hb
  refine ⟨top, a, ha, hcol, hdir, ?_⟩
  cases e
  · exact (hQ₁ r hb top a.1 a.2.1 hv).congr (hQ₂' r)
  · exact hQ₂ r hb top a.1 a.2.1 (Q₁.vertical (r, true) hb top a.1 a.2.1 hv)

end RibbonGraphB
