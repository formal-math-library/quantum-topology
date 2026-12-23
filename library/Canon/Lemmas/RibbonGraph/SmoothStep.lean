import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Smooth steps and smooth increasing interpolation

Tools for reparametrising heights and paths: a smooth monotone step between two levels, and
the gluing of two smooth increasing functions into one smooth increasing function.
-/

open scoped ContDiff

namespace RibbonGraphB

/-- A smooth monotone step: `0` on `(-∞, a]` and `1` on `[b, ∞)` (for `a < b`). -/
noncomputable def smoothStep (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a))

/-- The smooth step is infinitely differentiable. -/
theorem contDiff_smoothStep (a b : ℝ) : ContDiff ℝ ∞ (smoothStep a b) := by
  unfold smoothStep
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The smooth step vanishes to the left of `a`. -/
theorem smoothStep_of_le {a b t : ℝ} (hab : a < b) (h : t ≤ a) : smoothStep a b t = 0 := by
  unfold smoothStep
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- The smooth step equals one to the right of `b`. -/
theorem smoothStep_of_ge {a b t : ℝ} (hab : a < b) (h : b ≤ t) : smoothStep a b t = 1 := by
  unfold smoothStep
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The smooth step is nonnegative. -/
theorem smoothStep_nonneg (a b t : ℝ) : 0 ≤ smoothStep a b t :=
  Real.smoothTransition.nonneg _

/-- The smooth step is at most one. -/
theorem smoothStep_le_one (a b t : ℝ) : smoothStep a b t ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The smooth step is monotone when `a < b`. -/
theorem monotone_smoothStep {a b : ℝ} (hab : a < b) : Monotone (smoothStep a b) := by
  intro s t hst
  unfold smoothStep
  apply Real.smoothTransition.monotone
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- The derivative of the smooth step is nonnegative when `a < b`. -/
theorem deriv_smoothStep_nonneg {a b : ℝ} (hab : a < b) (t : ℝ) :
    0 ≤ deriv (smoothStep a b) t :=
  (monotone_smoothStep hab).deriv_nonneg

end RibbonGraphB

namespace RibbonGraphB

/-- The derivative of the smooth step vanishes to the left of `a`. -/
theorem deriv_smoothStep_of_lt {a b t : ℝ} (hab : a < b) (h : t < a) :
    deriv (smoothStep a b) t = 0 := by
  have : smoothStep a b =ᶠ[nhds t] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds h] with s hs
    exact smoothStep_of_le hab (le_of_lt hs)
  rw [this.deriv_eq]
  simp

/-- The derivative of the smooth step vanishes to the right of `b`. -/
theorem deriv_smoothStep_of_gt {a b t : ℝ} (hab : a < b) (h : b < t) :
    deriv (smoothStep a b) t = 0 := by
  have : smoothStep a b =ᶠ[nhds t] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds h] with s hs
    exact smoothStep_of_ge hab (le_of_lt hs)
  rw [this.deriv_eq]
  simp

/-- Gluing of increasing functions: if `f` and `g` are smooth with positive derivative and
`f a < g b` for some `a < b`, there is a smooth function with positive derivative that agrees
with `f` on `(-∞, a]` and with `g` on `[b, ∞)`. -/
theorem exists_smooth_increasing_glue {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hf' : ∀ t, 0 < deriv f t) (hg' : ∀ t, 0 < deriv g t)
    {a b : ℝ} (hab : a < b) (hfg : f a < g b) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧ (∀ t, t ≤ a → h t = f t) ∧
      ∀ t, b ≤ t → h t = g t := by
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hfmono : StrictMono f := strictMono_of_deriv_pos hf'
  have hgmono : StrictMono g := strictMono_of_deriv_pos hg'
  set c : ℝ := (f a + g b) / 2 with hc
  set ε : ℝ := (g b - f a) / 4 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  -- a point `a'` close to `a` where `f` is still below `c - ε`
  obtain ⟨a', ha'1, ha'2, ha'3⟩ : ∃ a', a < a' ∧ a' < (a + b) / 2 ∧ f a' < f a + ε := by
    have hcont : ContinuousAt f a := hfd.continuous.continuousAt
    have h1 : ∀ᶠ s in nhds a, f s < f a + ε :=
      hcont.eventually (Iio_mem_nhds (by linarith))
    have h2 : ∀ᶠ s in nhdsWithin a (Set.Ioi a), f s < f a + ε := h1.filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ s in nhdsWithin a (Set.Ioi a), s < (a + b) / 2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : a < (a + b) / 2))
    have h4 : ∀ᶠ s in nhdsWithin a (Set.Ioi a), a < s := eventually_mem_nhdsWithin
    obtain ⟨s, hs1, hs2, hs3⟩ := (h4.and (h3.and h2)).exists
    exact ⟨s, hs1, hs2, hs3⟩
  obtain ⟨b', hb'1, hb'2, hb'3⟩ : ∃ b', (a + b) / 2 < b' ∧ b' < b ∧ g b - ε < g b' := by
    have hcont : ContinuousAt g b := hgd.continuous.continuousAt
    have h1 : ∀ᶠ s in nhds b, g b - ε < g s :=
      hcont.eventually (Ioi_mem_nhds (by linarith))
    have h2 : ∀ᶠ s in nhdsWithin b (Set.Iio b), g b - ε < g s := h1.filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ s in nhdsWithin b (Set.Iio b), (a + b) / 2 < s :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : (a + b) / 2 < b))
    have h4 : ∀ᶠ s in nhdsWithin b (Set.Iio b), s < b := eventually_mem_nhdsWithin
    obtain ⟨s, hs1, hs2, hs3⟩ := (h4.and (h3.and h2)).exists
    exact ⟨s, hs2, hs1, hs3⟩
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
  -- bounds of `m` on `[a, b]`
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
    have h1 : f t ≤ f a' := hfmono.monotone ht2
    have h2 := hmlow t ht1
    have h3 : f a + ε = c - ε := by rw [hc, hε]; ring
    linarith
  have hmg : ∀ t, b' ≤ t → t ≤ b → m t ≤ g t := by
    intro t ht1 ht2
    have h1 : g b' ≤ g t := hgmono.monotone ht1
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
  · intro t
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
    have hs21 : σ₂ t ≤ σ₁ t := by
      rcases le_or_gt t b' with h | h
      · rw [hσ₂, smoothStep_of_le hb'b h]; exact hs1
      · rw [hσ₁, smoothStep_of_ge haa' (by linarith)]; exact smoothStep_le_one _ _ _
    have hA : 0 ≤ deriv σ₁ t * (m t - f t) := by
      rcases lt_or_ge t a with h | h
      · rw [hσ₁, deriv_smoothStep_of_lt haa' h]; simp
      · rcases le_or_gt t a' with h' | h'
        · exact mul_nonneg (deriv_smoothStep_nonneg haa' t) (by linarith [hfm t h h'])
        · rw [hσ₁, deriv_smoothStep_of_gt haa' h']; simp
    have hB : 0 ≤ deriv σ₂ t * (g t - m t) := by
      rcases lt_or_ge t b' with h | h
      · rw [hσ₂, deriv_smoothStep_of_lt hb'b h]; simp
      · rcases le_or_gt t b with h' | h'
        · exact mul_nonneg (deriv_smoothStep_nonneg hb'b t) (by linarith [hmg t h h'])
        · rw [hσ₂, deriv_smoothStep_of_gt hb'b h']; simp
    have hC : 0 < (1 - σ₁ t) * deriv f t + (σ₁ t - σ₂ t) * η + σ₂ t * deriv g t := by
      have hfpos := hf' t
      have hgpos := hg' t
      set μ : ℝ := min (deriv f t) (min η (deriv g t)) with hμ
      have hμpos : 0 < μ := lt_min hfpos (lt_min hηpos hgpos)
      have h1 : μ ≤ deriv f t := min_le_left _ _
      have h2 : μ ≤ η := le_trans (min_le_right _ _) (min_le_left _ _)
      have h3 : μ ≤ deriv g t := le_trans (min_le_right _ _) (min_le_right _ _)
      have e1 : (1 - σ₁ t) * μ ≤ (1 - σ₁ t) * deriv f t :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have e2 : (σ₁ t - σ₂ t) * μ ≤ (σ₁ t - σ₂ t) * η :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      have e3 : σ₂ t * μ ≤ σ₂ t * deriv g t := mul_le_mul_of_nonneg_left h3 hs2
      have e4 : (1 - σ₁ t) * μ + (σ₁ t - σ₂ t) * μ + σ₂ t * μ = μ := by ring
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

/-- A smooth cut-off function: for a compact set `S` and a disjoint closed set `Z` of a
finite-dimensional space there is a smooth function which is `1` near every point of `S` and
`0` near every point of `Z`. -/
theorem exists_contDiff_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S Z : Set E} (hS : IsCompact S) (hZ : IsClosed Z)
    (hd : Disjoint S Z) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (∀ x ∈ S, f =ᶠ[nhds x] fun _ => 1) ∧
      ∀ x ∈ Z, f =ᶠ[nhds x] fun _ => 0 := by
  obtain ⟨δ, hδ, hdisj⟩ := hd.exists_cthickenings hS hZ
  obtain ⟨f, hfs, hf, hfr⟩ :=
    (Metric.isClosed_cthickening (δ := δ) (E := Z)).isOpen_compl.exists_contDiff_support_eq
      (n := ⊤)
  obtain ⟨g, hgs, hg, hgr⟩ :=
    (Metric.isClosed_cthickening (δ := δ) (E := S)).isOpen_compl.exists_contDiff_support_eq
      (n := ⊤)
  have hf0 : ∀ x, 0 ≤ f x := fun x => (hfr (Set.mem_range_self x)).1
  have hg0 : ∀ x, 0 ≤ g x := fun x => (hgr (Set.mem_range_self x)).1
  have hfpos : ∀ x, x ∉ Metric.cthickening δ Z → 0 < f x := by
    intro x hx
    have : x ∈ Function.support f := by rw [hfs]; exact hx
    exact lt_of_le_of_ne (hf0 x) (Ne.symm this)
  have hgpos : ∀ x, x ∉ Metric.cthickening δ S → 0 < g x := by
    intro x hx
    have : x ∈ Function.support g := by rw [hgs]; exact hx
    exact lt_of_le_of_ne (hg0 x) (Ne.symm this)
  have hfz : ∀ x, x ∈ Metric.cthickening δ Z → f x = 0 := by
    intro x hx
    by_contra h
    have : x ∈ Function.support f := h
    rw [hfs] at this
    exact this hx
  have hgz : ∀ x, x ∈ Metric.cthickening δ S → g x = 0 := by
    intro x hx
    by_contra h
    have : x ∈ Function.support g := h
    rw [hgs] at this
    exact this hx
  have hsum : ∀ x, f x + g x ≠ 0 := by
    intro x
    by_cases hx : x ∈ Metric.cthickening δ Z
    · have : x ∉ Metric.cthickening δ S := fun h => Set.disjoint_left.1 hdisj h hx
      linarith [hgpos x this, hf0 x]
    · linarith [hfpos x hx, hg0 x]
  refine ⟨fun x => f x / (f x + g x), hf.div (hf.add hg) hsum, ?_, ?_⟩
  · intro x hx
    have hnhds : Metric.thickening δ S ∈ nhds x :=
      Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hδ S hx)
    filter_upwards [hnhds] with y hy
    have hy' : y ∈ Metric.cthickening δ S := Metric.thickening_subset_cthickening δ S hy
    have hyZ : y ∉ Metric.cthickening δ Z := fun h => Set.disjoint_left.1 hdisj hy' h
    rw [hgz y hy', add_zero, div_self (hfpos y hyZ).ne']
  · intro x hx
    have hnhds : Metric.thickening δ Z ∈ nhds x :=
      Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hδ Z hx)
    filter_upwards [hnhds] with y hy
    have hy' : y ∈ Metric.cthickening δ Z := Metric.thickening_subset_cthickening δ Z hy
    rw [hfz y hy', zero_div]

end RibbonGraphB
