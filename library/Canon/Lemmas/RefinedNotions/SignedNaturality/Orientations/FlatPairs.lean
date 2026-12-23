/-
Two families of circles that are straight in a chart.
-/
import Canon.Lemmas.FloerAnalysis.HS.ProductTriangleIndex
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointSmooth
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.SlideTurns

/-!
# Flat pairs

After a slide two circles cross two others in all four pairs, about one rectangle.  When the circles
are straight in a holomorphic coordinate near the rectangle, the scales and directions of the turns
are chosen such that there the scaled velocities are constant.

## Main definitions

* `RefinedNotions.SignedNaturality.IsFlatPair`: circles that are straight in a coordinate.
* `RefinedNotions.SignedNaturality.SlideTurns.IsFlat`: turns with constant scaled velocities.

## Main results

* `RefinedNotions.SignedNaturality.IsFlatPair.exists_slideTurns`: such turns.
-/

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily FarFloer.Signs
open FloerAnalysis FloerAnalysis.Orientation FloerAnalysis.IndexBridge
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

section Circle

variable {c : Circle → S} {χ : OpenPartialHomeomorph S ℂ}

omit [RiemannSurface S] in
/-- A smooth circle in a chart. -/
theorem contDiffOn_chart_circle (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ))
    (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    ContDiffOn ℝ ∞ (fun θ : ℝ => χ (c (Circle.exp θ))) {θ | c (Circle.exp θ) ∈ χ.source} := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact (contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas_real hχ)).comp hc.contMDiffOn
    fun θ hθ => hθ

omit [RiemannSurface S] in
/-- The velocity of a smooth circle in a chart is smooth. -/
theorem contDiffOn_chartVelocity
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ))
    (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    ContDiffOn ℝ ∞ (fun θ : ℝ => chartVelocity χ c (Circle.exp θ))
      {θ | c (Circle.exp θ) ∈ χ.source} := by
  have ho : IsOpen {θ : ℝ | c (Circle.exp θ) ∈ χ.source} :=
    χ.open_source.preimage hc.continuous
  refine ((contDiffOn_chart_circle hc hχ).deriv_of_isOpen ho (m := ∞) (by simp)).congr
    fun θ _ => ?_
  rw [chartVelocity]
  simp only [← Circle.exp_add]
  exact (deriv_comp_const_add (fun φ : ℝ => χ (c (Circle.exp φ))) θ 0).trans (by rw [add_zero])

/-- A function on the part of a smooth circle in a chart, cut off there, is smooth. -/
theorem contDiff_indicator_circle
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ))
    (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {K : Set ℂ} (hK : IsCompact K)
    (hKχ : K ⊆ χ.target) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ z ∉ K, ψ z = 0) {g : Circle → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun θ : ℝ => g (Circle.exp θ)) {θ | c (Circle.exp θ) ∈ χ.source}) :
    ContDiff ℝ ∞ fun θ : ℝ =>
      (c ⁻¹' χ.source).indicator (fun s => ψ (χ (c s)) * g s) (Circle.exp θ) := by
  refine contDiff_iff_contDiffAt.2 fun θ => ?_
  by_cases h : c (Circle.exp θ) ∈ χ.source
  · have ho : ∀ᶠ φ : ℝ in 𝓝 θ, c (Circle.exp φ) ∈ χ.source :=
      hc.continuous.continuousAt.eventually_mem (χ.open_source.mem_nhds h)
    refine (((hψ.comp_contDiffOn (contDiffOn_chart_circle hc hχ)).mul hg).contDiffAt
      ho).congr_of_eventuallyEq ?_
    filter_upwards [ho] with φ hφ
    exact indicator_of_mem (s := c ⁻¹' χ.source) hφ _
  · have hcl : IsClosed (χ.symm '' K) :=
      (hK.image_of_continuousOn (χ.continuousOn_symm.mono hKχ)).isClosed
    refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuous.continuousAt.eventually_mem (hcl.isOpen_compl.mem_nhds
      fun ⟨z, hz, e⟩ => h (e ▸ χ.map_target (hKχ hz)))] with φ hφ
    by_cases h' : Circle.exp φ ∈ c ⁻¹' χ.source
    · rw [indicator_of_mem h', h0 _ fun hK => hφ ⟨_, hK, χ.left_inv h'⟩, zero_mul]
    · exact indicator_of_notMem h' _

omit [RiemannSurface S] in
/-- The velocity in a chart is the derivative there. -/
theorem hasDerivAt_chart_circle (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ))
    (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {s : Circle} (hs : c s ∈ χ.source) :
    HasDerivAt (fun θ : ℝ => χ (c (s * Circle.exp θ))) (chartVelocity χ c s) 0 := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  have h := ((contDiffOn_chart_circle hc hχ).contDiffAt
    ((χ.open_source.preimage hc.continuous).mem_nhds hs)).differentiableAt (by simp)
  have h' : DifferentiableAt ℝ (fun φ : ℝ => χ (c (Circle.exp (θ + φ)))) 0 :=
    DifferentiableAt.comp (g := fun φ : ℝ => χ (c (Circle.exp φ))) 0 (by rwa [add_zero])
      (by fun_prop)
  simp only [← Circle.exp_add]
  rw [chartVelocity]
  simp only [← Circle.exp_add]
  exact h'.hasDerivAt

omit [RiemannSurface S] in
/-- A circle that stays on finitely many lines has its velocity along them. -/
theorem map_chartVelocity_eq_zero
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ))
    (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {s : Circle} (hs : c s ∈ χ.source) (L : ℂ →L[ℝ] ℝ)
    {F : Set ℝ} (hF : F.Finite) (h : ∀ᶠ u in 𝓝 s, L (χ (c u)) ∈ F) :
    L (chartVelocity χ c s) = 0 := by
  have h1 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_chart_circle hc hχ hs)
  have ht : Tendsto (fun θ : ℝ => s * Circle.exp θ) (𝓝 0) (𝓝 s) :=
    (continuous_const.mul Circle.exp.continuous).tendsto' _ _ (by simp)
  refine h1.unique ((hasDerivAt_const (0 : ℝ) (L (χ (c s)))).congr_of_eventuallyEq ?_)
  have h2 : ∀ᶠ r in 𝓝 (L (χ (c s))), r ∉ F \ {L (χ (c s))} :=
    (hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  have h3 : Tendsto (fun θ : ℝ => L (χ (c (s * Circle.exp θ)))) (𝓝 0) (𝓝 (L (χ (c s)))) := by
    simpa [Function.comp_def] using h1.continuousAt.tendsto
  filter_upwards [ht.eventually h, h3.eventually h2] with θ h4 h5
  by_contra h6
  exact h5 ⟨h4, h6⟩

end Circle

/-- A smooth function that is one on a rectangle and zero off a larger one. -/
theorem exists_rectBump {a a' b' b c c' e' e : ℝ} (h1 : a < a') (h2 : b' < b) (h3 : c < c')
    (h4 : e' < e) : ∃ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ z ∉ Icc a b ×ℂ Icc c e, ψ z = 0) ∧
      ∀ z ∈ Icc a' b' ×ℂ Icc c' e', ψ z = 1 := by
  obtain ⟨f, hf, hf', -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℂ) (n := ⊤)
    (s := Icc a' b' ×ℂ Icc c' e') (t := Icc a b ×ℂ Icc c e) (isClosed_Icc.reProdIm isClosed_Icc)
    (by
      rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
      exact fun z hz => ⟨⟨h1.trans_le hz.1.1, hz.1.2.trans_lt h2⟩, h3.trans_le hz.2.1,
        hz.2.2.trans_lt h4⟩)
  exact ⟨f, f.contMDiff.contDiff, hf', fun z hz => hf.self_of_nhdsSet z hz⟩

/-- A smooth scale of a circle that makes its velocity in a chart a unit vector in a rectangle,
and the height of this vector. -/
theorem exists_unitScale {c : Circle → S} {χ : OpenPartialHomeomorph S ℂ}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ)) (hv : ∀ s, velocity c s ≠ 0)
    (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {K : Set ℂ} (hK : IsCompact K)
    (hKχ : K ⊆ χ.target) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ z ∉ K, ψ z = 0) :
    ∃ l u : Circle → ℝ, (ContDiff ℝ ∞ fun θ : ℝ => l (Circle.exp θ)) ∧
      (ContDiff ℝ ∞ fun θ : ℝ => u (Circle.exp θ)) ∧ ∀ s, c s ∈ χ.source → ψ (χ (c s)) = 1 →
        Real.exp (l s) * ‖chartVelocity χ c s‖ = 1 ∧
          u s = (chartVelocity χ c s).im / ‖chartVelocity χ c s‖ := by
  have hne (s : Circle) (hs : c s ∈ χ.source) : chartVelocity χ c s ≠ 0 := by
    obtain ⟨h1, h2⟩ := chartVelocity_eq hχ (hc.of_le (by simp)) hs
    exact h2 ▸ mul_ne_zero h1 (hv s)
  have hV := contDiffOn_chartVelocity hc hχ
  have hn : ContDiffOn ℝ ∞ (fun θ : ℝ => ‖chartVelocity χ c (Circle.exp θ)‖)
      {θ | c (Circle.exp θ) ∈ χ.source} := hV.norm ℝ fun θ hθ => hne _ hθ
  have hn0 (θ : ℝ) (hθ : c (Circle.exp θ) ∈ χ.source) :
      ‖chartVelocity χ c (Circle.exp θ)‖ ≠ 0 := norm_ne_zero_iff.2 (hne _ hθ)
  refine ⟨_, _, contDiff_indicator_circle hc hχ hK hKχ hψ h0
      (g := fun s => -Real.log ‖chartVelocity χ c s‖) (hn.log hn0).neg,
    contDiff_indicator_circle hc hχ hK hKχ hψ h0
      (g := fun s => (chartVelocity χ c s).im / ‖chartVelocity χ c s‖)
      ((Complex.imCLM.contDiff.comp_contDiffOn hV).div hn hn0), fun s hs h1 => ?_⟩
  rw [indicator_of_mem (s := c ⁻¹' χ.source) hs, indicator_of_mem (s := c ⁻¹' χ.source) hs, h1,
    one_mul, one_mul, Real.exp_neg, Real.exp_log (norm_pos_iff.2 (hne s hs))]
  exact ⟨inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne s hs)), rfl⟩

/-- The window about the rectangle `[0, 2] × [0, 1]` of width `δ`. -/
def flatWindow (δ : ℝ) : Set ℂ :=
  Ioo (-δ) (2 + δ) ×ℂ Ioo (-δ) (1 + δ)

/-- Wider windows are larger. -/
theorem flatWindow_mono {ρ δ : ℝ} (h : ρ ≤ δ) : flatWindow ρ ⊆ flatWindow δ := fun z hz =>
  ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩

variable {d : ℕ} {a b : Fin d → Circle → S} {κ ς : Fin d} {δ : ℝ}
  {χ : OpenPartialHomeomorph S ℂ}

/-- Two families of circles are *flat* in the chart `χ`: there the circles `κ` and `ς` of the first
are the lines `1/2`, `1` and `0`, `2`, those of the second the heights `0` and `1`, they cross
nowhere else, and every other circle avoids the window and crosses only its partner. -/
structure IsFlatPair (a b : Fin d → Circle → S) (κ ς : Fin d) (δ : ℝ)
    (χ : OpenPartialHomeomorph S ℂ) : Prop where
  ne : κ ≠ ς
  pos : 0 < δ
  chart_mem : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S
  subset_target : flatWindow δ ⊆ χ.target
  kept : ∀ z ∈ flatWindow δ, χ.symm z ∈ range (a κ) ↔ z.re = 1 / 2 ∨ z.re = 1
  old : ∀ z ∈ flatWindow δ, χ.symm z ∈ range (a ς) ↔ z.re = 0 ∨ z.re = 2
  inner : ∀ z ∈ flatWindow δ, χ.symm z ∈ range (b κ) ↔ z.im = 0
  outer : ∀ z ∈ flatWindow δ, χ.symm z ∈ range (b ς) ↔ z.im = 1
  crossing : ∀ j k s t, (j = κ ∨ j = ς) → (k = κ ∨ k = ς) → a j s = b k t →
    a j s ∈ χ.symm '' flatWindow δ
  eq_or : ∀ j k s t, a j s = b k t → j = k ∨ (j = κ ∨ j = ς) ∧ (k = κ ∨ k = ς)
  disjoint : ∀ k, k ≠ κ → k ≠ ς → Disjoint (range (a k) ∪ range (b k)) (χ.symm '' flatWindow δ)
  /-- The circles above run to the left. -/
  re_neg : ∀ k s, (k = κ ∨ k = ς) → b k s ∈ χ.symm '' flatWindow δ →
    (chartVelocity χ (b k) s).re < 0
  /-- On the line `1` the circle `κ` runs in one direction. -/
  kept_turn : ∀ s t, a κ s ∈ χ.symm '' flatWindow δ → a κ t ∈ χ.symm '' flatWindow δ →
    (χ (a κ s)).re = 1 → (χ (a κ t)).re = 1 →
    0 < (chartVelocity χ (a κ) s).im * (chartVelocity χ (a κ) t).im
  /-- On the lines `0` and `2` the circle `ς` runs in opposite directions. -/
  old_turn : ∀ s t, a ς s ∈ χ.symm '' flatWindow δ → a ς t ∈ χ.symm '' flatWindow δ →
    (χ (a ς s)).re = 0 → (χ (a ς t)).re = 2 →
    (chartVelocity χ (a ς) s).im * (chartVelocity χ (a ς) t).im < 0

/-- The turns of a slide are *flat* in the chart `χ`: near the rectangle the scaled velocities of
the circles below are `i` times the opposite directions, those above minus one, and the circles
below are exchanged only there. -/
structure SlideTurns.IsFlat (T : SlideTurns a b κ ς) (δ : ℝ) (χ : OpenPartialHomeomorph S ℂ) :
    Prop where
  exp_lower_mul : ∀ k s, (k = κ ∨ k = ς) → a k s ∈ χ.symm '' flatWindow δ →
    Real.exp (T.lower k s) * chartVelocity χ (a k) s = -(Complex.I * T.direction k s)
  eq_one_or : ∀ k s, (k = κ ∨ k = ς) → a k s ∈ χ.symm '' flatWindow δ →
    T.direction k s = 1 ∨ T.direction k s = -1
  exp_upper_mul : ∀ k s, (k = κ ∨ k = ς) → b k s ∈ χ.symm '' flatWindow δ →
    Real.exp (T.upper k s) * chartVelocity χ (b k) s = -1
  exchange_eq_zero : ∀ s, b ς s ∉ χ.symm '' {z ∈ flatWindow δ | 0 < z.re ∧ z.re < 2} →
    T.exchange s = 0

namespace IsFlatPair

variable (h : IsFlatPair a b κ ς δ χ) (ha : IsSmoothFamily a) (hb : IsSmoothFamily b)
include h

omit [RiemannSurface S] in
/-- The points of the window. -/
theorem mem_image_iff {ε : ℝ} (hε : ε ≤ δ) {x : S} :
    x ∈ χ.symm '' flatWindow ε ↔ x ∈ χ.source ∧ χ x ∈ flatWindow ε := by
  have hsub := (flatWindow_mono hε).trans h.subset_target
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨χ.map_target (hsub hz), by rwa [χ.right_inv (hsub hz)]⟩
  · exact fun hx => ⟨_, hx.2, χ.left_inv hx.1⟩

omit [RiemannSurface S] in
/-- Near a point in the window a circle stays in it. -/
theorem eventually_mem {c : Circle → S} (hc : Continuous c) {s : Circle}
    (hs : c s ∈ χ.symm '' flatWindow δ) : ∀ᶠ u in 𝓝 s, c u ∈ χ.source ∧ χ (c u) ∈ flatWindow δ := by
  obtain ⟨h1, h2⟩ := (h.mem_image_iff le_rfl).1 hs
  have h3 : ∀ᶠ x in 𝓝 (c s), χ x ∈ flatWindow δ :=
    (χ.continuousAt h1).eventually_mem ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds h2)
  exact hc.continuousAt.eventually ((χ.open_source.eventually_mem h1).and h3)

omit [RiemannSurface S] in
/-- The velocities of the circles below are vertical in the window. -/
theorem re_chartVelocity (ha : IsSmoothFamily a) {k : Fin d} (hk : k = κ ∨ k = ς) {s : Circle}
    (hs : a k s ∈ χ.symm '' flatWindow δ) : (chartVelocity χ (a k) s).re = 0 := by
  have h1 := h.eventually_mem (ha.1.continuous k) hs
  have key (F : Set ℝ) (hF : F.Finite)
      (hmem : ∀ z ∈ flatWindow δ, χ.symm z ∈ range (a k) → z.re ∈ F) :
      (chartVelocity χ (a k) s).re = 0 :=
    map_chartVelocity_eq_zero (ha.2 k) h.chart_mem h1.self_of_nhds.1 Complex.reCLM hF
      (h1.mono fun u hu => hmem _ hu.2 ⟨u, (χ.left_inv hu.1).symm⟩)
  rcases hk with rfl | rfl
  · exact key {1 / 2, 1} (by simp) fun z hz hm => (h.kept z hz).1 hm
  · exact key {0, 2} (by simp) fun z hz hm => (h.old z hz).1 hm

omit [RiemannSurface S] in
/-- The velocities of the circles above are horizontal in the window. -/
theorem im_chartVelocity (hb : IsSmoothFamily b) {k : Fin d} (hk : k = κ ∨ k = ς) {s : Circle}
    (hs : b k s ∈ χ.symm '' flatWindow δ) : (chartVelocity χ (b k) s).im = 0 := by
  have h1 := h.eventually_mem (hb.1.continuous k) hs
  have key (r : ℝ) (hmem : ∀ z ∈ flatWindow δ, χ.symm z ∈ range (b k) → z.im = r) :
      (chartVelocity χ (b k) s).im = 0 :=
    map_chartVelocity_eq_zero (hb.2 k) h.chart_mem h1.self_of_nhds.1 Complex.imCLM
      (finite_singleton r) (h1.mono fun u hu => hmem _ hu.2 ⟨u, (χ.left_inv hu.1).symm⟩)
  rcases hk with rfl | rfl
  · exact key 0 fun z hz hm => (h.inner z hz).1 hm
  · exact key 1 fun z hz hm => (h.outer z hz).1 hm

/-- **Turns of a flat pair** that are flat in a smaller window. -/
theorem exists_slideTurns (ha : IsSmoothFamily a) (hb : IsSmoothFamily b) (hab : Crosses a b) :
    ∃ T : SlideTurns a b κ ς, T.IsFlat (δ / 4) χ := by
  have hδ := h.pos
  -- the cut-off functions
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := exists_rectBump (a := -(δ / 2)) (a' := -(δ / 4)) (b' := 2 + δ / 4)
    (b := 2 + δ / 2) (c := -(δ / 2)) (c' := -(δ / 4)) (e' := 1 + δ / 4) (e := 1 + δ / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨η, hη, hη0, hη1⟩ := exists_rectBump (a := 1 / 4) (a' := 1 / 2) (b' := 1)
    (b := 3 / 2) (c := 1 - δ / 2) (c' := 1) (e' := 1) (e := 1 + δ / 2)
    (by norm_num) (by norm_num) (by linarith) (by linarith)
  have hKψ : Icc (-(δ / 2)) (2 + δ / 2) ×ℂ Icc (-(δ / 2)) (1 + δ / 2) ⊆ χ.target := fun z hz =>
    h.subset_target ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1],
      by linarith [hz.2.2]⟩
  have hKη : Icc (1 / 4 : ℝ) (3 / 2) ×ℂ Icc (1 - δ / 2) (1 + δ / 2) ⊆ χ.target := fun z hz =>
    h.subset_target ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1],
      by linarith [hz.2.2]⟩
  have hsmall {c : Circle → S} {s : Circle} (hs : c s ∈ χ.symm '' flatWindow (δ / 4)) :
      c s ∈ χ.source ∧ ψ (χ (c s)) = 1 := by
    obtain ⟨h1, h2⟩ := (h.mem_image_iff (by linarith)).1 hs
    exact ⟨h1, hψ1 _ ⟨⟨h2.1.1.le, h2.1.2.le⟩, h2.2.1.le, h2.2.2.le⟩⟩
  have hmono : χ.symm '' flatWindow (δ / 4) ⊆ χ.symm '' flatWindow δ :=
    image_mono (flatWindow_mono (by linarith))
  -- the scales and directions of the circles
  choose l u hl hu hlu using fun k => exists_unitScale (ha.2 k) (ha.1.velocity_ne_zero k)
    h.chart_mem (isCompact_Icc.reProdIm isCompact_Icc) hKψ hψ hψ0
  choose l' u' hl' _ hlu' using fun k => exists_unitScale (hb.2 k) (hb.1.velocity_ne_zero k)
    h.chart_mem (isCompact_Icc.reProdIm isCompact_Icc) hKψ hψ hψ0
  choose m hm hm0 hm1 using fun k => exists_scaling
    ((FloerAnalysis.finite_crossings ha.1 hb.1 hab k k).image Prod.fst)
    (r := fun s => ‖velocity (b k) (Function.invFun (b k) (a k s))‖ / ‖velocity (a k) s‖)
    fun s _ => div_pos (norm_pos_iff.2 (hb.1.velocity_ne_zero _ _))
      (norm_pos_iff.2 (ha.1.velocity_ne_zero _ _))
  have hlow (k : Fin d) (hk : k = κ ∨ k = ς) (s : Circle)
      (hs : a k s ∈ χ.symm '' flatWindow (δ / 4)) :
      Real.exp (l k s) * chartVelocity χ (a k) s = Complex.I * u k s ∧
        (u k s = 1 ∨ u k s = -1) := by
    obtain ⟨h1, h2⟩ := hlu k s (hsmall hs).1 (hsmall hs).2
    have h3 := h.re_chartVelocity ha hk (hmono hs)
    have h4 : ‖chartVelocity χ (a k) s‖ ≠ 0 := right_ne_zero_of_mul_eq_one h1
    refine ⟨Complex.ext (by simp [h3]) ?_, ?_⟩
    · simp only [Complex.im_ofReal_mul, Complex.I_mul_im, Complex.ofReal_re, h2, eq_div_iff h4]
      linear_combination (chartVelocity χ (a k) s).im * h1
    · rw [h2, div_eq_iff h4, div_eq_iff h4, one_mul, neg_one_mul, ← abs_eq (norm_nonneg _)]
      exact Complex.abs_im_eq_norm.2 h3
  have hsign {r : ℝ} (hr : r = 1 ∨ r = -1) : -r = 1 ∨ -r = -1 :=
    hr.symm.imp (fun h => by rw [h, neg_neg]) fun h => by rw [h]
  have hup (k : Fin d) (hk : k = κ ∨ k = ς) (s : Circle)
      (hs : b k s ∈ χ.symm '' flatWindow (δ / 4)) :
      Real.exp (l' k s) * chartVelocity χ (b k) s = -1 := by
    have h1 := (hlu' k s (hsmall hs).1 (hsmall hs).2).1
    have h2 := h.im_chartVelocity hb hk (hmono hs)
    rw [← Complex.abs_re_eq_norm.2 h2, abs_of_neg (h.re_neg k s hk (hmono hs)), mul_neg,
      neg_eq_iff_eq_neg] at h1
    exact Complex.ext (by simp [-Complex.ofReal_exp, h1]) (by simp [-Complex.ofReal_exp, h2])
  have hcross (j k : Fin d) (s t : Circle) (hj : j = κ ∨ j = ς) (hk : k = κ ∨ k = ς)
      (e : a j s = b k t) : a j s ∈ χ.symm '' flatWindow (δ / 4) := by
    obtain ⟨z, hz, hzs⟩ := h.crossing j k s t hj hk e
    have h1 : z.re = 1 / 2 ∨ z.re = 1 ∨ z.re = 0 ∨ z.re = 2 := by
      rcases hj with rfl | rfl
      · exact ((h.kept z hz).1 ⟨s, hzs.symm⟩).imp_right .inl
      · exact .inr (.inr ((h.old z hz).1 ⟨s, hzs.symm⟩))
    have h2 : z.im = 0 ∨ z.im = 1 := by
      rcases hk with rfl | rfl
      · exact .inl ((h.inner z hz).1 ⟨t, (hzs.trans e).symm⟩)
      · exact .inr ((h.outer z hz).1 ⟨t, (hzs.trans e).symm⟩)
    refine ⟨z, ⟨?_, ?_⟩, hzs⟩
    · rcases h1 with h1 | h1 | h1 | h1 <;> constructor <;> simp only [h1] <;> linarith
    · rcases h2 with h2 | h2 <;> constructor <;> simp only [h2] <;> linarith
  have hex (t : Circle) {z : ℂ} (hz : z ∈ flatWindow δ) (e : χ.symm z = b ς t) :
      (b ς ⁻¹' χ.source).indicator (fun s => η (χ (b ς s)) * 1) t = η z := by
    rw [indicator_of_mem (s := b ς ⁻¹' χ.source)
      (show b ς t ∈ χ.source from e ▸ χ.map_target (h.subset_target hz)), ← e,
      χ.right_inv (h.subset_target hz), mul_one]
  refine ⟨{ lower := fun k => if k = κ ∨ k = ς then l k else fun s => Real.log (m k 1 s)
            upper := fun k => if k = κ ∨ k = ς then l' k else 0
            direction := fun k s => -u k s
            exchange := (b ς ⁻¹' χ.source).indicator fun s => η (χ (b ς s)) * 1
            ne := h.ne
            contDiff_lower := fun k => ?_
            contDiff_upper := fun k => ?_
            contDiff_direction := fun k => (hu k).neg
            contDiff_exchange := contDiff_indicator_circle (hb.2 ς) h.chart_mem
              (isCompact_Icc.reProdIm isCompact_Icc) hKη hη hη0 (g := fun _ => 1) contDiffOn_const
            eq_or := h.eq_or
            direction_eq_or := fun j k s t hj hk e =>
              hsign (hlow j hj s (hcross j k s t hj hk e)).2
            velocity_eq := fun j k s t hj hk e => ?_
            norm_eq := fun k s t h1 h2 e => ?_
            exchange_kept := fun s t e => ?_
            exchange_old := fun s t e => ?_ }, fun k s hk hs => ?_, fun k s hk hs =>
      hsign (hlow k hk s hs).2, fun k s hk hs => ?_, fun s hs => ?_⟩
  · split_ifs
    exacts [hl k, ((hm k).comp (contDiff_const.prodMk contDiff_id)).log fun θ => (hm0 k _ _).ne']
  · split_ifs
    exacts [hl' k, contDiff_const]
  · have h1 := hcross j k s t hj hk e
    obtain ⟨hc0, hc⟩ := chartVelocity_eq h.chart_mem ((ha.2 j).of_le (by simp)) (hsmall h1).1
    have hc' := (chartVelocity_eq h.chart_mem ((hb.2 k).of_le (by simp))
      (e ▸ (hsmall h1).1)).2
    rw [← e] at hc'
    have h2 := (hlow j hj s h1).1
    have h3 := hup k hk t (e ▸ h1)
    rw [hc] at h2
    rw [hc'] at h3
    rw [if_pos hj, if_pos hk]
    refine mul_left_cancel₀ hc0 ?_
    push_cast at h2 h3 ⊢
    linear_combination h2 + Complex.I * u j s * h3
  · have h3 := (hm1 k).2 s ⟨(s, t), e, rfl⟩
    rw [e, Function.leftInverse_invFun (hb.1.injective k) t] at h3
    rw [if_neg (not_or.2 ⟨h1, h2⟩), if_neg (not_or.2 ⟨h1, h2⟩), Real.exp_log (hm0 k _ _), h3,
      Pi.zero_apply, Real.exp_zero, one_mul,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 (ha.1.velocity_ne_zero k s))]
  · obtain ⟨z, hz, hzs⟩ := h.crossing κ ς s t (.inl rfl) (.inr rfl) e
    rw [hex t hz (hzs.trans e)]
    have h2 := (h.outer z hz).1 ⟨t, (hzs.trans e).symm⟩
    refine hη1 z ⟨?_, by simp [h2]⟩
    rcases (h.kept z hz).1 ⟨s, hzs.symm⟩ with h1 | h1 <;> constructor <;> simp only [h1] <;>
      norm_num
  · obtain ⟨z, hz, hzs⟩ := h.crossing ς ς s t (.inr rfl) (.inr rfl) e
    rw [hex t hz (hzs.trans e)]
    refine hη0 z fun h1 => ?_
    obtain ⟨h2, h3⟩ := h1.1
    rcases (h.old z hz).1 ⟨s, hzs.symm⟩ with h1 | h1 <;> linarith
  · dsimp only
    rw [if_pos hk, (hlow k hk s hs).1, Complex.ofReal_neg, mul_neg, neg_neg]
  · dsimp only
    rw [if_pos hk]
    exact hup k hk s hs
  · dsimp only
    by_cases h1 : b ς s ∈ χ.source
    · rw [indicator_of_mem (s := b ς ⁻¹' χ.source) h1, mul_one]
      refine hη0 _ fun h2 => ?_
      have h3 : (χ (b ς s)).im = 1 := (h.outer _ ⟨⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩,
        by linarith [h2.2.1], by linarith [h2.2.2]⟩).1 ⟨s, (χ.left_inv h1).symm⟩
      refine hs ⟨_, ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, χ.left_inv h1⟩ <;> linarith [h2.1.1, h2.1.2]
    · exact indicator_of_notMem (s := b ς ⁻¹' χ.source) h1 _

end IsFlatPair

end RefinedNotions.SignedNaturality

end
