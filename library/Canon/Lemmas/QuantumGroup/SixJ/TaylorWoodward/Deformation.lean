import Canon.Lemmas.SixJ.AlternatingSum
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Graph

/-!
# Moving the path of integration through the saddle

The part above the axis of the boundary of a rectangle, for a conjugation-symmetric integrand the
half of the whole, is moved onto a horizontal segment through a point near the saddle and pieces
on which the rate is below the rate at the saddle.
-/

noncomputable section

open Filter Topology Complex Set intervalIntegral SixJ
open scoped ComplexConjugate

namespace QuantumGroup.SixJAsymptotic

/-- The integral along the upper half of the boundary of `[l, u] × [-η, η]`, from left to right. -/
def upperBoundary (G : ℂ → ℂ) (l u η : ℝ) : ℂ :=
  (∫ x in l..u, G (x + η * I)) - I * (∫ y in (0 : ℝ)..η, G (u + y * I)) +
    I * ∫ y in (0 : ℝ)..η, G (l + y * I)

/-- For a symmetric integrand the boundary integral is determined by its upper half. -/
theorem rectBoundary_eq_upperBoundary {G : ℂ → ℂ} {l u η : ℝ}
    (hh : ∀ x ∈ uIcc l u, G (x + (-η : ℝ) * I) = conj (G (x + η * I)))
    (hv : ∀ x ∈ ({l, u} : Set ℝ), ∀ y : ℝ, G (x + (-y : ℝ) * I) = conj (G (x + y * I)))
    (hc : ∀ x ∈ ({l, u} : Set ℝ), Continuous fun y : ℝ => G (x + y * I)) :
    rectBoundary G l u η = -(2 * I) * ((upperBoundary G l u η).im : ℂ) := by
  have h1 : (∫ x in l..u, G (x + (-η : ℝ) * I)) = conj (∫ x in l..u, G (x + η * I)) := by
    rw [← intervalIntegral_conj]
    exact integral_congr hh
  have h2 : ∀ x ∈ ({l, u} : Set ℝ), (∫ y in -η..η, G (x + y * I)) =
      (∫ y in (0 : ℝ)..η, G (x + y * I)) + conj (∫ y in (0 : ℝ)..η, G (x + y * I)) := fun x hx => by
    rw [← integral_add_adjacent_intervals (b := 0) ((hc x hx).intervalIntegrable _ _)
      ((hc x hx).intervalIntegrable _ _), add_comm, ← intervalIntegral_conj]
    congr 1
    have := integral_comp_neg (a := 0) (b := η) (fun y : ℝ => G (x + y * I))
    rw [neg_zero] at this
    rw [← this]
    exact integral_congr fun y _ => hv x hx y
  rw [rectBoundary, h1, h2 l (Or.inl rfl), h2 u (Or.inr rfl), upperBoundary]
  apply Complex.ext <;> simp
  ring

/-- The upper boundary, cut at six abscissae and moved to the height of the window. -/
theorem upperBoundary_sub_window_eq {G : ℂ → ℂ} {A B : ℝ}
    (hG : DifferentiableOn ℂ G (Icc A B ×ℂ Ioi 0)) {l eL x₁ x₂ eR u w η h₁ h₂ : ℝ} {c : ℂ}
    (il : l ∈ Icc A B) (ieL : eL ∈ Icc A B) (i₁ : x₁ ∈ Icc A B) (i₂ : x₂ ∈ Icc A B)
    (ieR : eR ∈ Icc A B) (iu : u ∈ Icc A B) (ic₁ : c.re - w ∈ Icc A B) (ic₂ : c.re + w ∈ Icc A B)
    (hη : 0 < η) (hyc : 0 < c.im) (hp₁ : 0 < h₁) (hp₂ : 0 < h₂) (hL hR : ℝ) :
    upperBoundary G l u η - (∫ t in -w..w, G (c + t)) =
      ((∫ x in eL..x₁, G (x + η * I)) + I * (∫ y in η..h₁, G (x₁ + y * I)) -
        I * ∫ y in η..hL, G (eL + y * I)) +
      ((∫ x in x₂..eR, G (x + η * I)) + I * (∫ y in η..hR, G (eR + y * I)) -
        I * ∫ y in η..h₂, G (x₂ + y * I)) +
      I * (∫ y in η..hL, G (eL + y * I)) + -(I * ∫ y in η..hR, G (eR + y * I)) +
      I * (∫ y in h₁..c.im, G (x₁ + y * I)) + -(I * ∫ y in h₂..c.im, G (x₂ + y * I)) +
      (∫ x in l..eL, G (x + η * I)) + (∫ x in eR..u, G (x + η * I)) +
      (∫ x in x₁..(c.re - w), G (x + c.im * I)) + (∫ x in (c.re + w)..x₂, G (x + c.im * I)) +
      -(I * ∫ y in (0 : ℝ)..η, G (u + y * I)) + I * ∫ y in (0 : ℝ)..η, G (l + y * I) := by
  have hIH : ∀ y : ℝ, 0 < y → ∀ x x' : ℝ, x ∈ Icc A B → x' ∈ Icc A B →
      IntervalIntegrable (fun t : ℝ => G (t + y * I)) MeasureTheory.volume x x' :=
    fun y hy x x' hx hx' => (hG.continuousOn.comp (by fun_prop) fun t ht =>
      ⟨by simpa using uIcc_subset_Icc hx hx' ht, by simpa using hy⟩).intervalIntegrable
  have hIV : ∀ x : ℝ, x ∈ Icc A B → ∀ y y' : ℝ, 0 < y → 0 < y' →
      IntervalIntegrable (fun t : ℝ => G (x + t * I)) MeasureTheory.volume y y' :=
    fun x hx y y' hy hy' => (hG.continuousOn.comp (by fun_prop) fun t ht =>
      ⟨by simpa using hx, by simpa using (lt_min hy hy').trans_le ht.1⟩).intervalIntegrable
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G ⟨x₁, η⟩ ⟨x₂, c.im⟩
    (hG.mono fun z hz => ⟨uIcc_subset_Icc i₁ i₂ hz.1, (lt_min hη hyc).trans_le hz.2.1⟩)
  simp only [smul_eq_mul] at hrect
  have hsplitη : (∫ x in l..u, G (x + η * I)) = (∫ x in l..eL, G (x + η * I)) +
      (∫ x in eL..x₁, G (x + η * I)) + (∫ x in x₁..x₂, G (x + η * I)) +
      (∫ x in x₂..eR, G (x + η * I)) + ∫ x in eR..u, G (x + η * I) := by
    rw [integral_add_adjacent_intervals (hIH η hη _ _ il ieL) (hIH η hη _ _ ieL i₁),
      integral_add_adjacent_intervals (hIH η hη _ _ il i₁) (hIH η hη _ _ i₁ i₂),
      integral_add_adjacent_intervals (hIH η hη _ _ il i₂) (hIH η hη _ _ i₂ ieR),
      integral_add_adjacent_intervals (hIH η hη _ _ il ieR) (hIH η hη _ _ ieR iu)]
  have hsplitc : (∫ x in x₁..x₂, G (x + c.im * I)) = (∫ x in x₁..(c.re - w), G (x + c.im * I)) +
      (∫ x in (c.re - w)..(c.re + w), G (x + c.im * I)) +
      ∫ x in (c.re + w)..x₂, G (x + c.im * I) := by
    rw [integral_add_adjacent_intervals (hIH _ hyc _ _ i₁ ic₁) (hIH _ hyc _ _ ic₁ ic₂),
      integral_add_adjacent_intervals (hIH _ hyc _ _ i₁ ic₂) (hIH _ hyc _ _ ic₂ i₂)]
  have hwin : (∫ t in -w..w, G (c + t)) = ∫ x in (c.re - w)..(c.re + w), G (x + c.im * I) := by
    rw [show c.re - w = c.re + -w by ring,
      ← integral_comp_add_left (fun x : ℝ => G (x + c.im * I)) c.re]
    refine integral_congr fun t _ => congrArg G ?_
    apply Complex.ext <;> simp
  have hv₁ := integral_add_adjacent_intervals (hIV x₁ i₁ _ _ hη hp₁) (hIV x₁ i₁ _ _ hp₁ hyc)
  have hv₂ := integral_add_adjacent_intervals (hIV x₂ i₂ _ _ hη hp₂) (hIV x₂ i₂ _ _ hp₂ hyc)
  rw [upperBoundary, hsplitη, hwin]
  linear_combination hrect + hsplitc + I * hv₂ - I * hv₁

namespace MarkConfig

variable {C : MarkConfig}

/-- Between the curve and a point of a vertical line the rate is at most its value at the point. -/
theorem rate_le_of_mem_uIcc {x t y : ℝ} (hr : C.Regular x) (hc : C.Crossed x) (ht : 0 < t)
    (hy : y ∈ uIcc (C.height x) t) : C.rate x y ≤ C.rate x t := by
  obtain ⟨hp, -⟩ := height_spec hc
  obtain ⟨hup, hdown⟩ := slope_signs hr hc
  have hd : ∀ s, 0 < s → HasDerivAt (fun v => C.rate x v) (-C.slope x s) s := fun s hs =>
    hasDerivAt_rate_vertical (hr.1 s) hs
  rcases le_total (C.height x) t with h | h
  · rw [uIcc_of_le h] at hy
    refine monotoneOn_of_deriv_nonneg (convex_Icc (C.height x) t)
      (fun s hs => (hd s (hp.trans_le hs.1)).continuousAt.continuousWithinAt)
      (fun s hs => ?_) (fun s hs => ?_) hy (right_mem_Icc.2 h) hy.2
    · rw [interior_Icc] at hs
      exact (hd s (hp.trans hs.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hd s (hp.trans hs.1)).deriv]
      linarith [hup s hs.1]
  · rw [uIcc_of_ge h] at hy
    refine antitoneOn_of_deriv_nonpos (convex_Icc t (C.height x))
      (fun s hs => (hd s (ht.trans_le hs.1)).continuousAt.continuousWithinAt)
      (fun s hs => ?_) (fun s hs => ?_) (left_mem_Icc.2 h) hy hy.1
    · rw [interior_Icc] at hs
      exact (hd s (ht.trans hs.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hd s (ht.trans hs.1)).deriv]
      linarith [hdown s (ht.trans hs.1) hs.2]

/-- Between a lower and an upper mark there is room for a closed strip inside the domain. -/
theorem exists_strip_mem_domain {xL xR : ℝ} (hLR : xL ≤ xR) (hL : ∃ a, C.τ a ≤ xL)
    (hR : ∃ b, xR ≤ C.κ b) :
    ∃ ρ > 0, ∀ x ∈ Icc (xL - ρ) (xR + ρ), ∀ y : ℝ, (x : ℂ) + y * I ∈ C.domain := by
  obtain ⟨a, ha⟩ := hL
  obtain ⟨b, hb⟩ := hR
  have hdI : ∀ x ∈ Icc xL xR, (x : ℂ) ∈ C.domain := fun x hx => by
    simpa using mem_domain_of_between (C := C) (y := 0) ⟨a, ha.trans hx.1⟩ ⟨b, hx.2.trans hb⟩
  obtain ⟨ρd, hρd, hdom⟩ := isCompact_Icc.exists_cthickening_subset_open
    (isOpen_domain.preimage continuous_ofReal) hdI
  refine ⟨ρd, hρd, fun x hx y i => ?_⟩
  have hxm : x ∈ Metric.cthickening ρd (Icc xL xR) := by
    refine Metric.mem_cthickening_of_dist_le x (max xL (min x xR)) ρd _
      ⟨le_max_left _ _, max_le hLR (min_le_right _ _)⟩ ?_
    rw [Real.dist_eq, abs_le]
    constructor <;> rcases le_total x xR with h | h <;> rcases le_total xL x with h' | h' <;>
      simp [h, h', hLR] <;> linarith [hx.1, hx.2]
  simpa using hdom hxm i

/-- Where the rate is below a value, it is so by a margin nearby. -/
theorem exists_rate_le_near {x y h : ℝ} (hd : (x : ℂ) + y * I ∈ C.domain) (hlt : C.rate x y < h) :
    ∃ δ > 0, ∃ r > 0, ∀ z : ℂ, ‖z - (x + y * I)‖ ≤ r → C.rate z.re z.im ≤ h - δ := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (sub_pos.2 hlt)
  have hcont := (continuousOn_rate (C := C)).continuousAt (isOpen_domain.mem_nhds hd)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (hcont.eventually (eventually_le_nhds (show C.rate _ _ < h - δ by
      simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, sub_zero,
        add_zero, add_im, mul_im, mul_one, zero_add]
      linarith)))
  refine ⟨δ, hδ, r / 2, half_pos hr, fun z hz => hball ?_⟩
  rw [Metric.mem_ball, dist_eq]
  linarith

/-- **The path through the saddle.** -/
theorem exists_deformation {xL xs xR : ℝ} (hLs : xL < xs) (hsR : xs < xR)
    (hL : ∃ a, C.τ a ≤ xL) (hR : ∃ b, xR ≤ C.κ b)
    (hrc : ∀ x ∈ Ioo xL xR, C.Regular x ∧ C.Crossed x)
    (hmax : ∀ x ∈ Ioo xL xR, x ≠ xs → C.rate x (C.height x) < C.rate xs (C.height xs))
    (hendL : C.rate xL 0 < C.rate xs (C.height xs)) (hendR : C.rate xR 0 < C.rate xs (C.height xs))
    (htL : Tendsto C.height (𝓝[Ioo xL xR] xL) (𝓝 0))
    (htR : Tendsto C.height (𝓝[Ioo xL xR] xR) (𝓝 0))
    {w : ℝ} (hw : 0 < w) (hwL : xL < xs - w) (hwR : xs + w < xR)
    (h₁ : C.rate (xs - w) (C.height xs) < C.rate xs (C.height xs))
    (h₂ : C.rate (xs + w) (C.height xs) < C.rate xs (C.height xs)) :
    ∃ η δ ρ K₀ : ℝ, ∃ K : Set ℂ, 0 < η ∧ 0 < δ ∧ 0 < ρ ∧ IsCompact K ∧ K ⊆ C.domain ∧
      (∀ x ∈ Icc (xL - ρ) (xR + ρ), ∀ y : ℝ, (x : ℂ) + y * I ∈ C.domain) ∧
      ∀ l u : ℝ, ∀ c : ℂ, |l - xL| ≤ ρ → |u - xR| ≤ ρ → ‖c - (xs + C.height xs * I)‖ ≤ ρ →
      ∀ G : ℂ → ℂ, DifferentiableOn ℂ G (Icc (xL - ρ) (xR + ρ) ×ℂ Ioi 0) →
      ∀ M, (∀ z ∈ K, C.rate z.re z.im ≤ C.rate xs (C.height xs) - δ → 0 ≤ z.im →
          (η ≤ z.im ∨ z.re = l ∨ z.re = u) → ‖G z‖ ≤ M) →
        ‖upperBoundary G l u η - ∫ t in -w..w, G (c + t)‖ ≤ K₀ * M := by
  set h₀ := C.rate xs (C.height xs)
  set x₁ := xs - w with hx₁
  set x₂ := xs + w with hx₂
  set ys := C.height xs
  have hys : 0 < ys := (height_spec (hrc xs ⟨hLs, hsR⟩).2).1
  have hLR : xL < xR := hLs.trans hsR
  obtain ⟨ρd, hρd, hdom'⟩ := exists_strip_mem_domain hLR.le hL hR
  have hnear : ∀ x y : ℝ, x ∈ Icc xL xR → C.rate x y < h₀ →
      ∃ δ > 0, ∃ r > 0, ∀ z : ℂ, ‖z - (x + y * I)‖ ≤ r → C.rate z.re z.im ≤ h₀ - δ := fun x y hx h =>
    exists_rate_le_near (hdom' x ⟨by linarith [hx.1], by linarith [hx.2]⟩ y) h
  obtain ⟨δL, hδL, rL, hrL, hbL⟩ := hnear xL 0 ⟨le_rfl, hLR.le⟩ hendL
  obtain ⟨δR, hδR, rR, hrR, hbR⟩ := hnear xR 0 ⟨hLR.le, le_rfl⟩ hendR
  obtain ⟨δ₁, hδ₁, r₁, hr₁, hb₁⟩ := hnear x₁ ys ⟨hwL.le, by linarith⟩ h₁
  obtain ⟨δ₂, hδ₂, r₂, hr₂, hb₂⟩ := hnear x₂ ys ⟨by linarith, hwR.le⟩ h₂
  set ρ := min (min ρd (ys / 3)) (min (min (rL / 3) (rR / 3)) (min (r₁ / 3) (r₂ / 3)))
  have hρ : 0 < ρ := lt_min (lt_min hρd (by linarith))
    (lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
  obtain ⟨⟨hρd', hρys⟩, ⟨hρL, hρR⟩, hρ₁, hρ₂⟩ :
      (ρ ≤ ρd ∧ ρ ≤ ys / 3) ∧ (ρ ≤ rL / 3 ∧ ρ ≤ rR / 3) ∧ ρ ≤ r₁ / 3 ∧ ρ ≤ r₂ / 3 := by
    simp only [ρ, min_le_iff, le_refl, true_or, or_true, and_self]
  -- the two inner ends
  have := left_nhdsWithin_Ioo_neBot hLR
  have := right_nhdsWithin_Ioo_neBot hLR
  obtain ⟨eL, heLh, heL1, heL2, heLI⟩ :=
    ((htL.eventually (eventually_lt_nhds hρ)).and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hwL)).and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (show xL < xL + ρ by linarith))).and
        self_mem_nhdsWithin))).exists
  obtain ⟨eR, heRh, heR1, heR2, heRI⟩ :=
    ((htR.eventually (eventually_lt_nhds hρ)).and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hwR)).and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (show xR - ρ < xR by linarith))).and
        self_mem_nhdsWithin))).exists
  -- the gap along the curve
  set S := Icc eL x₁ ∪ Icc x₂ eR
  have hS : S ⊆ Ioo xL xR := by
    rintro x (hx | hx) <;> constructor <;> linarith [hx.1, hx.2, heLI.1, heRI.2]
  have hSc : IsCompact S := isCompact_Icc.union isCompact_Icc
  have hne : S.Nonempty := ⟨eL, Or.inl ⟨le_rfl, heL1.le⟩⟩
  have hgraph : ∀ x ∈ S, ContinuousAt C.height x := fun x hx =>
    continuousAt_height isOpen_Ioo hrc (hS hx)
  have hrateC : ContinuousOn (fun x => C.rate x (C.height x)) S := by
    intro x hx
    have h1 : ContinuousAt (fun v : ℝ => (v : ℂ) + C.height v * I) x :=
      continuous_ofReal.continuousAt.add ((continuous_ofReal.continuousAt.comp (hgraph x hx)).mul_const I)
    have h2 := ((continuousOn_rate (C := C)).continuousAt (isOpen_domain.mem_nhds
      ((hrc x (hS hx)).1.1 (C.height x)))).comp (f := fun v : ℝ => (v : ℂ) + C.height v * I) h1
    simpa [Function.comp_def] using h2.continuousWithinAt
  obtain ⟨xm, hxm, hxmax⟩ := hSc.exists_isMaxOn hne hrateC
  obtain ⟨xn, hxn, hxmin⟩ := hSc.exists_isMinOn hne fun x hx => (hgraph x hx).continuousWithinAt
  obtain ⟨Y, hY⟩ := hSc.exists_bound_of_continuousOn fun x hx => (hgraph x hx).continuousWithinAt
  obtain ⟨δg, hδg, hδg'⟩ := exists_between (sub_pos.2 (hmax xm (hS hxm) (by
    rcases hxm with h | h <;> intro he <;> linarith [h.1, h.2])))
  set δ := min δg (min (min δL δR) (min δ₁ δ₂))
  have hδ : 0 < δ := lt_min hδg (lt_min (lt_min hδL hδR) (lt_min hδ₁ hδ₂))
  obtain ⟨hδg₀, ⟨hδL₀, hδR₀⟩, hδ₁₀, hδ₂₀⟩ :
      δ ≤ δg ∧ (δ ≤ δL ∧ δ ≤ δR) ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ := by
    simp only [δ, min_le_iff, le_refl, true_or, or_true, and_self]
  set η := min (ρ / 2) (C.height xn / 2)
  have hn0 : 0 < C.height xn := (height_spec (hrc xn (hS hxn)).2).1
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hηρ : η ≤ ρ / 2 := min_le_left _ _
  have hηh : ∀ x ∈ S, η < C.height x := fun x hx => by
    have : C.height xn ≤ C.height x := hxmin hx
    linarith [min_le_right (ρ / 2) (C.height xn / 2)]
  set Ytop := |Y| + ys + ρ + 1
  set K := Icc (xL - ρ) (xR + ρ) ×ℂ Icc 0 Ytop
  have hKd : K ⊆ C.domain := fun z hz => by
    rw [← re_add_im z]
    exact hdom' z.re ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩ z.im
  set U := ({z : ℂ | η < z.im} ∩ {z : ℂ | z.im < Ytop}) ∩
    {z : ℂ | z ∈ C.domain ∧ C.rate z.re z.im < h₀ - δ}
  have hU : IsOpen U := ((isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_im continuous_const)).inter
      ((continuousOn_rate (C := C)).isOpen_inter_preimage isOpen_domain isOpen_Iio)
  have hgU : ∀ x ∈ S, (x : ℂ) + C.height x * I ∈ U := fun x hx => by
    have h1 := hηh x hx
    have h2 := (le_abs_self _).trans (hY x hx)
    have h3 : C.rate x (C.height x) ≤ C.rate xm (C.height xm) := hxmax hx
    refine ⟨⟨?_, ?_⟩, (hrc x (hS hx)).1.1 _, ?_⟩
    · simpa using h1
    · simp only [Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
        mul_zero, add_zero, zero_add, Ytop]
      linarith [le_abs_self Y]
    · simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, sub_zero,
        add_zero, add_im, mul_im, mul_one, zero_add]
      linarith
  obtain ⟨CL, hCL, hCL'⟩ := exists_norm_horizontal_le (a := eL) (b := x₁) heL1.le hη
    (c := C.height) (fun x hx => (hgraph x (Or.inl hx)).continuousWithinAt)
    (fun x hx => hη.trans (hηh x (Or.inl hx))) hU (fun x hx => hgU x (Or.inl hx))
  obtain ⟨CR, hCR, hCR'⟩ := exists_norm_horizontal_le (a := x₂) (b := eR) heR1.le hη
    (c := C.height) (fun x hx => (hgraph x (Or.inr hx)).continuousWithinAt)
    (fun x hx => hη.trans (hηh x (Or.inr hx))) hU (fun x hx => hgU x (Or.inr hx))
  refine ⟨η, δ, ρ, CL + CR + (4 * Ytop + 4 * (2 * ρ) + 2 * ρ), K, hη, hδ, hρ,
    isCompact_Icc.reProdIm isCompact_Icc, hKd,
    fun x hx => hdom' x ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
  intro l u c hl hu hc G hG M hM
  have hl' := abs_le.1 hl
  have hu' := abs_le.1 hu
  have hc1 := abs_le.1 ((abs_re_le_norm _).trans hc)
  have hc2 := abs_le.1 ((abs_im_le_norm _).trans hc)
  simp only [sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
    mul_zero, sub_zero, add_zero, mul_one, zero_add] at hc1 hc2
  have hyc : 0 < c.im := by linarith
  have hYt : ρ ≤ Ytop := by simp only [Ytop]; linarith [abs_nonneg Y]
  have hYc : c.im ≤ Ytop := by simp only [Ytop]; linarith [abs_nonneg Y]
  have hM' : ∀ x y : ℝ, x ∈ Icc (xL - ρ) (xR + ρ) → 0 ≤ y → y ≤ Ytop →
      C.rate x y ≤ h₀ - δ → (η ≤ y ∨ x = l ∨ x = u) → ‖G (x + y * I)‖ ≤ M := fun x y hx h0 hy hr hor =>
    hM _ ⟨by simpa using hx, by simpa using ⟨h0, hy⟩⟩ (by simpa using hr) (by simpa using h0)
      (by simpa using hor)
  have hboxL : ∀ x y : ℝ, |x - xL| ≤ ρ → 0 ≤ y → y ≤ ρ → C.rate x y ≤ h₀ - δ := fun x y hx h0 hy => by
    have := hbL ((x : ℂ) + y * I) ((norm_le_abs_re_add_abs_im _).trans (by
      simp [abs_of_nonneg h0]; linarith))
    simp at this
    linarith
  have hboxR : ∀ x y : ℝ, |x - xR| ≤ ρ → 0 ≤ y → y ≤ ρ → C.rate x y ≤ h₀ - δ := fun x y hx h0 hy => by
    have := hbR ((x : ℂ) + y * I) ((norm_le_abs_re_add_abs_im _).trans (by
      simp [abs_of_nonneg h0]; linarith))
    simp at this
    linarith
  have hwin₁ : ∀ x, |x - x₁| ≤ ρ → C.rate x c.im ≤ h₀ - δ := fun x hx => by
    have := hb₁ ((x : ℂ) + c.im * I) ((norm_le_abs_re_add_abs_im _).trans (by
      simp
      linarith [abs_le.2 (show -ρ ≤ c.im - ys ∧ c.im - ys ≤ ρ from hc2)]))
    simp at this
    linarith
  have hwin₂ : ∀ x, |x - x₂| ≤ ρ → C.rate x c.im ≤ h₀ - δ := fun x hx => by
    have := hb₂ ((x : ℂ) + c.im * I) ((norm_le_abs_re_add_abs_im _).trans (by
      simp
      linarith [abs_le.2 (show -ρ ≤ c.im - ys ∧ c.im - ys ≤ ρ from hc2)]))
    simp at this
    linarith
  have hI : ∀ x, xL - ρ ≤ x → x ≤ xR + ρ → x ∈ Icc (xL - ρ) (xR + ρ) := fun x a b => ⟨a, b⟩
  have il := hI l (by linarith) (by linarith [heLI.2])
  have iu := hI u (by linarith [heRI.1]) (by linarith)
  have ieL := hI eL (by linarith [heLI.1]) (by linarith [heLI.2])
  have ieR := hI eR (by linarith [heRI.1]) (by linarith [heRI.2])
  have i₁ := hI x₁ (by linarith) (by linarith)
  have i₂ := hI x₂ (by linarith) (by linarith)
  have he₁ : eL ∈ S ∧ x₁ ∈ S := ⟨Or.inl ⟨le_rfl, heL1.le⟩, Or.inl ⟨heL1.le, le_rfl⟩⟩
  have he₂ : x₂ ∈ S ∧ eR ∈ S := ⟨Or.inr ⟨le_rfl, heR1.le⟩, Or.inr ⟨heR1.le, le_rfl⟩⟩
  have ic₁ := hI (c.re - w) (by linarith) (by linarith)
  have ic₂ := hI (c.re + w) (by linarith) (by linarith)
  have hdec := upperBoundary_sub_window_eq hG il ieL i₁ i₂ ieR iu ic₁ ic₂ hη hyc
    (hη.trans (hηh x₁ he₁.2)) (hη.trans (hηh x₂ he₂.1)) (C.height eL) (C.height eR)
  -- the bounds
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM' l η il hη.le (by linarith) (hboxL l η hl hη.le (by linarith)) (Or.inl le_rfl))
  have bL := hCL' G (hG.mono (reProdIm_subset_iff'.2
    (Or.inl ⟨Icc_subset_Icc ieL.1 i₁.2, subset_rfl⟩))) M fun z ⟨hzU, hzI⟩ =>
      hM z ⟨⟨ieL.1.trans hzI.1.1, hzI.1.2.trans i₁.2⟩, (hη.trans hzU.1.1).le, hzU.1.2.le⟩ hzU.2.2.le
        (hη.trans hzU.1.1).le (Or.inl hzU.1.1.le)
  have bR := hCR' G (hG.mono (reProdIm_subset_iff'.2
    (Or.inl ⟨Icc_subset_Icc i₂.1 ieR.2, subset_rfl⟩))) M fun z ⟨hzU, hzI⟩ =>
      hM z ⟨⟨i₂.1.trans hzI.1.1, hzI.1.2.trans ieR.2⟩, (hη.trans hzU.1.1).le, hzU.1.2.le⟩ hzU.2.2.le
        (hη.trans hzU.1.1).le (Or.inl hzU.1.1.le)
  have bV : ∀ x y y' : ℝ, (∀ t ∈ uIcc y y', ‖G (x + t * I)‖ ≤ M) → |y' - y| ≤ Ytop →
      ‖I * ∫ t in y..y', G (x + t * I)‖ ≤ M * Ytop := fun x y y' hb hd => by
    rw [norm_mul, norm_I, one_mul]
    exact (norm_integral_le_of_norm_le_const fun t ht => hb t (uIoc_subset_uIcc ht)).trans
      (mul_le_mul_of_nonneg_left hd hM0)
  have bH : ∀ y x x' : ℝ, (∀ t ∈ uIcc x x', ‖G (t + y * I)‖ ≤ M) → |x' - x| ≤ 2 * ρ →
      ‖∫ t in x..x', G (t + y * I)‖ ≤ M * (2 * ρ) := fun y x x' hb hd =>
    (norm_integral_le_of_norm_le_const fun t ht => hb t (uIoc_subset_uIcc ht)).trans
      (mul_le_mul_of_nonneg_left hd hM0)
  have p1 : ‖I * ∫ y in η..C.height eL, G (eL + y * I)‖ ≤ M * Ytop := by
    refine bV eL _ _ (fun t ht => ?_) ?_
    · rw [uIcc_of_le (hηh eL he₁.1).le] at ht
      exact hM' eL t ieL (hη.le.trans ht.1) (by linarith [ht.2]) (hboxL eL t
        (abs_le.2 ⟨by linarith [heLI.1], by linarith⟩) (hη.le.trans ht.1) (by linarith [ht.2]))
        (Or.inl ht.1)
    · rw [abs_le]; constructor <;> linarith [hηh eL he₁.1]
  have p2 : ‖-(I * ∫ y in η..C.height eR, G (eR + y * I))‖ ≤ M * Ytop := by
    rw [norm_neg]
    refine bV eR _ _ (fun t ht => ?_) ?_
    · rw [uIcc_of_le (hηh eR he₂.2).le] at ht
      exact hM' eR t ieR (hη.le.trans ht.1) (by linarith [ht.2]) (hboxR eR t
        (abs_le.2 ⟨by linarith, by linarith [heRI.2]⟩) (hη.le.trans ht.1) (by linarith [ht.2]))
        (Or.inl ht.1)
    · rw [abs_le]; constructor <;> linarith [hηh eR he₂.2]
  have pw : ∀ x ∈ S, (∀ v, |v - x| ≤ ρ → C.rate v c.im ≤ h₀ - δ) → x ∈ Icc (xL - ρ) (xR + ρ) →
      ‖I * ∫ y in C.height x..c.im, G (x + y * I)‖ ≤ M * Ytop := fun x hx hb hxI => by
    have hYx : C.height x ≤ Ytop := by
      have := (le_abs_self _).trans (hY x hx); simp only [Ytop]; linarith [le_abs_self Y]
    have hlow := hηh x hx
    refine bV x _ _ (fun t ht => ?_) ?_
    · have ht1 : η ≤ t := le_trans (le_min hlow.le (by linarith)) ht.1
      exact hM' x t hxI (hη.le.trans ht1) (ht.2.trans (max_le hYx hYc))
        ((rate_le_of_mem_uIcc (hrc x (hS hx)).1 (hrc x (hS hx)).2 hyc ht).trans
          (hb x (by rw [sub_self, abs_zero]; exact hρ.le))) (Or.inl ht1)
    · rw [abs_le]; constructor <;> linarith
  have p3 := pw x₁ he₁.2 hwin₁ i₁
  have p4 : ‖-(I * ∫ y in C.height x₂..c.im, G (x₂ + y * I))‖ ≤ M * Ytop := by
    rw [norm_neg]; exact pw x₂ he₂.1 hwin₂ i₂
  have p5 : ‖∫ x in l..eL, G (x + η * I)‖ ≤ M * (2 * ρ) := by
    refine bH η l eL (fun t ht => ?_) (abs_le.2 ⟨by linarith [heLI.1], by linarith⟩)
    refine hM' t η (uIcc_subset_Icc il ieL ht) hη.le (by linarith) (hboxL t η ?_ hη.le (by linarith))
      (Or.inl le_rfl)
    have := uIcc_subset_Icc (a₂ := xL - ρ) (b₂ := xL + ρ) ⟨by linarith, by linarith⟩
      ⟨by linarith [heLI.1], by linarith⟩ ht
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  have p6 : ‖∫ x in eR..u, G (x + η * I)‖ ≤ M * (2 * ρ) := by
    refine bH η eR u (fun t ht => ?_) (abs_le.2 ⟨by linarith [heRI.2], by linarith⟩)
    refine hM' t η (uIcc_subset_Icc ieR iu ht) hη.le (by linarith) (hboxR t η ?_ hη.le (by linarith))
      (Or.inl le_rfl)
    have := uIcc_subset_Icc (a₂ := xR - ρ) (b₂ := xR + ρ) ⟨by linarith, by linarith [heRI.2]⟩
      ⟨by linarith, by linarith⟩ ht
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  have p7 : ‖∫ x in x₁..(c.re - w), G (x + c.im * I)‖ ≤ M * (2 * ρ) := by
    refine bH c.im _ _ (fun t ht => ?_) (abs_le.2 ⟨by linarith, by linarith⟩)
    refine hM' t c.im (uIcc_subset_Icc i₁ ic₁ ht) hyc.le hYc (hwin₁ t ?_) (Or.inl (by linarith))
    have := uIcc_subset_Icc (a₂ := x₁ - ρ) (b₂ := x₁ + ρ) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ht
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  have p8 : ‖∫ x in (c.re + w)..x₂, G (x + c.im * I)‖ ≤ M * (2 * ρ) := by
    refine bH c.im _ _ (fun t ht => ?_) (abs_le.2 ⟨by linarith, by linarith⟩)
    refine hM' t c.im (uIcc_subset_Icc ic₂ i₂ ht) hyc.le hYc (hwin₂ t ?_) (Or.inl (by linarith))
    have := uIcc_subset_Icc (a₂ := x₂ - ρ) (b₂ := x₂ + ρ) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ht
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  have pend : ∀ x, (x = l ∨ x = u) → ‖I * ∫ y in (0 : ℝ)..η, G (x + y * I)‖ ≤ M * ρ := fun x hx => by
    rw [norm_mul, norm_I, one_mul]
    refine (norm_integral_le_of_norm_le_const fun t ht => ?_).trans
      (mul_le_mul_of_nonneg_left (by rw [sub_zero, abs_of_pos hη]; linarith) hM0)
    rw [uIoc_of_le hη.le] at ht
    rcases hx with rfl | rfl
    · exact hM' _ t il ht.1.le (by linarith [ht.2]) (hboxL _ t hl ht.1.le (by linarith [ht.2]))
        (Or.inr (Or.inl rfl))
    · exact hM' _ t iu ht.1.le (by linarith [ht.2]) (hboxR _ t hu ht.1.le (by linarith [ht.2]))
        (Or.inr (Or.inr rfl))
  have p9 : ‖-(I * ∫ y in (0 : ℝ)..η, G (u + y * I))‖ ≤ M * ρ := by
    rw [norm_neg]; exact pend u (Or.inr rfl)
  have p10 := pend l (Or.inl rfl)
  rw [hdec]
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (norm_add_le_of_le (norm_add_le_of_le bL bR) p1) p2) p3) p4) p5) p6) p7) p8) p9) p10).trans_eq (by ring)

end MarkConfig

end QuantumGroup.SixJAsymptotic
