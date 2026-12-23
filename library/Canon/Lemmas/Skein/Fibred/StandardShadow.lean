/-
The shadow diagrams of a standard skein triple over a square of a fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.ShadowUnique
import Canon.Lemmas.Skein.Fibred.StandardGerm
import Canon.Lemmas.Skein.Kauffman.StandardCrossing
import Canon.Lemmas.SurfaceDiagram.BigonCrossing
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.GridAnalysis

/-!
# The shadow diagrams of a standard skein triple

Let three band germs of a fibred three-manifold be, over a square of a fibre chart, the standard
crossing and its two standard smoothings (`Skein.Fibred.IsCrossingGerm`,
`Skein.Fibred.IsSmoothingGerm`), and the same germ away from the square.  Then their shadow
diagrams on the surface form a Kauffman triple: this is the step from the skein relation of
links to the Kauffman relation of diagrams.

## Main results

* `Skein.Fibred.IsCrossingGerm.exists_shadow_eq_iff`,
  `Skein.Fibred.IsSmoothingGerm.exists_shadow_eq_iff`: over the square the shadow of a standard
  crossing is the pair of axes, and the shadow of a standard smoothing is the shadow of its
  arcs.
* `Skein.Fibred.IsCrossingGerm.apply_eq_zero_of_mem_crossingSet`,
  `Skein.Fibred.IsSmoothingGerm.notMem_crossingSet`: over the square the only double point of a
  standard crossing is the centre, and a standard smoothing has none.
* `Skein.Fibred.IsCrossingGerm.mark_eq`: the mark of the shadow diagram of a standard crossing
  at the centre is the pair of quadrants on which the product of the coordinates is positive.
* `Skein.Fibred.IsCrossingGerm.isKauffmanTriple`: the shadow diagrams of a standard crossing
  and of its two standard smoothings form a Kauffman triple.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-! ### Squares of the plane -/

/-- The closed disc of radius `2` of the plane lies in the open square of half side `ρ > 2`. -/
theorem closedBall_subset_plane_box {ρ : ℝ} (hρ : 2 < ρ) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 ⊆ {x | |x 0| < ρ ∧ |x 1| < ρ} := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  have h : ∀ k : Fin 2, |x k| ≤ 2 := fun k =>
    (Real.norm_eq_abs (x k) ▸ PiLp.norm_apply_le x k).trans hx
  exact ⟨(h 0).trans_lt hρ, (h 1).trans_lt hρ⟩

/-- A point of the domain of a plane chart with chart coordinates `0` is the centre of the
chart. -/
theorem eq_symm_zero_of_apply_eq_zero {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {y : F} (hy : y ∈ e.source) (h0 : e y 0 = 0) (h1 : e y 1 = 0) : y = e.symm 0 := by
  rw [← e.left_inv hy]
  congr 1
  ext k
  fin_cases k
  · simpa using h0
  · simpa using h1

/-! ### Corners at the crossing of two lines along the axes -/

/-- **The corners of the two axes.**  Close to the crossing of a line along the first axis run
through at speed `w` and a line along the second axis run through at speed `w'`, the corners
swept from the first line to the second are the two quadrants on which the product of the
coordinates is positive. -/
theorem mem_cornerSet_axes_iff {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {w w' : ℝ} (hw : w ≠ 0) (hw' : w' ≠ 0) (s s' : ℝ) {η : ℝ} {q : F} (hq : q ∈ e.source)
    (h0 : |e q 0| < |w| * η) (h1 : |e q 1| < |w'| * η) :
    q ∈ cornerSet e (fun t => (t - s) • (!₂[w, 0] : EuclideanSpace ℝ (Fin 2)))
      (fun t => (t - s') • (!₂[0, w'] : EuclideanSpace ℝ (Fin 2))) s s' η ↔
      0 < e q 0 * e q 1 := by
  have d₁ : deriv (fun t : ℝ => (t - s) • (!₂[w, 0] : EuclideanSpace ℝ (Fin 2))) s =
      !₂[w, 0] := by
    have h := ((hasDerivAt_id s).sub_const s).smul_const (!₂[w, 0] : EuclideanSpace ℝ (Fin 2))
    rw [one_smul] at h
    exact h.deriv
  have d₂ : deriv (fun t : ℝ => (t - s') • (!₂[0, w'] : EuclideanSpace ℝ (Fin 2))) s' =
      !₂[0, w'] := by
    have h := ((hasDerivAt_id s').sub_const s').smul_const
      (!₂[0, w'] : EuclideanSpace ℝ (Fin 2))
    rw [one_smul] at h
    exact h.deriv
  have hdet : planeDet (!₂[w, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, w'] = w * w' := by
    simp [planeDet]
  constructor
  · rintro ⟨-, a, b, -, -, hpos, heq⟩
    rw [d₁, d₂, hdet] at hpos
    have e0 : e q 0 = a * w := by
      rw [heq]
      simp
    have e1 : e q 1 = b * w' := by
      rw [heq]
      simp
    rw [e0, e1]
    calc (0 : ℝ) < a * (w * w' * b) := hpos
      _ = a * w * (b * w') := by ring
  · intro hpos
    have hwa : 0 < |w| := abs_pos.2 hw
    have hwa' : 0 < |w'| := abs_pos.2 hw'
    refine ⟨hq, e q 0 / w, e q 1 / w', ?_, ?_, ?_, ?_⟩
    · rw [abs_div, div_lt_iff₀ hwa, mul_comm]
      exact h0
    · rw [abs_div, div_lt_iff₀ hwa', mul_comm]
      exact h1
    · rw [d₁, d₂, hdet]
      calc (0 : ℝ) < e q 0 * e q 1 := hpos
        _ = e q 0 / w * (w * w' * (e q 1 / w')) := by field_simp
    · ext k
      fin_cases k
      · simp
        field_simp
      · simp
        field_simp

/-! ### Points of the cores in a fibre chart -/

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- An interior point of `M` whose shadow lies in the domain of the base chart of a fibre chart
is a point `ψ q` of the chart, and the first two coordinates of `q` are the chart coordinates of
the shadow. -/
theorem IsFibreChart.exists_eq_apply (h : IsFibreChart o p e ψ) {x : M}
    (hx : I.IsInteriorPoint x) (hs : p x ∈ e.source) :
    ∃ q, x = ψ q ∧ q 0 = e (p x) 0 ∧ q 1 = e (p x) 1 := by
  obtain ⟨q, rfl⟩ := h.mem_range x hx hs
  exact ⟨q, rfl, by rw [h.chart_proj]; simp, by rw [h.chart_proj]; simp⟩

/-- The shadow of the point `ψ q` of a fibre chart is the point of the base whose chart
coordinates are the first two coordinates of `q`. -/
theorem IsFibreChart.proj_eq_of_apply_eq (h : IsFibreChart o p e ψ) {y : F} (hy : y ∈ e.source)
    {q : EuclideanSpace ℝ (Fin 3)} (h0 : q 0 = e y 0) (h1 : q 1 = e y 1) : p (ψ q) = y := by
  rw [h.proj, ← e.left_inv hy]
  congr 1
  ext k
  fin_cases k
  · simpa using h0
  · simpa using h1

variable {ρ : ℝ} {n : ℕ} {g : Fin n → ℝ × ℝ → M}

/-! ### The cores of a standard crossing over the square -/

/-- Near a parameter of a core of a standard crossing whose point `ψ q` lies over the square, the
core is the upper or the lower strand of the standard crossing run through at constant speed. -/
theorem IsCrossingGerm.exists_eventually_core (h : IsCrossingGerm o p e ψ ρ g) {i : Fin n}
    {s : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| < ρ) (h1 : |q 1| < ρ)
    (hq : g i (s, 0) = ψ q) :
    ∃ (σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (a w : ℝ), (σ = overStrip ∨ σ = underStrip) ∧
      w ≠ 0 ∧ q = σ (a + w * s, 0) ∧ ∀ᶠ r in 𝓝 s, g i (r, 0) = ψ (σ (a + w * r, 0)) := by
  obtain ⟨σ, a, w, ε, hσ, hw, -, hev⟩ := h.strip i s q h0 h1 hq
  have hcont : Filter.Tendsto (fun r : ℝ => ((r, 0) : ℝ × ℝ)) (𝓝 s) (𝓝 (s, 0)) :=
    (continuous_id.prodMk continuous_const).tendsto s
  have hev' : ∀ᶠ r in 𝓝 s, g i (r, 0) = ψ (σ (a + w * r, 0)) := by
    filter_upwards [hcont.eventually hev] with r hr
    simpa using hr
  exact ⟨σ, a, w, hσ, hw, h.chart.injective (hq.symm.trans hev'.self_of_nhds), hev'⟩

/-- **The shadow of a standard crossing over the square is the pair of axes.** -/
theorem IsCrossingGerm.exists_shadow_eq_iff (h : IsCrossingGerm o p e ψ ρ g)
    (hg : IsCoreSystem I fun i s => g i (s, 0)) {y : F} (hy : y ∈ e.source)
    (h0 : |e y 0| < ρ) (h1 : |e y 1| < ρ) :
    (∃ i s, p (g i (s, 0)) = y) ↔ e y 0 = 0 ∨ e y 1 = 0 := by
  constructor
  · rintro ⟨i, s, rfl⟩
    obtain ⟨q, hq, hq0, hq1⟩ := h.chart.exists_eq_apply (hg.2.2.2.2 i s) hy
    obtain ⟨σ, a, w, hσ, -, hqσ, -⟩ :=
      h.exists_eventually_core (hq0 ▸ h0) (hq1 ▸ h1) hq
    rcases hσ with rfl | rfl
    · right
      rw [← hq1, hqσ, overStrip_apply_one]
      simp
    · left
      rw [← hq0, hqσ, underStrip_apply_zero]
      simp
  · rintro (h0' | h1')
    · obtain ⟨i, s, his⟩ := h.under_mem (e y 1) h1
      refine ⟨i, s, ?_⟩
      rw [his]
      exact h.chart.proj_eq_of_apply_eq hy (by rw [underStrip_apply_zero, h0']; simp)
        (by rw [underStrip_apply_one])
    · obtain ⟨i, s, his⟩ := h.over_mem (e y 0) h0
      refine ⟨i, s, ?_⟩
      rw [his]
      exact h.chart.proj_eq_of_apply_eq hy (by rw [overStrip_apply_zero])
        (by rw [overStrip_apply_one, h1']; simp)

/-- **The only double point of a standard crossing over the square is the centre.** -/
theorem IsCrossingGerm.apply_eq_zero_of_mem_crossingSet (h : IsCrossingGerm o p e ψ ρ g)
    (hg : IsCoreSystem I fun i s => g i (s, 0)) {y : F} (hy : y ∈ e.source)
    (h0 : |e y 0| < ρ) (h1 : |e y 1| < ρ) (hcr : y ∈ crossingSet p fun i s => g i (s, 0)) :
    e y 0 = 0 ∧ e y 1 = 0 := by
  obtain ⟨i, j, s, s', rfl, hj, hne⟩ := hcr
  obtain ⟨q, hq, hq0, hq1⟩ := h.chart.exists_eq_apply (hg.2.2.2.2 i s) hy
  obtain ⟨q', hq', hq0', hq1'⟩ := h.chart.exists_eq_apply (hg.2.2.2.2 j s') (hj ▸ hy)
  rw [hj] at hq0' hq1'
  obtain ⟨σ, a, w, hσ, -, hqσ, -⟩ := h.exists_eventually_core (hq0 ▸ h0) (hq1 ▸ h1) hq
  obtain ⟨σ', a', w', hσ', -, hqσ', -⟩ :=
    h.exists_eventually_core (hq0' ▸ h0) (hq1' ▸ h1) hq'
  have hne' : q ≠ q' := by
    rintro rfl
    exact hne (hg.2.2.2.1 i j s s' (hq.trans hq'.symm))
  rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
  · exfalso
    apply hne'
    have ht : a + w * s = a' + w' * s' := by
      have := hq0.trans hq0'.symm
      rwa [hqσ, hqσ', overStrip_apply_zero, overStrip_apply_zero] at this
    rw [hqσ, hqσ', ht]
  · refine ⟨?_, ?_⟩
    · rw [← hq0', hqσ', underStrip_apply_zero]
      simp
    · rw [← hq1, hqσ, overStrip_apply_one]
      simp
  · refine ⟨?_, ?_⟩
    · rw [← hq0, hqσ, underStrip_apply_zero]
      simp
    · rw [← hq1', hqσ', overStrip_apply_one]
      simp
  · exfalso
    apply hne'
    have ht : a + w * s = a' + w' * s' := by
      have := hq1.trans hq1'.symm
      rwa [hqσ, hqσ', underStrip_apply_one, underStrip_apply_one] at this
    rw [hqσ, hqσ', ht]

/-! ### The cores of a standard smoothing -/

variable {C : Set (EuclideanSpace ℝ (Fin 3))} {n' : ℕ} {g' : Fin n' → ℝ × ℝ → M}

/-- **The shadow of a standard smoothing over the square is the shadow of its arcs.** -/
theorem IsSmoothingGerm.exists_shadow_eq_iff (hψ : IsFibreChart o p e ψ)
    (h : IsSmoothingGerm p e ψ ρ C g g') (hg' : IsCoreSystem I fun i s => g' i (s, 0)) {y : F}
    (hy : y ∈ e.source) (h0 : |e y 0| < ρ) (h1 : |e y 1| < ρ) :
    (∃ i s, p (g' i (s, 0)) = y) ↔ ∃ q ∈ C, q 0 = e y 0 ∧ q 1 = e y 1 := by
  constructor
  · rintro ⟨i, s, rfl⟩
    obtain ⟨q, hq, hq0, hq1⟩ := hψ.exists_eq_apply (hg'.2.2.2.2 i s) hy
    exact ⟨q, h.arc i s q (hq0 ▸ h0) (hq1 ▸ h1) hq, hq0, hq1⟩
  · rintro ⟨q, hqC, hq0, hq1⟩
    obtain ⟨i, s, his⟩ := h.arc_mem q hqC (hq0 ▸ h0) (hq1 ▸ h1)
    exact ⟨i, s, by rw [his]; exact hψ.proj_eq_of_apply_eq hy hq0 hq1⟩

/-- **A standard smoothing with flat arcs has no double point over the square.** -/
theorem IsSmoothingGerm.notMem_crossingSet (hψ : IsFibreChart o p e ψ)
    (h : IsSmoothingGerm p e ψ ρ C g g') (hC : ∀ q ∈ C, q 2 = 0)
    (hg' : IsCoreSystem I fun i s => g' i (s, 0)) {y : F} (hy : y ∈ e.source)
    (h0 : |e y 0| < ρ) (h1 : |e y 1| < ρ) : y ∉ crossingSet p fun i s => g' i (s, 0) := by
  rintro ⟨i, j, s, s', rfl, hj, hne⟩
  obtain ⟨q, hq, hq0, hq1⟩ := hψ.exists_eq_apply (hg'.2.2.2.2 i s) hy
  obtain ⟨q', hq', hq0', hq1'⟩ := hψ.exists_eq_apply (hg'.2.2.2.2 j s') (hj ▸ hy)
  rw [hj] at hq0' hq1'
  have hqC := h.arc i s q (hq0 ▸ h0) (hq1 ▸ h1) hq
  have hqC' := h.arc j s' q' (hq0' ▸ h0) (hq1' ▸ h1) hq'
  have hqq : q = q' := by
    ext k
    fin_cases k
    · exact hq0.trans hq0'.symm
    · exact hq1.trans hq1'.symm
    · exact (hC q hqC).trans (hC q' hqC').symm
  exact hne (hg'.2.2.2.1 i j s s' (by rw [hq, hq', hqq]))

omit [TopologicalSpace M] in
/-- Away from the closed square of half side `5/2` the shadow of a standard smoothing is the
shadow of the germ that is smoothed. -/
theorem IsSmoothingGerm.exists_shadow_eq_iff_of_notMem (h : IsSmoothingGerm p e ψ ρ C g g')
    {y : F} (hy : y ∉ e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2}) :
    (∃ i s, p (g' i (s, 0)) = y) ↔ ∃ i s, p (g i (s, 0)) = y := by
  constructor
  · rintro ⟨i, s, rfl⟩
    obtain ⟨i₀, a, w, ε, -, -, hev⟩ := h.outside i s hy
    refine ⟨i₀, a + w * s, ?_⟩
    have h1 := hev.self_of_nhds
    simp only [mul_zero] at h1
    rw [h1]
  · rintro ⟨i, s, rfl⟩
    obtain ⟨i', s', h'⟩ := h.outside_mem i s hy
    exact ⟨i', s', by rw [h']⟩

omit [TopologicalSpace M] in
/-- Near a parameter of a core of a standard smoothing whose shadow lies off the closed square
of half side `5/2`, the core is a core of the germ that is smoothed, run through at constant
speed. -/
theorem IsSmoothingGerm.exists_eventually_core (h : IsSmoothingGerm p e ψ ρ C g g') {i : Fin n'}
    {s : ℝ} (hy : p (g' i (s, 0)) ∉ e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2}) :
    ∃ (i₀ : Fin n) (θ : ℝ → ℝ), ContDiffAt ℝ ∞ θ s ∧ deriv θ s ≠ 0 ∧
      ∀ᶠ r in 𝓝 s, g' i (r, 0) = g i₀ (θ r, 0) := by
  obtain ⟨i₀, a, w, ε, hw, -, hev⟩ := h.outside i s hy
  have hcont : Filter.Tendsto (fun r : ℝ => ((r, 0) : ℝ × ℝ)) (𝓝 s) (𝓝 (s, 0)) :=
    (continuous_id.prodMk continuous_const).tendsto s
  refine ⟨i₀, fun r => a + w * r, ?_, ?_, ?_⟩
  · exact (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
  · have hd : HasDerivAt (fun r : ℝ => a + w * r) (w * 1) s :=
      ((hasDerivAt_id s).const_mul w).const_add a
    rw [hd.deriv, mul_one]
    exact hw
  · filter_upwards [hcont.eventually hev] with r hr
    simpa using hr

variable [ChartedSpace (EuclideanHalfSpace 2) F]

/-- **The mark of the shadow diagram of a standard crossing.**  At the shadow of the crossing the
shadow diagram of a standard crossing marks the two quadrants of the chart on which the product
of the coordinates is positive: the upper strand runs along the first axis, the lower strand
along the second. -/
theorem IsCrossingGerm.mark_eq [IsManifold (𝓡∂ 2) ∞ F] (h : IsCrossingGerm o p e ψ ρ g) (hρ : 0 < ρ)
    (hg : IsCoreSystem I fun i s => g i (s, 0)) {D : SurfaceDiagram (∅ : Set F)}
    (hD : IsShadowDiagram o p (fun i s => g i (s, 0)) D) {i : Fin n} {s : ℝ}
    (his : g i (s, 0) = ψ (overStrip (0, 0))) :
    D.mark (p (g i (s, 0))) =
      ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 (p (g i (s, 0)))) Prop) := by
  have hψ := h.chart
  have hρ' : |(0 : ℝ)| < ρ := by simpa using hρ
  obtain ⟨j, s', hjs⟩ := h.under_mem 0 hρ'
  have hsrc : p (g i (s, 0)) ∈ e.source := by
    rw [his]
    exact hψ.proj_mem_source _
  have he0 : e (p (g i (s, 0))) = 0 := by
    rw [his, hψ.chart_proj]
    ext k
    fin_cases k
    · simp [overStrip_apply_zero]
    · simp [overStrip_apply_one]
  have heq : p (g i (s, 0)) = p (g j (s', 0)) := by
    rw [hjs]
    refine (hψ.proj_eq_of_apply_eq hsrc ?_ ?_).symm
    · rw [he0, underStrip_apply_zero]
      simp
    · rw [he0, underStrip_apply_one]
      simp
  have hne : ¬ (i = j ∧ ∃ k : ℤ, s' = s + k) := by
    rintro ⟨rfl, k, rfl⟩
    have h1 : g i (s + k, 0) = g i (s, 0) := hg.apply_add_intCast i s k
    rw [hjs, his] at h1
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (hψ.injective h1)
    simp only [underStrip_apply_two, overStrip_apply_two, hill_zero] at h2
    norm_num at h2
  have hlt : chartHeight ψ (g j (s', 0)) < chartHeight ψ (g i (s, 0)) := by
    rw [hjs, his, hψ.chartHeight_eq (mem_range_self _), hψ.chartHeight_eq (mem_range_self _),
      hψ.fibreInv_apply, hψ.fibreInv_apply, underStrip_apply_two, overStrip_apply_two, hill_zero]
    norm_num
  obtain ⟨η₀, hη₀, hm⟩ := hD.2 e ψ hψ i j s s' heq hsrc hne hlt
  -- the two branches are the axes run through at constant speed
  obtain ⟨σ, a, w, hσ, hw, hqσ, hev⟩ := h.exists_eventually_core
    (q := overStrip (0, 0)) (by rw [overStrip_apply_zero]; exact hρ')
    (by rw [overStrip_apply_one]; simpa using hρ) his
  obtain ⟨σ', a', w', hσ', hw', hqσ', hev'⟩ := h.exists_eventually_core
    (q := underStrip (0, 0)) (by rw [underStrip_apply_zero]; simpa using hρ)
    (by rw [underStrip_apply_one]; exact hρ') hjs
  have hσo : σ = overStrip := by
    rcases hσ with rfl | rfl
    · rfl
    · exfalso
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hqσ
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hqσ
      simp only [underStrip_apply_one, overStrip_apply_one, underStrip_apply_two,
        overStrip_apply_two, hill_zero] at h1 h2
      rw [← h1] at h2
      norm_num [hill_zero] at h2
  have hσu : σ' = underStrip := by
    rcases hσ' with rfl | rfl
    · exfalso
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hqσ'
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hqσ'
      simp only [underStrip_apply_zero, overStrip_apply_zero, underStrip_apply_two,
        overStrip_apply_two, hill_zero] at h1 h2
      rw [← h1] at h2
      norm_num [hill_zero] at h2
    · rfl
  subst hσo hσu
  have ha : a + w * s = 0 := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hqσ
    simp only [overStrip_apply_zero] at h1
    exact h1.symm
  have ha' : a' + w' * s' = 0 := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hqσ'
    simp only [underStrip_apply_one] at h1
    exact h1.symm
  have h₁ : (fun t => e (p (g i (t, 0)))) =ᶠ[𝓝 s]
      fun t => (t - s) • (!₂[w, 0] : EuclideanSpace ℝ (Fin 2)) := by
    filter_upwards [hev] with t ht
    rw [ht, hψ.chart_proj]
    ext k
    fin_cases k
    · simp [overStrip_apply_zero]
      linear_combination ha
    · simp [overStrip_apply_one]
  have h₂ : (fun t => e (p (g j (t, 0)))) =ᶠ[𝓝 s']
      fun t => (t - s') • (!₂[0, w'] : EuclideanSpace ℝ (Fin 2)) := by
    filter_upwards [hev'] with t ht
    rw [ht, hψ.chart_proj]
    ext k
    fin_cases k
    · simp [underStrip_apply_zero]
    · simp [underStrip_apply_one]
      linear_combination ha'
  obtain ⟨η₁, hη₁, hloc⟩ := exists_forall_cornerSet_eq_of_eventuallyEq e h₁ h₂
  have hη : 0 < min η₀ η₁ / 2 := half_pos (lt_min hη₀ hη₁)
  have hη' : min η₀ η₁ / 2 < min η₀ η₁ := half_lt_self (lt_min hη₀ hη₁)
  rw [hm _ ⟨hη, hη'.trans_le (min_le_left _ _)⟩, hloc _ (hη'.le.trans (min_le_right _ _))]
  refine Filter.Germ.coe_eq.2 ?_
  have hcont : ContinuousAt e (p (g i (s, 0))) := e.continuousAt hsrc
  have hU : {v : EuclideanSpace ℝ (Fin 2) | |v 0| < |w| * (min η₀ η₁ / 2) ∧
      |v 1| < |w'| * (min η₀ η₁ / 2)} ∈ 𝓝 (e (p (g i (s, 0)))) := by
    have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 2) | |v 0| < |w| * (min η₀ η₁ / 2) ∧
        |v 1| < |w'| * (min η₀ η₁ / 2)} := by
      have c0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => |x 0| := by fun_prop
      have c1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => |x 1| := by fun_prop
      exact (isOpen_lt c0 continuous_const).inter (isOpen_lt c1 continuous_const)
    refine hopen.mem_nhds ?_
    rw [he0]
    exact ⟨by simpa using mul_pos (abs_pos.2 hw) hη, by simpa using mul_pos (abs_pos.2 hw') hη⟩
  filter_upwards [e.open_source.mem_nhds hsrc, hcont hU] with q hqs hq
  exact propext (mem_cornerSet_axes_iff hw hw' s s' hqs hq.1 hq.2)

/-! ### The Kauffman triple -/

/-- The arcs of the standard `0`-smoothing are flat. -/
theorem apply_two_eq_zero_of_mem_zeroArcs {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ zeroArcs) :
    q 2 = 0 :=
  hq.1

/-- The arcs of the standard `∞`-smoothing are flat. -/
theorem apply_two_eq_zero_of_mem_inftyArcs {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ inftyArcs) : q 2 = 0 :=
  hq.1

/-- A point of the plane is the shadow of a point of the arcs of the standard `0`-smoothing
exactly if it lies on the standard smoothing of the cross joining the first quadrant to the
third. -/
theorem exists_mem_zeroArcs_iff {v : EuclideanSpace ℝ (Fin 2)} :
    (∃ q ∈ zeroArcs, q 0 = v 0 ∧ q 1 = v 1) ↔ v ∈ smoothingA := by
  constructor
  · rintro ⟨q, ⟨-, hq⟩, h0, h1⟩
    rw [h0, h1] at hq
    exact hq
  · intro hv
    have hv' : |v 1 - v 0| = smoothAbs (v 0 + v 1) := hv
    refine ⟨!₂[v 0, v 1, 0], ⟨by simp, ?_⟩, by simp, by simp⟩
    simpa using hv'

/-- A point of the plane is the shadow of a point of the arcs of the standard `∞`-smoothing
exactly if it lies on the standard smoothing of the cross joining the second quadrant to the
fourth. -/
theorem exists_mem_inftyArcs_iff {v : EuclideanSpace ℝ (Fin 2)} :
    (∃ q ∈ inftyArcs, q 0 = v 0 ∧ q 1 = v 1) ↔ v ∈ smoothingB := by
  constructor
  · rintro ⟨q, ⟨-, hq⟩, h0, h1⟩
    rw [h0, h1] at hq
    exact hq
  · intro hv
    have hv' : |v 0 + v 1| = smoothAbs (v 1 - v 0) := hv
    refine ⟨!₂[v 0, v 1, 0], ⟨by simp, ?_⟩, by simp, by simp⟩
    simpa using hv'

/-- (KT) **The shadow diagrams of a standard skein triple form a Kauffman triple.** -/
theorem IsCrossingGerm.isKauffmanTriple [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsSmoothlyFibred o p)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    {ρ : ℝ} (hρ : 5 / 2 < ρ) {np n0 ni : ℕ} {gp : Fin np → ℝ × ℝ → M}
    {g0 : Fin n0 → ℝ × ℝ → M} {gi : Fin ni → ℝ × ℝ → M} (hc : IsCrossingGerm o p e ψ ρ gp)
    (h0 : IsSmoothingGerm p e ψ ρ zeroArcs gp g0) (hi : IsSmoothingGerm p e ψ ρ inftyArcs gp gi)
    (hgp : IsRegularGerm o p gp) (hg0 : IsRegularGerm o p g0) (hgi : IsRegularGerm o p gi)
    {Dp D0 Di : SurfaceDiagram (∅ : Set F)}
    (hDp : IsShadowDiagram o p (fun i s => gp i (s, 0)) Dp)
    (hD0 : IsShadowDiagram o p (fun i s => g0 i (s, 0)) D0)
    (hDi : IsShadowDiagram o p (fun i s => gi i (s, 0)) Di) : Dp.IsKauffmanTriple D0 Di := by
  have hψ := hc.chart
  have he : IsSmoothChart (𝓡 2) e := hp.2 e ψ hψ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hcp := hgp.1.isCoreSystem
  have hc0 := hg0.1.isCoreSystem
  have hci := hgi.1.isCoreSystem
  have hSo : IsOpen {x : EuclideanSpace ℝ (Fin 2) | |x 0| < ρ ∧ |x 1| < ρ} :=
    isOpen_plane_box ρ
  -- the crossing
  obtain ⟨i₁, s₁, h₁⟩ := hc.over_mem 0 (by simpa using hρ0)
  have hp₀s : p (gp i₁ (s₁, 0)) ∈ e.source := by
    rw [h₁]
    exact hψ.proj_mem_source _
  have hp₀0 : e (p (gp i₁ (s₁, 0))) = 0 := by
    rw [h₁, hψ.chart_proj]
    ext k
    fin_cases k
    · simp [overStrip_apply_zero]
    · simp [overStrip_apply_one]
  -- the closed square of half side `5/2` lies in the open square
  have hU : ∀ y, y ∈ e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2} →
      y ∈ e.source ∧ |e y 0| < ρ ∧ |e y 1| < ρ := by
    intro y hy
    obtain ⟨hys, hy0, hy1⟩ := hψ.mem_symm_image_iff.1 hy
    exact ⟨hys, hy0.trans_lt hρ, hy1.trans_lt hρ⟩
  have hU' : ∀ y, y ∉ (restrPreimage e {x | |x 0| < ρ ∧ |x 1| < ρ} hSo).source →
      y ∉ e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2} := fun y hy hyU =>
    hy ((mem_restrPreimage_source e hSo).2 ⟨(hU y hyU).1, (hU y hyU).2⟩)
  refine ⟨p (gp i₁ (s₁, 0)), restrPreimage e {x | |x 0| < ρ ∧ |x 1| < ρ} hSo,
    he.restrPreimage hSo, ?_, hp₀0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (mem_restrPreimage_source e hSo).2 ⟨hp₀s, ?_⟩
    rw [hp₀0]
    exact ⟨by simpa using hρ0, by simpa using hρ0⟩
  · intro z hz
    exact mem_restrPreimage_target e hSo (by rw [hψ.target_eq]; exact mem_univ _)
      (closedBall_subset_plane_box (by linarith) hz)
  · rw [image_inter_source_eq_iff]
    intro y hy
    obtain ⟨hys, hy0, hy1⟩ := (mem_restrPreimage_source e hSo).1 hy
    rw [hDp.1]
    exact hc.exists_shadow_eq_iff hcp hys hy0 hy1
  · exact hc.mark_eq hρ0 hcp hDp h₁
  · rw [image_inter_source_eq_iff]
    intro y hy
    obtain ⟨hys, hy0, hy1⟩ := (mem_restrPreimage_source e hSo).1 hy
    rw [hD0.1]
    exact (h0.exists_shadow_eq_iff hψ hc0 hys hy0 hy1).trans exists_mem_zeroArcs_iff
  · rw [image_inter_source_eq_iff]
    intro y hy
    obtain ⟨hys, hy0, hy1⟩ := (mem_restrPreimage_source e hSo).1 hy
    rw [hDi.1]
    exact (hi.exists_shadow_eq_iff hψ hci hys hy0 hy1).trans exists_mem_inftyArcs_iff
  · ext y
    rw [mem_sdiff, mem_sdiff, hD0.1, hDp.1]
    exact and_congr_left fun hy => h0.exists_shadow_eq_iff_of_notMem (hU' y hy)
  · ext y
    rw [mem_sdiff, mem_sdiff, hDi.1, hDp.1]
    exact and_congr_left fun hy => hi.exists_shadow_eq_iff_of_notMem (hU' y hy)
  · intro y hy
    by_cases hyU : y ∈ e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2}
    · obtain ⟨hys, hy0, hy1⟩ := hU y hyU
      have mp : Dp.mark y = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 y) Prop) := by
        refine hDp.mark_eq_of_isArcAt ?_
        rintro ⟨i, s, rfl⟩
        refine hgp.2.1.isArcAt_shadow hp hcp fun hcr => hy ?_
        obtain ⟨z0, z1⟩ := hc.apply_eq_zero_of_mem_crossingSet hcp hys hy0 hy1 hcr
        rw [eq_symm_zero_of_apply_eq_zero hys z0 z1, eq_symm_zero_of_apply_eq_zero hp₀s
          (by rw [hp₀0]; rfl) (by rw [hp₀0]; rfl)]
      have m0 : D0.mark y = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 y) Prop) := by
        refine hD0.mark_eq_of_isArcAt ?_
        rintro ⟨i, s, rfl⟩
        exact hg0.2.1.isArcAt_shadow hp hc0 (h0.notMem_crossingSet hψ
          (fun q => apply_two_eq_zero_of_mem_zeroArcs) hc0 hys hy0 hy1)
      have mi : Di.mark y = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 y) Prop) := by
        refine hDi.mark_eq_of_isArcAt ?_
        rintro ⟨i, s, rfl⟩
        exact hgi.2.1.isArcAt_shadow hp hci (hi.notMem_crossingSet hψ
          (fun q => apply_two_eq_zero_of_mem_inftyArcs) hci hys hy0 hy1)
      exact ⟨m0.trans mp.symm, mi.trans mp.symm⟩
    · have hN : (e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2})ᶜ ∈ 𝓝 y :=
        (hψ.isCompact_symm_image (isCompact_plane_closedBox _)).isClosed.isOpen_compl.mem_nhds
          hyU
      exact ⟨hDp.mark_eq_of_eventually_eq hp hcp hc0 hgp.2.1 hg0.2.1 hD0 hN
          (fun i s his => h0.exists_eventually_core his) fun i s his => h0.outside_mem i s his,
        hDp.mark_eq_of_eventually_eq hp hcp hci hgp.2.1 hgi.2.1 hDi hN
          (fun i s his => hi.exists_eventually_core his) fun i s his => hi.outside_mem i s his⟩

end Skein.Fibred
