/-
Existence of exchange charts: two strands crossing a wall near each other, in normal form.
-/
import Canon.Lemmas.Skein.Wall.ExchangeChart
import Canon.Lemmas.Skein.Wall.ExchangeShear
import Canon.Lemmas.Skein.Wall.TransverseGraph
import Canon.Lemmas.Skein.Wall.WallChartShear
import Canon.Lemmas.Skein.Wall.WallNear

/-!
# Existence of exchange charts

Let `p₁`, `p₂` be two wall points of a germ of a tangle with cores transverse to the wall, over
different points of the domain of one wall chart `e₀`, and the only wall points over this domain
with height within `L` of `h`.  Then the domain carries a wall chart which is an exchange chart
(`Skein.KRel.IsExchangeChart`) for the two strands: `Skein.KRel.exists_isExchangeChart`.

The chart is `e₀` followed by three maps of the plane:

* a diagonal affine map, which puts `p₁` at `(0, 1)` and `p₂` at `(0, -1)`; in this chart `e₁`
  the shadows of the two strands are graphs `x₁ = Gᵢ x₀` near the two points, with heights
  `Zᵢ x₀`;
* the scaling `x₀ ↦ x₀ / μ`, after which the graphs are `x₁ = Gᵢ (μ x₀)`, close to the two
  lines `x₁ = ± 1` over `|x₀| ≤ 6`;
* the shear `v ↦ v + Skein.KRel.exchangeShear G₁ G₂ μ v`, which maps the two graphs over
  `|x₀| ≤ 5` to the two lines.

For small `μ` the box `|x₀| ≤ 5`, `|x₁| ≤ 5` of the final chart lies over the thin box
`|x₀| ≤ 5 μ`, `|x₁| ≤ 6` of `e₁`, over which the cores have no other point with height within
`L` of `h`.
-/

open scoped Manifold ContDiff Topology NNReal
open Set

noncomputable section

namespace Skein.KRel

/-- A continuous function at `0` stays within `r` of its value at `0` on a small interval. -/
theorem exists_pos_forall_abs_sub_le {F : ℝ → ℝ} (hF : Continuous F) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ∀ x : ℝ, |x| ≤ ρ → |F x - F 0| ≤ r := by
  obtain ⟨d, hd, h⟩ := Metric.continuousAt_iff.1 (hF.continuousAt (x := 0)) r hr
  refine ⟨d / 2, by positivity, fun x hx => ?_⟩
  have := h (x := x) (by rw [Real.dist_eq, sub_zero]; linarith)
  rw [Real.dist_eq] at this
  exact this.le

/-- On an interval around `s₀` on which `f` is continuous and injective, with `f s₀ = 0` and
every value of `[-ρ, ρ]` taken, the parameters with `|f s| ≤ ν`, `0 < ν ≤ ρ`, form a closed
interval with `s₀` in its interior, at the two ends of which `|f| = ν`. -/
theorem exists_Icc_of_injOn {f : ℝ → ℝ} {s₀ δ ρ ν : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn f (Icc (s₀ - δ) (s₀ + δ))) (hinj : InjOn f (Icc (s₀ - δ) (s₀ + δ)))
    (h0 : f s₀ = 0) (hsurj : ∀ x ∈ Icc (-ρ) ρ, ∃ s ∈ Icc (s₀ - δ) (s₀ + δ), f s = x)
    (hν : 0 < ν) (hνρ : ν ≤ ρ) :
    ∃ α β : ℝ, s₀ ∈ Ioo α β ∧ Icc α β ⊆ Icc (s₀ - δ) (s₀ + δ) ∧ |f α| = ν ∧ |f β| = ν ∧
      ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), (|f s| ≤ ν ↔ s ∈ Icc α β) := by
  have hs₀ : s₀ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  obtain ⟨p, hp, hfp⟩ := hsurj (-ν) ⟨by linarith, by linarith⟩
  obtain ⟨q, hq, hfq⟩ := hsurj ν ⟨by linarith, hνρ⟩
  have hp' : |f p| = ν := by rw [hfp, abs_neg, abs_of_pos hν]
  have hq' : |f q| = ν := by rw [hfq, abs_of_pos hν]
  rcases hc.strictMonoOn_of_injOn_Icc' (by linarith) hinj with hm | hm
  · have h1 : p < s₀ := (hm.lt_iff_lt hp hs₀).1 (by rw [hfp, h0]; linarith)
    have h2 : s₀ < q := (hm.lt_iff_lt hs₀ hq).1 (by rw [hfq, h0]; exact hν)
    refine ⟨p, q, ⟨h1, h2⟩, fun s hs => ⟨hp.1.trans hs.1, hs.2.trans hq.2⟩, hp', hq',
      fun s hs => ?_⟩
    rw [abs_le, ← hfp, ← hfq, hm.le_iff_le hp hs, hm.le_iff_le hs hq]
    rfl
  · have h1 : q < s₀ := (hm.lt_iff_gt hs₀ hq).1 (by rw [hfq, h0]; exact hν)
    have h2 : s₀ < p := (hm.lt_iff_gt hp hs₀).1 (by rw [hfp, h0]; linarith)
    refine ⟨q, p, ⟨h1, h2⟩, fun s hs => ⟨hq.1.trans hs.1, hs.2.trans hp.2⟩, hq', hp',
      fun s hs => ?_⟩
    rw [abs_le, ← hfp, ← hfq, hm.le_iff_ge hp hs, hm.le_iff_ge hs hq, and_comm]
    rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}

omit [ChartedSpace H S] in
/-- **One strand in the straightened chart.**  Let the shadow of the core of the component `k`
be, in the chart `e₁` and for the parameters of a window, the graph `x₁ = G x₀` over
`|x₀| ≤ ρ`, with height `Z x₀`, and let `e` be a chart with the same domain whose first
coordinate is that of `e₁` divided by `μ` and which maps the points of the graph over
`|x₀| ≤ 5 μ` to the line `x₁ = y`.  Then the parameters `[α, β]` of the window with
`|x₀| ≤ 5 μ` run, in the chart `e`, over the segment `|x₀| ≤ 5` of the line `x₁ = y`, as the
graph of the height `Z (μ x₀)`, from one end of this segment to the other, and cover it. -/
theorem exists_arc_of_graph {e₁ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {k : Fin n ⊕ Fin m}
    {s₀ δ ρ μ y : ℝ} {G Z : ℝ → ℝ} (hμ : 0 < μ) (hμρ : 5 * μ ≤ ρ)
    (hsrc : e.source = e₁.source)
    (hJsrc : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), (core c a k s).1 ∈ e₁.source)
    (hfs : ∀ x ∈ Icc (-ρ) ρ, ∃ s ∈ Icc (s₀ - δ) (s₀ + δ), e₁ (core c a k s).1 0 = x)
    (hgr : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), |e₁ (core c a k s).1 0| ≤ ρ →
      e₁ (core c a k s).1 1 = G (e₁ (core c a k s).1 0) ∧
        (core c a k s).2 = Z (e₁ (core c a k s).1 0))
    (he0 : ∀ x ∈ e₁.source, e x 0 = μ⁻¹ * e₁ x 0)
    (hstr : ∀ x ∈ e₁.source, |e₁ x 0| ≤ 5 * μ → e₁ x 1 = G (e₁ x 0) → e x 1 = y)
    {α β : ℝ} (hle : α ≤ β) (hαβ : Icc α β ⊆ Icc (s₀ - δ) (s₀ + δ))
    (hα : |e₁ (core c a k α).1 0| = 5 * μ) (hβ : |e₁ (core c a k β).1 0| = 5 * μ)
    (hiff : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), (|e₁ (core c a k s).1 0| ≤ 5 * μ ↔ s ∈ Icc α β)) :
    (∀ s ∈ Icc α β, (core c a k s).1 ∈ e.source ∧ |e (core c a k s).1 0| ≤ 5 ∧
      e (core c a k s).1 1 = y ∧ (core c a k s).2 = Z (μ * e (core c a k s).1 0)) ∧
    (|e (core c a k α).1 0| = 5 ∧ |e (core c a k β).1 0| = 5) ∧
    ∀ x ∈ Icc (-5 : ℝ) 5, ∃ s ∈ Icc α β, e (core c a k s).1 0 = x := by
  have hend : ∀ s ∈ Icc α β, |e₁ (core c a k s).1 0| = 5 * μ → |e (core c a k s).1 0| = 5 :=
    fun s hs h5 => by
      rw [he0 _ (hJsrc s (hαβ hs)), abs_mul, abs_of_pos (inv_pos.2 hμ), h5]
      field_simp
  refine ⟨fun s hs => ?_, ⟨hend α (left_mem_Icc.2 hle) hα, hend β (right_mem_Icc.2 hle) hβ⟩,
    fun x hx => ?_⟩
  · have hsJ := hαβ hs
    have hx := hJsrc s hsJ
    have h5 : |e₁ (core c a k s).1 0| ≤ 5 * μ := (hiff s hsJ).2 hs
    have hg := hgr s hsJ (h5.trans hμρ)
    refine ⟨hsrc ▸ hx, ?_, hstr _ hx h5 hg.1, ?_⟩
    · rw [he0 _ hx, abs_mul, abs_of_pos (inv_pos.2 hμ), inv_mul_le_iff₀ hμ, mul_comm]
      exact h5
    · rw [he0 _ hx, mul_inv_cancel_left₀ hμ.ne']
      exact hg.2
  · have hμx : |μ * x| ≤ 5 * μ := by
      rw [abs_mul, abs_of_pos hμ, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 hx) hμ.le
    obtain ⟨s, hsJ, hs⟩ := hfs (μ * x) (abs_le.1 (hμx.trans hμρ))
    refine ⟨s, (hiff s hsJ).1 (by rw [hs]; exact hμx), ?_⟩
    rw [he0 _ (hJsrc s hsJ), hs, inv_mul_cancel_left₀ hμ.ne']

/-- **Existence of exchange charts.**  Let `(c, a)` be a germ of a tangle with cores transverse
to the wall and `p₁ = (k₁, s₁)`, `p₂ = (k₂, s₂)` two wall points over different points of the
domain of one wall chart `e₀`, which are the only wall points over this domain with height
within `L` of `h`.  For any neighbourhoods `U₁`, `U₂` of the two parameters and any `κ > 0`
there is a wall chart `e` with the domain of `e₀`, whose first coordinate is a multiple of that
of `e₀`, which is an exchange chart with `p₁` at `(0, 1)` and `p₂` at `(0, -1)`, the two arcs
having their parameters in `U₁`, `U₂` and their heights within `κ` of those of `p₁`, `p₂`. -/
theorem exists_isExchangeChart [T2Space S]
    {o : Manifold.Orientation I S} {W : Set S} {X : Set S}
    {e₀ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ₀ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ₀ : IsWallChart o W e₀ ψ₀)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I X c a) (htr : IsCoreTransverse o W c a)
    {k₁ k₂ : Fin n ⊕ Fin m} {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ coreDom (n := n) (m := m) k₁) (hs₂ : s₂ ∈ coreDom (n := n) (m := m) k₂)
    (hsrc₁ : (core c a k₁ s₁).1 ∈ e₀.source) (hsrc₂ : (core c a k₂ s₂).1 ∈ e₀.source)
    (hw₁ : (core c a k₁ s₁).1 ∈ W) (hw₂ : (core c a k₂ s₂).1 ∈ W)
    (hne : (core c a k₁ s₁).1 ≠ (core c a k₂ s₂).1) {h L : ℝ}
    (hiso : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core c a k s).1 ∈ W →
      (core c a k s).1 ∈ e₀.source → |(core c a k s).2 - h| ≤ L →
      SameParam k k₁ s s₁ ∨ SameParam k k₂ s s₂)
    {U₁ U₂ : Set ℝ} (hU₁ : U₁ ∈ 𝓝 s₁) (hU₂ : U₂ ∈ 𝓝 s₂) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (lam α₁ β₁ α₂ β₂ : ℝ) (ζ₁ ζ₂ : ℝ → ℝ),
      IsWallChart o W e ψ ∧ e.source = e₀.source ∧ lam ≠ 0 ∧
      (∀ x ∈ e₀.source, e x 0 = lam * e₀ x 0) ∧
      IsExchangeChart e c a k₁ k₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ h L ∧
      s₁ ∈ Ioo α₁ β₁ ∧ Icc α₁ β₁ ⊆ U₁ ∧ s₂ ∈ Ioo α₂ β₂ ∧ Icc α₂ β₂ ⊆ U₂ ∧
      (∀ x ∈ Icc (-5 : ℝ) 5, |ζ₁ x - (core c a k₁ s₁).2| ≤ κ) ∧
      ∀ x ∈ Icc (-5 : ℝ) 5, |ζ₂ x - (core c a k₂ s₂).2| ≤ κ := by
  -- the two points in the chart `e₀`
  have h01 : e₀ (core c a k₁ s₁).1 0 = 0 := (hψ₀.mem_wall_iff _ hsrc₁).1 hw₁
  have h02 : e₀ (core c a k₂ s₂).1 0 = 0 := (hψ₀.mem_wall_iff _ hsrc₂).1 hw₂
  have hy : e₀ (core c a k₁ s₁).1 1 ≠ e₀ (core c a k₂ s₂).1 1 := by
    intro hy
    refine hne (e₀.injOn hsrc₁ hsrc₂ ?_)
    ext i
    fin_cases i
    · exact h01.trans h02.symm
    · exact hy
  have hy' : e₀ (core c a k₁ s₁).1 1 - e₀ (core c a k₂ s₂).1 1 ≠ 0 := sub_ne_zero.2 hy
  -- the diagonal map which puts them at `(0, 1)` and `(0, -1)`
  obtain ⟨σ, hσ0, hσA⟩ : ∃ σ : ℝ, σ ≠ 0 ∧
      0 < σ * (2 / (e₀ (core c a k₁ s₁).1 1 - e₀ (core c a k₂ s₂).1 1)) := by
    rcases lt_or_gt_of_ne hy' with hlt | hlt
    · refine ⟨-1, by norm_num, ?_⟩
      rw [neg_one_mul, neg_pos]
      exact div_neg_of_pos_of_neg two_pos hlt
    · exact ⟨1, one_ne_zero, by rw [one_mul]; exact div_pos two_pos hlt⟩
  obtain ⟨e₁, ψ₁, hψ₁, hsrc_e₁, he₁⟩ := hψ₀.exists_comp_diag hσA
    (-(e₀ (core c a k₁ s₁).1 1 + e₀ (core c a k₂ s₂).1 1) /
      (e₀ (core c a k₁ s₁).1 1 - e₀ (core c a k₂ s₂).1 1))
  have he₁0 : ∀ x ∈ e₀.source, e₁ x 0 = σ * e₀ x 0 := fun x hx => by
    rw [he₁ x hx]
    simp
  have hp₁0 : e₁ (core c a k₁ s₁).1 0 = 0 := by rw [he₁0 _ hsrc₁, h01, mul_zero]
  have hp₂0 : e₁ (core c a k₂ s₂).1 0 = 0 := by rw [he₁0 _ hsrc₂, h02, mul_zero]
  have hp₁1 : e₁ (core c a k₁ s₁).1 1 = 1 := by
    rw [he₁ _ hsrc₁]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring
  have hp₂1 : e₁ (core c a k₂ s₂).1 1 = -1 := by
    rw [he₁ _ hsrc₂]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring
  have hsrc₁' : (core c a k₁ s₁).1 ∈ e₁.source := hsrc_e₁ ▸ hsrc₁
  have hsrc₂' : (core c a k₂ s₂).1 ∈ e₁.source := hsrc_e₁ ▸ hsrc₂
  -- near the two points the shadows are graphs
  obtain ⟨δ₁, ρ₁, G₁, Z₁, hδ₁, hρ₁, hG₁, hZ₁, hJU₁, hJint₁, hJsrc₁, hfc₁, hfi₁, hfs₁, hgr₁⟩ :=
    hψ₁.exists_graph_of_deriv_ne_zero hg hs₁ hsrc₁' hp₁0
      (htr e₁ ψ₁ hψ₁ k₁ s₁ hs₁ hsrc₁' hp₁0) hU₁
  obtain ⟨δ₂, ρ₂, G₂, Z₂, hδ₂, hρ₂, hG₂, hZ₂, hJU₂, hJint₂, hJsrc₂, hfc₂, hfi₂, hfs₂, hgr₂⟩ :=
    hψ₁.exists_graph_of_deriv_ne_zero hg hs₂ hsrc₂' hp₂0
      (htr e₁ ψ₁ hψ₁ k₂ s₂ hs₂ hsrc₂' hp₂0) hU₂
  have hs₁J : s₁ ∈ Icc (s₁ - δ₁) (s₁ + δ₁) := ⟨by linarith, by linarith⟩
  have hs₂J : s₂ ∈ Icc (s₂ - δ₂) (s₂ + δ₂) := ⟨by linarith, by linarith⟩
  have hgr₁' := hgr₁ s₁ hs₁J (by rw [hp₁0, abs_zero]; exact hρ₁.le)
  have hgr₂' := hgr₂ s₂ hs₂J (by rw [hp₂0, abs_zero]; exact hρ₂.le)
  rw [hp₁0, hp₁1] at hgr₁'
  rw [hp₂0, hp₂1] at hgr₂'
  obtain ⟨hG₁0, hZ₁0⟩ := hgr₁'
  obtain ⟨hG₂0, hZ₂0⟩ := hgr₂'
  -- the other points of the cores stay away from the thin box
  obtain ⟨ν, hν, hC⟩ := hψ₁.exists_pos_forall_sameParam_of_abs_le hg (k₁ := k₁) (k₂ := k₂)
    (s₁ := s₁) (s₂ := s₂) (h := h) (L := L)
    (fun k s hs hw hsrc hh => hiso k s hs hw (hsrc_e₁ ▸ hsrc) hh) (lt_min hδ₁ hδ₂) 6
  -- the scale
  obtain ⟨ε, hε, hlip⟩ := exists_pos_forall_lipschitzWith_exchangeShear hG₁ hG₂ hG₁0.symm
    hG₂0.symm
  obtain ⟨r₁, hr₁, hc₁⟩ := exists_pos_forall_abs_sub_le hG₁.continuous (r := 1 / 2) (by norm_num)
  obtain ⟨r₂, hr₂, hc₂⟩ := exists_pos_forall_abs_sub_le hG₂.continuous (r := 1 / 2) (by norm_num)
  obtain ⟨r₃, hr₃, hc₃⟩ := exists_pos_forall_abs_sub_le hZ₁.continuous hκ
  obtain ⟨r₄, hr₄, hc₄⟩ := exists_pos_forall_abs_sub_le hZ₂.continuous hκ
  rw [← hG₁0] at hc₁
  rw [← hG₂0] at hc₂
  rw [← hZ₁0] at hc₃
  rw [← hZ₂0] at hc₄
  obtain ⟨μ, hμ, hμε, hμr₁, hμr₂, hμr₃, hμr₄, hμν, hμρ₁, hμρ₂⟩ : ∃ μ : ℝ, 0 < μ ∧ |μ| < ε ∧
      6 * μ ≤ r₁ ∧ 6 * μ ≤ r₂ ∧ 6 * μ ≤ r₃ ∧ 6 * μ ≤ r₄ ∧ 5 * μ ≤ ν ∧ 5 * μ ≤ ρ₁ ∧
      5 * μ ≤ ρ₂ := by
    have hmin : ∀ {p q : ℝ}, 0 < p → 0 < q → ∃ μ : ℝ, 0 < μ ∧ μ ≤ p ∧ μ ≤ q :=
      fun {p q} hp hq => ⟨min p q, lt_min hp hq, min_le_left _ _, min_le_right _ _⟩
    obtain ⟨μ₁, hμ₁, h1, h1'⟩ := hmin (half_pos hε) (div_pos hr₁ (by norm_num : (0 : ℝ) < 6))
    obtain ⟨μ₂, hμ₂, h2, h2'⟩ := hmin hμ₁ (div_pos hr₂ (by norm_num : (0 : ℝ) < 6))
    obtain ⟨μ₃, hμ₃, h3, h3'⟩ := hmin hμ₂ (div_pos hr₃ (by norm_num : (0 : ℝ) < 6))
    obtain ⟨μ₄, hμ₄, h4, h4'⟩ := hmin hμ₃ (div_pos hr₄ (by norm_num : (0 : ℝ) < 6))
    obtain ⟨μ₅, hμ₅, h5, h5'⟩ := hmin hμ₄ (div_pos hν (by norm_num : (0 : ℝ) < 5))
    obtain ⟨μ₆, hμ₆, h6, h6'⟩ := hmin hμ₅ (div_pos hρ₁ (by norm_num : (0 : ℝ) < 5))
    obtain ⟨μ₇, hμ₇, h7, h7'⟩ := hmin hμ₆ (div_pos hρ₂ (by norm_num : (0 : ℝ) < 5))
    refine ⟨μ₇, hμ₇, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [abs_of_pos hμ₇]
      linarith
    all_goals linarith
  -- the graphs are close to the lines over `|x₀| ≤ 6`
  have hμx : ∀ {x r : ℝ}, |x| ≤ 6 → 6 * μ ≤ r → |μ * x| ≤ r := fun {x r} hx hr => by
    rw [abs_mul, abs_of_pos hμ]
    nlinarith [abs_nonneg x]
  have hGμ : ∀ x : ℝ, |x| ≤ 6 → |G₁ (μ * x) - 1| ≤ 1 / 2 ∧ |G₂ (μ * x) + 1| ≤ 1 / 2 :=
    fun x hx => ⟨hc₁ _ (hμx hx hμr₁), by simpa using hc₂ _ (hμx hx hμr₂)⟩
  -- the scaling and the shear
  obtain ⟨e₂, ψ₂, hψ₂, hsrc_e₂, he₂⟩ := hψ₁.exists_comp_diag (lam := μ⁻¹) (a := 1)
    (by rw [mul_one]; exact inv_pos.2 hμ) 0
  have hK : ((1 / 2 : ℝ≥0)) < 1 := by norm_num
  obtain ⟨e, ψ, hψ, hsrc_e, he⟩ := hψ₂.exists_comp_shear
    (contDiff_exchangeShear_right hG₁ hG₂ μ) hK (hlip μ hμε) (exchangeShear_apply_zero μ)
  have hsrc : e.source = e₁.source := hsrc_e.trans hsrc_e₂
  have he₂0 : ∀ x ∈ e₁.source, e₂ x 0 = μ⁻¹ * e₁ x 0 := fun x hx => by
    rw [he₂ x hx]
    simp
  have he₂1 : ∀ x ∈ e₁.source, e₂ x 1 = e₁ x 1 := fun x hx => by
    rw [he₂ x hx]
    simp
  have he0 : ∀ x ∈ e₁.source, e x 0 = μ⁻¹ * e₁ x 0 := fun x hx => by
    rw [he x (hsrc_e₂ ▸ hx), PiLp.add_apply, exchangeShear_apply_zero, add_zero, he₂0 x hx]
  have he1 : ∀ x ∈ e₁.source, e x 1 = e₁ x 1 + exchangeShear G₁ G₂ μ (e₂ x) 1 := fun x hx => by
    rw [he x (hsrc_e₂ ▸ hx), PiLp.add_apply, he₂1 x hx]
  have hv0 : ∀ x ∈ e₁.source, |e₁ x 0| ≤ 5 * μ → |e₂ x 0| ≤ 5 := fun x hx h5 => by
    rw [he₂0 x hx, abs_mul, abs_of_pos (inv_pos.2 hμ), inv_mul_le_iff₀ hμ, mul_comm]
    exact h5
  have hμe₂ : ∀ x ∈ e₁.source, μ * e₂ x 0 = e₁ x 0 := fun x hx => by
    rw [he₂0 x hx, mul_inv_cancel_left₀ hμ.ne']
  -- the two graphs go to the two lines
  have hstr₁ : ∀ x ∈ e₁.source, |e₁ x 0| ≤ 5 * μ → e₁ x 1 = G₁ (e₁ x 0) → e x 1 = 1 := by
    intro x hx h5 hG
    have h6 : |e₂ x 0| ≤ 6 := (hv0 x hx h5).trans (by norm_num)
    have h1 : |e₂ x 1 - 1| ≤ 1 / 2 := by
      rw [he₂1 x hx, hG, ← hμe₂ x hx]
      exact (hGμ _ h6).1
    rw [he1 x hx, exchangeShear_apply_one_of_abs_le (hv0 x hx h5) h1, hμe₂ x hx, hG]
    ring
  have hstr₂ : ∀ x ∈ e₁.source, |e₁ x 0| ≤ 5 * μ → e₁ x 1 = G₂ (e₁ x 0) → e x 1 = -1 := by
    intro x hx h5 hG
    have h6 : |e₂ x 0| ≤ 6 := (hv0 x hx h5).trans (by norm_num)
    have h1 : |e₂ x 1 - -1| ≤ 1 / 2 := by
      rw [he₂1 x hx, hG, ← hμe₂ x hx, sub_neg_eq_add]
      exact (hGμ _ h6).2
    rw [he1 x hx, exchangeShear_apply_one_of_abs_le' (hv0 x hx h5) h1, hμe₂ x hx, hG]
    ring
  -- the two arcs
  obtain ⟨α₁, β₁, hs₁αβ, hαβJ₁, hα₁, hβ₁, hiff₁⟩ := exists_Icc_of_injOn hδ₁ hfc₁ hfi₁ hp₁0
    hfs₁ (ν := 5 * μ) (by positivity) hμρ₁
  obtain ⟨α₂, β₂, hs₂αβ, hαβJ₂, hα₂, hβ₂, hiff₂⟩ := exists_Icc_of_injOn hδ₂ hfc₂ hfi₂ hp₂0
    hfs₂ (ν := 5 * μ) (by positivity) hμρ₂
  obtain ⟨harc₁, hends₁, hsurj₁⟩ := exists_arc_of_graph hμ hμρ₁ hsrc hJsrc₁ hfs₁ hgr₁ he0 hstr₁
    (hs₁αβ.1.trans hs₁αβ.2).le hαβJ₁ hα₁ hβ₁ hiff₁
  obtain ⟨harc₂, hends₂, hsurj₂⟩ := exists_arc_of_graph hμ hμρ₂ hsrc hJsrc₂ hfs₂ hgr₂ he0 hstr₂
    (hs₂αβ.1.trans hs₂αβ.2).le hαβJ₂ hα₂ hβ₂ hiff₂
  have hmin₁ : Icc (s₁ - min δ₁ δ₂) (s₁ + min δ₁ δ₂) ⊆ Icc (s₁ - δ₁) (s₁ + δ₁) :=
    Icc_subset_Icc (by linarith [min_le_left δ₁ δ₂]) (by linarith [min_le_left δ₁ δ₂])
  have hmin₂ : Icc (s₂ - min δ₁ δ₂) (s₂ + min δ₁ δ₂) ⊆ Icc (s₂ - δ₂) (s₂ + δ₂) :=
    Icc_subset_Icc (by linarith [min_le_right δ₁ δ₂]) (by linarith [min_le_right δ₁ δ₂])
  refine ⟨e, ψ, μ⁻¹ * σ, α₁, β₁, α₂, β₂, fun x => Z₁ (μ * x), fun x => Z₂ (μ * x), hψ,
    hsrc.trans hsrc_e₁, mul_ne_zero (inv_pos.2 hμ).ne' hσ0, fun x hx => ?_,
    ⟨hZ₁.comp (contDiff_const.mul contDiff_id), hZ₂.comp (contDiff_const.mul contDiff_id),
      hαβJ₁.trans hJint₁, hαβJ₂.trans hJint₂, harc₁, harc₂, hends₁, hends₂, hsurj₁, hsurj₂,
      fun k s hs hsk h0 h1 hh => ?_⟩,
    hs₁αβ, hαβJ₁.trans hJU₁, hs₂αβ, hαβJ₂.trans hJU₂, fun x hx => ?_, fun x hx => ?_⟩
  · rw [he0 x (hsrc_e₁ ▸ hx), he₁0 x hx, mul_assoc]
  · -- the isolation
    have hx : (core c a k s).1 ∈ e₁.source := hsrc ▸ hsk
    have h0' : |e₁ (core c a k s).1 0| ≤ 5 * μ := by
      have := h0
      rw [he0 _ hx, abs_mul, abs_of_pos (inv_pos.2 hμ), inv_mul_le_iff₀ hμ, mul_comm] at this
      exact this
    have h1' : |e₁ (core c a k s).1 1| ≤ 6 := by
      have h2 := abs_exchangeShear_apply_one_le hGμ (e₂ (core c a k s).1)
      have h3 : e₁ (core c a k s).1 1 =
          e (core c a k s).1 1 - exchangeShear G₁ G₂ μ (e₂ (core c a k s).1) 1 := by
        rw [he1 _ hx]
        ring
      rw [h3]
      exact (abs_sub _ _).trans (by linarith)
    rcases hC k s hs hx (h0'.trans hμν) h1' hh with ⟨s', hs', hsame⟩ | ⟨s', hs', hsame⟩
    · left
      refine ⟨s', (hiff₁ s' (hmin₁ hs')).1 ?_, hsame⟩
      rw [← hsame.core_eq hg]
      exact h0'
    · right
      refine ⟨s', (hiff₂ s' (hmin₂ hs')).1 ?_, hsame⟩
      rw [← hsame.core_eq hg]
      exact h0'
  · exact hc₃ _ (hμx ((abs_le.2 hx).trans (by norm_num)) hμr₃)
  · exact hc₄ _ (hμx ((abs_le.2 hx).trans (by norm_num)) hμr₄)

end Skein.KRel
