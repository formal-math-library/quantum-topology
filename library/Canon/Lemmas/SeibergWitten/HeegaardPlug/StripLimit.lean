/-
Whole pages in the limits of solutions that leave a generator of a Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.WholePages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence

/-!
# Whole pages in the limits

The limits of solutions near a generator of the Floer complex of a Heegaard diagram are holomorphic
curves over a strip, and whole pages. These meet the basepoint, where the limit has as many points
as a polynomial has zeros in the exponential of the complex time. So there are no whole pages far up
and far down. The same holds outside the plug.

## Main results

* `SeibergWitten.HeegaardPlug.IsStripLimit.isSheetCurveAt`: the limit is a holomorphic curve, at the
  basepoint, too.
* `SeibergWitten.HeegaardPlug.IsStripLimit.eq_zero_or_eq_top_of_notMem`: at the edges and outside
  the strip there are only whole pages, away from the curves of the edge.
* `SeibergWitten.HeegaardPlug.IsStripLimit.eventually_ne_top`,
  `SeibergWitten.HeegaardPlug.HasPolynomials.eventually_ne_top`: no whole pages far up and far down.
-/

open Complex Filter FloerAnalysis Metric Set Topology
open Manifold3 (circleSet)
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- On all vertical lines but finitely many the exponential of the complex time is not a zero of a
given polynomial. -/
theorem eventually_eval_exp_ne_zero {p : Polynomial ℂ} (hp : p ≠ 0) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ s : ℝ in cofinite, ∀ σ : ℂ, σ.re = s → p.eval (exp (2 * π * σ / T)) ≠ 0 := by
  have h1 : ((fun z => T * Real.log ‖z‖ / (2 * π)) '' (p.roots.toFinset : Set ℂ)).Finite :=
    p.roots.toFinset.finite_toSet.image _
  filter_upwards [h1.compl_mem_cofinite] with s hs σ hσ h0
  refine hs ⟨exp (2 * π * σ / T), by simpa [hp] using h0, ?_⟩
  have h2 : (2 * π * σ / T : ℂ) = ((2 * π / T : ℝ) : ℂ) * σ := by
    push_cast
    ring
  dsimp only
  rw [norm_exp, Real.log_exp, h2, re_ofReal_mul, hσ]
  field_simp

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {o : Manifold.Orientation (𝓡 3) M} {P : PathSequence o} {N : ℂ → S → ℕ∞}

/-- The zeros tend to a holomorphic curve. -/
theorem PathSequence.TendstoAt.isSheetCurveAt [IsManifold 𝓘(ℂ) ω S] {Φ : ℂ × S → ℝ × M} {q : ℂ × S}
    (h : P.TendstoAt Φ N q) : IsSheetCurveAt N q := by
  obtain ⟨κ, hκ, hq, W, f, hW, hqW, -, hf, hN⟩ := h
  exact ⟨κ, hκ, hq, f, hf.analyticOnNhd _ hqW, hf.frequently_ne _ hqW,
    eventually_of_mem (hW.mem_nhds hqW) hN⟩

variable {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L} {B E : ℂ → ℂ → ℕ∞} {k : ℕ}
  {δ : ℝ} {η : ℂ → ℂ} {k₀ : ℂ} {f : ℂ → Polynomial ℂ} {p : Polynomial ℂ} {ζ : ℂ} {q : S}

/-- A whole page outside the plug is a common zero of the polynomials. -/
theorem HasPolynomials.eval_eq_zero (hf : HasPolynomials F B E k δ η k₀ f)
    (hB : ∀ q : ℂ × ℂ, (q.2, 2 - q.1.re) ∈ F.back.source → P.TendstoAt F.backMap B q)
    (hζ : 2 - ζ.re ∈ Ioo (5 / 2) (T + 1 / 2)) {w : ℂ} (hw : B ζ w = ⊤) {X : ℂ} (hX : X ∈ ball 0 1) :
    (f X).eval (exp (2 * π * (I * (2 - ζ)) / T)) = 0 := by
  set σ := I * (2 - ζ) with hσ
  have hσζ : 2 + I * σ = ζ := by
    rw [hσ, ← mul_assoc, I_mul_I]
    ring
  have h1 (w' : ℂ) : B ζ w' = ⊤ := by
    refine eq_top_of_isPreconnected isPreconnected_univ (fun q _ => ?_) (mem_univ w) (mem_univ _) hw
    refine (hB (ζ, q) ?_).isSheetCurveAt
    rw [F.back_source]
    exact ⟨⟨by linarith [hζ.1], hζ.2⟩, fun h => absurd hζ.1 (not_lt.2 h)⟩
  set z := exp (2 * π * σ / T)
  have hG (X : ℂ) (hX : X ∈ ball 0 1) :
      (f X).eval z = ∑ j ∈ Finset.range (k + 1), (f X).coeff j * z ^ j :=
    Polynomial.eval_eq_sum_range' (by rw [(hf.monic _ hX).2]; exact k.lt_succ_self) z
  have h2 : AnalyticOnNhd ℂ (fun X => ∑ j ∈ Finset.range (k + 1), (f X).coeff j * z ^ j)
      (ball 0 1) :=
    Finset.analyticOnNhd_fun_sum _ fun j _ => (hf.analyticOnNhd_coeff j).mul analyticOnNhd_const
  -- the points of the page near the short orbit
  have h3 := hf.analyticOnNhd 0 (mem_ball_self hf.pos)
  have h4 : Tendsto (fun q => exp (-(2 * π * σ)) * η q) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h4 := (h3.continuousAt.const_mul (exp (-(2 * π * σ)))).tendsto
      rw [hf.map_zero, mul_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [h3.differentiableAt.hasDerivAt.eventually_ne hf.deriv_ne_zero] with q hq
        using mul_ne_zero (exp_ne_zero _) hq
  have h5 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∑ j ∈ Finset.range (k + 1),
      (f (exp (-(2 * π * σ)) * η q)).coeff j * z ^ j = 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hf.pos),
      h4 (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 one_pos))] with q hq0 hq hqX
    have h5 := hf.back_eq σ q (by simp [hσ]; constructor <;> linarith [hζ.1, hζ.2]) hq0
      (by simpa using hq) (by simpa using hqX)
    rw [hσζ, h1] at h5
    rw [← hG _ hqX]
    exact (analyticOrderAt_eq_top.1 h5.symm).self_of_nhds
  rw [hG X hX]
  exact h2.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 1).isPreconnected
    (mem_ball_self one_pos) (h4.frequently h5.frequently) hX

/-- **Whole pages outside the plug** are given by the zeros of a polynomial. -/
theorem HasPolynomials.ne_top (hf : HasPolynomials F B E k δ η k₀ f)
    (hB : ∀ q : ℂ × ℂ, (q.2, 2 - q.1.re) ∈ F.back.source → P.TendstoAt F.backMap B q)
    (hζ : 2 - ζ.re ∈ Ioo (5 / 2) (T + 1 / 2))
    (h0 : (f 0).eval (exp (2 * π * (I * (2 - ζ)) / T)) ≠ 0) (w : ℂ) : B ζ w ≠ ⊤ := fun hw =>
  h0 (hf.eval_eq_zero hB hζ hw (mem_ball_self one_pos))

/-- **Whole pages outside the plug** are not far up or far down in the limit. -/
theorem HasPolynomials.eventually_ne_top (hf : HasPolynomials F B E k δ η k₀ f) (hT : 0 < T)
    (hB : ∀ q : ℂ × ℂ, (q.2, 2 - q.1.re) ∈ F.back.source → P.TendstoAt F.backMap B q) :
    ∀ᶠ s in cofinite, ∀ ζ : ℂ, ζ.im = s → 2 - ζ.re ∈ Ioo (5 / 2) (T + 1 / 2) →
      ∀ w, B ζ w ≠ ⊤ := by
  filter_upwards [eventually_eval_exp_ne_zero (hf.monic 0 (by simp)).1.ne_zero hT]
    with s hs ζ hζ hζr using hf.ne_top hB hζr (hs _ (by simpa using hζ))

/-- The curves of the lower handles fill a closed set. -/
theorem IsPlugDiagram.isClosed_lower [T2Space S] (hD : IsPlugDiagram a b c T) :
    IsClosed (circleSet a) :=
  isClosed_iUnion_of_finite fun j =>
    (isCompact_range (hD.isCurveFamily_lower.continuous j)).isClosed

/-- The curves of the upper handles fill a closed set. -/
theorem IsPlugDiagram.isClosed_upper [T2Space S] (hD : IsPlugDiagram a b c T) :
    IsClosed (circleSet b) :=
  isClosed_iUnion_of_finite fun j =>
    (isCompact_range (hD.isCurveFamily_upper.continuous j)).isClosed

/-- The coordinates of the pages, over the strip and near it. -/
theorem PlugField.mem_page_source : (q, 2 - ζ.re) ∈ F.page.source ↔ q ≠ c.symm 0 ∧
    ζ.re ∈ Ioo (-1 / 4) (5 / 4) ∧ (1 ≤ ζ.re → q ∉ circleSet a) ∧ (ζ.re ≤ 0 → q ∉ circleSet b) := by
  have h1 : 2 - ζ.re ∈ Ioo (3 / 4) (9 / 4) ↔ ζ.re ∈ Ioo (-1 / 4) (5 / 4) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h2 : 2 - ζ.re ≤ 1 ↔ 1 ≤ ζ.re := by constructor <;> intro h <;> linarith
  simp [F.page_source, pageDomain, circleSet, h1, h2, -mem_Ioo]

namespace IsStripLimit

/-- **The limit is a holomorphic curve** over the strip, at the basepoint, too. -/
theorem isSheetCurveAt [IsManifold 𝓘(ℂ) ω S] (hN : IsStripLimit F N p) (hL : HasLimit P F N B E)
    (hζ : ζ.re ∈ Ioo (-1 / 4) (5 / 4)) (ha : 1 ≤ ζ.re → q ∉ circleSet a)
    (hb : ζ.re ≤ 0 → q ∉ circleSet b) : IsSheetCurveAt N (ζ, q) := by
  by_cases hq : q = c.symm 0
  · exact hq ▸ (hN.meetsPlaneAt ζ hζ).isSheetCurveAt
  · exact (hL.page (ζ, q) (F.mem_page_source.2 ⟨hq, hζ, ha, hb⟩)).isSheetCurveAt

variable [RiemannSurface S]

/-- **Whole pages outside the strip**: at the edges the limit contains whole pages or nothing, away
from the curves of the edge. -/
theorem eq_zero_or_eq_top_of_notMem (hN : IsStripLimit F N p) (hL : HasLimit P F N B E)
    (hD : IsPlugDiagram a b c T) (hζ : ζ.re ∈ Ioo (-1 / 4) (5 / 4))
    (hq : ζ.re ≤ 0 ∧ q ∉ circleSet b ∨ 1 ≤ ζ.re ∧ q ∉ circleSet a) : N ζ q = 0 ∨ N ζ q = ⊤ := by
  have : Nonempty S := ⟨q⟩
  have hs : IsSheetCurveAt N (ζ, q) := by
    refine hN.isSheetCurveAt hL hζ (fun h1 => ?_) fun h1 => ?_ <;> obtain h2 | h2 := hq
    exacts [absurd h2.1 (by linarith), h2.2, h2.2, absurd h2.1 (by linarith)]
  have key {d : Fin g → Circle → S} (hO : (circleSet d)ᶜ ∈ 𝓝 q) {e : ℝ} (he : e ≠ 0)
      (h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p ∉ circleSet d, p ≠ c.symm 0 →
        N (ζ + (e * r : ℝ)) p = 0 ∨ N (ζ + (e * r : ℝ)) p = ⊤) : N ζ q = 0 ∨ N ζ q = ⊤ := by
    have h1 : Tendsto (fun r : ℝ => ζ + (e * r : ℝ)) (𝓝[>] 0) (𝓝[≠] ζ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _
        (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr
      simpa [he] using (mem_Ioi.1 hr).ne'
    obtain ⟨V, hV, -, h2⟩ := hs.exists_forall_eq_zero hO (h1.frequently ((h.and (h1.eventually
      (hN.meetsPlaneAt ζ hζ).eventually_eq_zero)).mono fun r hr p hp => by
        by_cases hpc : p = c.symm 0
        · exact .inl (hpc ▸ hr.2)
        · exact hr.1 p hp hpc).frequently)
    exact h2 q (mem_of_mem_nhds hV)
  obtain ⟨h0, hq⟩ | ⟨h0, hq⟩ := hq
  · refine key (hD.isClosed_upper.isOpen_compl.mem_nhds hq) (e := -1) (by norm_num) ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith [hζ.1] : 0 < ζ.re + 1 / 4)] with r hr p hp hpc
    have h1 : (ζ + (-1 * r : ℝ)).re = ζ.re - r := by simp [sub_eq_add_neg]
    exact hN.eq_zero_or_eq_top _ p (F.mem_page_source.2 ⟨hpc,
      by constructor <;> linarith [hr.1, hr.2], fun h2 => absurd h2 (by linarith [hr.1]),
      fun _ => hp⟩) (.inl (by linarith [hr.1]))
  · refine key (hD.isClosed_lower.isOpen_compl.mem_nhds hq) (e := 1) one_ne_zero ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith [hζ.2] : 0 < 5 / 4 - ζ.re)] with r hr p hp hpc
    have h1 : (ζ + (1 * r : ℝ)).re = ζ.re + r := by simp
    exact hN.eq_zero_or_eq_top _ p (F.mem_page_source.2 ⟨hpc,
      by constructor <;> linarith [hr.1, hr.2], fun _ => hp,
      fun h2 => absurd h2 (by linarith [hr.1])⟩) (.inr (by linarith [hr.1]))

/-- Near the edge `re ζ = 0`, away from the curves `b i`, the limit contains only whole pages
outside the strip. -/
theorem eventually_eq_zero_or_eq_top_upper (hN : IsStripLimit F N p) (hL : HasLimit P F N B E)
    (hD : IsPlugDiagram a b c T) (t : ℝ) (hq : q ∉ circleSet b) : IsSheetCurveAt N (t * I, q) ∧
      ∀ᶠ z in 𝓝 ((t * I : ℂ), q), z.1.re < 0 → N z.1 z.2 = 0 ∨ N z.1 z.2 = ⊤ := by
  refine ⟨hN.isSheetCurveAt hL (by norm_num) (by norm_num) fun _ => hq, ?_⟩
  have h1 := hD.isClosed_upper.isOpen_compl.mem_nhds hq
  have h2 : Ioi (-1 / 4) ∈ 𝓝 (t * I : ℂ).re := Ioi_mem_nhds (by norm_num)
  filter_upwards [prod_mem_nhds (continuous_re.continuousAt h2) h1] with z hz h0
  exact hN.eq_zero_or_eq_top_of_notMem hL hD ⟨hz.1, h0.trans (by norm_num)⟩ (.inl ⟨h0.le, hz.2⟩)

/-- Near the edge `re ζ = 1`, away from the curves `a i`, the limit contains only whole pages
outside the strip. -/
theorem eventually_eq_zero_or_eq_top_lower (hN : IsStripLimit F N p) (hL : HasLimit P F N B E)
    (hD : IsPlugDiagram a b c T) (t : ℝ) (hq : q ∉ circleSet a) : IsSheetCurveAt N (1 + t * I, q) ∧
      ∀ᶠ z in 𝓝 ((1 + t * I : ℂ), q), 1 < z.1.re → N z.1 z.2 = 0 ∨ N z.1 z.2 = ⊤ := by
  refine ⟨hN.isSheetCurveAt hL (by norm_num) (fun _ => hq) (by norm_num), ?_⟩
  have h1 := hD.isClosed_lower.isOpen_compl.mem_nhds hq
  have h2 : Iio (5 / 4) ∈ 𝓝 (1 + t * I : ℂ).re := Iio_mem_nhds (by norm_num)
  filter_upwards [prod_mem_nhds (continuous_re.continuousAt h2) h1] with z hz h0
  exact hN.eq_zero_or_eq_top_of_notMem hL hD ⟨by linarith, hz.1⟩ (.inr ⟨h0.le, hz.2⟩)

variable [ConnectedSpace S]

/-- **Whole pages** are given by the zeros of a polynomial. -/
theorem ne_top (hN : IsStripLimit F N p) (hL : HasLimit P F N B E) (hD : IsPlugDiagram a b c T)
    (hζ : ζ.re ∈ Ioo (-1 / 4) (5 / 4)) (h0 : p.eval (exp (2 * π * (I * (2 - ζ)) / T)) ≠ 0)
    (ha : 1 ≤ ζ.re → q ∉ circleSet a) (hb : ζ.re ≤ 0 → q ∉ circleSet b) : N ζ q ≠ ⊤ := by
  set U : Set S := {q | (1 ≤ ζ.re → q ∉ circleSet a) ∧ (ζ.re ≤ 0 → q ∉ circleSet b)}
  have hU : IsPreconnected U := by
    rcases le_or_gt 1 ζ.re with h1 | h1
    · have h2 : U = (circleSet a)ᶜ := by
        ext q
        simp [U, h1, not_le.2 (zero_lt_one.trans_le h1)]
      exact h2 ▸ hD.isConnected_lower.isPreconnected
    · rcases le_or_gt ζ.re 0 with h2 | h2
      · have h3 : U = (circleSet b)ᶜ := by
          ext q
          simp [U, not_le.2 h1, h2]
        exact h3 ▸ hD.isConnected_upper.isPreconnected
      · have h3 : U = univ := by
          ext q
          simp [U, not_le.2 h1, not_le.2 h2]
        exact h3 ▸ isPreconnected_univ
  have hz : c.symm 0 ∈ U := by
    have h1 : c.symm 0 ∈ c.symm '' closedBall 0 2 := mem_image_of_mem _ (by simp)
    refine ⟨fun _ h2 => ?_, fun _ h2 => ?_⟩ <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h2
    exacts [disjoint_left.1 (hD.disjoint_lower i) hi h1,
      disjoint_left.1 (hD.disjoint_upper i) hi h1]
  exact fun hq => (hN.meetsPlaneAt ζ hζ).ne_zero (eq_top_of_isPreconnected hU
    (fun q hq => hN.isSheetCurveAt hL hζ hq.1 hq.2) ⟨ha, hb⟩ hz hq)
    (Polynomial.rootMultiplicity_eq_zero h0)

/-- **Whole pages** are not far up or far down in the limit. -/
theorem eventually_ne_top (hN : IsStripLimit F N p) (hL : HasLimit P F N B E)
    (hD : IsPlugDiagram a b c T) (hp : p ≠ 0) :
    ∀ᶠ s in cofinite, ∀ ζ : ℂ, ζ.im = s → ζ.re ∈ Ioo (-1 / 4) (5 / 4) → ∀ q,
      (1 ≤ ζ.re → q ∉ circleSet a) → (ζ.re ≤ 0 → q ∉ circleSet b) → N ζ q ≠ ⊤ := by
  filter_upwards [eventually_eval_exp_ne_zero hp (by linarith [hD.lt] : 0 < T)]
    with s hs ζ hζ hζr q using hN.ne_top hL hD hζr (hs _ (by simpa using hζ))

end IsStripLimit

end SeibergWitten.HeegaardPlug
