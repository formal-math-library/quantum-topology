/-
The flat pair of bands over two curves crossing in a chart is a crossing in the chart ball.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.FlatCrossing
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossingBall
import Canon.Lemmas.Skein.ChebyshevFrobenius.Crossing
import Canon.Lemmas.Skein.Pictures

/-!
# The flat pair of bands is a crossing in the chart ball

Two simple closed curves `γ` and `c` of a surface cross in a chart `ψ` in which they are the
coordinate axes.  `Skein.KCF.flatPair` is the pair of bands over them in the thickened surface
which lie flat in the chart along the middle arcs of the two curves, with a hill on the core of
one band and a valley on the core of the other.  Seen through the coordinate ball
`Skein.KCF.chartBall ψ e (a / 6) ρ` of the thickened surface, the two flat strips are the two
bands of the standard crossing, and exchanging the hill and the valley changes the crossing.

## Main results

* `Skein.KCF.isCrossing_flatPair`: the pair with the hill on the band of `γ` is crossing data in
  the chart ball, the band of `γ` on top.
* `Skein.KCF.isCrossingChange_flatPair`: the pair with the valley on the band of `γ` is the
  crossing change of that pair.
* `Skein.KCF.exists_isCrossingChange_of_isCrossingChart`: two pairs of vertical bands over the
  two curves which differ in the height of `γ` near the crossing, `γ` above `c` in the first and
  below in the second, are threaded like two families of bands which differ by a crossing change
  in a coordinate ball.
-/

open scoped Manifold ContDiff Topology
open Set Polynomial

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-! ### The two bands of the pair -/

/-- The first band of the pair, over the curve `γ`. -/
theorem flatPair_zero {S : Type*} (γ c : ℝ → S) (ψ : ℝ × ℝ → S) (t₀ t₁ a r : ℝ)
    (χ₀ χ₁ H₀ H₁ : ℝ → ℝ) :
    flatPair γ c ψ t₀ t₁ a r χ₀ χ₁ H₀ H₁ 0 =
      chartBand γ ψ t₀ (fun t => a / 24 * χ₀ t) (fun t => r * (1 - χ₀ t)) H₀ :=
  rfl

/-- The second band of the pair, over the curve `c`. -/
theorem flatPair_one {S : Type*} (γ c : ℝ → S) (ψ : ℝ × ℝ → S) (t₀ t₁ a r : ℝ)
    (χ₀ χ₁ H₀ H₁ : ℝ → ℝ) :
    flatPair γ c ψ t₀ t₁ a r χ₀ χ₁ H₀ H₁ 1 =
      chartBand c (ψ ∘ Prod.swap) t₁ (fun t => a / 24 * χ₁ t) (fun t => r * (1 - χ₁ t)) H₁ :=
  rfl

/-! ### The flat strips in the chart ball -/

section Shape

variable {γ c : ℝ → S} {ψ : ℝ × ℝ → S} {t₀ t₁ a : ℝ}

/-- The hill is even: a sign in front of its argument does not change it. -/
theorem hill_sign_mul {e : ℝ} (he : e * e = 1) (x : ℝ) : hill (e * x) = hill x := by
  rcases mul_self_eq_one_iff.1 he with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, hill_neg]

/-- Along the arc of the chart round `t₀ + k`, a band which is flat there, of half-width `δ / 4`
and core height `ρ * hill (x / δ)`, is the image of the upper band of the standard crossing in the
coordinate ball of the chart. -/
theorem chartBand_eq_chartBall_overStrip (hγ : Function.Periodic γ 1)
    (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) {e δ ρ : ℝ} (he : e * e = 1) (hδ : 0 < δ)
    (hδa : 3 * δ ≤ a) {w v h : ℝ → ℝ} {t : ℝ} {k : ℤ} (hk : |t - t₀ - k| ≤ 3 * δ)
    (hw : w t = δ / 4) (hv : v t = 0) (hh : h t = ρ * hill ((t - t₀ - k) / δ)) (u : ℝ) :
    chartBand γ ψ t₀ w v h (t, u) =
      chartBall ψ e δ ρ (overStrip (e * ((t - t₀ - k) / δ), u)) := by
  rw [chartBand_of_abs_le hγ hψ w v h (hk.trans hδa) u, hw, hv, hh, chartBall,
    overStrip_apply_zero, overStrip_apply_one, overStrip_apply_two, hill_sign_mul he]
  have e1 : e * δ * (e * ((t - t₀ - k) / δ)) = t - t₀ - k := by
    field_simp
    linear_combination (t - t₀ - k) * he
  rw [e1]
  refine Prod.ext ?_ ?_
  · show ψ _ = ψ _
    congr 2
    ring
  · show _ + _ = _
    ring

/-- The same with the height reversed: the band is the image of the upper band of the standard
crossing with its height reversed. -/
theorem chartBand_eq_chartBall_overStripBar (hγ : Function.Periodic γ 1)
    (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) {e δ ρ : ℝ} (he : e * e = 1) (hδ : 0 < δ)
    (hδa : 3 * δ ≤ a) {w v h : ℝ → ℝ} {t : ℝ} {k : ℤ} (hk : |t - t₀ - k| ≤ 3 * δ)
    (hw : w t = δ / 4) (hv : v t = 0) (hh : h t = -(ρ * hill ((t - t₀ - k) / δ))) (u : ℝ) :
    chartBand γ ψ t₀ w v h (t, u) =
      chartBall ψ e δ ρ (overStripBar (e * ((t - t₀ - k) / δ), u)) := by
  rw [chartBand_of_abs_le hγ hψ w v h (hk.trans hδa) u, hw, hv, hh, chartBall]
  have e1 : e * δ * (e * ((t - t₀ - k) / δ)) = t - t₀ - k := by
    field_simp
    linear_combination (t - t₀ - k) * he
  have e0 : overStripBar (e * ((t - t₀ - k) / δ), u) 0 = e * ((t - t₀ - k) / δ) := by
    simp [overStripBar]
  have e1' : overStripBar (e * ((t - t₀ - k) / δ), u) 1 = u / 4 := by
    simp [overStripBar]
  have e2 : overStripBar (e * ((t - t₀ - k) / δ), u) 2 = -hill (e * ((t - t₀ - k) / δ)) := by
    simp [overStripBar]
  rw [e0, e1', e2, hill_sign_mul he, e1]
  refine Prod.ext ?_ ?_
  · show ψ _ = ψ _
    congr 2
    ring
  · show _ + _ = _
    ring

/-- Along the arc of the chart round `t₁ + k`, a band over the second curve which is flat there,
of half-width `δ / 4` and core height `-ρ * hill (y / δ)`, is the image of the lower band of the
standard crossing in the coordinate ball of the chart. -/
theorem chartBand_swap_eq_chartBall_underStrip (hc : Function.Periodic c 1)
    (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) {e δ ρ : ℝ} (he : e * e = 1) (hδ : 0 < δ)
    (hδa : 3 * δ ≤ a) {w v h : ℝ → ℝ} {t : ℝ} {k : ℤ} (hk : |t - t₁ - k| ≤ 3 * δ)
    (hw : w t = δ / 4) (hv : v t = 0) (hh : h t = -(ρ * hill ((t - t₁ - k) / δ))) (u : ℝ) :
    chartBand c (ψ ∘ Prod.swap) t₁ w v h (t, u) =
      chartBall ψ e δ ρ (underStrip ((t - t₁ - k) / δ, e * u)) := by
  rw [chartBand_of_abs_le hc hψ.swap w v h (hk.trans hδa) u, hw, hv, hh, chartBall,
    underStrip_apply_zero, underStrip_apply_one, underStrip_apply_two]
  refine Prod.ext ?_ ?_
  · show ψ (_, _) = ψ _
    congr 2
    · linear_combination (-(δ * u) / 4) * he
    · field_simp
  · show _ + _ = _
    ring

/-- The same with the height reversed. -/
theorem chartBand_swap_eq_chartBall_underStripBar (hc : Function.Periodic c 1)
    (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) {e δ ρ : ℝ} (he : e * e = 1) (hδ : 0 < δ)
    (hδa : 3 * δ ≤ a) {w v h : ℝ → ℝ} {t : ℝ} {k : ℤ} (hk : |t - t₁ - k| ≤ 3 * δ)
    (hw : w t = δ / 4) (hv : v t = 0) (hh : h t = ρ * hill ((t - t₁ - k) / δ)) (u : ℝ) :
    chartBand c (ψ ∘ Prod.swap) t₁ w v h (t, u) =
      chartBall ψ e δ ρ (underStripBar ((t - t₁ - k) / δ, e * u)) := by
  rw [chartBand_of_abs_le hc hψ.swap w v h (hk.trans hδa) u, hw, hv, hh, chartBall]
  have e0 : underStripBar ((t - t₁ - k) / δ, e * u) 0 = e * u / 4 := by simp [underStripBar]
  have e1 : underStripBar ((t - t₁ - k) / δ, e * u) 1 = (t - t₁ - k) / δ := by
    simp [underStripBar]
  have e2 : underStripBar ((t - t₁ - k) / δ, e * u) 2 = hill ((t - t₁ - k) / δ) := by
    simp [underStripBar]
  rw [e0, e1, e2]
  refine Prod.ext ?_ ?_
  · show ψ (_, _) = ψ _
    congr 2
    · linear_combination (-(δ * u) / 4) * he
    · field_simp
  · show _ + _ = _
    ring

omit [TopologicalSpace S] in
/-- The points of the coordinate ball of a chart lie over the square of half-side `3 δ`. -/
theorem fst_chartBall_mem (ψ : ℝ × ℝ → S) {e δ ρ : ℝ} (he : e * e = 1) (hδ : 0 < δ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standardBall) :
    (chartBall ψ e δ ρ q).1 ∈ ψ '' (Icc (-(3 * δ)) (3 * δ) ×ˢ Icc (-(3 * δ)) (3 * δ)) := by
  rw [mem_standardBall_iff] at hq
  refine ⟨(e * δ * q 0, δ * q 1), ⟨abs_le.1 ?_, abs_le.1 ?_⟩, rfl⟩
  · have he' : |e| = 1 := by
      rcases mul_self_eq_one_iff.1 he with rfl | rfl <;> simp
    rw [abs_mul, abs_mul, he', one_mul, abs_of_pos hδ]
    nlinarith [hq.1, abs_nonneg (q 0)]
  · rw [abs_mul, abs_of_pos hδ]
    nlinarith [hq.2.1, abs_nonneg (q 1)]

/-- A point of a tilted band over the first curve which lies over the square of half-side `3 δ`
of the chart has its parameter on the arc of half-length `3 δ`. -/
theorem exists_abs_le_of_fst_chartBand_mem (hγ : Function.Periodic γ 1)
    (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) {δ : ℝ} (hδa : 3 * δ ≤ a) {w : ℝ → ℝ} (v h : ℝ → ℝ)
    (hsupp : ∀ t, (∀ k : ℤ, 3 * a / 4 < |t - t₀ - k|) → w t = 0) {t u : ℝ}
    (hmem : (chartBand γ ψ t₀ w v h (t, u)).1 ∈
      ψ '' (Icc (-(3 * δ)) (3 * δ) ×ˢ Icc (-(3 * δ)) (3 * δ))) :
    ∃ k : ℤ, |t - t₀ - k| ≤ 3 * δ := by
  by_cases ht : ∃ k : ℤ, |t - t₀ - k| ≤ a
  · obtain ⟨k, hk⟩ := ht
    rw [chartBand_of_abs_le hγ hψ w v h hk u] at hmem
    obtain ⟨q, hq, he⟩ := hmem
    have e1 := congrArg Prod.fst (hψ.injective he)
    simp only at e1
    exact ⟨k, by rw [← e1]; exact abs_le.2 hq.1⟩
  · rw [not_exists] at ht
    exfalso
    rw [chartBand_of_forall_lt hψ v h hsupp fun k => not_le.1 (ht k)] at hmem
    obtain ⟨q, hq, he⟩ := hmem
    obtain ⟨k, hk⟩ := hψ.left_mem t ⟨q, ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
      ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩, he⟩
    exact ht k hk

/-- Two tilted bands with the same tilt whose core heights agree at a parameter agree on the
cross-section at this parameter. -/
theorem chartBand_congr_height {S : Type*} (γ : ℝ → S) (ψ : ℝ × ℝ → S) (t₀ : ℝ) (w v : ℝ → ℝ)
    {H H' : ℝ → ℝ} {t : ℝ} (ht : H t = H' t) (u : ℝ) :
    chartBand γ ψ t₀ w v H (t, u) = chartBand γ ψ t₀ w v H' (t, u) := by
  simp only [chartBand, ht]

/-- On the middle arc of the first curve the first band of the pair, with the hill on it, is the
upper band of the standard crossing in the chart ball. -/
theorem flatBand_eq_chartBall_overStrip (hγ : Function.Periodic γ 1)
    (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) {P₀ χ₀ : ℝ → ℝ} (h₀ : IsHillCutoff t₀ a P₀ χ₀)
    {e : ℝ} (he : e * e = 1) (ρ r : ℝ) (h : ℝ → ℝ) {t : ℝ} {k : ℤ}
    (hk : |t - t₀ - k| ≤ a / 2) (u : ℝ) :
    chartBand γ ψ t₀ (fun t => a / 24 * χ₀ t) (fun t => r * (1 - χ₀ t))
        (fun t => ρ * P₀ t + (1 - χ₀ t) * h t) (t, u) =
      chartBall ψ e (a / 6) ρ (overStrip (e * ((t - t₀ - k) / (a / 6)), u)) := by
  have ha := hψ.pos
  have hχ := h₀.cutoff_eq_one_of_abs_le hk
  refine chartBand_eq_chartBall_overStrip hγ hψ he (by positivity) (by linarith)
    (by linarith) ?_ ?_ ?_ u
  · simp only [hχ]; ring
  · simp only [hχ]; ring
  · simp only [hχ, h₀.hill_eq_of_abs_le hk]; ring

/-- The same for the first band with the valley on it. -/
theorem flatBand_eq_chartBall_overStripBar (hγ : Function.Periodic γ 1)
    (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) {P₀ χ₀ : ℝ → ℝ} (h₀ : IsHillCutoff t₀ a P₀ χ₀)
    {e : ℝ} (he : e * e = 1) (ρ r : ℝ) (h : ℝ → ℝ) {t : ℝ} {k : ℤ}
    (hk : |t - t₀ - k| ≤ a / 2) (u : ℝ) :
    chartBand γ ψ t₀ (fun t => a / 24 * χ₀ t) (fun t => r * (1 - χ₀ t))
        (fun t => -(ρ * P₀ t) + (1 - χ₀ t) * h t) (t, u) =
      chartBall ψ e (a / 6) ρ (overStripBar (e * ((t - t₀ - k) / (a / 6)), u)) := by
  have ha := hψ.pos
  have hχ := h₀.cutoff_eq_one_of_abs_le hk
  refine chartBand_eq_chartBall_overStripBar hγ hψ he (by positivity) (by linarith)
    (by linarith) ?_ ?_ ?_ u
  · simp only [hχ]; ring
  · simp only [hχ]; ring
  · simp only [hχ, h₀.hill_eq_of_abs_le hk]; ring

/-- On the middle arc of the second curve the second band of the pair, with the valley on it, is
the lower band of the standard crossing in the chart ball. -/
theorem flatBand_swap_eq_chartBall_underStrip (hc : Function.Periodic c 1)
    (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) {P₁ χ₁ : ℝ → ℝ} (h₁ : IsHillCutoff t₁ a P₁ χ₁)
    {e : ℝ} (he : e * e = 1) (ρ r : ℝ) (g : ℝ → ℝ) {t : ℝ} {k : ℤ}
    (hk : |t - t₁ - k| ≤ a / 2) (u : ℝ) :
    chartBand c (ψ ∘ Prod.swap) t₁ (fun t => a / 24 * χ₁ t) (fun t => r * (1 - χ₁ t))
        (fun t => -(ρ * P₁ t) + (1 - χ₁ t) * g t) (t, u) =
      chartBall ψ e (a / 6) ρ (underStrip ((t - t₁ - k) / (a / 6), e * u)) := by
  have ha := hψ.pos
  have hχ := h₁.cutoff_eq_one_of_abs_le hk
  refine chartBand_swap_eq_chartBall_underStrip hc hψ he (by positivity) (by linarith)
    (by linarith) ?_ ?_ ?_ u
  · simp only [hχ]; ring
  · simp only [hχ]; ring
  · simp only [hχ, h₁.hill_eq_of_abs_le hk]; ring

/-- The same for the second band with the hill on it. -/
theorem flatBand_swap_eq_chartBall_underStripBar (hc : Function.Periodic c 1)
    (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) {P₁ χ₁ : ℝ → ℝ} (h₁ : IsHillCutoff t₁ a P₁ χ₁)
    {e : ℝ} (he : e * e = 1) (ρ r : ℝ) (g : ℝ → ℝ) {t : ℝ} {k : ℤ}
    (hk : |t - t₁ - k| ≤ a / 2) (u : ℝ) :
    chartBand c (ψ ∘ Prod.swap) t₁ (fun t => a / 24 * χ₁ t) (fun t => r * (1 - χ₁ t))
        (fun t => ρ * P₁ t + (1 - χ₁ t) * g t) (t, u) =
      chartBall ψ e (a / 6) ρ (underStripBar ((t - t₁ - k) / (a / 6), e * u)) := by
  have ha := hψ.pos
  have hχ := h₁.cutoff_eq_one_of_abs_le hk
  refine chartBand_swap_eq_chartBall_underStripBar hc hψ he (by positivity)
    (by linarith) (by linarith) ?_ ?_ ?_ u
  · simp only [hχ]; ring
  · simp only [hχ]; ring
  · simp only [hχ, h₁.hill_eq_of_abs_le hk]; ring

/-- A point of the arc `|t - t₀ - k| ≤ a / 2`, rescaled by `a / 6`, lies in `[-3, 3]`. -/
theorem sign_mul_div_mem_Icc {e : ℝ} (he : e * e = 1) (ha : 0 < a) {x : ℝ} (hx : |x| ≤ a / 2) :
    e * (x / (a / 6)) ∈ Icc (-3 : ℝ) 3 := by
  have he' : |e| = 1 := by
    rcases mul_self_eq_one_iff.1 he with rfl | rfl <;> simp
  refine abs_le.1 ?_
  rw [abs_mul, he', one_mul, abs_div, abs_of_pos (by positivity : 0 < a / 6),
    div_le_iff₀ (by positivity)]
  linarith

end Shape

/-! ### The crossing and its change -/

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- The flat pair of bands with the hill `ρ P₀` on the core of the band of `γ` and the valley
`-ρ P₁` on the core of the band of `c` meets the chart ball in the standard crossing, the band of
`γ` on top: its upper band is the piece `(x, s) ↦ (t₀ + e (a / 6) x, s)` of the band of `γ`, and
its lower band is the piece `(y, s) ↦ (t₁ + (a / 6) y, e s)` of the band of `c`. -/
theorem isCrossing_flatPair (o : Manifold.Orientation I S) {γ c : ℝ → S} (hγ : IsLoop I γ)
    (hc : IsLoop I c) {ψ : ℝ × ℝ → S} {t₀ t₁ a : ℝ} (hψ : IsCrossingChart I γ c ψ t₀ t₁ a)
    {P₀ χ₀ P₁ χ₁ : ℝ → ℝ} (h₀ : IsHillCutoff t₀ a P₀ χ₀) (h₁ : IsHillCutoff t₁ a P₁ χ₁)
    {e ρ : ℝ} (he : e = 1 ∨ e = -1) (r : ℝ)
    (hball : IsOrientedBall (thickenedOrientation o) (chartBall ψ e (a / 6) ρ)) (h g : ℝ → ℝ)
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (flatPair γ c ψ t₀ t₁ a r χ₀ χ₁
      (fun t => ρ * P₀ t + (1 - χ₀ t) * h t) (fun t => -(ρ * P₁ t) + (1 - χ₁ t) * g t))) :
    IsCrossing (thickenedOrientation o) (chartBall ψ e (a / 6) ρ)
      (flatPair γ c ψ t₀ t₁ a r χ₀ χ₁
        (fun t => ρ * P₀ t + (1 - χ₀ t) * h t) (fun t => -(ρ * P₁ t) + (1 - χ₁ t) * g t))
      0 1 t₀ (e * (a / 6)) 1 t₁ (a / 6) e := by
  have ha := hψ.pos
  have hee : e * e = 1 := mul_self_eq_one_iff.2 he
  have he' : |e| = 1 := by rcases he with rfl | rfl <;> simp
  have hδ : (0 : ℝ) < a / 6 := by positivity
  have htilt₀ : ∀ t, (∀ k : ℤ, 3 * a / 4 < |t - t₀ - k|) → a / 24 * χ₀ t = 0 := fun t ht => by
    rw [h₀.cutoff_eq_zero t fun k => (ht k).le, mul_zero]
  have htilt₁ : ∀ t, (∀ k : ℤ, 3 * a / 4 < |t - t₁ - k|) → a / 24 * χ₁ t = 0 := fun t ht => by
    rw [h₁.cutoff_eq_zero t fun k => (ht k).le, mul_zero]
  have hupper : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      flatPair γ c ψ t₀ t₁ a r χ₀ χ₁ (fun t => ρ * P₀ t + (1 - χ₀ t) * h t)
          (fun t => -(ρ * P₁ t) + (1 - χ₁ t) * g t) 0 (t₀ + e * (a / 6) * x, 1 * s) =
        chartBall ψ e (a / 6) ρ (overStrip (x, s)) := by
    intro x hx s _
    have hk : |t₀ + e * (a / 6) * x - t₀ - ((0 : ℤ) : ℝ)| ≤ a / 2 := by
      rw [Int.cast_zero, sub_zero, add_sub_cancel_left, abs_mul, abs_mul, he', one_mul,
        abs_of_pos hδ]
      have := abs_le.2 hx
      nlinarith
    have key := flatBand_eq_chartBall_overStrip hγ.periodic hψ h₀ hee ρ r h hk (1 * s)
    have e1 : e * ((t₀ + e * (a / 6) * x - t₀ - ((0 : ℤ) : ℝ)) / (a / 6)) = x := by
      rw [Int.cast_zero, sub_zero, add_sub_cancel_left]
      field_simp
      linear_combination x * hee
    rw [e1, one_mul] at key
    rw [one_mul]
    exact key
  have hlower : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      flatPair γ c ψ t₀ t₁ a r χ₀ χ₁ (fun t => ρ * P₀ t + (1 - χ₀ t) * h t)
          (fun t => -(ρ * P₁ t) + (1 - χ₁ t) * g t) 1 (t₁ + a / 6 * y, e * s) =
        chartBall ψ e (a / 6) ρ (underStrip (y, s)) := by
    intro y hy s _
    have hk : |t₁ + a / 6 * y - t₁ - ((0 : ℤ) : ℝ)| ≤ a / 2 := by
      rw [Int.cast_zero, sub_zero, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
      have := abs_le.2 hy
      nlinarith
    have key := flatBand_swap_eq_chartBall_underStrip hc.periodic hψ h₁ hee ρ r g hk (e * s)
    have e1 : (t₁ + a / 6 * y - t₁ - ((0 : ℤ) : ℝ)) / (a / 6) = y := by
      rw [Int.cast_zero, sub_zero, add_sub_cancel_left]
      field_simp
    have e2 : e * (e * s) = s := by linear_combination s * hee
    rw [e1, e2] at key
    exact key
  refine ⟨hball, hb, mul_ne_zero (by rcases he with rfl | rfl <;> norm_num) hδ.ne', hδ.ne',
    abs_one, he', hupper, hlower, ?_⟩
  rw [Skein.crossingTangle_inter_standardBall]
  apply Subset.antisymm
  · rintro x ⟨⟨i, s, u, hu, rfl⟩, q, hq, hqx⟩
    have hmem := fst_chartBall_mem ψ (ρ := ρ) hee hδ hq
    rw [hqx] at hmem
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · have hmem0 : (chartBand γ ψ t₀ (fun t => a / 24 * χ₀ t) (fun t => r * (1 - χ₀ t))
          (fun t => ρ * P₀ t + (1 - χ₀ t) * h t) (s, u)).1 ∈
          ψ '' (Icc (-(3 * (a / 6))) (3 * (a / 6)) ×ˢ Icc (-(3 * (a / 6))) (3 * (a / 6))) := hmem
      obtain ⟨k, hk⟩ := exists_abs_le_of_fst_chartBand_mem hγ.periodic hψ (δ := a / 6) (by linarith)
        _ _ htilt₀ hmem0
      rw [show 3 * (a / 6) = a / 2 by ring] at hk
      exact ⟨overStrip (e * ((s - t₀ - k) / (a / 6)), u), Or.inl (mem_image_of_mem _
        ⟨sign_mul_div_mem_Icc hee ha hk, abs_le.1 hu⟩),
        (flatBand_eq_chartBall_overStrip hγ.periodic hψ h₀ hee ρ r h hk u).symm⟩
    · have hmem1 : (chartBand c (ψ ∘ Prod.swap) t₁ (fun t => a / 24 * χ₁ t)
          (fun t => r * (1 - χ₁ t)) (fun t => -(ρ * P₁ t) + (1 - χ₁ t) * g t) (s, u)).1 ∈
          (ψ ∘ Prod.swap) '' (Icc (-(3 * (a / 6))) (3 * (a / 6)) ×ˢ
            Icc (-(3 * (a / 6))) (3 * (a / 6))) := by
        obtain ⟨p, hp, hpe⟩ := hmem
        exact ⟨p.swap, ⟨hp.2, hp.1⟩, hpe⟩
      obtain ⟨k, hk⟩ := exists_abs_le_of_fst_chartBand_mem hc.periodic hψ.swap (δ := a / 6)
        (by linarith) _ _ htilt₁ hmem1
      rw [show 3 * (a / 6) = a / 2 by ring] at hk
      have hx := sign_mul_div_mem_Icc (e := 1) (one_mul 1) ha hk
      rw [one_mul] at hx
      exact ⟨underStrip ((s - t₁ - k) / (a / 6), e * u), Or.inr (mem_image_of_mem _
        ⟨hx, abs_le.1 (by rw [abs_mul, he', one_mul]; exact hu)⟩),
        (flatBand_swap_eq_chartBall_underStrip hc.periodic hψ h₁ hee ρ r g hk u).symm⟩
  · rintro x ⟨p, hp | hp, rfl⟩
    · obtain ⟨⟨x', s'⟩, hxs, rfl⟩ := hp
      refine ⟨⟨0, t₀ + e * (a / 6) * x', 1 * s', ?_, hupper x' hxs.1 s' hxs.2⟩,
        mem_image_of_mem _ (overStrip_mem_standardBall hxs)⟩
      rw [one_mul]
      exact abs_le.2 hxs.2
    · obtain ⟨⟨y', s'⟩, hys, rfl⟩ := hp
      refine ⟨⟨1, t₁ + a / 6 * y', e * s', ?_, hlower y' hys.1 s' hys.2⟩,
        mem_image_of_mem _ (underStrip_mem_standardBall hys)⟩
      rw [abs_mul, he', one_mul]
      exact abs_le.2 hys.2

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The flat pair of bands with the valley `-ρ P₀` on the core of the band of `γ` and the hill
`ρ P₁` on the core of the band of `c`, over heights `h'` and `g` with `h' = h` off the middle arc
of `γ`, is the crossing change in the chart ball of the pair of
`Skein.KCF.isCrossing_flatPair`. -/
theorem isCrossingChange_flatPair {γ c : ℝ → S} (hγ : IsLoop I γ)
    (hc : IsLoop I c) {ψ : ℝ × ℝ → S} {t₀ t₁ a : ℝ} (hψ : IsCrossingChart I γ c ψ t₀ t₁ a)
    {P₀ χ₀ P₁ χ₁ : ℝ → ℝ} (h₀ : IsHillCutoff t₀ a P₀ χ₀) (h₁ : IsHillCutoff t₁ a P₁ χ₁)
    {e ρ : ℝ} (he : e = 1 ∨ e = -1) (r : ℝ) {h h' : ℝ → ℝ} (g : ℝ → ℝ)
    (hoff : ∀ t, (∀ k : ℤ, a / 2 ≤ |t - t₀ - k|) → h' t = h t)
    (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (flatPair γ c ψ t₀ t₁ a r χ₀ χ₁
      (fun t => -(ρ * P₀ t) + (1 - χ₀ t) * h' t) (fun t => ρ * P₁ t + (1 - χ₁ t) * g t))) :
    IsCrossingChange (I := I.prod 𝓘(ℝ, ℝ)) (chartBall ψ e (a / 6) ρ)
      (flatPair γ c ψ t₀ t₁ a r χ₀ χ₁
        (fun t => ρ * P₀ t + (1 - χ₀ t) * h t) (fun t => -(ρ * P₁ t) + (1 - χ₁ t) * g t))
      (flatPair γ c ψ t₀ t₁ a r χ₀ χ₁
        (fun t => -(ρ * P₀ t) + (1 - χ₀ t) * h' t) (fun t => ρ * P₁ t + (1 - χ₁ t) * g t))
      0 1 t₀ (e * (a / 6)) 1 t₁ (a / 6) e := by
  have ha := hψ.pos
  have hee : e * e = 1 := mul_self_eq_one_iff.2 he
  have he' : |e| = 1 := by rcases he with rfl | rfl <;> simp
  have hδ : (0 : ℝ) < a / 6 := by positivity
  refine ⟨hb', ?_, ?_, ?_⟩
  · intro x hx s _
    have hk : |t₀ + e * (a / 6) * x - t₀ - ((0 : ℤ) : ℝ)| ≤ a / 2 := by
      rw [Int.cast_zero, sub_zero, add_sub_cancel_left, abs_mul, abs_mul, he', one_mul,
        abs_of_pos hδ]
      have := abs_le.2 hx
      nlinarith
    have key := flatBand_eq_chartBall_overStripBar hγ.periodic hψ h₀ hee ρ r h' hk (1 * s)
    have e1 : e * ((t₀ + e * (a / 6) * x - t₀ - ((0 : ℤ) : ℝ)) / (a / 6)) = x := by
      rw [Int.cast_zero, sub_zero, add_sub_cancel_left]
      field_simp
      linear_combination x * hee
    rw [e1, one_mul] at key
    rw [one_mul]
    exact key
  · intro y hy s _
    have hk : |t₁ + a / 6 * y - t₁ - ((0 : ℤ) : ℝ)| ≤ a / 2 := by
      rw [Int.cast_zero, sub_zero, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
      have := abs_le.2 hy
      nlinarith
    have key := flatBand_swap_eq_chartBall_underStripBar hc.periodic hψ h₁ hee ρ r g hk (e * s)
    have e1 : (t₁ + a / 6 * y - t₁ - ((0 : ℤ) : ℝ)) / (a / 6) = y := by
      rw [Int.cast_zero, sub_zero, add_sub_cancel_left]
      field_simp
    have e2 : e * (e * s) = s := by linear_combination s * hee
    rw [e1, e2] at key
    exact key
  · intro i s u hu hout
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · by_cases hk : ∃ k : ℤ, |s - t₀ - k| ≤ a / 2
      · obtain ⟨k, hk⟩ := hk
        exact absurd ⟨_, overStrip_mem_standardBall
          ⟨sign_mul_div_mem_Icc hee ha hk, abs_le.1 hu⟩,
          (flatBand_eq_chartBall_overStrip hγ.periodic hψ h₀ hee ρ r h hk u).symm⟩ hout
      · rw [not_exists] at hk
        have hP : P₀ s = 0 := h₀.hill_eq_zero s fun k => (not_le.1 (hk k)).le
        have hh : h' s = h s := hoff s fun k => (not_le.1 (hk k)).le
        rw [flatPair_zero, flatPair_zero]
        refine chartBand_congr_height γ ψ t₀ _ _ ?_ u
        simp only [hP, hh, mul_zero, neg_zero]
    · by_cases hk : ∃ k : ℤ, |s - t₁ - k| ≤ a / 2
      · obtain ⟨k, hk⟩ := hk
        have hx := sign_mul_div_mem_Icc (e := 1) (one_mul 1) ha hk
        rw [one_mul] at hx
        exact absurd ⟨_, underStrip_mem_standardBall
          ⟨hx, abs_le.1 (by rw [abs_mul, he', one_mul]; exact hu)⟩,
          (flatBand_swap_eq_chartBall_underStrip hc.periodic hψ h₁ hee ρ r g hk u).symm⟩ hout
      · rw [not_exists] at hk
        have hP : P₁ s = 0 := h₁.hill_eq_zero s fun k => (not_le.1 (hk k)).le
        rw [flatPair_one, flatPair_one]
        refine chartBand_congr_height c (ψ ∘ Prod.swap) t₁ _ _ ?_ u
        simp only [hP, mul_zero, neg_zero]

/-! ### The crossing change between two pairs of vertical bands -/

/-- **A crossing change between vertical bands.**  Let the curves `γ` and `c` cross in the chart
`ψ`, and let `h`, `h'` be two heights for `γ` which agree off the middle arc of the chart, with
`γ` above `c` at the crossing for `h` and below for `h'`.  Then threading along the vertical
bands over `γ` and `c` at the heights `h`, `g`, resp. `h'`, `g`, is threading along two families
of bands of which the first has a standard crossing in a coordinate ball and the second is its
crossing change. -/
theorem exists_isCrossingChange_of_isCrossingChart [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {R : Type*} [CommRing R] (A : Rˣ) {γ c : ℝ → S}
    (hγ : IsLoop I γ) (hc : IsLoop I c) {ψ : ℝ × ℝ → S} {t₀ t₁ a : ℝ}
    (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) {h h' g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hh : ContDiff ℝ ∞ h) (hh' : ContDiff ℝ ∞ h') (hg : ContDiff ℝ ∞ g)
    (hhp : Function.Periodic h 1) (hhp' : Function.Periodic h' 1) (hgp : Function.Periodic g 1)
    (hsep : ∀ t t', γ t = c t' → 2 * r < |h t - g t'|)
    (hsep' : ∀ t t', γ t = c t' → 2 * r < |h' t - g t'|)
    (hoff : ∀ t, (∀ k : ℤ, a / 2 ≤ |t - t₀ - k|) → h' t = h t)
    (hover : g t₁ < h t₀) (hunder : h' t₀ < g t₁) :
    ∃ (b b' : Fin 2 → ℝ × ℝ → S × ℝ) (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ)
      (s₁ c₁ e₁ s₂ c₂ e₂ : ℝ),
      IsCrossing (thickenedOrientation o) φ b 0 1 s₁ c₁ e₁ s₂ c₂ e₂ ∧
      IsCrossingChange (I := I.prod 𝓘(ℝ, ℝ)) φ b b' 0 1 s₁ c₁ e₁ s₂ c₂ e₂ ∧
      (∀ P : Fin 2 → R[X], threadFamily (thickenedOrientation o) A P b =
        threadFamily (thickenedOrientation o) A P ![verticalBand γ h r, verticalBand c g r]) ∧
      ∀ P : Fin 2 → R[X], threadFamily (thickenedOrientation o) A P b' =
        threadFamily (thickenedOrientation o) A P ![verticalBand γ h' r, verticalBand c g r] := by
  obtain ⟨P₀, χ₀, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
    exists_periodic_hill_cutoff t₀ hψ.pos hψ.lt
  obtain ⟨P₁, χ₁, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ :=
    exists_periodic_hill_cutoff t₁ hψ.pos hψ.lt
  have h₀ : IsHillCutoff t₀ a P₀ χ₀ := ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩
  have h₁ : IsHillCutoff t₁ a P₁ χ₁ := ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩
  have ha := hψ.pos
  obtain ⟨e, he, hball⟩ := exists_isOrientedBall_of_chart hE o hψ.contMDiff hψ.mfderiv_injective
    hψ.injective (δ := a / 6) (ρ := 1) (by positivity) one_pos
  obtain ⟨hb, hthread⟩ := isBandFamily_flatPair_of_lt o A hγ hc hψ h₀ h₁ (ρ := 1) one_pos hr hh
    hg hhp hgp hsep hover
  obtain ⟨hb', hthread'⟩ := isBandFamily_flatPair_of_gt o A hγ hc hψ h₀ h₁ (ρ := 1) one_pos hr
    hh' hg hhp' hgp hsep' hunder
  exact ⟨_, _, chartBall ψ e (a / 6) 1, t₀, e * (a / 6), 1, t₁, a / 6, e,
    isCrossing_flatPair o hγ hc hψ h₀ h₁ he r hball h g hb,
    isCrossingChange_flatPair hγ hc hψ h₀ h₁ he r g hoff hb', hthread, hthread'⟩

end Skein.KCF
