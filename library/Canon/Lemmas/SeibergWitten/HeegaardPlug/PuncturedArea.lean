/-
Stokes' theorem on a surface with a puncture.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CutForm

/-!
# Stokes' theorem on a surface with a puncture

Let `μ` be a one-form on a closed Riemann surface that is smooth with positive differential away
from the point `z`, with primitives `A` and `B` along two families of curves, and let the integral
of `μ` over small circles about `z` be at least `-1` in the limit. If the domain `f` of a class of
discs from `x` to `y` is not negative, and not zero away from `z`, then the sum of `A - B` over the
points of `y` less that over the points of `x` is larger than `-f z`.

## Main results

* `SeibergWitten.HeegaardPlug.neg_lt_of_isDomain`
-/

open FloerAnalysis hiding chartArea
open Complex Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold MeasureTheory Metric
  FurtherProofs.TautFoliation Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {μ : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ} {z : S}
  [CompactSpace S] [Nonempty S] {d : ℕ} {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
  (hb : IsCurveFamily b) (hab : Crosses a b) (hna : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a k))
  (hnb : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b k)) {x y : SymmetricProductSpace S d}
  {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {f : S → ℤ}
  (hf : IsDomain (range ∘ a) (range ∘ b) φ f)

include ha hb hab hna hnb hf in
/-- **Stokes' theorem on a surface with a puncture.** -/
theorem neg_lt_of_isDomain (hpos : ∀ p ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k), 0 ≤ f p)
    (hz : z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k)) {p : S}
    (hp : p ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k)) (hpz : p ≠ z) (hfp : f p ≠ 0)
    (hμ : ∀ x ≠ z, ContDiffWithinAt ℝ ∞ (formInChartB 𝓘(ℝ, ℂ) x μ) (range 𝓘(ℝ, ℂ))
      (extChartAt 𝓘(ℝ, ℂ) x x))
    (hμ0 : ∀ x ≠ z, 0 < extDeriv 𝓘(ℝ, ℂ) μ x ![(1 : ℂ), I])
    (hlim : ∀ k > (2 * π)⁻¹, ∀ᶠ w in 𝓝[≠] (chartAt ℂ z z),
      -k ≤ formInChartB 𝓘(ℝ, ℂ) z μ w ![I * (w - chartAt ℂ z z)])
    {A B : S → ℝ} (hA : IsPrimitiveAlong a μ A) (hB : IsPrimitiveAlong b μ B) :
    -(f z : ℝ) < tupleSum A y - tupleSum A x - (tupleSum B y - tupleSum B x) := by
  set N := (⋃ k, range (a k)) ∪ ⋃ k, range (b k)
  have hN : IsClosed N := (isClosed_iUnion_of_finite fun k => ha.isClosed_range k).union
    (isClosed_iUnion_of_finite fun k => hb.isClosed_range k)
  have hnull : IsChartNull N := isChartNull_curves hna hnb
  have hfl (p : S) (hp : p ∉ N) : ∀ᶠ w in 𝓝 p, f w = f p := hf.eventually_eq ha hb hp
  have hfp0 : 0 < f p := (hpos p hp).lt_of_ne' hfp
  obtain ⟨ζ, -, hζ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ)) p).mem_iff.1
    (((hfl p hp).and (hN.isOpen_compl.mem_nhds hp)).and (isOpen_ne.mem_nhds hpz))
  obtain ⟨q, m, hq, hqU⟩ := exists_isNormSq z (((hfl z hz).and (hN.isOpen_compl.mem_nhds hz)).and
    ((isClosed_tsupport ζ).isOpen_compl.mem_nhds fun h => (hζ h).2 rfl))
  set s := √m / 2
  have hs : 0 < s := half_pos (Real.sqrt_pos.2 hq.pos)
  have hsm : 2 * s ^ 2 < m := by
    rw [div_pow, Real.sq_sqrt hq.pos.le]
    linarith [hq.pos]
  set χ : S → ℝ := fun x => 1 - cutProfile s (q x)
  have hqN (x : S) (hx : x ∈ N) : m ≤ q x := not_lt.1 fun h => (hqU x h).1.2 hx
  have hqζ (x : S) (hx : x ∈ tsupport ζ) : m ≤ q x := not_lt.1 fun h => (hqU x h).2 hx
  have hχs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ := by
    exact (contDiff_const.sub (contDiff_cutProfile s)).contMDiff.comp hq.contMDiff
  have hχ1 (x : S) : χ x ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hχ0 (x : S) (hx : 2 * s ^ 2 ≤ q x) : χ x = 0 := sub_eq_zero.2 (cutProfile_eq_one hs hx).symm
  have hK : IsCompact {x | q x ≤ 2 * s ^ 2} :=
    (isClosed_le hq.contMDiff.continuous continuous_const).isCompact
  set δ := chartArea p (fun x => ζ x * f x) (extDeriv 𝓘(ℝ, ℂ) μ)
  have key {r k : ℝ} (hr : 0 < r) (hrs : 2 * r ^ 2 < s ^ 2) (hk0 : 0 ≤ k)
      (hk : ∀ w ≠ chartAt ℂ z z, ‖w - chartAt ℂ z z‖ ^ 2 < 2 * r ^ 2 →
        -k ≤ formInChartB 𝓘(ℝ, ℂ) z μ w ![I * (w - chartAt ℂ z z)]) :
      0 < δ ∧
        δ - 2 * π * k * f z ≤ tupleSum A y - tupleSum A x - (tupleSum B y - tupleSum B x) := by
    have hrm : 2 * r ^ 2 < m := by nlinarith
    have hη := isSmoothForm_cutForm hq hr hμ
    set η := cutForm q r μ
    set κ := extDeriv 𝓘(ℝ, ℂ) η
    have hηN (x : S) (hx : x ∈ N) : η x = μ x := cutForm_eq hr (hrm.le.trans (hqN x hx))
    have hκμ (x : S) (hx : 2 * r ^ 2 < q x) : κ x = extDeriv 𝓘(ℝ, ℂ) μ x :=
      extDeriv_cutForm_eq hr hq.contMDiff.continuous hx
    have hA' : IsPrimitiveAlong a η A := fun k θ => by
      rw [hηN _ (.inl (mem_iUnion.2 ⟨k, mem_range_self _⟩))]
      exact hA k θ
    have hB' : IsPrimitiveAlong b η B := fun k θ => by
      rw [hηN _ (.inr (mem_iUnion.2 ⟨k, mem_range_self _⟩))]
      exact hB k θ
    obtain ⟨P, ρ, hρ, hρ0, hρ1, hρc, ⟨C, hC⟩, hE⟩ :=
      exists_sum_chartArea_eq ha hb hab hna hnb hfl hη
    rw [sum_edgeIntegral_of_isDomain ha hb hab hf hη hA' hB'] at hE
    rw [← hE]
    have hκs : IsSmoothForm 𝓘(ℝ, ℂ) κ := hη.extDeriv
    have hθ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ fun x => 1 - ζ x - χ x :=
      (contMDiff_const.sub ζ.contMDiff).sub hχs
    have h1 : κ =
        (fun x => ζ x • κ x) + ((fun x => χ x • κ x) + fun x => (1 - ζ x - χ x) • κ x) := by
      funext x
      change κ x = ζ x • κ x + (χ x • κ x + (1 - ζ x - χ x) • κ x)
      rw [← add_smul, ← add_smul]
      ring_nf
      exact (one_smul ℝ _).symm
    have h2 (i : P) := chartArea_add hN hnull hfl hC (hρ i).continuous
      (isClosed_tsupport (ρ i)).isCompact (hρc i) (hκs.fun_smul ζ.contMDiff)
      ((hκs.fun_smul hχs).add (hκs.fun_smul hθ))
    have h3 (i : P) := chartArea_add hN hnull hfl hC (hρ i).continuous
      (isClosed_tsupport (ρ i)).isCompact (hρc i) (hκs.fun_smul hχs) (hκs.fun_smul hθ)
    have h4 : ∑ i : P, chartArea (i : S) (fun x => ρ i x * f x) (fun x => ζ x • κ x) = δ := by
      rw [sum_chartArea_eq hN hnull hfl hC (fun i => (hρ i).continuous) hρ1 hρc
        (hκs.fun_smul ζ.contMDiff) ζ.hasCompactSupport ζ.tsupport_subset_chartAt_source
        fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul], chartArea_smul]
      refine chartArea_congr _ fun x hx => hκμ x (hrm.trans_le (hqζ x (subset_tsupport _ ?_)))
      exact left_ne_zero_of_mul hx
    have h5 : -(2 * π * k * f z) ≤
        ∑ i : P, chartArea (i : S) (fun x => ρ i x * f x) (fun x => χ x • κ x) := by
      rw [sum_chartArea_eq hN hnull hfl hC (fun i => (hρ i).continuous) hρ1 hρc
        (hκs.fun_smul hχs) hK (fun x hx => hq.mem_source x (hx.trans_lt hsm))
        fun x hx => by rw [hχ0 x (not_le.1 hx).le, zero_smul], chartArea_smul]
      exact le_chartArea_cutForm hq hr hμ hμ0 hrm hk0 hk hN hnull hfl hC (hpos z hz)
        hχs.continuous hK (fun x hx => hq.mem_source x (hx.trans_lt hsm))
        (fun x hx => hχ0 x (not_le.1 hx).le) (fun x hx => (hqU x (hx.trans_lt hsm)).1.1) hχ1
    have h6 : 0 ≤
        ∑ i : P, chartArea (i : S) (fun x => ρ i x * f x) (fun x => (1 - ζ x - χ x) • κ x) := by
      refine Finset.sum_nonneg fun i _ => integral_nonneg_of_ae ?_
      filter_upwards [ae_symm_notMem hnull i,
        ae_restrict_mem (chartAt ℂ (i : S)).open_target.measurableSet] with w hw hwt
      refine integrand_nonneg (N := N) (fun x hx => ?_) (hρ0 i) hwt hw
      change 0 ≤ (f x : ℝ) * ((1 - ζ x - χ x) * κ x ![(1 : ℂ), I])
      refine mul_nonneg (by exact_mod_cast hpos x hx) ?_
      have h7 (h : ζ x ≠ 0) : m ≤ q x := hqζ x (subset_tsupport _ h)
      by_cases hx2 : 2 * r ^ 2 < q x
      · have hxz : x ≠ z := by
          rintro rfl
          rw [hq.map_zero] at hx2
          exact absurd hx2 (not_lt.2 (by positivity))
        rw [hκμ x hx2]
        refine mul_nonneg ?_ (hμ0 x hxz).le
        by_cases h8 : ζ x = 0
        · linarith [(hχ1 x).2]
        · linarith [hχ0 x (hsm.le.trans (h7 h8)), ζ.le_one (x := x)]
      · rw [show ζ x = 0 from by_contra fun h8 => by linarith [h7 h8],
          show χ x = 1 from sub_eq_self.2 (cutProfile_eq_zero hs (by linarith))]
        simp
    refine ⟨?_, ?_⟩
    · refine (chartArea_pos hN hnull hfl hC ζ (fun x hx => (hζ hx).1.1 ▸ hfp0) hκs fun x hx => ?_)
        |>.trans_eq (chartArea_congr _ fun x hx => hκμ x (hrm.trans_le (hqζ x
          (subset_tsupport _ (left_ne_zero_of_mul hx)))))
      rw [hκμ x (hrm.trans_le (hqζ x hx))]
      exact hμ0 x (hζ hx).2
    · rw [show ∑ i : P, chartArea (i : S) (fun x => ρ i x * f x) (extDeriv 𝓘(ℝ, ℂ) η) =
        ∑ i : P, chartArea (i : S) (fun x => ρ i x * f x) ((fun x => ζ x • κ x) +
          ((fun x => χ x • κ x) + fun x => (1 - ζ x - χ x) • κ x)) by rw [← h1]]
      simp only [h2, h3, Finset.sum_add_distrib, h4]
      linarith
  -- a small disc
  have h1 (k : ℝ) (hk : k > (2 * π)⁻¹) : 0 < δ ∧
      δ - 2 * π * k * f z ≤ tupleSum A y - tupleSum A x - (tupleSum B y - tupleSum B x) := by
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1
      (eventually_nhdsWithin_iff.1 (hlim k hk))
    have h3 : 0 < min s ε := lt_min hs hε
    have h4 : 2 * (min s ε / 2) ^ 2 < min s ε ^ 2 := by nlinarith
    refine key (half_pos h3) (h4.trans_le (pow_le_pow_left₀ h3.le (min_le_left _ _) 2))
      ((by positivity : (0 : ℝ) ≤ (2 * π)⁻¹).trans hk.le) fun w hw hw2 => h2 w ?_ hw
    rw [mem_ball_iff_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le ((hw2.trans h4).trans_le
      (pow_le_pow_left₀ h3.le (min_le_right _ _) 2))
  have hn : (0 : ℝ) ≤ f z := by exact_mod_cast hpos z hz
  have hδ : 0 < δ := (h1 ((2 * π)⁻¹ + 1) (by simp)).1
  have h2 := (h1 ((2 * π)⁻¹ * (1 + δ / (2 * (f z + 1)))) (lt_mul_of_one_lt_right (by positivity)
    (by linarith [show 0 < δ / (2 * (f z + 1)) by positivity]))).2
  refine lt_of_lt_of_le ?_ h2
  have h3 : 2 * π * ((2 * π)⁻¹ * (1 + δ / (2 * (f z + 1)))) * f z =
      f z + δ * (f z / (2 * (f z + 1))) := by
    field_simp
  have h4 : (f z : ℝ) / (2 * (f z + 1)) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  rw [h3]
  nlinarith

end SeibergWitten.HeegaardPlug
