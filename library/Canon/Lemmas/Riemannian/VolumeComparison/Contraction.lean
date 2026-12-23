/-
Contraction towards a point under a lower bound of the sectional curvature.
-/
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.Toponogov
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Contraction of segments from a point

Where the sectional curvature is at least `-k`, two points at the same distance `t L` from `p` on
segments of length `L` from `p` move apart, as `t` grows, at relative speed at most
`1 / t + 4 k L² t`.  So contraction towards `p` by the factor `t` shrinks distances by at most the
factor `t exp (-2 k L²)`.

Route: the first variation at the ends of the segment between the two points, bounded by the
concavity of the squared distance from `p` along it.

## Main results

* `Riemannian.exists_pair_support`: both first variations are governed by one number.
* `Riemannian.mul_dist_le_of_sectional_ge`: the contraction.
-/

open Set Filter Bundle
open scoped Topology ContDiff Manifold ENNReal

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open _root_.LocalModels (IsSeg le_of_upperSupport)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
  {O : Set M} {k : ℝ}
  (hd : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ x y : M, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y))
  (hO : IsOpen O) (hk : 0 ≤ k)
  (hK : ∀ e ∈ atlas E M, ∀ y ∈ e.target, e.symm y ∈ O → ∀ u v : E,
    LinearIndependent ℝ ![u, v] → -k ≤ sectionalCurvature (chartMetric g.inner e) y u v)

include hd hO hk hK

/-- The two first variations at the common end of two segments are one number: the inner product
of their velocities there. -/
theorem exists_pair_support {γ ζ : ℝ → M} {p x m a : M} (hγ : IsSeg γ p x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hta : γ t = a) (hζ : IsSeg ζ m a)
    (hγO : ∀ s ∈ Icc (0 : ℝ) t, γ s ∈ O) (hζO : ∀ s ∈ Icc (0 : ℝ) 1, ζ s ∈ O) :
    ∃ S K : ℝ,
      (∀ᶠ h in 𝓝[≤] (0 : ℝ), dist p (ζ (1 + h)) ^ 2 ≤ dist p a ^ 2 + 2 * h * S + h ^ 2 * K) ∧
      ∀ᶠ h in 𝓝 (0 : ℝ), t + t * h ∈ Icc (0 : ℝ) 1 →
        dist m (γ (t + t * h)) ^ 2 ≤ dist m a ^ 2 + 2 * h * S + h ^ 2 * K := by
  obtain ⟨cγ, hcγ, hgγ⟩ := exists_geodesic_of_isSeg g hd hγ
  obtain ⟨c₂, hc₂, hg₂⟩ := exists_geodesic_of_isSeg g hd hζ
  set c₁ : ℝ → M := fun s => cγ (t * s) with hc₁
  have hts : ∀ s ∈ Icc (0 : ℝ) 1, t * s ∈ Icc (0 : ℝ) t := fun s hs =>
    ⟨mul_nonneg ht.1 hs.1, mul_le_of_le_one_right ht.1 hs.2⟩
  have hts' : ∀ s ∈ Icc (0 : ℝ) 1, t * s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨(hts s hs).1, (hts s hs).2.trans ht.2⟩
  have h₁geo : ∀ s ∈ Icc (0 : ℝ) 1, IsGeodesicAt g c₁ s := fun s hs => by
    obtain ⟨e, hea, J, hJ, hm, hJg⟩ := (hgγ _ (hts' s hs)).1
    exact ⟨e, hea, (fun s => t * s) ⁻¹' J, hJ, fun u hu => hm hu, (hJg.comp_mul t).1⟩
  have h10 : c₁ 0 = p := by
    simp only [hc₁, mul_zero]; rw [hcγ (left_mem_Icc.2 zero_le_one), hγ.1]
  have h11 : c₁ 1 = a := by simp only [hc₁, mul_one]; rw [hcγ ht, hta]
  have h20 : c₂ 0 = m := (hc₂ (left_mem_Icc.2 zero_le_one)).trans hζ.1
  have h21 : c₂ 1 = a := (hc₂ (right_mem_Icc.2 zero_le_one)).trans hζ.2.1
  obtain ⟨e, hea, J₁, hJ₁, hm₁, hg₁e⟩ := h₁geo 1 (right_mem_Icc.2 zero_le_one)
  have hae : a ∈ e.source := h11 ▸ hm₁ hJ₁
  obtain ⟨-, -, -, -, J₂, hJ₂, hm₂, hg₂e⟩ :=
    (hg₂ 1 (right_mem_Icc.2 zero_le_one)).1.exists_chart hea (h21.symm ▸ hae)
  set G := chartMetric g.inner e
  set T := deriv (e ∘ c₁) 1 with hT
  set w := deriv (e ∘ c₂) 1
  have hTT : G (e a) T T = dist p a ^ 2 := by
    have := (hgγ t ht).2 e hea (by rw [hcγ ht, hta]; exact hae)
    rw [hcγ ht, hta] at this
    rw [hT, show (e ∘ c₁) = fun s => (e ∘ cγ) (t * s) from rfl, deriv_comp_mul_left, mul_one]
    simp only [map_smul, smul_apply, smul_eq_mul, G, this]
    rw [← hta, hγ.dist_left ht]
    ring
  have hww : G (e a) w w = dist m a ^ 2 := by
    have := (hg₂ 1 (right_mem_Icc.2 zero_le_one)).2 e hea (h21.symm ▸ hae)
    rwa [h21] at this
  have e₁ := eventually_sq_dist_le g hd hO hk hK (c := c₁) (fun s hs => by
      rw [hc₁]; dsimp only; rw [hcγ (hts' s hs)]; exact hγO _ (hts s hs)) h₁geo hea hJ₂ hm₂ hg₂e
    (h11.trans h21.symm) (by rw [h21, h10]; exact hTT) one_pos
  have e₂ := eventually_sq_dist_le g hd hO hk hK (c := c₂) (fun s hs => by
      rw [hc₂ hs]; exact hζO s hs) (fun s hs => (hg₂ s hs).1) hea hJ₁ hm₁ hg₁e
    (h21.trans h11.symm) (by rw [h11, h20]; exact hww) one_pos
  simp only [h21, h10] at e₁
  simp only [h11, h20] at e₂
  set K := max ((1 + k * dist p a ^ 2) * G (e a) w w + 1) ((1 + k * dist m a ^ 2) * G (e a) T T + 1)
  refine ⟨G (e a) w T, K, ?_, ?_⟩
  · have hlim : Tendsto (fun h : ℝ => 1 + h) (𝓝[≤] 0) (𝓝 1) :=
      ((continuous_const_add 1).tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually e₁, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with h hh h0 h1
    simp only [add_sub_cancel_left] at hh
    rw [hc₂ ⟨by linarith [mem_Ici.1 h1], by linarith [mem_Iic.1 h0]⟩] at hh
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg h)))
  · have hlim : Tendsto (fun h : ℝ => 1 + h) (𝓝 0) (𝓝 1) :=
      (continuous_const_add 1).tendsto' 0 1 (by simp)
    filter_upwards [hlim.eventually e₂] with h hh hmem
    simp only [add_sub_cancel_left] at hh
    rw [show c₁ (1 + h) = γ (t + t * h) by
      simp only [hc₁]; rw [show t * (1 + h) = t + t * h by ring, hcγ hmem]] at hh
    refine hh.trans ?_
    rw [show G (e a) T w = G (e a) w T from (isMetricOn_chartMetric g hea).symm _ _ _]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg h))

/-- The squared distance from `p` is nearly concave along a segment. -/
theorem sq_dist_seg_ge [ProperSpace M] {η : ℝ → M} {p a b : M} (hη : IsSeg η a b) {R : ℝ}
    (hR : ∀ s ∈ Icc (0 : ℝ) 1, dist p (η s) ≤ R) (hball : Metric.closedBall p R ⊆ O) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) * dist p a ^ 2 + s * dist p b ^ 2 - (1 + k * R ^ 2) * dist a b ^ 2 * (s * (1 - s)) ≤
      dist p (η s) ^ 2 := by
  have hcont : ContinuousOn (fun s => dist p (η s) ^ 2) (Icc 0 1) :=
    ((continuous_dist.comp_continuousOn (continuousOn_const.prodMk hη.continuousOn)).pow 2)
  have := le_of_upperSupport hcont (c := (1 + k * R ^ 2) * dist a b ^ 2) (fun t ht ε hε => ?_) hs
  · simpa [hη.1, hη.2.1] using this
  obtain ⟨σ, hσ⟩ := exists_isSeg g hd p (η t)
  obtain ⟨c, hc, hcg⟩ := exists_geodesic_of_isSeg g hd hσ
  obtain ⟨c', hc', hcg'⟩ := exists_geodesic_of_isSeg g hd hη
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨⟨e, hea, J, htJ, hm, hJ⟩, hspeed⟩ := hcg' t ht'
  have hend : c 1 = c' t := by rw [hc (right_mem_Icc.2 zero_le_one), hσ.2.1, hc' ht']
  have h0 : c 0 = p := (hc (left_mem_Icc.2 zero_le_one)).trans hσ.1
  have ev := eventually_sq_dist_le g hd hO hk hK (c := c) (fun u hu => hball (by
      rw [hc hu, Metric.mem_closedBall, dist_comm, hσ.dist_left hu]
      exact (mul_le_of_le_one_left dist_nonneg hu.2).trans (hR t ht')))
    (fun u hu => (hcg u hu).1) hea htJ hm hJ hend (by
      have := (hcg 1 (right_mem_Icc.2 zero_le_one)).2 e hea (hend.symm ▸ hm htJ)
      rw [hend] at this
      rw [this, h0, hc' ht']) hε
  rw [h0, hspeed e hea (hm htJ), hc' ht'] at ev
  refine ⟨2 * chartMetric g.inner e (e (η t)) (deriv (e ∘ c') t) (deriv (e ∘ c) 1), ?_⟩
  filter_upwards [ev, Icc_mem_nhds ht.1 ht.2] with u hu huI
  rw [hc' huI] at hu
  have h1 : dist p (η t) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg (hR t ht') 2
  have h2 := mul_le_mul_of_nonneg_left h1
    (mul_nonneg hk (mul_nonneg (sq_nonneg (dist a b)) (sq_nonneg (u - t))))
  linarith

/-- At time `t` the rate of spreading of two segments of length `L` from `p` is at most
`(1 + 4 k L² t²) / t` times their distance, plus any positive number.  The curvature bound is only
needed as far as half their distance beyond `t L`, and along the segments. -/
theorem eventually_dist_segments_le [ProperSpace M] {γ σ : ℝ → M} {p x y : M} (hγ : IsSeg γ p x)
    (hσ : IsSeg σ p y) {L : ℝ} (hγL : dist p x = L) (hσL : dist p y = L)
    {ρ : ℝ} (hball : Metric.closedBall p ρ ⊆ O) (hLρ : L ≤ ρ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hD : 0 < dist (γ t) (σ t)) (hDρ : t * L + dist (γ t) (σ t) / 2 ≤ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[>] t, dist (γ z) (σ z) ≤ dist (γ t) (σ t) +
      (z - t) * ((1 + 4 * k * L ^ 2 * t ^ 2) * dist (γ t) (σ t) / t + ε) := by
  have ht' := Ioo_subset_Icc_self ht
  set a := γ t
  set b := σ t
  set D := dist a b
  set C := 1 + 4 * k * L ^ 2 * t ^ 2
  have hC0 : 0 ≤ C := by positivity
  have ht0 : 0 < t := ht.1
  have hL : 0 ≤ L := hγL ▸ dist_nonneg
  have hpa : dist p a = t * L := by rw [hγ.dist_left ht', hγL]
  have hpb : dist p b = t * L := by rw [hσ.dist_left ht', hσL]
  obtain ⟨η, hη⟩ := exists_isSeg g hd a b
  have hD2 : D ≤ 2 * (t * L) := by
    have := dist_triangle a p b
    rw [dist_comm a p, hpa, hpb] at this
    linarith
  have hR : ∀ s ∈ Icc (0 : ℝ) 1, dist p (η s) ≤ min (2 * (t * L)) ρ := fun s hs => by
    have h1 : dist p (η s) ≤ t * L + s * D := by
      have := dist_triangle p a (η s)
      rwa [hpa, hη.dist_left hs] at this
    have h2 : dist p (η s) ≤ t * L + (1 - s) * D := by
      have := dist_triangle p b (η s)
      rwa [hpb, dist_comm b, hη.dist_right hs] at this
    exact (show dist p (η s) ≤ t * L + D / 2 by linarith).trans
      (le_min (by linarith) hDρ)
  have htL : t * L ≤ L := mul_le_of_le_one_left hL ht.2.le
  have hηO : ∀ s ∈ Icc (0 : ℝ) 1, η s ∈ O := fun s hs => hball (by
    rw [Metric.mem_closedBall, dist_comm]; exact (hR s hs).trans (min_le_right _ _))
  set m := η (1 / 2)
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hma : dist m a = D / 2 := by rw [dist_comm, hη.dist_left hhalf]; ring
  have hmb : dist m b = D / 2 := by rw [hη.dist_right hhalf]; ring
  -- the two half segments, towards `a` and towards `b`
  have hζ : ∀ f : ℝ → ℝ, (∀ s ∈ Icc (0 : ℝ) 1, f s ∈ Icc (0 : ℝ) 1) → f 0 = 1 / 2 →
      (∀ s u, |f s - f u| = |s - u| / 2) → dist m (η (f 1)) = D / 2 →
      IsSeg (η ∘ f) m (η (f 1)) := fun f hf h0 hlin h1 => ⟨by simp [m, h0], rfl, fun s hs u hu => by
    rw [Function.comp_apply, Function.comp_apply, hη.2.2 _ (hf s hs) _ (hf u hu), hlin, h1]
    ring⟩
  have key : ∀ (τ : ℝ → M) (q : M) (f : ℝ → ℝ), IsSeg τ p q → dist p q = L →
      (∀ s ∈ Icc (0 : ℝ) 1, f s ∈ Icc (0 : ℝ) 1) → f 0 = 1 / 2 →
      (∀ s u, |f s - f u| = |s - u| / 2) → η (f 1) = τ t → dist m (τ t) = D / 2 →
      (∀ h ≤ 0, f (1 + h) * (1 - f (1 + h)) = -h / 2 * (1 + h / 2)) →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), dist m (τ (t + t * h)) ≤ D / 2 + h * (C * D / 2 + ε * t / 2) := by
    intro τ q f hτ hqL hf h0 hlin hf1 hmq hprod
    have hseg := hζ f hf h0 hlin (by rw [hf1, hmq])
    rw [hf1] at hseg
    obtain ⟨S, K, hS, hK'⟩ := exists_pair_support g hd hO hk hK hτ ht' rfl hseg
      (fun s hs => hball (by
        rw [Metric.mem_closedBall, dist_comm, hτ.dist_left ⟨hs.1, hs.2.trans ht'.2⟩, hqL]
        exact (mul_le_of_le_one_left hL (hs.2.trans ht'.2)).trans hLρ))
      fun s hs => hηO _ (hf s hs)
    have hpq : dist p (τ t) = t * L := by rw [hτ.dist_left ht', hqL]
    rw [hpq] at hS
    rw [hmq] at hK'
    -- concavity bounds the first variation
    have hSC : S ≤ C * D ^ 2 / 4 := by
      by_contra hlt
      set δ := 2 * S - C * D ^ 2 / 2
      have hδ : 0 < δ := by simp only [δ]; linarith [not_le.1 hlt]
      obtain ⟨h, ⟨hh, hh0⟩, hsmall⟩ := ((hS.and self_mem_nhdsWithin).filter_mono
        (nhdsWithin_mono (0 : ℝ) Iio_subset_Iic_self) |>.and
        (Ioo_mem_nhdsLT (show max (-1) (-(δ / (|K| + 1))) < (0 : ℝ) from
          max_lt (by norm_num) (neg_lt_zero.2 (by positivity))))).exists
      obtain ⟨hmax, hneg⟩ := hsmall
      have hh1 : -1 < h := (le_max_left _ _).trans_lt hmax
      have hh2 : -(δ / (|K| + 1)) < h := (le_max_right _ _).trans_lt hmax
      have hge := sq_dist_seg_ge g hd hO hk hK hη (R := min (2 * (t * L)) ρ) hR
        (fun z hz => hball (Metric.closedBall_subset_closedBall (min_le_right _ _) hz))
        (hf (1 + h) ⟨by linarith, by linarith⟩)
      rw [hpa, hpb, hprod h hneg.le] at hge
      have hC : 1 + k * min (2 * (t * L)) ρ ^ 2 ≤ C := by
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (dist_nonneg.trans (hR 0 (left_mem_Icc.2 zero_le_one))) (min_le_left (2 * (t * L)) ρ) 2) hk
        simp only [C]
        linarith
      have hC' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg D))
        (show 0 ≤ -h / 2 * (1 + h / 2) from mul_nonneg (by linarith) (by linarith))
      simp only [Function.comp_apply] at hh
      have hh3 : -h * (|K| + 1) < δ := by
        rw [← lt_div_iff₀ (by positivity)]; linarith
      have h1 : h ^ 2 * K ≤ h ^ 2 * |K| := mul_le_mul_of_nonneg_left (le_abs_self K) (sq_nonneg h)
      have h2 : -h / 2 * (1 + h / 2) * (C * D ^ 2) ≤ -h / 2 * (C * D ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith [sq_nonneg h]
      have h4 := mul_lt_mul_of_pos_left hh3 (neg_pos.2 hneg)
      simp only [δ] at h4
      linarith [sq_nonneg h]
    have hsm : ∀ᶠ h in 𝓝 (0 : ℝ), h * |K| ≤ ε * t * D / 2 ∧ t + t * h ≤ 1 :=
      (((continuous_mul_const |K|).tendsto' 0 0 (zero_mul _)).eventually_le_const
          (by have := ht.1; positivity)).and
        (((by fun_prop : Continuous fun h : ℝ => t + t * h).tendsto' 0 t (by simp)).eventually_le_const
          ht.2)
    filter_upwards [nhdsWithin_le_nhds hK', nhdsWithin_le_nhds hsm, self_mem_nhdsWithin]
      with h hh hh' (hh0 : 0 < h)
    have hmem : t + t * h ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [ht.1], hh'.2⟩
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((hh hmem).trans ?_)
    have h1 : h ^ 2 * K ≤ h * (ε * t * D / 2) := by
      have := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (le_abs_self K) hh0.le).trans hh'.1) hh0.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left hSC hh0.le
    linarith [sq_nonneg (h * (C * D / 2 + ε * t / 2))]
  have hfa := key γ x (fun s => 1 / 2 - s / 2) hγ hγL
    (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩) (by simp)
    (fun s u => by rw [show 1 / 2 - s / 2 - (1 / 2 - u / 2) = -((s - u) / 2) by ring, abs_neg,
      abs_div, abs_two]) (by norm_num [hη.1, a]) hma (fun h _ => by ring)
  have hfb := key σ y (fun s => 1 / 2 + s / 2) hσ hσL
    (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) (by simp)
    (fun s u => by rw [show 1 / 2 + s / 2 - (1 / 2 + u / 2) = (s - u) / 2 by ring,
      abs_div, abs_two]) (by norm_num [hη.2.1, b]) hmb (fun h _ => by ring)
  have hlim : Tendsto (fun z => (z - t) / t) (𝓝[>] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((((continuous_sub_right t).div_const t).tendsto' t 0 (by simp)).mono_left
        nhdsWithin_le_nhds) ?_
    exact eventually_nhdsWithin_of_forall fun z hz => div_pos (sub_pos.2 hz) ht.1
  filter_upwards [hlim.eventually hfa, hlim.eventually hfb] with z ha hb
  have hz : t + t * ((z - t) / t) = z := by field_simp; ring
  rw [hz] at ha hb
  refine (dist_triangle_left (γ z) (σ z) m).trans ((add_le_add ha hb).trans_eq ?_)
  field_simp
  ring

/-- **Contraction towards a point.** On the ball of radius `ρ ≥ L` about `p` let the sectional
curvature be at least `-k ≤ 0`.  Contracting segments of length `L` from `p` by the factor `t`
shrinks distances of at most `2 (ρ - L)` by at most the factor `t exp (-2 k L²)`. -/
theorem mul_dist_le_of_sectional_ge [ProperSpace M] {γ σ : ℝ → M} {p x y : M} (hγ : IsSeg γ p x)
    (hσ : IsSeg σ p y) {L : ℝ} (hγL : dist p x = L) (hσL : dist p y = L)
    {ρ : ℝ} (hball : Metric.closedBall p ρ ⊆ O) (hLρ : L ≤ ρ) {l : ℝ} (hl : l ∈ Ioc (0 : ℝ) 1) :
    l * Real.exp (-(2 * k * L ^ 2)) * min (dist x y) (2 * (ρ - L)) ≤ dist (γ l) (σ l) := by
  set A := 2 * k * L ^ 2
  have hl0 : l ≠ 0 := hl.1.ne'
  set D : ℝ → ℝ := fun t => dist (γ t) (σ t)
  have hA : 0 ≤ A := by positivity
  suffices h : ∀ η > (0 : ℝ), min (D 1) (2 * (ρ - L)) ≤ (D l + η) / l * Real.exp (A + η) by
    have hlim : Tendsto (fun η => (D l + η) / l * Real.exp (A + η)) (𝓝[>] 0)
        (𝓝 (D l / l * Real.exp A)) := by
      refine ((Continuous.tendsto' ?_ _ _ (by simp)).mono_left nhdsWithin_le_nhds)
      fun_prop
    have h1 := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall h)
    simp only [D, hγ.2.1, hσ.2.1] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hl.1.le (Real.exp_nonneg (-A)))
    refine le_trans (le_of_eq (by ring)) (h2.trans_eq ?_)
    rw [Real.exp_neg]
    field_simp
  intro η hη
  rcases le_or_gt (2 * (ρ - L)) ((D l + η) / l * Real.exp (A + η)) with hfar | hnear
  · exact (min_le_right _ _).trans hfar
  refine (min_le_left _ _).trans ?_
  set c := (D l + η) / l
  have hc : 0 < c := div_pos (add_pos_of_nonneg_of_pos dist_nonneg hη) hl.1
  set B : ℝ → ℝ := fun t => c * (t * Real.exp (A * t ^ 2 + η * t))
  set B' : ℝ → ℝ := fun t => c * Real.exp (A * t ^ 2 + η * t) * (1 + 2 * A * t ^ 2 + η * t)
  have hB : ∀ t, HasDerivAt B (B' t) t := fun t => by
    refine (((hasDerivAt_id t).mul ((((hasDerivAt_pow 2 t).const_mul A).add
      ((hasDerivAt_id t).const_mul η)).exp)).const_mul c).congr_deriv ?_
    simp only [B', id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, Pi.add_apply]
    ring
  have hBl : D l ≤ B l := by
    have h1 : 1 ≤ Real.exp (A * l ^ 2 + η * l) :=
      Real.one_le_exp (by have := hl.1; positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (add_pos_of_nonneg_of_pos (dist_nonneg (x := γ l)
      (y := σ l)) hη).le
    have h3 : B l = (D l + η) * Real.exp (A * l ^ 2 + η * l) := by
      simp only [B, c]; field_simp
    rw [h3]
    simp only [D] at *
    linarith
  have hBf := image_le_of_liminf_slope_right_lt_deriv_boundary' (f := D) (a := l) (b := 1)
    (f' := fun t => if D t = 0 ∨ ρ < t * L + D t / 2 then 2 * L
      else (1 + 2 * A * t ^ 2) * D t / t)
    (continuous_dist.comp_continuousOn ((hγ.continuousOn.mono (Icc_subset_Icc hl.1.le le_rfl)).prodMk
      (hσ.continuousOn.mono (Icc_subset_Icc hl.1.le le_rfl)))) ?_ hBl
    (fun t _ => (hB t).continuousAt.continuousWithinAt) (fun t _ => (hB t).hasDerivWithinAt) ?_
    (right_mem_Icc.2 hl.2)
  · simpa [B, c, mul_comm] using hBf
  · intro t ht r hr
    have ht0 : 0 < t := hl.1.trans_le ht.1
    refine Eventually.frequently ?_
    by_cases hcase : D t = 0 ∨ ρ < t * L + D t / 2
    · simp only [if_pos hcase] at hr
      filter_upwards [Ioc_mem_nhdsGT ht.2] with z hz
      rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hz.1)]
      have hz' : z ∈ Icc (0 : ℝ) 1 := ⟨(ht0.trans hz.1).le, hz.2⟩
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht.2.le⟩
      have h1 := dist_triangle4 (γ z) (γ t) (σ t) (σ z)
      rw [dist_comm (γ z) (γ t), hγ.2.2 t htI z hz', hσ.2.2 t htI z hz', hγL, hσL,
        abs_sub_comm, abs_of_pos (sub_pos.2 hz.1)] at h1
      have h2 := mul_lt_mul_of_pos_left hr (sub_pos.2 hz.1)
      simp only [D]
      linarith
    set F := (1 + 2 * A * t ^ 2) * D t / t
    simp only [if_neg hcase] at hr
    simp only [not_or, not_lt] at hcase
    filter_upwards [eventually_dist_segments_le g hd hO hk hK hγ hσ hγL hσL hball hLρ
      ⟨ht0, ht.2⟩ (lt_of_le_of_ne dist_nonneg (Ne.symm hcase.1)) hcase.2
      (half_pos (sub_pos.2 hr)), self_mem_nhdsWithin] with z hz (hzt : t < z)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hzt)]
    have : (1 + 4 * k * L ^ 2 * t ^ 2) * dist (γ t) (σ t) / t = F := by
      simp only [F, A, D]; ring
    rw [this] at hz
    have := mul_lt_mul_of_pos_left (show F + (r - F) / 2 < r by linarith) (sub_pos.2 hzt)
    simp only [D] at *
    linarith
  · intro t ht heq
    have ht0 : 0 < t := hl.1.trans_le ht.1
    have hB0 : 0 < B t := mul_pos hc (mul_pos ht0 (Real.exp_pos _))
    have hBρ : t * L + B t / 2 ≤ ρ := by
      have hL0 : 0 ≤ L := hγL ▸ dist_nonneg
      have h1 : t * Real.exp (A * t ^ 2 + η * t) ≤ Real.exp (A + η) := by
        refine (mul_le_of_le_one_left (Real.exp_pos _).le ht.2.le).trans (Real.exp_le_exp.2 ?_)
        exact add_le_add (mul_le_of_le_one_right hA (pow_le_one₀ ht0.le ht.2.le))
          (mul_le_of_le_one_right hη.le ht.2.le)
      have h2 := mul_le_mul_of_nonneg_left h1 hc.le
      simp only [B]
      linarith [mul_le_of_le_one_left hL0 ht.2.le]
    simp only [heq, if_neg (not_or.2 ⟨hB0.ne', not_lt.2 hBρ⟩)]
    rw [div_lt_iff₀ ht0]
    simp only [B, B']
    have := mul_pos (mul_pos hc (Real.exp_pos (A * t ^ 2 + η * t))) (mul_pos hη (pow_pos ht0 2))
    linarith

end Riemannian
