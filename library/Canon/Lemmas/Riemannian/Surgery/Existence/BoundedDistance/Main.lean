/-
Curvature is bounded at bounded distance.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.BlowUp
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.ConicalPoint
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.Short

/-!
# Curvature is bounded at bounded distance

Where the sectional curvature is almost non-negative on the scale `Q`, points of curvature above
`Q` have canonical neighbourhoods and flows backwards in time, the curvature at distance `A/√Q`
from a point with `R ≤ Q` is at most `K(A) Q`.  By induction on `A` in steps of a multiple of
`1/√Q`: otherwise a neck on a segment to the first point with `R = K Q`, joined to the base point by
a path of curvature comparable with its own, is nearly a piece of a cone, and no flow ends on one.

* `Riemannian.Surgery.exists_scal_le_at_bounded_distance`.
-/

open scoped Manifold ContDiff Topology Matrix
open Bundle Set Metric
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 4

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- A weaker lower bound of the Ricci curvature keeps a backward flow. -/
theorem HasBackwardFlowAt.mono {M : Type u} [MetricSpace M] [ChartedSpace (Space 3) M]
    [IsManifold (𝓡 3) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {z : M} {P τ η η' : ℝ} {B : ℕ → ℝ} (h : HasBackwardFlowAt g z P τ η B) (hP : 0 ≤ P)
    (hη : η ≤ η') : HasBackwardFlowAt g z P τ η' B := by
  intro χ U hU hχ hinj hm
  obtain ⟨G, hG, h0, hb⟩ := h χ U hU hχ hinj hm
  refine ⟨G, hG, h0, fun t ht y hy => ⟨?_, (hb t ht y hy).2⟩⟩
  have h1 := (hb t ht y hy).1.add ((Coord.posDef_gram (hG.isMetricOn t) hy).posSemidef.smul
    (mul_nonneg (sub_nonneg.2 hη) hP))
  convert h1 using 1
  rw [add_assoc, ← add_smul]
  ring_nf

/-- Geodesics through immersions into the ball of radius `r/√R` about a neck centre are minimal. -/
theorem exists_neckCentre_geodesic_minimal :
    ∃ ε₀ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ {M : Type u} [MetricSpace M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)},
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
        ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y)) →
      ∀ {ε : ℝ} {z : M}, ε ≤ ε₀ → IsNeckCentre g ε z →
        ∀ (χ : Space 3 → M) (U : Set (Space 3)), IsOpen U → ContMDiffOn (𝓡 3) (𝓡 3) ∞ χ U →
          (∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) χ y)) →
          MapsTo χ U (Metric.ball z (r / √(Global.scal g z))) → ∀ c J,
          IsGeodesicOn (pullback g χ) U c J → IsPreconnected J → Icc (0 : ℝ) 1 ⊆ J →
            ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
              dist (χ (c s)) (χ (c t)) =
                |s - t| * √(pullback g χ (c 0) (deriv c 0) (deriv c 0)) := by
  obtain ⟨ε₁, hε₁, r, hr, hmin⟩ := exists_pullback_geodesic_minimal.{u}
  obtain ⟨ε₂, hε₂, hsc⟩ := exists_scal_near_neck.{u} (η := 1 / 2) (by norm_num)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, r / 2, by positivity,
    fun {M} _ _ _ {g} hd {ε z} hε hz χ U hU hχ hinj hmaps c J => ?_⟩
  obtain ⟨Q, φ, hφ, a, ha, hφa⟩ := hz
  have hR := abs_le.1 (hsc g hφ (hε.trans (min_le_right _ _)) a
    (mem_shell_of_norm_eq_one (inv_pos.2 hφ.quality_pos) ha))
  rw [hφa] at hR
  have hRpos : 0 < Global.scal g z := by linarith [hφ.scale_pos]
  have hrad : r / 2 / √(Global.scal g z) ≤ r / √Q := by
    rw [div_div, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 hφ.scale_pos)]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by linarith [hφ.scale_pos])
  exact hmin M g hd ε Q φ (hε.trans (min_le_left _ _)) hφ a ha χ U hχ
    (hmaps.mono_right (Metric.ball_subset_ball (x := φ a) hrad |> fun h => hφa ▸ h))
    (isMetricOn_pullback_of_injective_mfderiv g hU hχ hinj) c J

/-- **Curvature is bounded at bounded distance.**  Let a point `x` have `R x ≤ Q`, and on the ball
of radius `(A + 1)/√Q` about it let the sectional curvature be at least `-δ Q` where `R ≤ K Q`, and
points with `Q ≤ R ≤ K Q` have canonical neighbourhoods.  Let each neck centre `z` with `R z ≥ Q`
that a path of length less than `(A + 1)/√Q` with `R ≤ Λ R z` joins to `x`, `Λ R z ≤ K Q`, carry a
backward flow for the time `τ Λ / R z` with `Ric ≥ -δ Q` and derivative bounds `B Λ`.  Then
`R ≤ K Q` on the ball of radius `A/√Q`, for `K` and `δ` that depend on `ε`, `C`, `A`, `τ` and `B`
only. -/
theorem exists_scal_le_at_bounded_distance :
    ∃ ε₀ > 0, ∀ ε C A : ℝ, 0 < ε → ε ≤ ε₀ → 1 ≤ C → ∀ τ : ℝ → ℝ, (∀ Λ, 0 < τ Λ) →
      ∀ B : ℝ → ℕ → ℝ, ∃ K ≥ 1, ∃ δ > 0, ∀ {M : Type u} [MetricSpace M] [ProperSpace M]
        [PreconnectedSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
        {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)},
        (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
          ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y)) →
        ∀ {x : M} {Q : ℝ}, 0 < Q → Global.scal g x ≤ Q →
        (∀ e ∈ atlas (Space 3) M, ∀ y ∈ e.target, dist x (e.symm y) < (A + 1) / √Q →
          Global.scal g (e.symm y) ≤ K * Q → ∀ u v : Space 3, LinearIndependent ℝ ![u, v] →
            -(δ * Q) ≤ sectionalCurvature (chartMetric g.inner e) y u v) →
        (∀ z, dist x z < (A + 1) / √Q → Q ≤ Global.scal g z → Global.scal g z ≤ K * Q →
          IsCanonicalAt g ε C z) →
        (∀ z, IsNeckCentre g (2 * ε) z → Q ≤ Global.scal g z → ∀ Λ ≥ (1 : ℝ),
          Λ * Global.scal g z ≤ K * Q → ∀ γ : ℝ → M, ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 γ (Icc 0 1) →
            γ 0 = x → γ 1 = z →
            (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
             Manifold.pathELength (𝓡 3) γ 0 1) < ENNReal.ofReal ((A + 1) / √Q) →
            (∀ v ∈ Icc (0 : ℝ) 1, Global.scal g (γ v) ≤ Λ * Global.scal g z) →
            HasBackwardFlowAt g z (Global.scal g z) (τ Λ) (δ * Q / Global.scal g z) (B Λ)) →
        ∀ w, dist x w < A / √Q → Global.scal g w ≤ K * Q := by
  obtain ⟨ε₁, hε₁, hpoint⟩ := exists_conical_point.{u}
  obtain ⟨ε₂, hε₂, r, hr, hmin⟩ := exists_neckCentre_geodesic_minimal.{u}
  refine ⟨min ε₁ (ε₂ / 2), lt_min hε₁ (by positivity), fun ε C A hε hεε hC τ hτ B => ?_⟩
  obtain ⟨d, hd0, hstep⟩ := hpoint ε C hε (hεε.trans (min_le_left _ _)) hC
  obtain ⟨n, hn⟩ := exists_nat_ge (A / d)
  rw [div_le_iff₀ hd0] at hn
  induction n generalizing A with
  | zero =>
    refine ⟨1, le_rfl, 1, one_pos, fun {M} _ _ _ _ _ {g} hd {x Q} hQ hx _ _ _ w hw => ?_⟩
    rw [Nat.cast_zero, zero_mul] at hn
    linarith [dist_nonneg (x := x) (y := w),
      div_nonpos_of_nonpos_of_nonneg hn (Real.sqrt_nonneg Q)]
  | succ n ih =>
    obtain ⟨K', hK', δ', hδ', hprev⟩ :=
      ih (A - d) (by push_cast at hn; linarith)
    obtain ⟨Λ, hΛ⟩ := hstep A
    obtain ⟨Λ', hΛ', hcone⟩ := hΛ K'
    obtain ⟨ηb, hηb, hblow⟩ :=
      exists_not_conical.{u} (τ Λ') Λ (min r 1) (B Λ') (hτ Λ') (lt_min hr one_pos)
    obtain ⟨K₀, hK₀, δ₀, hδ₀, hcone⟩ := hcone ηb hηb
    refine ⟨max K₀ K', hK₀.trans (le_max_left _ _), min (min δ₀ δ') ηb,
      lt_min (lt_min hδ₀ hδ') hηb,
      fun {M} _ _ _ _ _ {g} hd {x Q} hQ hx hsec hcn hflow w hw => ?_⟩
    have hq : (0 : ℝ) ≤ √Q := Real.sqrt_nonneg Q
    have hKQ : ∀ {K₁ : ℝ}, K₁ ≤ max K₀ K' → ∀ {R : ℝ}, R ≤ K₁ * Q → R ≤ max K₀ K' * Q :=
      fun h _ hR => hR.trans (mul_le_mul_of_nonneg_right h hQ.le)
    have hδ₁ : ∀ {δ₁ : ℝ}, min (min δ₀ δ') ηb ≤ δ₁ →
        -(δ₁ * Q) ≤ -(min (min δ₀ δ') ηb * Q) :=
      fun h => neg_le_neg (mul_le_mul_of_nonneg_right h hQ.le)
    have hr1 : (A - d + 1) / √Q ≤ (A + 1) / √Q := by gcongr; linarith
    by_contra hlt
    have hlow : ∀ z, dist x z < (A - d) / √Q → Global.scal g z ≤ K' * Q :=
      hprev hd hQ hx
        (fun e he y hy hy' hR u v huv => (hδ₁ ((min_le_left _ _).trans (min_le_right _ _))).trans
          (hsec e he y hy (hy'.trans_le hr1) (hKQ (le_max_right _ _) hR) u v huv))
        (fun z hz hzQ hR => hcn z (hz.trans_le hr1) hzQ (hKQ (le_max_right _ _) hR))
        (fun z hz hzQ L hL hLR γ hγ h0 h1 hlen hR =>
          (hflow z hz hzQ L hL (hKQ (le_max_right _ _) hLR) γ hγ h0 h1
            (hlen.trans_le (ENNReal.ofReal_le_ofReal hr1)) hR).mono (hQ.le.trans hzQ)
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
              ((min_le_left _ _).trans (min_le_right _ _)) hQ.le) (hQ.le.trans hzQ)))
    obtain ⟨z, p, hzn, hzQ, hzK, ⟨γ, hγ, h0, h1, hlen, hγR⟩, hzp, hlaw⟩ :=
      hcone hd hQ hx hlow
        (fun e he y hy hy' hR u v huv => (hδ₁ ((min_le_left _ _).trans (min_le_left _ _))).trans
          (hsec e he y hy hy' (hKQ (le_max_left _ _) hR) u v huv))
        (fun z hz hzQ hR => hcn z hz hzQ (hKQ (le_max_left _ _) hR)) hw
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ.le) (not_le.1 hlt))
    have hP : 0 < Global.scal g z := hQ.trans_le hzQ
    have hη : min (min δ₀ δ') ηb * Q / Global.scal g z ≤ ηb := by
      rw [div_le_iff₀ hP]
      exact mul_le_mul (min_le_right _ _) hzQ hQ.le hηb.le
    have hsub : Metric.ball z (min r 1 / √(Global.scal g z)) ⊆
        Metric.ball z (1 / √(Global.scal g z)) :=
      Metric.ball_subset_ball (div_le_div_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))
    exact hblow hd hP rfl hzp
      ((hflow z hzn hzQ Λ' hΛ' (hKQ (le_max_left _ _) hzK) γ hγ h0 h1 hlen hγR).mono hP.le hη)
      (fun χ U hU hχ hinj hmaps => hmin hd (by linarith [hεε.trans (min_le_right _ _)]) hzn χ U hU
        hχ hinj (hmaps.mono_right (Metric.ball_subset_ball
          (div_le_div_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)))))
      fun x₁ hx₁ w₁ hw₁ b hb => hlaw x₁ (hsub hx₁) w₁ (hsub hw₁) b (hsub hb)

end Riemannian.Surgery
