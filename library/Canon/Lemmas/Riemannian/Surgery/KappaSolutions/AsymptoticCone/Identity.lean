/-
The law of cosines of the asymptotic cone, at large scales of the space itself.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.AsymptoticCone.Rays

/-!
# The blow-downs are metric cones

In a non-negatively curved proper space the squared distance from a base point is, at a large
scale `r` and up to `ε r²`, along each segment exactly as concave as in the plane: one inequality
is the comparison, the other is the comparison seen from a point twice as far out on a ray through
the point in question (`LocalModels.IsNonnegCurved.exists_forall_abs_sq_dist_sub_le`).
-/

open Filter Metric Set
open scoped Topology

namespace LocalModels

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- **The cone identity at large scales.** Along a segment within `R r` of `o` the squared
distance from `o` differs from its planar interpolation by at most `ε r²`, for `r` large. -/
theorem IsNonnegCurved.exists_forall_abs_sq_dist_sub_le (hX : IsNonnegCurved X) (o : X) {ε : ℝ}
    (hε : 0 < ε) (R : ℝ) :
    ∃ Λ, 0 < Λ ∧ ∀ r ≥ Λ, ∀ a b : X, ∀ γ : ℝ → X, IsSeg γ a b → dist o a ≤ R * r →
      dist o b ≤ R * r → ∀ t ∈ Icc (0 : ℝ) 1, |dist o (γ t) ^ 2 - ((1 - t) * dist o a ^ 2 +
        t * dist o b ^ 2 - t * (1 - t) * dist a b ^ 2)| ≤ ε * r ^ 2 := by
  by_cases hunb : ∀ D : ℝ, ∃ x, D < dist o x
  swap
  · -- a bounded space: both sides are bounded
    push Not at hunb
    obtain ⟨D, hD⟩ := hunb
    refine ⟨√(2 * D ^ 2 / ε) + 1, by positivity, fun r hr a b γ hγ _ _ t ht => ?_⟩
    have hD0 : 0 ≤ D := dist_nonneg.trans (hD a)
    have hr2 : 2 * D ^ 2 ≤ ε * r ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (le_of_add_le_of_nonneg_left hr zero_le_one) 2
      rw [Real.sq_sqrt (by positivity), div_le_iff₀ hε] at h
      linarith
    have hℓ : dist a b ≤ 2 * D := by linarith [dist_triangle_left a b o, hD a, hD b]
    have h1 := pow_le_pow_left₀ dist_nonneg (hD (γ t)) 2
    have h2 := mul_nonneg (sub_nonneg.2 ht.2) (sq_nonneg (dist o a))
    have h3 := mul_nonneg ht.1 (sq_nonneg (dist o b))
    have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hℓ 2)
      (mul_nonneg ht.1 (sub_nonneg.2 ht.2))
    have h5 := mul_nonneg (sq_nonneg D) (sq_nonneg (2 * t - 1))
    have h6 := hX.comparison hγ o t ht
    rw [abs_le]
    constructor <;> linarith [sq_nonneg D]
  set Q := max R 1
  have hQ : 1 ≤ Q := le_max_right _ _
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  set η := min 1 (ε / (74 * Q))
  have hη : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨Λ₁, hΛ₁, hray⟩ := hX.exists_forall_ray_near_scale o hunb hη (3 * Q)
  obtain ⟨Λ₂, hΛ₂, hstab⟩ := hX.exists_forall_sq_dist_rays_le o
    (show 0 < ε / 4 by positivity) (3 * Q)
  refine ⟨max Λ₁ Λ₂, lt_of_lt_of_le hΛ₁ (le_max_left _ _), fun r hr a b γ hγ ha hb t ht => ?_⟩
  have hr₁ : Λ₁ ≤ r := (le_max_left _ _).trans hr
  have hr₂ : Λ₂ ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 < r := hΛ₁.trans_le hr₁
  replace ha := ha.trans (mul_le_mul_of_nonneg_right (le_max_left R 1) hr0.le)
  replace hb := hb.trans (mul_le_mul_of_nonneg_right (le_max_left R 1) hr0.le)
  rw [show max R 1 = Q from rfl] at ha hb
  have hℓ : dist a b ≤ 2 * (Q * r) := by linarith [dist_triangle_left a b o]
  have hM : dist o (γ t) ≤ 3 * Q * r := by
    have := dist_triangle o a (γ t)
    rw [hγ.dist_left ht] at this
    linarith [mul_le_mul_of_nonneg_right ht.2 (dist_nonneg (x := a) (y := b))]
  obtain ⟨σ, hσ, hσm⟩ := hray r hr₁ (γ t) hM
  set M := dist o (γ t)
  have hM0 : 0 ≤ M := dist_nonneg
  set p := σ (2 * M)
  -- the distance from `p` of an end of the segment
  have hend : ∀ z : X, ∀ u : ℝ, dist o z ≤ Q * r → 0 ≤ u → u ≤ 2 * (Q * r) → u ≤ dist (γ t) z →
      2 * u ^ 2 + 2 * M ^ 2 - dist o z ^ 2 - (30 * (Q * η) + ε / 2) * r ^ 2 ≤ dist p z ^ 2 := by
    intro z u hz hu0 huQ hu
    obtain ⟨α, hα, hαz⟩ := hray r hr₁ z (by linarith [mul_nonneg hQ0.le hr0.le])
    set A := dist o z
    have hA0 : 0 ≤ A := dist_nonneg
    have hdbl : 2 * dist (σ M) (α A) ^ 2 + 2 * M ^ 2 - A ^ 2 - ε / 2 * r ^ 2 ≤
        dist p (α A) ^ 2 := by
      have h := hstab r hr₂ σ α hσ hα M A (2 * M) A hM0 hM hA0
        (by linarith [mul_nonneg hQ0.le hr0.le]) (by linarith) le_rfl
      have hεr : 0 ≤ ε * r ^ 2 := by positivity
      rcases hM0.eq_or_lt with hM1 | hM1
      · simp only [p, ← hM1, mul_zero, hσ.1, hα.dist_origin hA0]
        linarith
      rcases hA0.eq_or_lt with hA1 | hA1
      · simp only [p, ← hA1, hα.1, dist_comm _ o, hσ.dist_origin hM0,
          hσ.dist_origin (show 0 ≤ 2 * M by linarith)]
        linarith
      refine le_of_mul_le_mul_left ?_ (mul_pos hM1 hA1)
      linarith
    have hp : dist p (α A) ≤ 7 * (Q * r) := by
      have := dist_triangle_left p (α A) o
      rw [hσ.dist_origin (by linarith), hα.dist_origin hA0] at this
      linarith
    have h1 : dist p (α A) ^ 2 - 14 * (Q * η) * r ^ 2 ≤ dist p z ^ 2 := by
      have h' : dist p (α A) ≤ dist p z + η * r := by linarith [dist_triangle p z (α A)]
      rcases le_total (dist p z) (dist p (α A)) with h | h
      · have := mul_le_mul (show dist p (α A) - dist p z ≤ η * r by linarith)
          (show dist p (α A) + dist p z ≤ 14 * (Q * r) by linarith) (by positivity) (by positivity)
        linarith
      · linarith [pow_le_pow_left₀ dist_nonneg h 2,
          show 0 ≤ 14 * (Q * η) * r ^ 2 by positivity]
    have h2 : u ^ 2 - 8 * (Q * η) * r ^ 2 ≤ dist (σ M) (α A) ^ 2 := by
      have h' : u ≤ dist (σ M) (α A) + 2 * (η * r) := by
        linarith [dist_triangle4 (γ t) (σ M) (α A) z, dist_comm z (α A)]
      rcases le_total (dist (σ M) (α A)) u with h | h
      · have := mul_le_mul (show u - dist (σ M) (α A) ≤ 2 * (η * r) by linarith)
          (show u + dist (σ M) (α A) ≤ 4 * (Q * r) by linarith) (by positivity) (by positivity)
        linarith
      · linarith [pow_le_pow_left₀ hu0 h 2, show 0 ≤ 8 * (Q * η) * r ^ 2 by positivity]
    linarith
  have hA := hend a (t * dist a b) ha (mul_nonneg ht.1 dist_nonneg)
    ((mul_le_of_le_one_left dist_nonneg ht.2).trans hℓ) (by rw [dist_comm (γ t) a, hγ.dist_left ht])
  have hB := hend b ((1 - t) * dist a b) hb (mul_nonneg (sub_nonneg.2 ht.2) dist_nonneg)
    ((mul_le_of_le_one_left dist_nonneg (by linarith [ht.1])).trans hℓ) (hγ.dist_right ht).ge
  have hm : dist p (γ t) ^ 2 ≤ M ^ 2 + 7 * (Q * η) * r ^ 2 := by
    have h' : dist p (γ t) ≤ M + η * r := by
      have h := dist_triangle p (σ M) (γ t)
      rw [hσ.2 _ (show 0 ≤ 2 * M by linarith) _ hM0, show 2 * M - M = M by ring,
        abs_of_nonneg hM0] at h
      linarith [dist_comm (σ M) (γ t)]
    have h2 : η * r ≤ Q * r :=
      mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hQ) hr0.le
    linarith [pow_le_pow_left₀ dist_nonneg h' 2,
      mul_le_mul_of_nonneg_left (show 2 * M + η * r ≤ 7 * (Q * r) by linarith)
        (mul_nonneg hη.le hr0.le)]
  have hηε : 74 * (Q * η) ≤ ε := by
    calc 74 * (Q * η) = η * (74 * Q) := by ring
      _ ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h1 := mul_le_mul_of_nonneg_left hA (sub_nonneg.2 ht.2)
  have h2 := mul_le_mul_of_nonneg_left hB ht.1
  have h3 := hX.comparison hγ p t ht
  have h4 := hX.comparison hγ o t ht
  have h5 := mul_le_mul_of_nonneg_right hηε (sq_nonneg r)
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ ε * r ^ 2 by positivity]

end LocalModels
