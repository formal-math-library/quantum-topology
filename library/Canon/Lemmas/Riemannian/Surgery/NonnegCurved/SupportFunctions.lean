/-
Non-negative curvature in the comparison sense from quadratic support functions.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-!
# The comparison from support functions

A continuous function that has at each interior point of an interval an upper support
`φ t + a (s - t) + (c + ε) (s - t)²` for every `ε > 0` becomes concave after subtracting `c t²`
(`LocalModels.le_of_upperSupport`).  Applied to squared distances along segments this is the
passage from a bound on the second variation of energy to Toponogov's comparison in the large
(`LocalModels.isNonnegCurved_of_upperSupport`).
-/

open Filter Metric Set
open scoped Topology

namespace LocalModels

/-- A continuous function with quadratic upper supports of coefficient `c + ε` at every interior
point lies above the parabola of coefficient `c` through its end values. -/
theorem le_of_upperSupport {φ : ℝ → ℝ} {c : ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ε > 0, ∃ a : ℝ,
      ∀ᶠ s in 𝓝 t, φ s ≤ φ t + a * (s - t) + (c + ε) * (s - t) ^ 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * φ 0 + t * φ 1 - c * (t * (1 - t)) ≤ φ t := by
  by_contra hlt
  set g : ℝ → ℝ := fun s => φ s - ((1 - s) * φ 0 + s * φ 1 - c * (s * (1 - s))) with hg
  have hneg : g t < 0 := by rw [hg]; linarith [not_le.1 hlt]
  -- a small concave perturbation keeps the minimum negative, hence interior
  set δ := -g t with hδ
  have hδ0 : 0 < δ := neg_pos.2 hneg
  set k : ℝ → ℝ := fun s => g s + δ * (s * (1 - s)) with hk
  have hk0 : k 0 = 0 := by simp [hk, hg]
  have hk1 : k 1 = 0 := by simp [hk, hg]
  have hkt : k t < 0 := by
    have : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have : δ * (t * (1 - t)) ≤ δ * (1 / 4) := mul_le_mul_of_nonneg_left this hδ0.le
    rw [hk]
    dsimp only
    linarith
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t, ht⟩
    (show ContinuousOn k (Icc 0 1) from (hφ.sub (by fun_prop)).add (by fun_prop))
  have hm' : m ∈ Ioo (0 : ℝ) 1 := by
    have : k m < 0 := lt_of_le_of_lt (hmin ht) hkt
    refine ⟨lt_of_le_of_ne hm.1 ?_, lt_of_le_of_ne hm.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  obtain ⟨a, ha⟩ := h m hm' (δ / 2) (half_pos hδ0)
  -- the linear part of the support of `k` at `m`, read on both sides of `m`
  set a' := a + φ 0 - φ 1 + c * (1 - 2 * m) + δ * (1 - 2 * m) with ha'
  have key : ∀ᶠ s in 𝓝 m, 0 ≤ a' * (s - m) - δ / 2 * (s - m) ^ 2 := by
    filter_upwards [ha, Icc_mem_nhds hm'.1 hm'.2] with s hs hsI
    have h1 : k m ≤ k s := hmin hsI
    simp only [hk, hg] at h1
    rw [ha']
    linear_combination h1 + hs
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 key
  have h2 := hball (y := m + r / 2) (by rw [Real.dist_eq, abs_of_pos] <;> linarith)
  have h3 := hball (y := m - r / 2) (by rw [Real.dist_eq, abs_of_neg] <;> linarith)
  nlinarith [mul_pos hδ0 (mul_pos hr hr)]

variable {X : Type*} [MetricSpace X]

/-- A segment is continuous on `[0,1]`. -/
theorem IsSeg.continuousOn {γ : ℝ → X} {x y : X} (h : IsSeg γ x y) :
    ContinuousOn γ (Icc 0 1) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨dist x y, dist_nonneg⟩) fun s hs t ht => ?_)
    |>.continuousOn
  rw [h.2.2 s hs t ht, Real.dist_eq]
  exact le_of_eq (mul_comm _ _)

/-- **Toponogov's comparison in the large.** A geodesic space in which the squared distance from
every point has, along each segment, upper supports of second derivative at most twice the
squared length is non-negatively curved in the comparison sense. -/
theorem isNonnegCurved_of_upperSupport (hseg : ∀ x y : X, ∃ γ, IsSeg γ x y)
    (h : ∀ (γ : ℝ → X) (x y : X), IsSeg γ x y → ∀ p, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ε > 0, ∃ a : ℝ,
      ∀ᶠ s in 𝓝 t, dist p (γ s) ^ 2 ≤
        dist p (γ t) ^ 2 + a * (s - t) + (dist x y ^ 2 + ε) * (s - t) ^ 2) :
    IsNonnegCurved X where
  exists_seg := hseg
  comparison {γ x y} hγ p t ht := by
    have := le_of_upperSupport (φ := fun s => dist p (γ s) ^ 2)
      ((continuous_dist.comp_continuousOn (continuousOn_const.prodMk hγ.continuousOn)).pow 2) (h γ x y hγ p) ht
    simp only [hγ.1, hγ.2.1] at this
    linarith

end LocalModels
