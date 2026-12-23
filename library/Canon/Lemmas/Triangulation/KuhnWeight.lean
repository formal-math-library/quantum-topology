/-
Vertex weights on a Kuhn complex that cut out a compact region with a collar.
-/
import Canon.Lemmas.Triangulation.Kuhn
import Canon.Lemmas.Analysis.MonotoneOnCover
import Canon.Lemmas.Analysis.UniformStrictDeriv
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Order.Interval.Set.Infinite

/-!
# Weights on a Kuhn complex for a region with a collar

Let `X` be a compact region of `ℝⁿ` with a collar `c : B × [-1, 1] → ℝⁿ`, the region being the
side `s ≥ 0`, and let the collar coordinate be a function `h` of class `C¹` on the open collar.
For a fine Kuhn triangulation of a box around `X`, give a vertex the weight `h - t₀` if it lies
in the collar and `±1` according to whether it lies in `X` otherwise, where `t₀` is a small
number that is not a vertex value of `h`.  The piecewise-linear function `F` with these vertex
values is positive on `X` and negative off `X` away from the middle of the collar, and on each
collar line it increases strictly, because it is `C¹`-close to `h - t₀` there.

## Main results

* `Kuhn.sum_mul_pos_of_mem_closedFace`: a convex combination of positive weights is positive.
* `Kuhn.half_le_sum_mul_sub`: on one simplex, the interpolant of a function that is close to a
  linear functional grows at least half as fast as the function.
* `Kuhn.isCompact_image_prod_Icc`, `Kuhn.isOpen_image_prod_Ioo`: closed parts of a collar are
  compact, open parts are open.
* `Kuhn.exists_weight`: the existence of the mesh and of the weights, with these properties.
-/

open Set Metric AbstractSimplicialComplex

namespace Kuhn

/-- A combination of weights with non-negative coefficients of sum one is positive if the
weights are positive on a set that carries the coefficients. -/
theorem sum_mul_pos_of_mem_closedFace {κ : Type*} [Fintype κ] {D : Finset κ} {y : κ → ℝ}
    (hy : y ∈ closedFace D) {w : κ → ℝ} (hw : ∀ v ∈ D, 0 < w v) : 0 < ∑ v, y v * w v := by
  obtain ⟨⟨hy0, hy1⟩, hyD⟩ := hy
  have hterm : ∀ v ∈ Finset.univ, 0 ≤ y v * w v := by
    intro v _
    by_cases hv : v ∈ D
    · exact mul_nonneg (hy0 v) (hw v hv).le
    · rw [hyD v hv, zero_mul]
  obtain ⟨v, -, hv⟩ : ∃ v ∈ Finset.univ, y v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero hcon] at hy1
    exact zero_ne_one hy1
  have hvD : v ∈ D := by
    by_contra hvD
    exact hv (hyD v hvD)
  exact Finset.sum_pos' hterm
    ⟨v, Finset.mem_univ v, mul_pos (lt_of_le_of_ne (hy0 v) (Ne.symm hv)) (hw v hvD)⟩

/-- On one simplex of the Kuhn complex, let the weights of the vertices be the values of `h`
up to a constant, and let `h` differ from a linear functional by a function with Lipschitz
constant `ε` near the simplex.  If `h` grows by `σ` between two points of the simplex whose
distance is at most `Lc * σ`, and `ε * (4 * n + 5) * Lc ≤ 1 / 2`, then the weighted sum of the
barycentric coordinates grows by at least `σ / 2`. -/
theorem half_le_sum_mul_sub {n N : ℕ} {a δ : ℝ} (hδ : 0 < δ) {h : (Fin n → ℝ) → ℝ}
    {wt : (Fin n → Fin (N + 1)) → ℝ} {t₀ ε η Lc σ : ℝ} (hε : 0 ≤ ε)
    (hεL : ε * (4 * (n : ℝ) + 5) * Lc ≤ 1 / 2) (hη : 2 * δ ≤ η)
    {D : Finset (Fin n → Fin (N + 1))} (hD : D ∈ (complex n N).faces)
    {x y : (Fin n → Fin (N + 1)) → ℝ} (hx : x ∈ closedFace D) (hy : y ∈ closedFace D)
    (hwt : ∀ v ∈ D, wt v = h (pos n N a δ v) - t₀) {A : (Fin n → ℝ) →L[ℝ] ℝ}
    (hA : ∀ u ∈ closedBall (toBox n N a δ x) η, ∀ u' ∈ closedBall (toBox n N a δ x) η,
      |h u - h u' - A (u - u')| ≤ ε * ‖u - u'‖)
    (hσ : 0 ≤ σ) (hh : h (toBox n N a δ y) - h (toBox n N a δ x) = σ)
    (hL : ‖toBox n N a δ y - toBox n N a δ x‖ ≤ Lc * σ) :
    σ / 2 ≤ ∑ v, y v * wt v - ∑ v, x v * wt v := by
  obtain ⟨v₀, hv₀⟩ : D.Nonempty := hD.1
  have hvx : ∀ v ∈ D, ‖toBox n N a δ x - pos n N a δ v‖ ≤ δ := fun v hv =>
    norm_toBox_sub_pos_le a hδ.le hD hx hv
  have hvy : ∀ v ∈ D, ‖toBox n N a δ y - pos n N a δ v‖ ≤ δ := fun v hv =>
    norm_toBox_sub_pos_le a hδ.le hD hy hv
  have hsupp : ∀ v, (y v ≠ 0 ∨ x v ≠ 0) → v ∈ D := by
    intro v hv
    by_contra hvD
    rcases hv with hv | hv
    · exact hv (hy.2 v hvD)
    · exact hv (hx.2 v hvD)
  -- the constant cancels in the difference of the weighted sums
  have h1 : ∑ v, y v * wt v - ∑ v, x v * wt v = ∑ v, (y v - x v) * h (pos n N a δ v) := by
    have h2 : ∀ v, y v * wt v - x v * wt v =
        (y v - x v) * h (pos n N a δ v) - t₀ * (y v - x v) := by
      intro v
      by_cases hv : v ∈ D
      · rw [hwt v hv]
        ring
      · rw [hy.2 v hv, hx.2 v hv]
        ring
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun v _ => h2 v, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, hy.1.2, hx.1.2]
    ring
  -- the interpolation estimate on the ball around the first point
  have h3 := abs_sum_sub_mul_sub_le (h := h) (A := A) (ε := ε) (D := 2 * δ)
    (S := closedBall (toBox n N a δ x) η) (pos n N a δ) (x := y) (y := x) hA hy.1 hx.1
    (fun v hv => by
      rw [mem_closedBall, dist_comm, dist_eq_norm]
      exact (hvx v (hsupp v hv)).trans (by linarith))
    (fun v w hv hw => by
      have e1 := hvx v (hsupp v hv)
      have e2 := hvx w (hsupp w hw)
      calc ‖pos n N a δ v - pos n N a δ w‖
          = ‖(toBox n N a δ x - pos n N a δ w) - (toBox n N a δ x - pos n N a δ v)‖ := by
            congr 1
            abel
        _ ≤ ‖toBox n N a δ x - pos n N a δ w‖ + ‖toBox n N a δ x - pos n N a δ v‖ :=
            norm_sub_le _ _
        _ ≤ 2 * δ := by linarith)
    (by
      change toBox n N a δ y ∈ closedBall (toBox n N a δ x) η
      rw [mem_closedBall, dist_eq_norm]
      have e1 := hvx v₀ hv₀
      have e2 := hvy v₀ hv₀
      calc ‖toBox n N a δ y - toBox n N a δ x‖
          = ‖(toBox n N a δ y - pos n N a δ v₀) - (toBox n N a δ x - pos n N a δ v₀)‖ := by
            congr 1
            abel
        _ ≤ ‖toBox n N a δ y - pos n N a δ v₀‖ + ‖toBox n N a δ x - pos n N a δ v₀‖ :=
            norm_sub_le _ _
        _ ≤ η := by linarith)
    (by
      change toBox n N a δ x ∈ closedBall (toBox n N a δ x) η
      exact mem_closedBall_self (by linarith))
    hε
  change |(∑ v, (y v - x v) * h (pos n N a δ v)) -
    (h (toBox n N a δ y) - h (toBox n N a δ x))| ≤
      ε * (2 * δ) * ∑ v, |y v - x v| + ε * ‖toBox n N a δ y - toBox n N a δ x‖ at h3
  have h4 := sum_abs_sub_le a hδ hD hy hx
  rw [hh] at h3
  rw [h1]
  have hΔ : 0 ≤ ‖toBox n N a δ y - toBox n N a δ x‖ := norm_nonneg _
  have e1 : ε * (2 * δ) * ∑ v, |y v - x v| ≤
      ε * (4 * ((n : ℝ) + 1) * ‖toBox n N a δ y - toBox n N a δ x‖) := by
    have := mul_le_mul_of_nonneg_left h4 hε
    linarith
  have e2 : ε * (4 * (n : ℝ) + 5) * ‖toBox n N a δ y - toBox n N a δ x‖ ≤
      ε * (4 * (n : ℝ) + 5) * (Lc * σ) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  have e3 : ε * (4 * (n : ℝ) + 5) * Lc * σ ≤ 1 / 2 * σ := mul_le_mul_of_nonneg_right hεL hσ
  have e4 := (abs_le.1 h3).1
  linarith

/-- The image under a map that is continuous on `B × [-1, 1]`, for a compact space `B`, of a
closed part `B × [α, β]` is compact. -/
theorem isCompact_image_prod_Icc {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [CompactSpace B] {c : B × ℝ → E} (hc : ContinuousOn c (univ ×ˢ Icc (-1) 1)) {α β : ℝ}
    (hα : -1 ≤ α) (hβ : β ≤ 1) : IsCompact (c '' (univ ×ˢ Icc α β)) :=
  (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (hc.mono (prod_mono Subset.rfl (Icc_subset_Icc hα hβ)))

/-- For an embedding of `B × [-1, 1]`, with `B` compact, in a Hausdorff space such that the
image of `B × (-1, 1)` is open, the image of each `B × (α, β)` is open. -/
theorem isOpen_image_prod_Ioo {E B : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace B] [CompactSpace B] {c : B × ℝ → E}
    (hc : ContinuousOn c (univ ×ˢ Icc (-1) 1)) (hinj : InjOn c (univ ×ˢ Icc (-1) 1))
    (hU : IsOpen (c '' (univ ×ˢ Ioo (-1) 1))) {α β : ℝ} (hα : α ∈ Icc (-1 : ℝ) 1)
    (hβ : β ∈ Icc (-1 : ℝ) 1) : IsOpen (c '' (univ ×ˢ Ioo α β)) := by
  have h : c '' (univ ×ˢ Ioo α β) = c '' (univ ×ˢ Ioo (-1) 1) \
      (c '' (univ ×ˢ Icc (-1) α) ∪ c '' (univ ×ˢ Icc β 1)) := by
    ext p
    constructor
    · rintro ⟨⟨b, s⟩, ⟨-, hs⟩, rfl⟩
      have hs1 : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1, hα.1], by linarith [hs.2, hβ.2]⟩
      refine ⟨⟨(b, s), ⟨mem_univ _, by linarith [hs.1, hα.1], by linarith [hs.2, hβ.2]⟩, rfl⟩, ?_⟩
      rintro (⟨⟨b', s'⟩, ⟨-, hs'⟩, he⟩ | ⟨⟨b', s'⟩, ⟨-, hs'⟩, he⟩)
      · have h1 := hinj ⟨mem_univ _, hs'.1, by linarith [hs'.2, hα.2]⟩ ⟨mem_univ _, hs1⟩ he
        have h2 : s' = s := congrArg Prod.snd h1
        linarith [hs'.2, hs.1]
      · have h1 := hinj ⟨mem_univ _, by linarith [hs'.1, hβ.1], hs'.2⟩ ⟨mem_univ _, hs1⟩ he
        have h2 : s' = s := congrArg Prod.snd h1
        linarith [hs'.1, hs.2]
    · rintro ⟨⟨⟨b, s⟩, ⟨-, hs⟩, rfl⟩, hn⟩
      refine ⟨(b, s), ⟨mem_univ _, ?_, ?_⟩, rfl⟩
      · by_contra hsα
        exact hn (Or.inl ⟨(b, s), ⟨mem_univ _, hs.1.le, not_lt.1 hsα⟩, rfl⟩)
      · by_contra hsβ
        exact hn (Or.inr ⟨(b, s), ⟨mem_univ _, not_lt.1 hsβ, hs.2.le⟩, rfl⟩)
  rw [h]
  exact hU.sdiff ((isCompact_image_prod_Icc hc le_rfl hα.2).isClosed.union
    (isCompact_image_prod_Icc hc hβ.1 le_rfl).isClosed)

/-- For a compact region with a collar there are a Kuhn complex of a box containing the region
and non-zero weights on its vertices such that, off the middle part of the collar, the weighted
sum of the barycentric coordinates is non-negative exactly on the region, and along the collar
it is a continuous function `G` that increases strictly from negative to positive values. -/
theorem exists_weight {n : ℕ} {B : Type*} [TopologicalSpace B] [CompactSpace B]
    {X : Set (Fin n → ℝ)} (hX : IsCompact X) {c : B × ℝ → Fin n → ℝ} {h : (Fin n → ℝ) → ℝ}
    {L : ℝ} (hc : ContinuousOn c (Set.univ ×ˢ Set.Icc (-1) 1))
    (hinj : Set.InjOn c (Set.univ ×ˢ Set.Icc (-1) 1))
    (hU : IsOpen (c '' (Set.univ ×ˢ Set.Ioo (-1) 1)))
    (hXU : IsOpen (X ∪ c '' (Set.univ ×ˢ Set.Ioo (-1) 1)))
    (hcX : ∀ b, ∀ s ∈ Set.Icc (-1 : ℝ) 1, c (b, s) ∈ X ↔ 0 ≤ s)
    (hh : ContDiffOn ℝ 1 h (c '' (Set.univ ×ˢ Set.Ioo (-1) 1)))
    (hhc : ∀ b, ∀ s ∈ Set.Ioo (-1 : ℝ) 1, h (c (b, s)) = s)
    (hL : ∀ b, ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ s' ∈ Set.Icc (-1 : ℝ) 1,
      ‖c (b, s) - c (b, s')‖ ≤ L * |s - s'|) :
    ∃ (N : ℕ) (a δ : ℝ) (wt : (Fin n → Fin (N + 1)) → ℝ) (G : B × ℝ → ℝ),
      0 < δ ∧ (∀ v, wt v ≠ 0) ∧
      X ∪ c '' (Set.univ ×ˢ Set.Icc (-1 / 2) (1 / 2)) ⊆
        Set.Icc (fun _ => a) (fun _ => a + δ * (N : ℝ)) ∧
      (∀ y ∈ (Kuhn.complex n N).stdRealization,
        Kuhn.toBox n N a δ y ∉ c '' (Set.univ ×ˢ Set.Icc (-1 / 2) (1 / 2)) →
          (0 ≤ ∑ v, y v * wt v ↔ Kuhn.toBox n N a δ y ∈ X)) ∧
      ContinuousOn G (Set.univ ×ˢ Set.Icc (-1 / 2) (1 / 2)) ∧
      (∀ b, StrictMonoOn (fun s => G (b, s)) (Set.Icc (-1 / 2) (1 / 2))) ∧
      (∀ b, G (b, -1 / 2) < 0) ∧ (∀ b, 0 < G (b, 1 / 2)) ∧
      ∀ y ∈ (Kuhn.complex n N).stdRealization, ∀ b, ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        Kuhn.toBox n N a δ y = c (b, s) → G (b, s) = ∑ v, y v * wt v := by
  classical
  -- the parts of the collar
  have hO₁ : IsOpen (c '' (univ ×ˢ Ioo (-3 / 4 : ℝ) (3 / 4))) :=
    isOpen_image_prod_Ioo hc hinj hU ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hO₂ : IsOpen (c '' (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2))) :=
    isOpen_image_prod_Ioo hc hinj hU ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hZ₁ : IsCompact (c '' (univ ×ˢ Icc (-1 / 2 : ℝ) (1 / 2))) :=
    isCompact_image_prod_Icc hc (by norm_num) (by norm_num)
  have hZ₁O₁ : c '' (univ ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)) ⊆ c '' (univ ×ˢ Ioo (-3 / 4 : ℝ) (3 / 4)) :=
    image_mono (prod_mono Subset.rfl fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hO₁U : c '' (univ ×ˢ Ioo (-3 / 4 : ℝ) (3 / 4)) ⊆ c '' (univ ×ˢ Ioo (-1 : ℝ) 1) :=
    image_mono (prod_mono Subset.rfl fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hO₂Z₁ : c '' (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) ⊆ c '' (univ ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)) :=
    image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self)
  -- a box around the region and the collar
  obtain ⟨R, hR0, hR⟩ := ((hX.union (isCompact_image_prod_Icc hc le_rfl le_rfl)).isBounded
    ).subset_closedBall_lt 0 0
  have hBall : closedBall (0 : Fin n → ℝ) R ⊆ Icc (fun _ => -R) (fun _ => R) := by
    intro x hx
    rw [mem_closedBall, dist_zero_right] at hx
    have hxi : ∀ i, |x i| ≤ R := fun i => (norm_le_pi_norm x i).trans hx
    exact ⟨fun i => (abs_le.1 (hxi i)).1, fun i => (abs_le.1 (hxi i)).2⟩
  have hXBox : X ∪ c '' (univ ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)) ⊆
      Icc (fun _ : Fin n => -R) (fun _ => R) := by
    refine Subset.trans ?_ (hR.trans hBall)
    exact union_subset_union_right _ (image_mono (prod_mono Subset.rfl
      (Icc_subset_Icc (by norm_num) (by norm_num))))
  -- the region where all weights will be positive
  have hK₁ : IsCompact (X \ c '' (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2))) := hX.diff hO₂
  have hW₁ : IsOpen ((X ∪ c '' (univ ×ˢ Ioo (-1 : ℝ) 1)) \ c '' (univ ×ˢ Icc (-1 : ℝ) (1 / 4))) :=
    hXU.sdiff (isCompact_image_prod_Icc hc le_rfl (by norm_num)).isClosed
  have hK₁W₁ : X \ c '' (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) ⊆
      (X ∪ c '' (univ ×ˢ Ioo (-1 : ℝ) 1)) \ c '' (univ ×ˢ Icc (-1 : ℝ) (1 / 4)) := by
    rintro x ⟨hxX, hxO⟩
    refine ⟨Or.inl hxX, ?_⟩
    rintro ⟨⟨b, s⟩, ⟨-, hs⟩, rfl⟩
    have hs0 : 0 ≤ s := (hcX b s ⟨hs.1, by linarith [hs.2]⟩).1 hxX
    exact hxO ⟨(b, s), ⟨mem_univ _, by linarith, by linarith [hs.2]⟩, rfl⟩
  -- the region where all weights will be negative
  have hXO₂ : X ∪ c '' (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) =
      (X ∪ c '' (univ ×ˢ Ioo (-1 : ℝ) 1)) \ c '' (univ ×ˢ Icc (-1 : ℝ) (-1 / 2)) := by
    ext x
    constructor
    · rintro (hxX | ⟨⟨b, s⟩, ⟨-, hs⟩, rfl⟩)
      · refine ⟨Or.inl hxX, ?_⟩
        rintro ⟨⟨b, s⟩, ⟨-, hs⟩, rfl⟩
        have hs0 : 0 ≤ s := (hcX b s ⟨hs.1, by linarith [hs.2]⟩).1 hxX
        linarith [hs.2]
      · refine ⟨Or.inr ⟨(b, s), ⟨mem_univ _, by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩, ?_⟩
        rintro ⟨⟨b', s'⟩, ⟨-, hs'⟩, he⟩
        have h1 := hinj ⟨mem_univ _, hs'.1, by linarith [hs'.2]⟩
          ⟨mem_univ _, by linarith [hs.1], by linarith [hs.2]⟩ he
        have h2 : s' = s := congrArg Prod.snd h1
        linarith [hs'.2, hs.1]
    · rintro ⟨hxX | ⟨⟨b, s⟩, ⟨-, hs⟩, rfl⟩, hn⟩
      · exact Or.inl hxX
      · by_cases hs0 : 0 ≤ s
        · exact Or.inl ((hcX b s ⟨hs.1.le, hs.2.le⟩).2 hs0)
        · refine Or.inr ⟨(b, s), ⟨mem_univ _, ?_, by linarith⟩, rfl⟩
          by_contra hs2
          exact hn ⟨(b, s), ⟨mem_univ _, hs.1.le, not_lt.1 hs2⟩, rfl⟩
  have hK₂ : IsCompact (Icc (fun _ : Fin n => -R) (fun _ => R) \
      (X ∪ c '' (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)))) := by
    refine isCompact_Icc.diff ?_
    rw [hXO₂]
    exact hXU.sdiff (isCompact_image_prod_Icc hc le_rfl (by norm_num)).isClosed
  have hW₂ : IsOpen (X ∪ c '' (univ ×ˢ Icc (-1 / 4 : ℝ) (3 / 4)))ᶜ :=
    (hX.union (isCompact_image_prod_Icc hc (by norm_num) (by norm_num))).isClosed.isOpen_compl
  have hK₂W₂ : Icc (fun _ : Fin n => -R) (fun _ => R) \
      (X ∪ c '' (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2))) ⊆
      (X ∪ c '' (univ ×ˢ Icc (-1 / 4 : ℝ) (3 / 4)))ᶜ := by
    rintro z ⟨-, hz⟩ (hzX | ⟨⟨b, s⟩, ⟨-, hs⟩, rfl⟩)
    · exact hz (Or.inl hzX)
    · by_cases hs0 : 0 ≤ s
      · exact hz (Or.inl ((hcX b s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2 hs0))
      · exact hz (Or.inr ⟨(b, s), ⟨mem_univ _, by linarith [hs.1], by linarith⟩, rfl⟩)
  obtain ⟨ρ₁, hρ₁, hρ₁'⟩ := hK₁.exists_cthickening_subset_open hW₁ hK₁W₁
  obtain ⟨ρ₂, hρ₂, hρ₂'⟩ := hK₂.exists_cthickening_subset_open hW₂ hK₂W₂
  obtain ⟨ρ₃, hρ₃, hρ₃'⟩ := hZ₁.exists_cthickening_subset_open hO₁ hZ₁O₁
  -- the approximation of the collar coordinate by linear functionals
  have hnL : 0 < 2 * (4 * (n : ℝ) + 5) * (|L| + 1) := by positivity
  obtain ⟨η, hη, hηA⟩ := exists_forall_closedBall_abs_sub_sub_le hU hh hZ₁
    (hZ₁O₁.trans hO₁U) (one_div_pos.2 hnL)
  -- the mesh
  have hρ : 0 < min (min ρ₁ ρ₂) (min ρ₃ (η / 2)) := by positivity
  obtain ⟨N', hN'⟩ := exists_nat_gt (2 * R / min (min ρ₁ ρ₂) (min ρ₃ (η / 2)))
  have hN0 : (0 : ℝ) < ((N' + 1 : ℕ) : ℝ) := by positivity
  have hδ : 0 < 2 * R / ((N' + 1 : ℕ) : ℝ) := by positivity
  have hδρ : 2 * R / ((N' + 1 : ℕ) : ℝ) ≤ min (min ρ₁ ρ₂) (min ρ₃ (η / 2)) := by
    rw [div_le_iff₀ hN0]
    rw [div_lt_iff₀ hρ] at hN'
    push_cast
    nlinarith
  have hδ₁ : 2 * R / ((N' + 1 : ℕ) : ℝ) ≤ ρ₁ :=
    hδρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₂ : 2 * R / ((N' + 1 : ℕ) : ℝ) ≤ ρ₂ :=
    hδρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ₃ : 2 * R / ((N' + 1 : ℕ) : ℝ) ≤ ρ₃ :=
    hδρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδη : 2 * (2 * R / ((N' + 1 : ℕ) : ℝ)) ≤ η := by
    have := hδρ.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hBoxeq : Icc (fun _ : Fin n => -R)
      (fun _ => -R + 2 * R / ((N' + 1 : ℕ) : ℝ) * ((N' + 1 : ℕ) : ℝ)) =
      Icc (fun _ : Fin n => -R) (fun _ => R) := by
    have : -R + 2 * R / ((N' + 1 : ℕ) : ℝ) * ((N' + 1 : ℕ) : ℝ) = R := by
      field_simp
      ring
    rw [this]
  generalize 2 * R / ((N' + 1 : ℕ) : ℝ) = δ at hδ hδ₁ hδ₂ hδ₃ hδη hBoxeq
  generalize N' + 1 = N at hBoxeq
  -- barycentric coordinates on the box
  obtain ⟨κ, hκc, hκ, hκ'⟩ := exists_coords (n := n) (N := N) (-R) hδ
  have himg := image_toBox (n := n) (N := N) (-R) hδ
  rw [hBoxeq] at hκc hκ himg
  -- the level and the weights
  obtain ⟨t₀, ht₀, ht₀'⟩ := (Ioo_infinite (by norm_num : (-1 / 4 : ℝ) < 1 / 4)).exists_notMem_finset
    (Finset.univ.image fun v : Fin n → Fin (N + 1) => h (pos n N (-R) δ v))
  have ht₀v : ∀ v : Fin n → Fin (N + 1), h (pos n N (-R) δ v) ≠ t₀ := fun v hv =>
    ht₀' (Finset.mem_image.2 ⟨v, Finset.mem_univ v, hv⟩)
  set w₀ : (Fin n → ℝ) → ℝ := fun p =>
    if p ∈ c '' (univ ×ˢ Ioo (-3 / 4 : ℝ) (3 / 4)) then h p - t₀ else if p ∈ X then 1 else -1
    with hw₀
  have hw₁ : ∀ p ∈ (X ∪ c '' (univ ×ˢ Ioo (-1 : ℝ) 1)) \ c '' (univ ×ˢ Icc (-1 : ℝ) (1 / 4)),
      0 < w₀ p := by
    rintro p ⟨hp, hp'⟩
    simp only [hw₀]
    split_ifs with h1 h2
    · obtain ⟨⟨b, s⟩, ⟨-, hs⟩, rfl⟩ := h1
      rw [hhc b s ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      have hs4 : 1 / 4 < s := by
        by_contra hle
        exact hp' ⟨(b, s), ⟨mem_univ _, by linarith [hs.1], not_lt.1 hle⟩, rfl⟩
      linarith [ht₀.2]
    · exact one_pos
    · exfalso
      rcases hp with hp | ⟨⟨b, s⟩, ⟨-, hs⟩, rfl⟩
      · exact h2 hp
      · have hs0 : ¬ 0 ≤ s := fun hs0 => h2 ((hcX b s ⟨hs.1.le, hs.2.le⟩).2 hs0)
        exact hp' ⟨(b, s), ⟨mem_univ _, hs.1.le, by linarith⟩, rfl⟩
  have hw₂ : ∀ p ∈ (X ∪ c '' (univ ×ˢ Icc (-1 / 4 : ℝ) (3 / 4)))ᶜ, w₀ p < 0 := by
    intro p hp
    simp only [hw₀]
    split_ifs with h1 h2
    · obtain ⟨⟨b, s⟩, ⟨-, hs⟩, rfl⟩ := h1
      rw [hhc b s ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      have hs4 : s < -1 / 4 := by
        by_contra hle
        exact hp (Or.inr ⟨(b, s), ⟨mem_univ _, not_lt.1 hle, hs.2.le⟩, rfl⟩)
      linarith [ht₀.1]
    · exact absurd (Or.inl h2) hp
    · norm_num
  -- the signs of the weighted sums near the two regions
  have hsign₁ : ∀ y ∈ (complex n N).stdRealization,
      toBox n N (-R) δ y ∈ X \ c '' (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) →
      0 < ∑ v, y v * w₀ (pos n N (-R) δ v) := by
    intro y hy hz
    obtain ⟨D, hD, hyD⟩ := mem_iUnion₂.1 hy
    refine sum_mul_pos_of_mem_closedFace hyD fun v hv => hw₁ _ (hρ₁' ?_)
    refine mem_cthickening_of_dist_le _ _ _ _ hz ?_
    rw [dist_comm, dist_eq_norm]
    exact (norm_toBox_sub_pos_le (-R) hδ.le hD hyD hv).trans hδ₁
  have hsign₂ : ∀ y ∈ (complex n N).stdRealization,
      toBox n N (-R) δ y ∈ Icc (fun _ : Fin n => -R) (fun _ => R) \
        (X ∪ c '' (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2))) →
      ∑ v, y v * w₀ (pos n N (-R) δ v) < 0 := by
    intro y hy hz
    obtain ⟨D, hD, hyD⟩ := mem_iUnion₂.1 hy
    have h1 : 0 < ∑ v, y v * (-w₀ (pos n N (-R) δ v)) := by
      refine sum_mul_pos_of_mem_closedFace hyD fun v hv => neg_pos.2 (hw₂ _ (hρ₂' ?_))
      refine mem_cthickening_of_dist_le _ _ _ _ hz ?_
      rw [dist_comm, dist_eq_norm]
      exact (norm_toBox_sub_pos_le (-R) hδ.le hD hyD hv).trans hδ₂
    simp only [mul_neg, Finset.sum_neg_distrib] at h1
    linarith
  -- the collar lines lie in the box, where the coordinates are defined
  have hcBox : ∀ b, ∀ s ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      c (b, s) ∈ Icc (fun _ : Fin n => -R) (fun _ => R) := fun b s hs =>
    hXBox (Or.inr ⟨(b, s), ⟨mem_univ _, hs⟩, rfl⟩)
  have hcO₂ : ∀ b, ∀ s ∈ Icc (-1 : ℝ) 1, c (b, s) ∈ c '' (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) →
      s ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
    rintro b s hs ⟨⟨b', s'⟩, ⟨-, hs'⟩, he⟩
    have h1 := hinj ⟨mem_univ _, by linarith [hs'.1], by linarith [hs'.2]⟩ ⟨mem_univ _, hs⟩ he
    have h2 : s' = s := congrArg Prod.snd h1
    rw [← h2]
    exact hs'
  refine ⟨N, -R, δ, fun v => w₀ (pos n N (-R) δ v),
    fun p => ∑ v, κ (c p) v * w₀ (pos n N (-R) δ v), hδ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the weights do not vanish
    intro v
    simp only [hw₀]
    split_ifs
    · exact sub_ne_zero.2 (ht₀v v)
    · exact one_ne_zero
    · norm_num
  · rw [hBoxeq]
    exact hXBox
  · -- off the middle of the collar the sign detects the region
    intro y hy hz
    have hzBox : toBox n N (-R) δ y ∈ Icc (fun _ : Fin n => -R) (fun _ => R) := by
      rw [← himg]
      exact mem_image_of_mem _ hy
    by_cases hzX : toBox n N (-R) δ y ∈ X
    · exact ⟨fun _ => hzX, fun _ => (hsign₁ y hy ⟨hzX, fun hO => hz (hO₂Z₁ hO)⟩).le⟩
    · have h1 := hsign₂ y hy ⟨hzBox, fun hor => hor.elim hzX fun hO => hz (hO₂Z₁ hO)⟩
      exact ⟨fun h0 => absurd h0 (not_le.2 h1), fun hzX' => absurd hzX' hzX⟩
  · -- continuity along the collar
    have hF : Continuous fun y : (Fin n → Fin (N + 1)) → ℝ =>
        ∑ v, y v * w₀ (pos n N (-R) δ v) := by fun_prop
    have hκc' : ContinuousOn (fun p : B × ℝ => κ (c p)) (univ ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)) :=
      hκc.comp (hc.mono (prod_mono Subset.rfl (Icc_subset_Icc (by norm_num) (by norm_num))))
        fun p hp => hcBox p.1 p.2 hp.2
    exact hF.comp_continuousOn hκc'
  · -- strict monotonicity along the collar
    intro b
    have hmono : MonotoneOn (fun s => (∑ v, κ (c (b, s)) v * w₀ (pos n N (-R) δ v)) - s / 2)
        (Icc (-1 / 2 : ℝ) (1 / 2)) := by
      have hκb : ContinuousOn (fun s : ℝ => κ (c (b, s))) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
        hκc.comp ((hc.comp (Continuous.prodMk_right b).continuousOn fun s hs =>
          ⟨mem_univ _, hs⟩).mono (Icc_subset_Icc (by norm_num) (by norm_num)))
          fun s hs => hcBox b s hs
      refine monotoneOn_Icc_of_finite_closed_cover
        (ι := {D : Finset (Fin n → Fin (N + 1)) // D ∈ (complex n N).faces})
        (fun D => Icc (-1 / 2 : ℝ) (1 / 2) ∩ (fun s : ℝ => κ (c (b, s))) ⁻¹' closedFace D.1)
        (fun D => hκb.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_closedFace D.1))
        ?_ ?_
      · intro s hs
        obtain ⟨D, hD, hsD⟩ := mem_iUnion₂.1 (hκ _ (hcBox b s hs)).1
        exact mem_iUnion.2 ⟨⟨D, hD⟩, hs, hsD⟩
      · rintro ⟨D, hD⟩ s ⟨⟨hs, hsD⟩, -⟩ s' ⟨⟨hs', hs'D⟩, -⟩ hss'
        have hzs := (hκ _ (hcBox b s hs)).2
        have hzs' := (hκ _ (hcBox b s' hs')).2
        have hsI : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hs'I : s' ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
        have hZ : toBox n N (-R) δ (κ (c (b, s))) ∈ c '' (univ ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)) := by
          rw [hzs]
          exact ⟨(b, s), ⟨mem_univ _, hs⟩, rfl⟩
        obtain ⟨A, hA⟩ := hηA _ hZ
        have key := half_le_sum_mul_sub (a := -R) (N := N) hδ (h := h)
          (wt := fun v => w₀ (pos n N (-R) δ v)) (t₀ := t₀)
          (ε := 1 / (2 * (4 * (n : ℝ) + 5) * (|L| + 1))) (η := η) (Lc := |L| + 1)
          (σ := s' - s) (one_div_pos.2 hnL).le
          (by
            have h1 : (4 * (n : ℝ) + 5) ≠ 0 := by positivity
            have h2 : |L| + 1 ≠ 0 := by positivity
            field_simp
            exact le_refl _) hδη hD hsD hs'D
          (fun v hv => by
            have hv1 : pos n N (-R) δ v ∈ c '' (univ ×ˢ Ioo (-3 / 4 : ℝ) (3 / 4)) := by
              refine hρ₃' (mem_cthickening_of_dist_le _ _ _ _ hZ ?_)
              rw [dist_comm, dist_eq_norm]
              exact (norm_toBox_sub_pos_le (-R) hδ.le hD hsD hv).trans hδ₃
            simp only [hw₀]
            rw [if_pos hv1]) hA (by linarith)
          (by rw [hzs, hzs', hhc b s hsI, hhc b s' hs'I])
          (by
            rw [hzs, hzs']
            refine (hL b s' ⟨hs'I.1.le, hs'I.2.le⟩ s ⟨hsI.1.le, hsI.2.le⟩).trans ?_
            rw [abs_of_nonneg (by linarith : 0 ≤ s' - s)]
            exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self L]) (by linarith))
        linarith
    intro s hs s' hs' hss'
    have := hmono hs hs' hss'.le
    simp only at this
    linarith
  · -- negative at the inner end
    intro b
    have hs : (-1 / 2 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
    have hz := hκ _ (hcBox b _ hs)
    refine hsign₂ _ hz.1 ?_
    rw [hz.2]
    refine ⟨hcBox b _ hs, ?_⟩
    rintro (hX' | hO)
    · have := (hcX b (-1 / 2) ⟨by norm_num, by norm_num⟩).1 hX'
      norm_num at this
    · have := (hcO₂ b (-1 / 2) ⟨by norm_num, by norm_num⟩ hO).1
      exact lt_irrefl _ this
  · -- positive at the outer end
    intro b
    have hs : (1 / 2 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
    have hz := hκ _ (hcBox b _ hs)
    refine hsign₁ _ hz.1 ?_
    rw [hz.2]
    refine ⟨(hcX b (1 / 2) ⟨by norm_num, by norm_num⟩).2 (by norm_num), fun hO => ?_⟩
    have := (hcO₂ b (1 / 2) ⟨by norm_num, by norm_num⟩ hO).2
    exact lt_irrefl _ this
  · -- the function along the collar is the weighted sum of the coordinates
    intro y hy b s _ hyc
    change ∑ v, κ (c (b, s)) v * w₀ (pos n N (-R) δ v) = ∑ v, y v * w₀ (pos n N (-R) δ v)
    rw [← hyc, hκ' y hy]

end Kuhn
