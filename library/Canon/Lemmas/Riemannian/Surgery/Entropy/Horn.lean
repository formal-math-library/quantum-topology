/-
The loss of entropy at a surgery deep in horns.
-/
import Canon.Lemmas.Riemannian.Surgery.Entropy.NeckCutoff

/-!
# Polynomial decay of the loss along horns

If a coordinate `s` climbs the horns by two each time the scalar curvature grows by the factor
`ρ ≤ 2^(1/3)`, with gradient small against the curvature, and the entropy beyond the level `2j` is
at least `τ R₀ ρ^j / 2 - C`, then a bound `μ ≤ -C - 8` of the entropy loses at a surgery at most
`(τ R₀ + 2) / ρ^(4N)`, `R₀` the curvature at the foot and `R₀ ρ^N` that at the top. This holds at
every scale `τ`, also far below `R₀⁻¹`.

* `Riemannian.Surgery.mul_prod_le_of_geometric`: the product.
* `Riemannian.Surgery.le_entropy_of_horn`: the loss at one time of surgery.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set

namespace Riemannian.Surgery

/-- The product of the ratios in a geometric horn: each ratio is at most `1 / 5`. -/
theorem mul_prod_le_of_geometric {A B : ℕ → ℝ} {x ρ : ℝ} {N : ℕ} (hρ : 1 ≤ ρ) (hρ3 : ρ ^ 3 ≤ 2)
    (hx : 0 ≤ x) (hA0 : ∀ j ≤ N, 0 < A j)
    (hA : ∀ j ≤ N, A j ≤ x * ρ ^ j / 8 + 2) (hB : ∀ j ≤ N, x * ρ ^ j / 2 + 8 ≤ B j) :
    A N * ∏ j ∈ Finset.range N, A j / (A j + B j) ≤ (x + 2) / ρ ^ (4 * N) := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have h4 : ∀ j ≤ N, 4 * A j ≤ B j := fun j hj => by linarith [hA j hj, hB j hj]
  have hpos : ∀ j ∈ Finset.range N, 0 ≤ A j / (A j + B j) := fun j hj => by
    have hj' := (Finset.mem_range.1 hj).le
    exact div_nonneg (hA0 j hj').le (by linarith [hA0 j hj', h4 j hj'])
  have hP : ∏ j ∈ Finset.range N, A j / (A j + B j) ≤ (1 / 5) ^ N := by
    refine (Finset.prod_le_prod (g := fun _ => (1 / 5 : ℝ)) hpos fun j hj => ?_).trans (by simp)
    have hj' := (Finset.mem_range.1 hj).le
    rw [div_le_div_iff₀ (by linarith [hA0 j hj', h4 j hj']) (by norm_num)]
    linarith [h4 j hj']
  have h1 : A N ≤ (x + 2) * ρ ^ N := by
    linarith [hA N le_rfl, mul_nonneg hx (pow_nonneg hρ0.le N), one_le_pow₀ hρ (n := N)]
  refine (mul_le_mul h1 hP (Finset.prod_nonneg hpos) (by positivity)).trans ?_
  rw [le_div_iff₀ (by positivity), one_div_pow]
  have h5 : ρ ^ N * ρ ^ (4 * N) ≤ 5 ^ N := by
    rw [← pow_add]
    refine (pow_le_pow_right₀ hρ (by omega : N + 4 * N ≤ 6 * N)).trans ?_
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ N
    calc ρ ^ 6 = (ρ ^ 3) ^ 2 := by ring
      _ ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) hρ3 2
      _ ≤ 5 := by norm_num
  calc (x + 2) * ρ ^ N * (1 / 5 ^ N) * ρ ^ (4 * N)
      = (x + 2) * (ρ ^ N * ρ ^ (4 * N) / 5 ^ N) := by ring
    _ ≤ (x + 2) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 h5) (by linarith)
    _ = x + 2 := mul_one _

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N']
  [IsManifold (𝓡 n) ∞ N'] [CompactSpace N'] [T2Space N'] [MeasurableSpace N'] [BorelSpace N']
  (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N' => TangentSpace (𝓡 n) x))

/-- **The loss of entropy at a time of surgery.** The coordinate `s` is at most `2N + 1` on the
part shared with the manifold before surgery, its gradient is small against the curvature
`R₀ ρ^j` of the `j`th band, and beyond the level `2j` the entropy gains half of `τ R₀ ρ^j` up to
the constant `C`, so a gain of at least `8` on a bound `μ ≤ -C - 8`. -/
theorem le_entropy_of_horn {τ μ C R₀ ρ : ℝ} {N : ℕ} {s : M → ℝ}
    {Φ : OpenPartialHomeomorph M N'} (hτ : 0 ≤ τ) (hμ0 : μ ≤ -C - 8) (hρ : 1 ≤ ρ)
    (hρ3 : ρ ^ 3 ≤ 2) (hR₀ : 0 ≤ R₀)
    (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ s)
    (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hΦ' : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ.symm Φ.target)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w)
    (hU : {x | s x ≤ 2 * N + 1} ⊆ Φ.source)
    (hμ : ∀ u : N' → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u → (∀ x, 0 < u x) →
      ∫ x, u x ∂(Riemannian.volumeMeasure h) = 1 → μ ≤ Global.entropy h τ u)
    (hgrad : ∀ j ≤ N, ∀ x, 2 * (j : ℝ) < s x → s x < 2 * j + 1 →
      32 * angleSpeed * Global.gradInner g s s x ≤ R₀ * ρ ^ j)
    (hin : ∀ j ≤ N, ∀ v : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v →
      (∀ x, s x ≤ 2 * (j : ℝ) → v x = 0) →
      (τ * R₀ * ρ ^ j / 2 - C) * (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) +
        Real.negMulLog (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤ Global.entropySq g τ v)
    {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hone : ∫ x, u x ∂(Riemannian.volumeMeasure g) = 1) :
    μ - (τ * R₀ + 2) / ρ ^ (4 * N) ≤ Global.entropy g τ u := by
  have hK := angleSpeed_pos
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hxj : ∀ j, 0 ≤ τ * R₀ * ρ ^ j := fun j =>
    mul_nonneg (mul_nonneg hτ hR₀) (pow_nonneg hρ0.le j)
  refine le_trans (sub_le_sub_left ?_ μ) (le_entropy_of_neckCoordinate g h hτ (G := fun j => R₀ * ρ ^ j / (32 * angleSpeed))
    (B := fun j => τ * R₀ * ρ ^ j / 2 - C - μ) hs (fun j _ =>
      div_nonneg (mul_nonneg hR₀ (pow_nonneg hρ0.le j)) (by positivity))
    (fun j _ => by linarith [hxj j]) hΦ hΦ' hiso hU hμ
    (fun j hj x h1 h2 => ?_) (fun j hj v hv hv0 => ?_) hu hpos hone)
  · refine mul_prod_le_of_geometric (x := τ * R₀) (N := N)
      (A := fun j => 4 * τ * angleSpeed * (R₀ * ρ ^ j / (32 * angleSpeed)) + 2)
      (B := fun j => τ * R₀ * ρ ^ j / 2 - C - μ) hρ hρ3 (mul_nonneg hτ hR₀)
      (fun j _ => add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (mul_nonneg zero_le_four hτ)
        hK.le) (div_nonneg (mul_nonneg hR₀ (pow_nonneg hρ0.le j)) (by positivity))) two_pos)
      (fun j _ => le_of_eq ?_) fun j _ => by linarith
    field_simp
    ring
  · rw [le_div_iff₀ (by positivity), mul_comm]
    exact hgrad j hj x h1 h2
  · refine le_trans (add_le_add ?_ le_rfl) (hin j hj v hv hv0)
    exact mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun x => sq_nonneg _)

end Riemannian.Surgery
