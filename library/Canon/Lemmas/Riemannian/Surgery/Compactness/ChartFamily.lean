/-
One family of parametrisations from parametrisations of uniform size on each ball.
-/
import Canon.Lemmas.Riemannian.PositiveRicci.Setting
import Canon.Lemmas.Riemannian.PositiveRicci.ChartInvariance
import Canon.Lemmas.Riemannian.Ball

/-!
# One family of parametrisations

* `Riemannian.exists_chartFamily`: if on each ball about the base points eventually every point has
  a parametrisation of a uniform radius with uniform bounds, one family of parametrisations serves
  all balls.
* `Riemannian.exists_forall_derivSq_le`: bounds that hold eventually for each order hold, after
  enlarging, from one index on for all orders at once, where the balls have compact neighbourhoods.
-/

open Filter Set Bundle Topology
open scoped ContDiff Manifold
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

open Coord (Space)

variable {n : ℕ} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Space n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
    (fun y : M i => TangentSpace (𝓡 n) y)}
  {x : ∀ i, M i}

/-- **One family of parametrisations for all balls.** -/
theorem exists_chartFamily {ρ : ℕ → ℝ} {c : ℕ → ℕ → ℝ} (hρ : ∀ m, 0 < ρ m)
    (hloc : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ ball (g i) (x i) m,
      ∃ χ : OpenPartialHomeomorph (Space n) (M i),
        χ.symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (M i) ∧
        Metric.ball 0 (ρ m) ⊆ χ.source ∧ χ 0 = p ∧
        ∀ y ∈ Metric.ball (0 : Space n) (ρ m),
          (∀ u, 4⁻¹ * ‖u‖ ^ 2 ≤ chartMetric (g i).inner χ.symm y u u) ∧
          ∀ k, ‖iteratedFDeriv ℝ k (chartMetric (g i).inner χ.symm) y‖ ≤ c m k) :
    ∃ (ρ' : ℕ → ℝ) (χ : ∀ i, M i → OpenPartialHomeomorph (Space n) (M i)),
      (∀ m, 0 < ρ' m) ∧ (∀ i p, (χ i p).symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (M i)) ∧
      (∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ ball (g i) (x i) m,
        Metric.ball 0 (ρ' m) ⊆ (χ i p).source ∧ χ i p 0 = p) ∧
      (∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ ball (g i) (x i) m,
        ∀ y ∈ Metric.ball (0 : Space n) (ρ' m), ∀ v,
          4⁻¹ * ‖v‖ ^ 2 ≤ chartMetric (g i).inner (χ i p).symm y v v) ∧
      ∀ m k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ p ∈ ball (g i) (x i) m,
        ∀ y ∈ Metric.ball (0 : Space n) (ρ' m),
          ‖iteratedFDeriv ℝ k (chartMetric (g i).inner (χ i p).symm) y‖ ≤ C := by
  classical
  let Good : ℕ → ∀ i, M i → OpenPartialHomeomorph (Space n) (M i) → Prop := fun j i p χ =>
    χ.symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (M i) ∧
      Metric.ball 0 (ρ j) ⊆ χ.source ∧ χ 0 = p ∧
      ∀ y ∈ Metric.ball (0 : Space n) (ρ j),
        (∀ u, 4⁻¹ * ‖u‖ ^ 2 ≤ chartMetric (g i).inner χ.symm y u u) ∧
        ∀ k, ‖iteratedFDeriv ℝ k (chartMetric (g i).inner χ.symm) y‖ ≤ c j k
  let has : ∀ i, M i → ℕ → Prop := fun i p j => p ∈ ball (g i) (x i) j ∧ ∃ χ, Good j i p χ
  let χ : ∀ i, M i → OpenPartialHomeomorph (Space n) (M i) := fun i p =>
    if h : ∃ j, has i p j then (Nat.find_spec h).2.choose else (chartAt (Space n) p).symm
  set ρ' : ℕ → ℝ := fun m => (Finset.range (m + 1)).inf' ⟨0, by simp⟩ ρ with hρ'
  have key : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ ball (g i) (x i) m,
      ∃ j ≤ m, Good j i p (χ i p) ∧ Metric.ball (0 : Space n) (ρ' m) ⊆ Metric.ball 0 (ρ j) :=
    fun m => (hloc m).mono fun i hi p hp => by
      obtain ⟨χ₀, hχ₀⟩ := hi p hp
      have h : ∃ j, has i p j := ⟨m, hp, χ₀, hχ₀⟩
      have hle : Nat.find h ≤ m := Nat.find_min' h ⟨hp, χ₀, hχ₀⟩
      refine ⟨Nat.find h, hle, ?_, Metric.ball_subset_ball
        (Finset.inf'_le ρ (Finset.mem_range.2 (Nat.lt_succ_of_le hle)))⟩
      simp only [χ, dif_pos h]
      exact (Nat.find_spec h).2.choose_spec
  refine ⟨ρ', χ, fun m => (Finset.lt_inf'_iff _).2 fun j _ => hρ j, fun i p => ?_,
    fun m => (key m).mono fun i hi p hp => ?_, fun m => (key m).mono fun i hi p hp y hy => ?_,
    fun m k => ⟨∑ j ∈ Finset.range (m + 1), |c j k|, (key m).mono fun i hi p hp y hy => ?_⟩⟩
  · by_cases h : ∃ j, has i p j
    · simp only [χ, dif_pos h]
      exact (Nat.find_spec h).2.choose_spec.1
    · simp only [χ, dif_neg h, OpenPartialHomeomorph.symm_symm]
      exact IsManifold.chart_mem_maximalAtlas p
  · obtain ⟨j, -, hj, hsub⟩ := hi p hp
    exact ⟨hsub.trans hj.2.1, hj.2.2.1⟩
  · obtain ⟨j, -, hj, hsub⟩ := hi p hp
    exact (hj.2.2.2 y (hsub hy)).1
  · obtain ⟨j, hjm, hj, hsub⟩ := hi p hp
    exact ((hj.2.2.2 y (hsub hy)).2 k).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |c j k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hjm))))

/-- **All orders at once.** -/
theorem exists_forall_derivSq_le {S : ∀ i, Set (M i)}
    (hcompact : ∀ᶠ i in atTop, ∃ K, IsCompact K ∧ S i ⊆ K) {C₀ : ℝ}
    (h₀ : ∀ᶠ i in atTop, ∀ y ∈ S i, Global.derivSq (g i) 0 y ≤ C₀)
    (hC : ∀ k : ℕ, ∃ C, ∀ᶠ i in atTop, ∀ y ∈ S i, Global.derivSq (g i) k y ≤ C) :
    ∃ C : ℕ → ℝ, C 0 = C₀ ∧ ∀ᶠ i in atTop, ∀ k, ∀ y ∈ S i, Global.derivSq (g i) k y ≤ C k := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hcompact.and h₀)
  choose C hC using hC
  choose N' hN' using fun k => eventually_atTop.1 (hC k)
  have hsup : ∀ k i, ∃ B, N ≤ i → ∀ y ∈ S i, Global.derivSq (g i) k y ≤ B := fun k i => by
    by_cases h : N ≤ i
    · obtain ⟨K, hK, hSK⟩ := (hN i h).1
      obtain ⟨B, hB⟩ := hK.bddAbove_image (Global.contMDiff_derivSq (g i) k).continuous.continuousOn
      exact ⟨B, fun _ y hy => hB ⟨y, hSK hy, rfl⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose B hB using hsup
  refine ⟨fun k => if k = 0 then C₀ else |C k| + ∑ i ∈ Finset.range (N' k), |B k i|, by simp,
    eventually_atTop.2 ⟨N, fun i hi k y hy => ?_⟩⟩
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using (hN i hi).2 y hy
  simp only [if_neg hk]
  have hs : 0 ≤ ∑ j ∈ Finset.range (N' k), |B k j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases lt_or_ge i (N' k) with h | h
  · exact ((hB k i hi y hy).trans (le_abs_self _)).trans
      ((Finset.single_le_sum (f := fun j => |B k j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 h)).trans (le_add_of_nonneg_left (abs_nonneg _)))
  · exact (hN' k i h y hy).trans ((le_abs_self _).trans (le_add_of_nonneg_right hs))

end Riemannian
