/-
Functions that vanish to second order along a facet: coordinates, nearby points, sums.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.StatementNotions.ConicalBifold
import Canon.Lemmas.WebFoams.Atlas.Chart

/-!
# Functions along facets

Whether a function vanishes to second order, and no more, along a set of codimension two does not
depend on the coordinates.  It is a condition on the points of the set near the given one, and it is
stable under positive combinations.

## Main results

* `WebFoams.IsFacetFunctionAt.of_coordinates`: the condition in any coordinates.
* `WebFoams.IsFacetFunctionAt.eventually`: the points near by.
* `WebFoams.isFacetFunctionAt_sum`: positive combinations.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb StatementNotions.ConicalBifold

noncomputable section

namespace WebFoams

variable {n : ℕ}

/-! ### The square of the distance from the axis -/

theorem norm_sub_stretch_sq (v : Coord (n + 2)) : ‖v - stretch {0, 1} 0 v‖ ^ 2 = planeSq v := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero]
  · simp [planeSq]
  · intro k _
    have h0 : k.succ.succ ≠ 0 := Fin.succ_ne_zero _
    have h1 : k.succ.succ ≠ 1 := fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h)
    simp [h0, h1]

theorem planeSq_le_norm_sub_sq {u : Coord (n + 2)} (h0 : u 0 = 0) (h1 : u 1 = 0)
    (v : Coord (n + 2)) : planeSq v ≤ ‖v - u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  simp [planeSq, h0, h1]

theorem planeSq_eq_zero_iff {v : Coord (n + 2)} : planeSq v = 0 ↔ v 0 = 0 ∧ v 1 = 0 := by
  rw [planeSq, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff,
    sq_eq_zero_iff]

theorem planeSq_nonneg (v : Coord (n + 2)) : 0 ≤ planeSq v := by
  unfold planeSq
  positivity

/-- A smooth map that keeps the axis multiplies the distance from it by a bounded factor. -/
theorem exists_planeSq_le {g : Coord (n + 2) → Coord (n + 2)} (hg : ContDiffAt ℝ 1 g 0)
    (h : ∀ᶠ w in 𝓝 0, w 0 = 0 → w 1 = 0 → g w 0 = 0 ∧ g w 1 = 0) :
    ∃ K > 0, ∀ᶠ w in 𝓝 0, planeSq (g w) ≤ K * planeSq w := by
  obtain ⟨K, t, ht, hK⟩ := hg.exists_lipschitzOnWith
  have hs : Tendsto (fun w : Coord (n + 2) => stretch {0, 1} 0 w) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun w : Coord (n + 2) => stretch {0, 1} 0 w := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
      split_ifs <;> fun_prop
    have h0 : stretch {0, 1} 0 (0 : Coord (n + 2)) = 0 := by
      ext k
      simp
    have := hc.tendsto 0
    rwa [h0] at this
  refine ⟨(K : ℝ) ^ 2 + 1, by positivity, ?_⟩
  filter_upwards [ht, hs.eventually ht, hs.eventually h] with w hw hw' hax
  obtain ⟨h0, h1⟩ := hax (by simp) (by simp)
  refine (planeSq_le_norm_sub_sq h0 h1 (g w)).trans ?_
  have := hK.dist_le_mul w hw _ hw'
  rw [dist_eq_norm, dist_eq_norm] at this
  calc _ ≤ ((K : ℝ) * ‖w - stretch {0, 1} 0 w‖) ^ 2 := by gcongr
    _ = (K : ℝ) ^ 2 * planeSq w := by rw [mul_pow, norm_sub_stretch_sq]
    _ ≤ _ := by nlinarith [planeSq_nonneg w]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {Q Q' : M → ℝ} {p : M}

/-- A map is a local diffeomorphism near each point at which it is one. -/
theorem eventually_isLocalDiffeomorphAt {f : Coord n → M} {x : Coord n}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) I ∞ f x) :
    ∀ᶠ y in 𝓝 x, IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) I ∞ f y := by
  obtain ⟨Φ, hx, h⟩ := hf
  filter_upwards [Φ.open_source.mem_nhds hx] with y hy using ⟨Φ, hy, h⟩

/-- **The condition in any coordinates** in which the set is the axis. -/
theorem IsFacetFunctionAt.of_coordinates (h : IsFacetFunctionAt n I S Q p)
    {ψ : Coord (n + 2) → M} (hψ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord (n + 2)) I ∞ ψ 0)
    (h0 : ψ 0 = p) (hS : ∀ᶠ v in 𝓝 0, ψ v ∈ S ↔ v 0 = 0 ∧ v 1 = 0) :
    (∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ (Q ∘ ψ) v) ∧ (∀ᶠ v in 𝓝 0, v 0 = 0 → v 1 = 0 → Q (ψ v) = 0) ∧
      ∃ c > 0, ∀ᶠ v in 𝓝 0, c * planeSq v ≤ Q (ψ v) := by
  obtain ⟨ψ', hψ', h0', hS', hd, hz, c, hc, hle⟩ := h
  have hi := hψ'.localInverse_isLocalDiffeomorphAt
  rw [h0', ← h0] at hi
  have hi0 : hψ'.localInverse (ψ 0) = 0 := by
    rw [h0, ← h0']
    exact hψ'.localInverse_left_inv hψ'.localInverse_mem_target
  have hχ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord (n + 2)) 𝓘(ℝ, Coord (n + 2)) ∞
      (hψ'.localInverse ∘ ψ) 0 := hψ.comp _ _ hi
  have hχ0 : Tendsto (hψ'.localInverse ∘ ψ) (𝓝 0) (𝓝 0) := by
    have := hχ.contMDiffAt.continuousAt.tendsto
    rwa [Function.comp_apply, hi0] at this
  have he : ∀ᶠ v in 𝓝 0, ψ' ((hψ'.localInverse ∘ ψ) v) = ψ v := by
    have h₁ := hψ'.localInverse_eventuallyEq_right
    rw [h0', ← h0] at h₁
    exact hψ.contMDiffAt.continuousAt.eventually h₁
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [he.eventually_nhds, hχ0.eventually hd, eventually_isLocalDiffeomorphAt hχ]
      with v hv hdv hχv
    exact (hdv.comp v hχv.contMDiffAt.contDiffAt).congr_of_eventuallyEq
      (hv.mono fun w hw => (congrArg Q hw).symm)
  · filter_upwards [he, hS, hχ0.eventually hS', hχ0.eventually hz] with v hv hSv hS'v hzv h₁ h₂
    obtain ⟨h₃, h₄⟩ := hS'v.1 (hv ▸ hSv.2 ⟨h₁, h₂⟩)
    exact hv ▸ hzv h₃ h₄
  · have hg := hχ.localInverse_isLocalDiffeomorphAt
    have hχ00 : (hψ'.localInverse ∘ ψ) 0 = 0 := hi0
    have hg0 : hχ.localInverse 0 = 0 := by
      have := hχ.localInverse_left_inv hχ.localInverse_mem_target
      rwa [hχ00] at this
    rw [hχ00] at hg
    have hgt : Tendsto hχ.localInverse (𝓝 0) (𝓝 0) := by
      have := hg.contMDiffAt.continuousAt.tendsto
      rwa [hg0] at this
    have hr : ∀ᶠ w in 𝓝 0, (hψ'.localInverse ∘ ψ) (hχ.localInverse w) = w := by
      have := hχ.localInverse_eventuallyEq_right
      rwa [hχ00] at this
    obtain ⟨K, hK, hKle⟩ := exists_planeSq_le (hg.contMDiffAt.contDiffAt.of_le (by simp)) (by
      filter_upwards [hr, hgt.eventually he, hgt.eventually hS, hS'] with w h₁ h₂ h₃ h₄ h₅ h₆
      exact h₃.1 (h₂ ▸ h₁.symm ▸ h₄.2 ⟨h₅, h₆⟩))
    refine ⟨c / K, by positivity, ?_⟩
    filter_upwards [he, hχ0.eventually hle, hχ0.eventually hKle, hχ.localInverse_eventuallyEq_left]
      with v h₁ h₂ h₃ h₄
    rw [h₁] at h₂
    have h₄ : hχ.localInverse ((hψ'.localInverse ∘ ψ) v) = v := h₄
    rw [h₄] at h₃
    refine le_trans ?_ h₂
    rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    nlinarith

/-- Only the function near the point matters. -/
theorem IsFacetFunctionAt.congr (h : IsFacetFunctionAt n I S Q p) (hQ : Q =ᶠ[𝓝 p] Q') :
    IsFacetFunctionAt n I S Q' p := by
  obtain ⟨ψ, hψ, rfl, hS, hd, hz, c, hc, hle⟩ := h
  have he : ∀ᶠ v in 𝓝 0, Q (ψ v) = Q' (ψ v) := hψ.contMDiffAt.continuousAt.eventually hQ
  refine ⟨ψ, hψ, rfl, hS, ?_, ?_, c, hc, ?_⟩
  · filter_upwards [hd, he.eventually_nhds] with v hv hev
    exact hv.congr_of_eventuallyEq (hev.mono fun w hw => hw.symm)
  · filter_upwards [hz, he] with v hv hev h₀ h₁ using hev ▸ hv h₀ h₁
  · filter_upwards [hle, he] with v hv hev using hev ▸ hv

/-- The function is one at all points of the set near by. -/
theorem IsFacetFunctionAt.eventually (h : IsFacetFunctionAt n I S Q p) :
    ∀ᶠ q in 𝓝 p, q ∈ S → IsFacetFunctionAt n I S Q q := by
  obtain ⟨ψ, hψ, rfl, hS, hd, hz, c, hc, hle⟩ := h
  rw [← hψ.map_nhds_eq', eventually_map]
  filter_upwards [eventually_isLocalDiffeomorphAt hψ, hS.eventually_nhds, hd.eventually_nhds,
    hz.eventually_nhds, hle.eventually_nhds] with v h₁ h₂ h₃ h₄ h₅ hvS
  obtain ⟨hv0, hv1⟩ := h₂.self_of_nhds.1 hvS
  have ht : Tendsto (fun w => v + w) (𝓝 0) (𝓝 v) := by
    have : Continuous fun w : Coord (n + 2) => v + w := by fun_prop
    simpa using this.tendsto 0
  refine ⟨fun w => ψ (v + w), (isLocalDiffeomorphAt_add v 0).comp _ _ (by rwa [add_zero]),
    congrArg ψ (add_zero v), ?_, ?_, ?_, c, hc, ?_⟩
  · filter_upwards [ht.eventually h₂] with w hw
    simpa [hv0, hv1] using hw
  · filter_upwards [ht.eventually h₃] with w hw
    exact hw.comp w (contDiffAt_const.add contDiffAt_id)
  · filter_upwards [ht.eventually h₄] with w hw
    simpa [hv0, hv1] using hw
  · filter_upwards [ht.eventually h₅] with w hw
    simpa [planeSq, hv0, hv1] using hw

/-- **Positive combinations** of functions along a facet. -/
theorem isFacetFunctionAt_sum {ι : Type*} {s : Finset ι} {a Q : ι → M → ℝ}
    (ha : ∀ i ∈ s, ∀ᶠ q in 𝓝 p, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (a i) q) (ha0 : ∀ i ∈ s, ∀ q, 0 ≤ a i q)
    (hQ : ∀ i ∈ s, IsFacetFunctionAt n I S (Q i) p) (hpos : ∃ i ∈ s, 0 < a i p) :
    IsFacetFunctionAt n I S (fun q => ∑ i ∈ s, a i q * Q i q) p := by
  obtain ⟨j, hj, hjp⟩ := hpos
  obtain ⟨ψ, hψ, rfl, hS, -⟩ := hQ j hj
  have hall := fun i hi => (hQ i hi).of_coordinates hψ rfl hS
  have hψa : ∀ i ∈ s, ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ (a i ∘ ψ) v := fun i hi => by
    filter_upwards [hψ.contMDiffAt.continuousAt.eventually (ha i hi),
      eventually_isLocalDiffeomorphAt hψ] with v h₁ h₂
    exact (h₁.comp v h₂.contMDiffAt).contDiffAt
  refine ⟨ψ, hψ, rfl, hS, ?_, ?_, ?_⟩
  · filter_upwards [(Finset.eventually_all s).2 hψa, (Finset.eventually_all s).2 fun i hi =>
      (hall i hi).1] with v h₁ h₂
    exact ContDiffAt.sum fun i hi => (h₁ i hi).mul (h₂ i hi)
  · filter_upwards [(Finset.eventually_all s).2 fun i hi => (hall i hi).2.1] with v h h₀ h₁
    exact Finset.sum_eq_zero fun i hi => by rw [h i hi h₀ h₁, mul_zero]
  · obtain ⟨c, hc, hle⟩ := (hall j hj).2.2
    refine ⟨a j (ψ 0) / 2 * c, by positivity, ?_⟩
    have haj : ∀ᶠ v in 𝓝 0, a j (ψ 0) / 2 < a j (ψ v) :=
      (hψa j hj).self_of_nhds.continuousAt.tendsto.eventually (lt_mem_nhds (half_lt_self hjp))
    have hQ0 : ∀ i ∈ s, ∀ᶠ v in 𝓝 0, 0 ≤ Q i (ψ v) := fun i hi => by
      obtain ⟨b, hb, hbv⟩ := (hall i hi).2.2
      exact hbv.mono fun v => (mul_nonneg hb.le (planeSq_nonneg v)).trans
    filter_upwards [haj, hle, (Finset.eventually_all s).2 hQ0] with v h₁ h₂ h₃
    have hnn : ∀ i ∈ s, 0 ≤ a i (ψ v) * Q i (ψ v) := fun i hi => mul_nonneg (ha0 i hi _) (h₃ i hi)
    refine le_trans ?_ (Finset.single_le_sum hnn hj)
    rw [mul_assoc]
    exact mul_le_mul h₁.le h₂ (mul_nonneg hc.le (planeSq_nonneg v)) (ha0 j hj _)

end WebFoams
