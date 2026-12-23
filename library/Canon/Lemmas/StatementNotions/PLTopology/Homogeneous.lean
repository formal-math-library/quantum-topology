/-
Homogeneous piecewise-linear maps.
-/
import Canon.Lemmas.StatementNotions.PLTopology.Affine

/-!
# Homogeneous piecewise-linear maps

Near a point a piecewise-linear map is affine on each ray from the point.  So a homogeneous
piecewise-linear map is, near the point, affine in the direction of the point.

## Main results

* `PLTopology.eventually_apply_lineMap`: the map on the rays.
* `PLTopology.eventually_apply_add_smul`: the homogeneous case.
-/

open Set Filter Topology PiecewiseLinear

namespace PLTopology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E} {x : E}

/-- A map that is piecewise linear near `x` is affine on short segments that begin at `x`. -/
theorem eventually_apply_lineMap (hf : IsPLOn f U) (hU : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1,
      f (AffineMap.lineMap x y t) = AffineMap.lineMap (f x) (f y) t := by
  classical
  obtain ⟨hc, A, hA⟩ := hf
  have h : ∀ᶠ y in 𝓝 x, ∀ a ∈ A, a x ≠ f x → a y ≠ f y := by
    refine (eventually_all_finset A).2 fun a _ => ?_
    by_cases hax : a x = f x
    · exact .of_forall fun y h => (h hax).elim
    · filter_upwards [(a.continuous_of_finiteDimensional.continuousAt.prodMk
        (hc.continuousAt hU)).eventually_mem
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hax)] with y hy _ using hy
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hU h)
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy t ht
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x y t ∈ Metric.ball x ε := fun t ht =>
    (convex_ball x ε).lineMap_mem (Metric.mem_ball_self hε) hy ht
  rcases ht.1.eq_or_lt with rfl | h0
  · simp
  have : PreconnectedSpace (Ioc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioc
  have : Nonempty (Ioc (0 : ℝ) 1) := ⟨⟨1, by simp⟩⟩
  have hcont : Continuous fun t : Ioc (0 : ℝ) 1 => f (AffineMap.lineMap x y (t : ℝ)) :=
    hc.comp_continuous (by fun_prop) fun t => (hball (hseg t ⟨t.2.1.le, t.2.2⟩)).1
  obtain ⟨a, ha, hfa⟩ := exists_eq_of_selection hcont {a ∈ A | a x = f x}
    (g := fun a t => a (AffineMap.lineMap x y (t : ℝ)))
    (fun a _ => a.continuous_of_finiteDimensional.comp (by fun_prop)) (fun t => by
      obtain ⟨hU', h'⟩ := hball (hseg t ⟨t.2.1.le, t.2.2⟩)
      obtain ⟨a, ha, hfa⟩ := hA _ hU'
      exact ⟨a, Finset.mem_filter.2 ⟨ha, by_contra fun hax => h' a ha hax hfa.symm⟩, hfa⟩)
    fun a ha b hb => by
      have hab : a x = b x := (Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm
      simp only [AffineMap.apply_lineMap, hab]
      by_cases h : a y = b y
      · exact .inl fun _ => by rw [h]
      · exact .inr fun t ht => h (by simpa [AffineMap.lineMap_apply, t.2.1.ne'] using ht)
  have h1 := hfa ⟨1, by simp⟩
  have h2 := hfa ⟨t, h0, ht.2⟩
  rw [AffineMap.lineMap_apply_one] at h1
  rw [h2, AffineMap.apply_lineMap, ← h1, (Finset.mem_filter.1 ha).2]

/-- **A homogeneous piecewise-linear map is affine in the direction of the point.** -/
theorem eventually_apply_add_smul (hf : IsPLOn f U) (hU : U ∈ 𝓝 x)
    (h : ∀ t : ℝ, 0 < t → ∀ y, f (t • y) = t • f y) :
    ∀ᶠ p : E × ℝ in 𝓝 (x, 0), f (p.1 + p.2 • x) = f p.1 + p.2 • f x := by
  have key : ∀ y, (∀ t ∈ Icc (0 : ℝ) 1,
      f (AffineMap.lineMap x y t) = AffineMap.lineMap (f x) (f y) t) →
      ∀ s : ℝ, 0 ≤ s → f (y + s • x) = f y + s • f x := fun y hy s hs => by
    have h1 : 0 < 1 + s := by linarith
    have h2 := hy (1 + s)⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
    have h3 : y + s • x = (1 + s) • AffineMap.lineMap x y (1 + s)⁻¹ := by
      rw [AffineMap.lineMap_apply_module, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ h1.ne',
        mul_one_sub, mul_inv_cancel₀ h1.ne', one_smul, add_sub_cancel_left, add_comm]
    rw [h3, h _ h1, h2, AffineMap.lineMap_apply_module, smul_add, smul_smul, smul_smul,
      mul_inv_cancel₀ h1.ne', mul_one_sub, mul_inv_cancel₀ h1.ne', one_smul, add_sub_cancel_left,
      add_comm]
  have h1 := eventually_apply_lineMap hf hU
  have h2 : Tendsto (fun p : E × ℝ => p.1 + p.2 • x) (𝓝 (x, 0)) (𝓝 x) := by
    have : Continuous fun p : E × ℝ => p.1 + p.2 • x := by fun_prop
    simpa using this.tendsto (x, 0)
  filter_upwards [continuousAt_fst.eventually h1, h2.eventually h1] with p hp hp'
  rcases le_total 0 p.2 with h0 | h0
  · exact key _ hp _ h0
  · have h3 := key _ hp' (-p.2) (neg_nonneg.2 h0)
    rw [neg_smul, neg_smul, add_neg_cancel_right] at h3
    rw [h3, neg_add_cancel_right]

end PLTopology
