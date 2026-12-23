/-
Smooth approximations of the join coordinate.
-/
import Canon.Lemmas.RegularNeighbourhood.Join
import Canon.Lemmas.RegularNeighbourhood.Smoothing

/-!
# Smooth approximations of the join coordinate

The weight of the points around a full subpolyhedron `X` is Lipschitz.  On a compact set between `X`
and the opposite simplices it has smooth approximations that increase towards `X` along the join
lines.

## Main results

* `ComparisonTheorems.RegularNeighbourhood.IsFullNeighbourhood.exists_lipschitzWith_weight`
* `ComparisonTheorems.RegularNeighbourhood.IsFullNeighbourhood.exists_smooth_weight`
-/

open Filter Geometry Geometry.SimplicialComplex Metric Set Topology
open scoped ContDiff NNReal

namespace ComparisonTheorems.RegularNeighbourhood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {X : Set E}

/-- The weight is Lipschitz. -/
theorem IsFullNeighbourhood.exists_lipschitzWith_weight (h : IsFullNeighbourhood K X) :
    ∃ M : ℝ≥0, LipschitzWith M (weight K X) := by
  -- on each simplex the weight is affine
  have haff : ∀ s : K.faces, ∃ M : ℝ≥0, ∀ x ∈ convexHull ℝ ((s : Finset E) : Set E),
      ∀ z ∈ convexHull ℝ ((s : Finset E) : Set E), |weight K X z - weight K X x| ≤ M * ‖z - x‖ := by
    intro s
    obtain ⟨c, hc⟩ := exists_affineMap_coord s.2
    set A := (Finsupp.linearCombination ℝ (X.indicator 1 : E → ℝ)).comp c.linear
    refine ⟨‖A.toContinuousLinearMap‖₊, fun x hx z hz => ?_⟩
    have he : weight K X z - weight K X x = A.toContinuousLinearMap (z - x) := by
      rw [weight, weight, (hc x hx).1, (hc z hz).1, ← map_sub, ← vsub_eq_sub (c z), ←
        c.linearMap_vsub]
      rfl
    rw [he, ← Real.norm_eq_abs]
    exact A.toContinuousLinearMap.le_opNorm _
  choose M hM using haff
  have := h.finite.to_subtype
  have := Fintype.ofFinite K.faces
  refine ⟨∑ s, M s, lipschitzWith_of_eventually h.continuous_weight fun x => ?_⟩
  -- near a point only the simplices that contain it matter
  have hnear : ∀ᶠ z in 𝓝 x, ∀ s : K.faces, z ∈ convexHull ℝ ((s : Finset E) : Set E) →
      x ∈ convexHull ℝ ((s : Finset E) : Set E) := by
    rw [eventually_all]
    intro s
    by_cases hx : x ∈ convexHull ℝ ((s : Finset E) : Set E)
    · exact Eventually.of_forall fun _ _ => hx
    · filter_upwards [(s.1.finite_toSet.isClosed_convexHull ℝ).isOpen_compl.mem_nhds hx] with z hz
        using fun hz' => absurd hz' hz
  have hle : ∀ z, z ∈ K.space → (∀ s : K.faces, z ∈ convexHull ℝ ((s : Finset E) : Set E) →
      x ∈ convexHull ℝ ((s : Finset E) : Set E)) →
      |weight K X z - weight K X x| ≤ (∑ s, M s : ℝ≥0) * ‖z - x‖ := fun z hz hzx => by
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.1 hz
    refine (hM ⟨s, hs⟩ x (hzx ⟨s, hs⟩ hzs) z hzs).trans ?_
    gcongr
    exact Finset.single_le_sum (f := M) (fun _ _ => zero_le) (Finset.mem_univ _)
  by_cases hx : weight K X x = 0
  · filter_upwards [hnear] with z hz
    by_cases hzK : z ∈ K.space
    · exact hle z hzK hz
    · rw [weight_of_notMem hzK, hx, sub_self, abs_zero]
      positivity
  · filter_upwards [hnear, mem_interior_iff_mem_nhds.1 (h.mem_interior hx)] with z hz hzK
    exact hle z hzK hz

/-- **Smooth approximations of the weight.**  Between `X` and the opposite simplices the
approximation increases towards `X` along the join lines. -/
theorem IsFullNeighbourhood.exists_smooth_weight (h : IsFullNeighbourhood K X) {C : Set E}
    (hC : IsCompact C) (hCX : ∀ x ∈ C, weight K X x ∈ Ioo (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ x, |g x - weight K X x| ≤ η) ∧
      ∀ x ∈ C, 0 < fderiv ℝ g x (part K X x - weight K X x • x) := by
  obtain ⟨M, hM⟩ := h.exists_lipschitzWith_weight
  set D : E → E := fun x => part K X x - weight K X x • x
  have hD : Continuous D := h.continuous_part.sub (h.continuous_weight.smul continuous_id)
  -- balls on which the weight is affine in one direction, which hardly differs from the others
  have hball : ∀ x : C, ∃ r > 0, ∀ z ∈ ball (x : E) r, (∀ t : ℝ, |t| ≤ 1 / 2 →
      weight K X (z + t • D x) = weight K X z + t * (weight K X x * (1 - weight K X x))) ∧
      (M : ℝ) * ‖D z - D x‖ < weight K X x * (1 - weight K X x) := fun x => by
    have hx := hCX x x.2
    have h1 : ∀ᶠ z in 𝓝 (x : E), (M : ℝ) * ‖D z - D x‖ < weight K X x * (1 - weight K X x) := by
      have hc : Continuous fun z => (M : ℝ) * ‖D z - D x‖ := by fun_prop
      refine hc.continuousAt.eventually_lt continuousAt_const ?_
      simpa using mul_pos hx.1 (sub_pos.2 hx.2)
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 ((h.eventually_weight_add x).and h1)
    exact ⟨r, hr, hr'⟩
  choose r hr hball using hball
  obtain ⟨δ, hδ, hδC⟩ := lebesgue_number_lemma_of_metric (c := fun x : C => ball (x : E) (r x)) hC
    (fun _ => isOpen_ball) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr _)⟩
  set ε := min δ (η / (M + 1))
  have hM1 : (0 : ℝ) < M + 1 := by positivity
  have hε : 0 < ε := lt_min hδ (div_pos hη hM1)
  obtain ⟨g, hg, hg1, hg2⟩ := exists_smoothing h.continuous_weight hε
  refine ⟨g, hg, ?_, fun x => ?_, fun x hx => ?_⟩
  · -- the approximation vanishes away from the polyhedron
    refine HasCompactSupport.intro (K := cthickening ε K.space) ?_ fun x hx => ?_
    · exact (h.finite.isCompact_biUnion fun s _ =>
        s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).cthickening
    · have h0 := hg1 x 0 0 fun z hz => by
        rw [weight_of_notMem fun hzK => hx (mem_cthickening_of_dist_le x z ε _ hzK
          (mem_ball'.1 hz).le), sub_self, abs_zero]
      rwa [sub_zero, abs_nonpos_iff] at h0
  · refine hg1 x _ _ fun z hz => ?_
    rw [← Real.dist_eq]
    refine (hM.dist_le_mul z x).trans ?_
    have h1 : dist z x ≤ η / (M + 1) := (mem_ball.1 hz).le.trans (min_le_right _ _)
    rw [le_div_iff₀ hM1] at h1
    nlinarith [dist_nonneg (x := z) (y := x)]
  · obtain ⟨x₀, hx₀⟩ := hδC x hx
    have hxx₀ := hball x₀ x (hx₀ (mem_ball_self hδ))
    set c := weight K X (x₀ : E) * (1 - weight K X (x₀ : E))
    have hdiff : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
    -- the derivative in the direction of the nearby join line
    have h1 : fderiv ℝ g x (D x₀) = c := by
      have h2 : HasDerivAt (fun t : ℝ => g (x + t • D x₀)) (fderiv ℝ g x (D x₀)) 0 := by
        have h3 : HasDerivAt (fun t : ℝ => x + t • D x₀) (D x₀) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (D x₀)).const_add x
        have h4 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • D x₀) := by
          simpa using hdiff.hasFDerivAt
        exact h4.comp_hasDerivAt 0 h3
      have h5 : (fun t : ℝ => g (x + t • D x₀)) =ᶠ[𝓝 0] fun t => g x + t * c := by
        filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_half_pos] with t ht
        have h6 := hg2 x (t • D x₀) (t * c) 0 fun z hz => by
          rw [(hball x₀ z (hx₀ (ball_subset_ball (min_le_left _ _) hz))).1 t (by simpa using ht),
            add_sub_cancel_left, sub_self, abs_zero]
        rw [abs_nonpos_iff] at h6
        linarith
      have h7 : HasDerivAt (fun t : ℝ => g x + t * c) c 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add (g x)
      exact (h2.congr_of_eventuallyEq h5.symm).unique h7
    have hgM : LipschitzWith M g := LipschitzWith.of_dist_le_mul fun y z => by
      have h2 := hg2 z (y - z) 0 (M * dist y z) fun u _ => by
        rw [sub_zero, ← Real.dist_eq]
        refine (hM.dist_le_mul _ _).trans_eq ?_
        rw [dist_self_add_left, dist_eq_norm]
      rwa [sub_zero, add_sub_cancel, ← Real.dist_eq] at h2
    have h2 : |fderiv ℝ g x (D x - D x₀)| ≤ M * ‖D x - D x₀‖ :=
      ((fderiv ℝ g x).le_opNorm _).trans (by gcongr; exact norm_fderiv_le_of_lipschitz ℝ hgM)
    have h3 : fderiv ℝ g x (D x) = c + fderiv ℝ g x (D x - D x₀) := by
      rw [← h1, ← map_add, add_sub_cancel]
    change 0 < fderiv ℝ g x (D x)
    rw [h3]
    linarith [neg_abs_le (fderiv ℝ g x (D x - D x₀)), hxx₀.2]

end ComparisonTheorems.RegularNeighbourhood
