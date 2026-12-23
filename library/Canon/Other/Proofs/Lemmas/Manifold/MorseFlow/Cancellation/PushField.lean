import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Cancellation.Avoidance

/-!
# Pushing the field down a branch

In the thin tube about a branch the field can be pushed down the axis so that a combination of the
squared distance to the axis and of the height rises along it at a positive rate. A flow with such a
field leaves the tube within a bounded time.

## Main results

* `CancellingChart.exists_axialPush`: the push;
* `CancellingChart.exists_leave_time`: orbits of a pushed field leave the tube.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon

open MorseDynamics

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- An orbit read in a chart follows the field read there. -/
theorem IsFlowOf.hasDerivAt_chart {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {φ : ℝ → M → M} {X : M → EuclideanSpace ℝ (Fin n)} (hφ : IsFlowOf φ X)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {x : M} {t : ℝ} (ht : φ t x ∈ e.source) :
    HasDerivAt (fun r => e (φ r x)) (chartVelocity e X (e (φ t x))) t := by
  have h := ((mdifferentiable_chart he).mdifferentiableAt ht).hasMFDerivAt.comp t
    (hφ.isIntegralCurve x t)
  rw [hasMFDerivAt_iff_hasFDerivAt] at h
  have h1 : HasFDerivAt (fun r => e (φ r x))
      ((differential (𝓡 n) (𝓡 n) e (φ t x)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ t x)))) t := h
  rw [chartVelocity, e.left_inv ht]
  simpa using h1.hasDerivAt

namespace CancellingChart

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M} {p q p' : M.carrier}
  (P : CancellingChart H p q p') {δ : ℝ}

/-- A change of the field supported inside the thin tube and parallel to the axis after which a
combination of the squared distance to the axis and of the height rises at a positive rate. -/
theorem exists_axialPush (hδ : 0 < δ) (hδη : δ ≤ P.radius) :
    ∃ (w : Space → Space) (K₀ : Set Space) (L κ : ℝ), ContDiff ℝ ∞ w ∧ IsCompact K₀ ∧
      K₀ ⊆ P.core δ ∧ (∀ y ∈ K₀, y 0 ∈ Ioo (-(P.radius / 2)) (4 + P.radius / 2)) ∧
      (∀ y ∉ K₀, w y = 0) ∧
      (∀ y, perp (chartVelocity P.chart H.field y + w y) =
        perp (chartVelocity P.chart H.field y)) ∧ 0 ≤ L ∧ 0 < κ ∧
      ∀ y ∈ P.core δ, κ ≤ L * ⟪perp y, perp (chartVelocity P.chart H.field y)⟫ -
        (chartVelocity P.chart H.field y + w y) 0 := by
  set e := P.chart
  set η := P.radius
  have hη := P.radius_pos
  set v := chartVelocity e H.field
  have hvc : ContinuousOn v e.target := continuousOn_chartVelocity P.mem_atlas H.contMDiff_field
  set K := P.core δ
  have hKtube : K ⊆ cancellingTube η := P.core_subset_tube hδη
  have hKt : K ⊆ e.target := P.core_subset_target hδη
  have hKc : IsCompact K := P.isCompact_core
  -- the push
  obtain ⟨c₀, hc₀⟩ := (isCompact_Icc (a := -(η / 2)) (b := 4 + η / 2)).exists_bound_of_continuousOn
    (f := fun u => v (EuclideanSpace.single 0 u) 0)
    (((EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn
      (hvc.comp (s := Icc (-(η / 2)) (4 + η / 2)) continuous_single_zero.continuousOn
        fun u hu => P.tube_subset (P.single_mem_tube
          ⟨by linarith [hu.1], by linarith [hu.2]⟩))))
  let ρ : ContDiffBump (2 : ℝ) := ⟨2, 2 + η / 4, two_pos, by linarith⟩
  let χ : ContDiffBump (0 : Space) := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
  set w : Space → Space := fun y =>
    (-(max c₀ 0 + 1) * ρ (y 0) * χ (perp y)) • EuclideanSpace.single 0 1
  set K₀ : Set Space := {y | y 0 ∈ Icc (-(η / 4)) (4 + η / 4) ∧ ‖perp y‖ ≤ δ / 2}
  have hK₀ : K₀ ⊆ K := fun y hy =>
    ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, hy.2.trans (by linarith)⟩
  have hK₀c : IsCompact K₀ := hKc.of_isClosed_subset
    ((isClosed_Icc.preimage (by fun_prop : Continuous fun y : Space => y 0)).inter
      (isClosed_le continuous_perp.norm continuous_const)) hK₀
  have hw0 : ∀ y ∉ K₀, w y = 0 := fun y hy => by
    simp only [w]
    by_cases hy0 : y 0 ∈ Icc (-(η / 4)) (4 + η / 4)
    · rw [χ.zero_of_le_dist, mul_zero, zero_smul]
      rw [dist_zero_right]
      exact (not_le.1 fun h => hy ⟨hy0, h⟩).le
    · rw [ρ.zero_of_le_dist, mul_zero, zero_mul, zero_smul]
      rw [Real.dist_eq, le_abs]
      rcases not_and_or.1 hy0 with h | h <;> rw [not_le] at h
      · right; change 2 + η / 4 ≤ _; linarith
      · left; change 2 + η / 4 ≤ _; linarith
  have hwc : ContDiff ℝ ∞ w := by
    have hp0 : ContDiff ℝ ∞ fun y : Space => y 0 := contDiff_euclidean.1 contDiff_id 0
    refine (((contDiff_const.mul (ρ.contDiff.comp hp0)).mul (χ.contDiff.comp ?_))).smul
      contDiff_const
    exact contDiff_id.sub (hp0.smul contDiff_const)
  have hperpw : ∀ y, perp (v y + w y) = perp (v y) := fun y => by
    simp [w, perp, add_smul]
  -- the height rising along the changed field in the tube
  have hV'c : ContinuousOn (fun y => v y + w y) K := (hvc.mono hKt).add hwc.continuous.continuousOn
  have hinner0 : ∀ y ∈ K, 0 ≤ ⟪perp y, perp (v y)⟫ := fun y hy => by
    by_cases h : perp y = 0
    · simp [h]
    · exact (P.inner_pos y (hKtube hy) h).le
  have hbad : ∀ y ∈ K, 0 ≤ (v y + w y) 0 → perp y ≠ 0 := by
    intro y hy h0 hyp
    have hys : y = EuclideanSpace.single 0 (y 0) := by
      simpa [hyp, smul_single_one] using (smul_single_add_perp y).symm
    have hχ : χ (perp y) = 1 := χ.one_of_mem_closedBall (by simp [hyp, χ.rIn_pos.le])
    have hw' : (v y + w y) 0 = v y 0 - (max c₀ 0 + 1) * ρ (y 0) := by
      simp [w, hχ]
      ring
    rw [hw'] at h0
    by_cases h4 : y 0 ∈ Icc (0 : ℝ) 4
    · have hρ : ρ (y 0) = 1 := ρ.one_of_mem_closedBall (by
        rw [mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> show _ ≤ _ <;> simp [ρ] <;> linarith [h4.1, h4.2])
      have hb := hc₀ (y 0) hy.1
      rw [Real.norm_eq_abs, ← hys] at hb
      rw [hρ, mul_one] at h0
      linarith [le_abs_self (v y 0), le_max_left c₀ 0]
    · have hneg := P.velocity_neg y (hKtube hy) hyp (by
        rcases not_and_or.1 h4 with h | h
        · exact Or.inl (not_le.1 h)
        · exact Or.inr (not_le.1 h))
      have : 0 ≤ (max c₀ 0 + 1) * ρ (y 0) := mul_nonneg (by positivity) ρ.nonneg
      have hneg' : v y 0 < 0 := hneg
      linarith
  have hcont0 : ContinuousOn (fun y => (v y + w y) 0) K :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hV'c
  have hcinner : ContinuousOn (fun y => ⟪perp y, perp (v y)⟫) K :=
    (continuous_perp.continuousOn).inner (continuous_perp.comp_continuousOn (hvc.mono hKt))
  have hKbad : IsCompact (K ∩ (fun y => (v y + w y) 0) ⁻¹' Ici 0) :=
    hKc.of_isClosed_subset (hcont0.preimage_isClosed_of_isClosed hKc.isClosed isClosed_Ici)
      inter_subset_left
  obtain ⟨m, hm, hm'⟩ := hKbad.exists_forall_le' (hcinner.mono inter_subset_left)
    (a := 0) fun y hy => P.inner_pos y (hKtube hy.1) (hbad y hy.1 hy.2)
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcont0
  set L := (max C 0 + 1) / m
  have hL : 0 ≤ L := by positivity
  have hposK : ∀ y ∈ K, 0 < L * ⟪perp y, perp (v y)⟫ - (v y + w y) 0 := by
    intro y hy
    rcases lt_or_ge ((v y + w y) 0) 0 with h | h
    · linarith [mul_nonneg hL (hinner0 y hy)]
    · have h1 : max C 0 + 1 ≤ L * ⟪perp y, perp (v y)⟫ := by
        calc max C 0 + 1 = L * m := (div_mul_cancel₀ _ hm.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (hm' y ⟨hy, h⟩) hL
      have := hC y hy
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self ((v y + w y) 0), le_max_left C 0]
  obtain ⟨κ, hκ, hκ'⟩ := hKc.exists_forall_le'
    (show ContinuousOn (fun y => L * ⟪perp y, perp (v y)⟫ - (v y + w y) 0) K from
      (continuousOn_const.mul hcinner).sub hcont0) (a := 0) hposK
  exact ⟨w, K₀, L, κ, hwc, hK₀c, hK₀,
    fun y hy => ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, hw0, hperpw, hL, hκ, hκ'⟩

/-- The orbits of a field along which that combination rises leave the thin tube within a bounded
time. -/
theorem exists_leave_time (hδη : δ ≤ P.radius) (hδ : 0 < δ) {ψ : ℝ → M.carrier → M.carrier}
    {Y : M.carrier → Space} (hψ : IsFlowOf ψ Y) {L κ : ℝ} (hL : 0 ≤ L) (hκ : 0 < κ)
    (hrise : ∀ y ∈ P.core δ, κ ≤ L * ⟪perp y, perp (chartVelocity P.chart Y y)⟫ -
      chartVelocity P.chart Y y 0) :
    ∃ T, 0 < T ∧ ∀ y, ∃ r ∈ Icc (0 : ℝ) T, ψ r y ∉ P.region δ := by
  set e := P.chart
  set η := P.radius
  have hη := P.radius_pos
  set T := (L / 2 * δ ^ 2 + (4 + η)) / κ + 1
  refine ⟨T, by positivity, fun y => ?_⟩
  by_contra hall
  push Not at hall
  set g := fun r => L / 2 * ‖perp (e (ψ r y))‖ ^ 2 - e (ψ r y) 0
  have hd : ∀ r ∈ Icc (0 : ℝ) T, ∃ g', κ ≤ g' ∧ HasDerivAt g g' r := by
    intro r hr
    obtain ⟨hs, hk⟩ := (P.mem_region_iff hδη).1 (hall r hr)
    have hc := hψ.hasDerivAt_chart P.mem_atlas hs
    have hc0 : HasDerivAt (fun r => e (ψ r y) 0)
        (chartVelocity e Y (e (ψ r y)) 0) r :=
      (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r hc
    refine ⟨_, hrise _ hk,
      (((hasDerivAt_perp hc).norm_sq.const_mul (L / 2)).sub hc0).congr_deriv ?_⟩
    ring
  have hT : 0 ≤ T := by positivity
  have hcont : ContinuousOn g (Icc 0 T) := fun r hr => by
    obtain ⟨g', -, hg⟩ := hd r hr
    exact hg.continuousAt.continuousWithinAt
  have hmv := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 T) hcont
    (fun r hr => by
      obtain ⟨g', -, hg⟩ := hd r (interior_subset hr)
      exact hg.differentiableAt.differentiableWithinAt)
    (C := κ) (fun r hr => by
      obtain ⟨g', hg', hg⟩ := hd r (interior_subset hr)
      rwa [hg.deriv]) 0 (left_mem_Icc.2 hT) T (right_mem_Icc.2 hT) hT
  obtain ⟨h01, h02⟩ := ((P.mem_region_iff hδη).1 (hall 0 (left_mem_Icc.2 hT))).2
  obtain ⟨hT1, hT2⟩ := ((P.mem_region_iff hδη).1 (hall T (right_mem_Icc.2 hT))).2
  have hsq : L / 2 * ‖perp (e (ψ T y))‖ ^ 2 ≤ L / 2 * δ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hT2 2) (by positivity)
  have hκT : κ * (T - 0) = L / 2 * δ ^ 2 + (4 + η) + κ := by
    simp only [T]
    field_simp
    ring
  simp only [g] at hmv
  rw [hκT] at hmv
  nlinarith [h01.1, h01.2, hT1.1, hT1.2, sq_nonneg ‖perp (e (ψ 0 y))‖,
    mul_nonneg (by positivity : (0 : ℝ) ≤ L / 2) (sq_nonneg ‖perp (e (ψ 0 y))‖)]

end CancellingChart

end Canon
