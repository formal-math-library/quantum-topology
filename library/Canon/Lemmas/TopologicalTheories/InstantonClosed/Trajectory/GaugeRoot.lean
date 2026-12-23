/-
Square roots of gauge transformations which move an irreducible connection little.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeLimit

/-!
# Square roots of small gauge transformations

A gauge transformation which moves an irreducible connection little is near `1` or near `-1`.  So
the transform is the one by the square of a gauge transformation which moves the connection
little too.

* `FarTopology.InstantonClosed.exists_radius_gauge_near_one`: near `1` up to sign.
* `FarTopology.InstantonClosed.exists_radius_gauge_root`: the square root.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {β : Form M}

/-- **A gauge transformation which moves an irreducible connection little is near `1`**, up to a
sign. -/
theorem exists_radius_gauge_near_one (hβ : IsConnection β) (hirr : IsIrreducible e β) {η : ℝ}
    (hη : 0 < η) :
    ∃ δ > 0, ∀ k ∈ gaugeGroup M, (∀ i x, ‖gaugeTransform e k β i x - β i x‖ ≤ δ) →
      ∃ s ∈ gaugeGroup M, gaugeTransform e s β = gaugeTransform e k β ∧ ∀ x, ‖s x - 1‖ ≤ η := by
  by_contra! h
  choose k hk hkd hbad using fun n : ℕ => h _ (Nat.one_div_pos_of_nat (n := n) (α := ℝ))
  have hto : ∀ i, TendstoUniformly (fun n => gaugeTransform e (k n) β i) (β i) atTop := fun i =>
    Metric.tendstoUniformly_iff.2 fun ε hε => by
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds hε)] with n hn x
      rw [dist_eq_norm, norm_sub_rev]
      exact (hkd n i x).trans_lt hn
  obtain ⟨ψ, -, g₀, hg₀, hlim, hfix⟩ := exists_subseq_gauge_tendstoUniformly hβ hβ hk hto
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformly_iff.1 hlim η hη)).exists
  rcases hirr g₀ hg₀ hfix with rfl | rfl
  · obtain ⟨x, hx⟩ := hbad (ψ n) _ (hk _) rfl
    have h1 := hn x
    rw [Pi.one_apply, dist_eq_norm, norm_sub_rev] at h1
    linarith
  · have hneg : (fun x => -k (ψ n) x) ∈ gaugeGroup M :=
      ⟨(hk _).1.neg, fun x => by rw [norm_neg, (hk _).2 x]⟩
    obtain ⟨x, hx⟩ := hbad (ψ n) _ hneg (by
      funext i x
      have hd : e.deriv i (fun y => -k (ψ n) y) x = -e.deriv i (k (ψ n)) x := by
        have h0 := e.deriv_fun_mul i (p := fun _ => (-1 : ℍ[ℝ])) mdifferentiableAt_const
          (((hk (ψ n)).1 x).mdifferentiableAt (by simp))
        simpa [OrientedFrame.deriv, Manifold.frameDeriv_fun_const] using h0
      simp [gaugeTransform, hd, inv_neg])
    have h1 := hn x
    rw [Pi.neg_apply, Pi.one_apply, dist_eq_norm] at h1
    rw [show -k (ψ n) x - 1 = -1 - k (ψ n) x by abel] at hx
    linarith

/-- **A square root.**  Transforms near an irreducible connection are transforms by squares of
gauge transformations which move it little. -/
theorem exists_radius_gauge_root (hβ : IsConnection β) (hirr : IsIrreducible e β) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ k ∈ gaugeGroup M, (∀ i x, ‖gaugeTransform e k β i x - β i x‖ ≤ δ) →
      ∃ h ∈ gaugeGroup M, gaugeTransform e h (gaugeTransform e h β) = gaugeTransform e k β ∧
        ∀ i x, ‖gaugeTransform e h β i x - β i x‖ ≤ ε := by
  choose B hB using fun i =>
    isCompact_univ.exists_bound_of_continuousOn (hβ i).1.continuous.continuousOn
  set C := ∑ i, |B i| + 1
  have hC : ∀ i x, ‖β i x‖ ≤ C := fun i x => ((hB i x trivial).trans (le_abs_self _)).trans
    ((Finset.single_le_sum (f := fun i => |B i|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one))
  have hC0 : 0 < C := by positivity
  set N : ℍ[ℝ] → ℍ[ℝ] := fun p => ‖p‖⁻¹ • p
  have hN : ∀ p : ℍ[ℝ], p ≠ 0 → ContDiffAt ℝ ∞ N p := fun p hp =>
    ((contDiffAt_norm ℝ hp).inv (norm_ne_zero_iff.2 hp)).smul contDiffAt_id
  have h2 : (1 : ℍ[ℝ]) + 1 ≠ 0 := fun h => by
    have h' := congrArg (fun q : ℍ[ℝ] => q.re) h
    simp only [Quaternion.re_add, Quaternion.re_one, Quaternion.re_zero] at h'
    linarith
  have hN1 : N (1 + 1) = 1 := by
    show ‖(1 : ℍ[ℝ]) + 1‖⁻¹ • ((1 : ℍ[ℝ]) + 1) = 1
    rw [show (1 : ℍ[ℝ]) + 1 = (2 : ℝ) • (1 : ℍ[ℝ]) from (two_smul ℝ _).symm, norm_smul, norm_one,
      smul_smul]
    norm_num
  set ρ := min (1 / 2) (ε / (8 * C))
  have hρ : 0 < ρ := lt_min one_half_pos (by positivity)
  obtain ⟨η₀, hη₀, hNρ⟩ := Metric.continuousAt_iff.1
    ((hN _ h2).continuousAt.comp (f := fun p : ℍ[ℝ] => 1 + p) (x := 1)
      (continuous_const.add continuous_id).continuousAt) ρ hρ
  set η := min (η₀ / 2) (min 1 (ε / (16 * C)))
  have hη : 0 < η := lt_min (half_pos hη₀) (lt_min one_pos (by positivity))
  obtain ⟨δ₀, hδ₀, hs⟩ := exists_radius_gauge_near_one hβ hirr hη
  refine ⟨min δ₀ (ε / 8), lt_min hδ₀ (by positivity), fun k hk hkd => ?_⟩
  obtain ⟨s, hsg, hsk, hs1⟩ := hs k hk fun i x => (hkd i x).trans (min_le_left _ _)
  have hne : ∀ x, (1 : ℍ[ℝ]) + s x ≠ 0 := fun x h0 => by
    have h1 : ‖s x - 1‖ ≤ 1 := (hs1 x).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [show s x = -1 from (neg_eq_of_add_eq_zero_right h0).symm,
      show (-1 : ℍ[ℝ]) - 1 = -((2 : ℝ) • (1 : ℍ[ℝ])) by rw [two_smul]; abel, norm_neg,
      norm_smul] at h1
    norm_num at h1
  set h : M → ℍ[ℝ] := fun x => N (1 + s x)
  have hhs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ h := fun x =>
    ContDiffAt.comp_contMDiffAt (g := N) (f := fun y => 1 + s y) (hN _ (hne x))
      (contMDiffAt_const.add (hsg.1 x))
  have hhg : h ∈ gaugeGroup M := ⟨hhs, fun x => by
    simp only [h, N, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne x))]⟩
  have hsq : (fun x => h x * h x) = s := funext fun x => by
    have hn : ‖(1 : ℍ[ℝ]) + s x‖ ≠ 0 := norm_ne_zero_iff.2 (hne x)
    have h1 : ((1 : ℍ[ℝ]) + s x) * (1 + s x) = (‖(1 : ℍ[ℝ]) + s x‖ ^ 2) • s x := by
      have hflip : s x * star (1 + s x) = 1 + s x := by
        rw [star_add, star_one, mul_add, mul_one, mul_star_of_mem_gaugeGroup hsg, add_comm]
      calc ((1 : ℍ[ℝ]) + s x) * (1 + s x) = s x * star (1 + s x) * (1 + s x) := by rw [hflip]
        _ = _ := by
          rw [mul_assoc, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
            Quaternion.mul_coe_eq_smul, sq]
    simp only [h, N, smul_mul_smul_comm, h1, smul_smul]
    rw [show ‖(1 : ℍ[ℝ]) + s x‖⁻¹ * ‖(1 : ℍ[ℝ]) + s x‖⁻¹ * ‖(1 : ℍ[ℝ]) + s x‖ ^ 2 = 1 by
      field_simp, one_smul]
  refine ⟨h, hhg, by rw [← gaugeTransform_mul e hhg hhg, hsq, hsk], fun i x => ?_⟩
  have hh1 : ‖h x - 1‖ ≤ ρ := by
    have h1 : dist (s x) 1 < η₀ := by
      rw [dist_eq_norm]
      exact (hs1 x).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη₀))
    have h3 := hNρ h1
    rw [Function.comp_apply, Function.comp_apply, hN1, dist_eq_norm] at h3
    exact h3.le
  have hds : ‖e.deriv i s x‖ ≤ min δ₀ (ε / 8) + 2 * C * η := by
    rw [deriv_eq_of_gaugeTransform hsg β, hsk,
      show s x * gaugeTransform e k β i x - β i x * s x =
        s x * (gaugeTransform e k β i x - β i x) + ((s x - 1) * β i x - β i x * (s x - 1)) by
          noncomm_ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans ?_))
    · rw [norm_mul, hsg.2 x, one_mul]
      exact hkd i x
    · rw [norm_mul, norm_mul]
      nlinarith [hs1 x, hC i x, norm_nonneg (s x - 1), norm_nonneg (β i x)]
  have hdh : ‖e.deriv i h x‖ ≤ ‖e.deriv i s x‖ := by
    have hd : e.deriv i s x = e.deriv i h x * h x + h x * e.deriv i h x := by
      rw [← hsq]
      exact (e.deriv_fun_mul i ((hhs x).mdifferentiableAt (by simp))
        ((hhs x).mdifferentiableAt (by simp))).trans (add_comm _ _)
    set v := e.deriv i h x
    have h1 := norm_sub_le (v * h x + h x * v) (v * (h x - 1) + (h x - 1) * v)
    rw [show v * h x + h x * v - (v * (h x - 1) + (h x - 1) * v) = (2 : ℝ) • v by
      rw [two_smul]; noncomm_ring, norm_smul, Real.norm_two, ← hd] at h1
    have h3 : ‖v * (h x - 1) + (h x - 1) * v‖ ≤ ‖v‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      nlinarith [norm_nonneg v, hh1.trans (min_le_left (1 / 2) _)]
    linarith
  have hx : gaugeTransform e h β i x - β i x =
      star (h x) * ((β i x * (h x - 1) - (h x - 1) * β i x) + e.deriv i h x) := by
    simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hhg]
    conv_lhs => arg 2; rw [← one_mul (β i x), ← star_mul_of_mem_gaugeGroup hhg x]
    noncomm_ring
  rw [hx, norm_mul, norm_star, hhg.2 x, one_mul]
  refine (norm_add_le _ _).trans (le_trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    (norm_mul_le _ _) (norm_mul_le _ _))) (hdh.trans hds)) ?_)
  have e1 : ρ * C ≤ ε / 8 := by
    have := (le_div_iff₀ (show (0 : ℝ) < 8 * C by positivity)).1
      (min_le_right (1 / 2) (ε / (8 * C)))
    linarith
  have e2 : η * C ≤ ε / 16 := by
    have := (le_div_iff₀ (show (0 : ℝ) < 16 * C by positivity)).1
      ((min_le_right (η₀ / 2) _).trans (min_le_right 1 (ε / (16 * C))))
    linarith
  have e3 := min_le_right δ₀ (ε / 8)
  nlinarith [mul_le_mul hh1 (hC i x) (norm_nonneg _) hρ.le]

end FarTopology.InstantonClosed

end
