/-
Bounds for all derivatives of curvature on space-time regions from a curvature bound.
-/
import Canon.Lemmas.Riemannian.Global.BallVolume
import Canon.Lemmas.Riemannian.Surgery.Shi.BallEstimate

/-!
# Derivative bounds on regions of space-time

Where `|Rm|² ≤ B` on a compact set containing the unit ball about a point at one time, for the
times `[b - τ, T]`, Shi's estimates bound every `|∇ᵏ Rm|²` at the point for the times `[b, T]`.  For a sequence of flows
on an interval without a first time this turns bounds of the curvature at bounded distance into
bounds of all its derivatives at bounded distance.

* `Riemannian.ball_subset_ball_of_inner_le_ball`: balls of two metrics comparable on a ball.
* `Riemannian.Shi.exists_derivSq_le_region`: the bounds for one flow.
* `Riemannian.Shi.exists_eventually_derivSq_le`: the bounds along a sequence of flows.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set Filter MeasureTheory

set_option maxSynthPendingDepth 3

namespace Riemannian

section Metrics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g g' : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- If `g' ≤ c² g` on the `g'`-ball of radius `c r` about `p`, the `g`-ball of radius `r` about `p`
lies in it: a `g`-short path from `p` cannot leave it. -/
theorem ball_subset_ball_of_inner_le_ball {c : ℝ} (hc : 0 < c) {p : M} {r : ℝ}
    (h : ∀ y ∈ ball g' p (c * r), ∀ v : TangentSpace 𝓘(ℝ, E) y,
      g'.inner y v v ≤ c ^ 2 * g.inner y v v) : ball g p r ⊆ ball g' p (c * r) := by
  intro x hx
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ :
      ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = x ∧ ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1) ∧
        (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
        Manifold.pathELength 𝓘(ℝ, E) γ 0 1) < ENNReal.ofReal r := by
    let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    exact Manifold.exists_lt_of_riemannianEDist_lt hx
  by_contra hout
  set bad := Icc (0 : ℝ) 1 ∩ γ ⁻¹' (ball g' p (c * r))ᶜ
  have hclosed : IsClosed bad :=
    hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
      (isOpen_ball g' p (c * r)).isClosed_compl
  have hne : bad.Nonempty := ⟨1, right_mem_Icc.2 zero_le_one, by rwa [mem_preimage, hγ1]⟩
  have hτ := hclosed.csInf_mem hne (bddBelow_Icc.mono inter_subset_left)
  set τ := sInf bad
  refine hτ.2 ?_
  have hstay : ∀ s ∈ Ioo 0 τ, γ s ∈ ball g' p (c * r) := fun s hs => by
    by_contra hs'
    exact not_le.2 hs.2
      (csInf_le (bddBelow_Icc.mono inter_subset_left) ⟨⟨hs.1.le, hs.2.le.trans hτ.1.2⟩, hs'⟩)
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g'.toRiemannianMetric⟩
  refine lt_of_le_of_lt (Manifold.riemannianEDist_le_pathELength
    (hγ.mono (Icc_subset_Icc_right hτ.1.2)) hγ0 rfl hτ.1.1) ?_
  refine lt_of_le_of_lt ?_ ((ENNReal.ofReal_mul hc.le).symm ▸
    ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top hlen)
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (setLIntegral_mono' measurableSet_Ioo fun s hs => ?_)
    (lintegral_mono_set (Ioo_subset_Ioo_right hτ.1.2))
  rw [enorm_tangentSpace_eq g', enorm_tangentSpace_eq g, ← ENNReal.ofReal_mul hc.le]
  refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt (h _ (hstay s hs) _)).trans_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

end Metrics

namespace Shi

/-- **Derivative bounds on a region of space-time.** -/
theorem exists_derivSq_le_region (n : ℕ) (B : ℝ) {b T τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    ∃ C, ∀ {M : Type*} [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)) (t₀ : ℝ) (p : M) (K : Set M),
      IsRicciFlowOn g (Icc (b - τ) T) → t₀ ∈ Icc (b - τ) T → IsCompact K →
      ball (g t₀) p 1 ⊆ K →
      (∀ t ∈ Icc (b - τ) T, ∀ x ∈ K, Global.derivSq (g t) 0 x ≤ B) →
      ∀ j ≤ k, ∀ t ∈ Icc b T, Global.derivSq (g t) j p ≤ C := by
  set c := Real.exp (n * √B * |T - (b - τ)|) with hc
  have hc0 : 0 < c := Real.exp_pos _
  obtain ⟨C, hC⟩ := exists_derivSq_le_ball n B hτ (r₀ := c⁻¹ / 2) (R := c⁻¹) (by positivity)
    (half_lt_self (by positivity)) k
  refine ⟨C, fun {M} _ _ _ _ g t₀ p K hg ht₀ hK hball hB j hj t ht => ?_⟩
  have hsub : Icc (t - τ) t ⊆ Icc (b - τ) T := Icc_subset_Icc (by linarith [ht.1]) ht.2
  have hlast : t - τ + τ = t := sub_add_cancel t τ
  have hballs : ∀ s ∈ Icc (b - τ) T, ball (g s) p c⁻¹ ⊆ K := fun s hs => by
    refine (ball_subset_ball_of_inner_le_ball (g s) (g t₀) hc0 fun y hy v => ?_).trans ?_
    · have hyK : y ∈ K := by
        rw [mul_inv_cancel₀ hc0.ne'] at hy
        exact hball hy
      refine (inner_le_exp_mul hg (fun r hr => hB r hr y hyK) hs ht₀ v).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ ?_
      · rw [hc, ← Real.exp_nat_mul, Real.exp_le_exp]
        push_cast
        have : |t₀ - s| ≤ |T - (b - τ)| :=
          (abs_le.2 ⟨by linarith [hs.2, ht₀.1], by linarith [hs.1, ht₀.2]⟩).trans (le_abs_self _)
        have h := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 * (n * √B) by positivity)
        linarith
      · by_cases hv : v = 0
        · simp [hv]
        · exact ((g s).pos y v hv).le
    · rw [mul_inv_cancel₀ hc0.ne']
      exact hball
  have h := hC g (t - τ) p K
    (by
      rw [hlast]
      exact hg.mono hsub ordConnected_Icc (nontrivial_of_mem_mem_ne
        (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)))
    hK (by rw [hlast]; exact fun s hs => hballs s (hsub hs))
    (by rw [hlast]; exact fun s hs => hB s (hsub hs)) j hj p
    (mem_ball_self _ _ (by positivity))
  rwa [hlast] at h

variable {n : ℕ} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : M i => TangentSpace (𝓡 n) y)}
  {x : ∀ i, M i} {I : Set ℝ} {t₀ : ℝ}

/-- **Curvature bounds at bounded distance bound all derivatives at bounded distance**, along a
sequence of flows on an interval without a first time. -/
theorem exists_eventually_derivSq_le (hI : I.OrdConnected) (hleft : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (ht₀ : t₀ ∈ I)
    (hflow : ∀ b T, b < T → Icc b T ⊆ I → ∀ᶠ i in atTop, IsRicciFlowOn (g i) (Icc b T))
    (hcurv : ∀ (m : ℕ) b T, b < T → Icc b T ⊆ I → ∃ B, ∀ᶠ i in atTop, ∃ K, IsCompact K ∧
      ball (g i t₀) (x i) m ⊆ K ∧
      ∀ t ∈ Icc b T, ∀ y ∈ K, Global.derivSq (g i t) 0 y ≤ B)
    (m : ℝ) {b T : ℝ} (hsub : Icc b T ⊆ I) (k : ℕ) :
    ∃ C, ∀ᶠ i in atTop, ∀ y ∈ ball (g i t₀) (x i) m, ∀ t ∈ Icc b T,
      Global.derivSq (g i t) k y ≤ C := by
  rcases lt_or_ge T b with hTb | hbT
  · exact ⟨0, Eventually.of_forall fun i y _ t ht => absurd (ht.1.trans ht.2) (not_le.2 hTb)⟩
  set b' := min b t₀
  set T' := max T t₀
  have hb' : b' ∈ I := by
    rcases min_choice b t₀ with h | h <;> simp only [b', h]
    exacts [hsub (left_mem_Icc.2 hbT), ht₀]
  have hT' : T' ∈ I := by
    rcases max_choice T t₀ with h | h <;> simp only [T', h]
    exacts [hsub (right_mem_Icc.2 hbT), ht₀]
  obtain ⟨s, hs, hsb⟩ := hleft b' hb'
  have hsT : s < T' := hsb.trans_le ((min_le_left _ _).trans (hbT.trans (le_max_left _ _)))
  have hsub' : Icc s T' ⊆ I := hI.out hs hT'
  obtain ⟨m', hm'⟩ := exists_nat_gt (max m 0 + 1)
  obtain ⟨B, hB⟩ := hcurv m' s T' hsT hsub'
  obtain ⟨C, hC⟩ := exists_derivSq_le_region n B (b := b') (T := T') (sub_pos.2 hsb) k
  refine ⟨C, ?_⟩
  filter_upwards [hB, hflow s T' hsT hsub'] with i hK hg y hy t ht
  obtain ⟨K, hK, hKb, hKB⟩ := hK
  rw [← sub_sub_cancel b' s] at hg hKB
  refine hC (g i) t₀ y K hg ⟨?_, le_max_right _ _⟩ hK (fun z hz => hKb ?_) hKB k le_rfl t
    ⟨(min_le_left _ _).trans ht.1, ht.2.trans (le_max_left _ _)⟩
  · rw [sub_sub_cancel]
    exact hsb.le.trans (min_le_right _ _)
  · let _ : RiemannianBundle (fun y : M i => TangentSpace (𝓡 n) y) :=
      ⟨(g i t₀).toRiemannianMetric⟩
    refine lt_of_le_of_lt (Manifold.riemannianEDist_triangle (y := y))
      (lt_of_lt_of_le (ENNReal.add_lt_add hy hz) ?_)
    refine (add_le_add_left (ENNReal.ofReal_le_ofReal (le_max_left m 0)) _).trans ?_
    rw [← ENNReal.ofReal_add (le_max_right _ _) zero_le_one]
    exact ENNReal.ofReal_le_ofReal hm'.le

end Shi

end Riemannian
