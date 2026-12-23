/-
Shi's derivative estimates on balls.
-/
import Canon.Lemmas.Riemannian.Surgery.Shi.BallCutoff
import Canon.Lemmas.Riemannian.Surgery.Shi.DistanceSupport
import Canon.Lemmas.Riemannian.Surgery.Shi.Local

/-!
# Derivative estimates on balls

* `Riemannian.Shi.exists_derivSq_le_ball`: where `|Rm|² ≤ B` on a compact set that contains the
  balls of radius `R` about a point for a time `τ`, all `|∇ʲ Rm|²`, `j ≤ k`, are bounded on every
  smaller ball at the final time, with a constant that does not depend on the flow.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Shi

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A cutoff with barriers is one for every larger constant. -/
theorem IsBarrierCutoff.mono {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {a b A A' : ℝ} {η : ℝ → M → ℝ}
    (h : IsBarrierCutoff g a b A η) (hA : A ≤ A') : IsBarrierCutoff g a b A' η where
  continuousOn := h.continuousOn
  nonneg := h.nonneg
  le_one := h.le_one
  exists_support := h.exists_support
  exists_barrier t ht x hx := by
    obtain ⟨V, χ, χ', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.exists_barrier t ht x hx
    exact ⟨V, χ, χ', h1, h2, h3, h4, h5, h6, h7,
      h8.trans (mul_le_mul_of_nonneg_right hA hx.le), h9.trans hA⟩

/-- In a ball of radius at most the cut, the cut distance is less than the radius. -/
theorem truncDist_lt_of_mem_ball (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) {p : M} {R s : ℝ} (hs : 0 < s) {x : M}
    (hx : x ∈ ball h p s) : truncDist h p R x < s := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  calc truncDist h p R x ≤ (Manifold.riemannianEDist (𝓡 n) p x).toReal :=
        ENNReal.toReal_mono (ne_top_of_lt hx) (min_le_left _ _)
    _ < (ENNReal.ofReal s).toReal := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hx
    _ = s := ENNReal.toReal_ofReal hs.le

/-- **Shi's estimates on balls.** -/
theorem exists_derivSq_le_ball (n : ℕ) (B : ℝ) {τ r₀ R : ℝ} (hτ : 0 < τ) (hr₀ : 0 < r₀)
    (hR : r₀ < R) (k : ℕ) :
    ∃ C, ∀ {M : Type*} [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)) (a : ℝ) (p : M) (K : Set M),
      IsRicciFlowOn g (Icc a (a + τ)) → IsCompact K →
      (∀ t ∈ Icc a (a + τ), ball (g t) p R ⊆ K) →
      (∀ t ∈ Icc a (a + τ), ∀ x ∈ K, Global.derivSq (g t) 0 x ≤ B) →
      ∀ j ≤ k, ∀ x ∈ ball (g (a + τ)) p r₀, Global.derivSq (g (a + τ)) j x ≤ C := by
  -- the radii of the nested balls
  set ρ : ℕ → ℝ := fun j => r₀ + (R - r₀) * (1 / 2 : ℝ) ^ j with hρ
  have hρr : ∀ j, r₀ < ρ j := fun j => lt_add_of_pos_right _ (by positivity)
  have hρR : ∀ j, ρ j ≤ R := fun j => by
    have := mul_le_of_le_one_right (sub_nonneg.2 hR.le)
      (pow_le_one₀ (by norm_num) (by norm_num : (1 : ℝ) / 2 ≤ 1) (n := j))
    simp only [hρ]
    linarith
  have hρs : ∀ j, ρ (j + 1) < ρ j ∧ ρ (j + 1) ≤ (ρ (j + 1) + ρ j) / 2 := fun j => by
    have h : ρ (j + 1) < ρ j := by
      simp only [hρ, pow_succ]
      linarith [show 0 < (R - r₀) * (1 / 2 : ℝ) ^ j by positivity]
    exact ⟨h, by linarith⟩
  choose L hL hsupp using fun j =>
    exists_truncDist_support n B (r₁ := ρ (j + 1)) (R := ρ j) (hr₀.trans (hρr _))
  choose A hA hcut using fun j =>
    exists_isBarrierCutoff_truncDist n B (hρs j).1 (hr₀.trans (hρr j)).le (hL j)
  set A' := ∑ j ∈ Finset.range k, A j
  have hA' : 0 ≤ A' := Finset.sum_nonneg fun j _ => hA j
  set θ := min (τ / (k + 1)) 1 with hθdef
  have hθ : 0 < θ := lt_min (by positivity) one_pos
  have hkθ : ∀ j ≤ k, (j : ℝ) * θ < τ := fun j hj => by
    have h1 : (j : ℝ) * θ ≤ k * (τ / (k + 1)) :=
      mul_le_mul (Nat.cast_le.2 hj) (min_le_left _ _) hθ.le (Nat.cast_nonneg _)
    have h2 : (k : ℝ) * (τ / (k + 1)) < τ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith
    linarith
  obtain ⟨C, hC⟩ := exists_derivSq_le n B hA' hτ.le hθ k
  refine ⟨C, fun {M} _ _ _ _ g a p K hg hK hball hB j hj x hx => ?_⟩
  set b := a + τ
  have hsub : ∀ i ≤ k, Icc (a + i * θ) b ⊆ Icc a b := fun i _ =>
    Icc_subset_Icc (le_add_of_nonneg_right (by positivity)) le_rfl
  have hball' : ∀ i, ∀ t ∈ Icc a b, ball (g t) p (ρ i) ⊆ K := fun i t ht z hz =>
    hball t ht (lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal (hρR i)))
  set η : ℕ → ℝ → M → ℝ := fun i t z =>
    distanceProfile (ρ (i + 1)) (ρ i) (truncDist (g t) p (ρ i) z) with hη
  have hcutoff : ∀ i < k, IsBarrierCutoff g (a + i * θ) b A' (η i) := fun i hi => by
    have hs := hsub i hi.le
    have hlt : a + i * θ < b := by linarith [hkθ i hi.le]
    refine (hcut i g (a + i * θ) b p K (hg.mono hs ordConnected_Icc
      (nontrivial_of_lt (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt)) hK
      (fun t ht => hball' i t (hs ht)) (fun t ht => hB t (hs ht))
      fun t ht => hsupp i (g t) p K hK (hball' i t (hs (Ioc_subset_Icc_self ht)))
        (hB t (hs (Ioc_subset_Icc_self ht)))).mono ?_
    exact Finset.single_le_sum (fun j _ => hA j) (Finset.mem_range.2 hi)
  refine hC g a b η hg (by simp [b]) hcutoff (fun i _ t _ z hz => ?_) (fun t ht z hz => ?_) j hj b
    ⟨by linarith [hkθ k le_rfl], le_rfl⟩ x ?_
  · have h1 := mem_ball_of_truncDist_lt (g t) p (hr₀.trans (hρr (i + 1))).le
      (lt_of_distanceProfile_pos (hρs (i + 1)).1 hz)
    simp only [hη]
    rw [distanceProfile_eq_one (hρs i).1
      ((truncDist_lt_of_mem_ball (g t) (hr₀.trans (hρr _)) h1).le.trans (hρs i).2)]
    exact min_le_right _ _
  · exact hB t ht z (hball' 0 t ht (mem_ball_of_truncDist_lt (g t) p (hr₀.trans (hρr 0)).le
      (lt_of_distanceProfile_pos (hρs 0).1 hz)))
  · simp only [hη]
    rw [distanceProfile_eq_one (hρs k).1 ((truncDist_lt_of_mem_ball (g b) hr₀ hx).le.trans
      ((hρr (k + 1)).le.trans (hρs k).2))]
    exact one_pos

end Shi

end Riemannian
