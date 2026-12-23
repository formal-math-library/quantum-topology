/-
The curve of zeros through a zero with a bordered linearisation.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BorderedFamily

/-!
# The curve through a zero

Let the linear part of a map, bordered by one functional `q`, have a bounded inverse, and let the
remainder have a small Lipschitz constant.  The small zeros with `q u = s` form a curve through
`0`, Lipschitz in `s` and close to its tangent, the inverse applied to `(0, 1)`.  Carried by a
parametrisation of the nearby points of a space, it is an injective curve in that space whose
small pieces are neighbourhoods of its origin.

* `FarTopology.InstantonClosed.exists_zeroCurve`: the curve of zeros.
* `FarTopology.InstantonClosed.exists_localCurve`: the curve in the space.
* `FarTopology.InstantonClosed.lt_of_affine_approx`: a function which is nearly a functional
  increases along a curve near a line on which the functional increases.
-/

open Set Metric Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- **The curve of zeros**: each value `s` of the functional is taken by one small zero, which is
Lipschitz in `s` and close to its tangent. -/
theorem exists_zeroCurve (D : E →L[ℝ] F) (q : E →L[ℝ] ℝ) (S : F × ℝ →L[ℝ] E) (N : E → F)
    {c L ρ : ℝ} (hc : 0 ≤ c) (hDS : ∀ p, (D (S p), q (S p)) = p) (hSD : ∀ u, S (D u, q u) = u)
    (hS : ∀ p, ‖S p‖ ≤ c * ‖p‖) (hN0 : N 0 = 0)
    (hN : ∀ y z, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ → ‖N y - N z‖ ≤ L * ‖y - z‖) (hsmall : 2 * (c * L) ≤ 1) :
    ∃ v : ℝ → E, ∀ s : ℝ, 2 * c * |s| ≤ ρ → ‖v s‖ ≤ 2 * c * |s| ∧
      D (v s) + N (v s) = 0 ∧ q (v s) = s ∧
      (∀ u, ‖u‖ ≤ ρ → D u + N u = 0 → q u = s → u = v s) ∧
      ∀ t : ℝ, 2 * c * |t| ≤ ρ → ‖v t - v s‖ ≤ 2 * c * |t - s| ∧
        ‖v t - v s - (t - s) • S (0, 1)‖ ≤ c * (L * ‖v t - v s‖) := by
  classical
  set D' : E →L[ℝ] F × ℝ := D.prod q
  set N' : E → F × ℝ := fun u => (N u, 0) with hN'
  have hN'0 : N' 0 = 0 := by simp [hN', hN0]
  have hN'L : ∀ y z, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ → ‖N' y - N' z‖ ≤ L * ‖y - z‖ := fun y z hy hz => by
    simpa [hN', Prod.norm_def] using hN y z hy hz
  have hnorm : ∀ s : ℝ, ‖((0 : F), -s)‖ = |s| := fun s => by simp [Prod.norm_def]
  have hiff : ∀ u (s : ℝ), ((0 : F), -s) + D' u + N' u = 0 ↔ D u + N u = 0 ∧ q u = s :=
      fun u s => by
    simp [D', hN', Prod.ext_iff, neg_add_eq_zero, eq_comm (a := s)]
  have hex : ∀ s : ℝ, ∃ v, 2 * c * |s| ≤ ρ → ‖v‖ ≤ 2 * c * |s| ∧ D v + N v = 0 ∧ q v = s ∧
      ∀ u, ‖u‖ ≤ ρ → D u + N u = 0 → q u = s → u = v := fun s => by
    by_cases hs : 2 * c * |s| ≤ ρ
    · obtain ⟨v, hv, hv0, huniq⟩ := existsUnique_zero_of_inverse ((0 : F), -s) D' S N' hc
        (fun p => hDS p) hSD hS hN'0 hN'L hsmall (by rwa [hnorm])
      rw [hnorm] at hv
      exact ⟨v, fun _ => ⟨hv, ((hiff v s).1 hv0).1, ((hiff v s).1 hv0).2,
        fun u hu h0 hq => huniq u hu ((hiff u s).2 ⟨h0, hq⟩)⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose v hv using hex
  refine ⟨v, fun s hs => ⟨(hv s hs).1, (hv s hs).2.1, (hv s hs).2.2.1, (hv s hs).2.2.2,
    fun t ht => ?_⟩⟩
  have hzero : ∀ r : ℝ, 2 * c * |r| ≤ ρ → ((0 : F), -r) + D' (v r) + N' (v r) = 0 := fun r hr =>
    (hiff _ _).2 ⟨(hv r hr).2.1, (hv r hr).2.2.1⟩
  have hL := hN'L _ _ ((hv t ht).1.trans ht) ((hv s hs).1.trans hs)
  have h1 := norm_sub_le_of_zero (S := S) (d := 0) (n := 0) hc hSD hS (hzero t ht) (hzero s hs)
    hL (by simp) (by simp) hsmall
  have h2 := norm_sub_sub_le_of_zero (S := S) (d := 0) (n := 0) hc hSD hS (hzero t ht)
    (hzero s hs) hL (by simp) (by simp)
  have hdir : S (((0 : F), -s) - ((0 : F), -t)) = (t - s) • S (0, 1) := by
    rw [← map_smul]
    congr 1
    simp [neg_add_eq_sub]
  have hlen : ‖((0 : F), -t) - ((0 : F), -s)‖ = |t - s| := by
    simp [Prod.norm_def, neg_add_eq_sub, abs_sub_comm]
  rw [hlen, add_zero, add_zero] at h1
  rw [hdir, add_zero, add_zero] at h2
  exact ⟨h1, h2⟩

/-- **The curve in a space** which small zeros parametrise near the point of `0`: it is continuous
and injective, and each of its small pieces is a neighbourhood of that point. -/
theorem exists_localCurve {X : Type*} [TopologicalSpace X] (D : E →L[ℝ] F) (q : E →L[ℝ] ℝ)
    (S : F × ℝ →L[ℝ] E) (N : E → F) {c L ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hDS : ∀ p, (D (S p), q (S p)) = p) (hSD : ∀ u, S (D u, q u) = u)
    (hS : ∀ p, ‖S p‖ ≤ c * ‖p‖) (hN0 : N 0 = 0)
    (hN : ∀ y z, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ → ‖N y - N z‖ ≤ L * ‖y - z‖) (hsmall : 2 * (c * L) ≤ 1)
    (Θ : E → X) (hΘ : ContinuousOn Θ {u | ‖u‖ ≤ ρ ∧ D u + N u = 0})
    (hinj : InjOn Θ {u | ‖u‖ ≤ ρ ∧ D u + N u = 0})
    (hnhds : ∀ δ > 0, Θ '' {u | ‖u‖ < δ ∧ D u + N u = 0} ∈ 𝓝 (Θ 0)) :
    ∃ (v : ℝ → E) (σ : ℝ), 0 < σ ∧ ContinuousOn (fun t => Θ (v (σ * t))) (Icc (-1) 1) ∧
      InjOn (fun t => Θ (v (σ * t))) (Icc (-1) 1) ∧ v 0 = 0 ∧
      (∀ ε > 0, (fun t => Θ (v (σ * t))) '' Ioo (-ε) ε ∈ 𝓝 (Θ 0)) ∧
      ∀ s, |s| ≤ σ → ‖v s‖ ≤ ρ ∧ D (v s) + N (v s) = 0 ∧ q (v s) = s ∧
        ∀ t, |t| ≤ σ → ‖v t - v s‖ ≤ 2 * c * |t - s| ∧
          ‖v t - v s - (t - s) • S (0, 1)‖ ≤ c * (L * ‖v t - v s‖) := by
  obtain ⟨v, hv⟩ := exists_zeroCurve D q S N hc hDS hSD hS hN0 hN hsmall
  set σ := ρ / (2 * c + 1) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσρ : ∀ s, |s| ≤ σ → 2 * c * |s| ≤ ρ := fun s hs => by
    have h1 : σ * (2 * c + 1) = ρ := div_mul_cancel₀ _ (by positivity)
    nlinarith [abs_nonneg s, mul_le_mul_of_nonneg_left hs hc]
  have habs : ∀ t ∈ Icc (-1 : ℝ) 1, |σ * t| ≤ σ := fun t ht => by
    rw [abs_mul, abs_of_pos hσ0]
    exact mul_le_of_le_one_right hσ0.le (abs_le.2 ht)
  have hmem : ∀ s, |s| ≤ σ → ‖v s‖ ≤ ρ ∧ D (v s) + N (v s) = 0 := fun s hs =>
    ⟨(hv s (hσρ s hs)).1.trans (hσρ s hs), (hv s (hσρ s hs)).2.1⟩
  have hv0 : v 0 = 0 :=
    norm_le_zero_iff.1 (by simpa using (hv 0 (hσρ 0 (by simpa using hσ0.le))).1)
  refine ⟨v, σ, hσ0, ?_, fun t ht t' ht' h => ?_, hv0, fun ε hε => ?_, fun s hs => ⟨(hmem s hs).1,
    (hmem s hs).2, (hv s (hσρ s hs)).2.2.1, fun t ht => (hv s (hσρ s hs)).2.2.2.2 t (hσρ t ht)⟩⟩
  · refine hΘ.comp ?_ fun t ht => hmem _ (habs t ht)
    refine (LipschitzOnWith.of_dist_le_mul (K := (2 * c * σ).toNNReal) fun t ht t' ht' => ?_
      ).continuousOn
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity), Real.norm_eq_abs]
    refine ((hv _ (hσρ _ (habs t' ht'))).2.2.2.2 _ (hσρ _ (habs t ht))).1.trans_eq ?_
    rw [← mul_sub, abs_mul, abs_of_pos hσ0, ← mul_assoc]
  · have h1 := congrArg q (hinj (hmem _ (habs t ht)) (hmem _ (habs t' ht')) h)
    rw [(hv _ (hσρ _ (habs t ht))).2.2.1, (hv _ (hσρ _ (habs t' ht'))).2.2.1] at h1
    exact mul_left_cancel₀ hσ0.ne' h1
  · have hε' : 0 < min ε 1 := lt_min hε one_pos
    refine Filter.mem_of_superset
      (hnhds (min ρ (σ * min ε 1 / (‖q‖ + 1))) (lt_min hρ (by positivity))) ?_
    rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩
    have hq : |q u| < σ * min ε 1 := by
      have h1 : ‖q u‖ ≤ ‖q‖ * ‖u‖ := q.le_opNorm u
      have h2 := (lt_div_iff₀ (by positivity)).1 (hu.trans_le (min_le_right _ _))
      rw [Real.norm_eq_abs] at h1
      nlinarith [norm_nonneg u]
    have hqσ : |q u| ≤ σ := hq.le.trans (mul_le_of_le_one_right hσ0.le (min_le_right _ _))
    refine ⟨q u / σ, ?_, ?_⟩
    · have : |q u / σ| < ε := by
        rw [abs_div, abs_of_pos hσ0, div_lt_iff₀' hσ0]
        exact hq.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hσ0.le)
      exact abs_lt.1 this
    · show Θ (v (σ * (q u / σ))) = Θ u
      rw [mul_div_cancel₀ _ hσ0.ne',
        ← (hv _ (hσρ _ hqσ)).2.2.2.1 u (hu.le.trans (min_le_left _ _)) hu0 rfl]

omit [CompleteSpace F] in
/-- A function which is nearly a functional increases from `u` to a point near `u + h • k` when
the functional is large enough on `k`. -/
theorem lt_of_affine_approx {g : E → ℝ} {p : E →L[ℝ] ℝ} {u u' k : E} {h β K η : ℝ} (hh : 0 < h)
    (hη : 0 ≤ η) (hu : ‖u' - u‖ ≤ K * h) (hk : ‖u' - u - h • k‖ ≤ β * h)
    (hg : |g u' - g u - p (u' - u)| ≤ η * ‖u' - u‖) (hp : ‖p‖ * β + K * η < p k) : g u < g u' := by
  have h1 : |p (u' - u - h • k)| ≤ ‖p‖ * (β * h) :=
    (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left hk (norm_nonneg p))
  rw [map_sub p (u' - u) (h • k), map_smul, smul_eq_mul] at h1
  have h2 := hg.trans (mul_le_mul_of_nonneg_left hu hη)
  nlinarith [(abs_le.1 h1).1, (abs_le.1 h2).1]

end FarTopology.InstantonClosed

end
