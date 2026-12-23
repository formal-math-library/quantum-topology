/-
Partitions of unity whose functions have supports of the size of a local scale.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxCover
import Canon.Lemmas.SeibergWitten.VortexPosition.NearPoints
import Canon.Lemmas.SeibergWitten.VortexPosition.SmallPartition
import Canon.Lemmas.SeibergWitten.VortexPosition.SmallerChart
import Canon.Lemmas.SeibergWitten.VortexSurface.Derivative
import Canon.Lemmas.SeibergWitten.VortexSurface.LocalScale

/-!
# Partitions of unity with a local scale

Solutions of the Seiberg-Witten equations for a large perturbation change on lengths that depend on
the point. The product of the line with a closed three-manifold has partitions of unity by functions
that change on the same lengths, and whose supports have this size.

## Main results

* `SeibergWitten.VortexPosition.exists_partition_isWithin`: functions with small supports.
* `SeibergWitten.VortexPosition.exists_partition_localScale`: supports of the size of the local
  scale.
-/

open EmbeddedContact Filter Manifold Metric Set Topology
open FurtherProofs.InstantonKnot (cylinderFrame)
open SeibergWitten.VortexSurface (localScale localScale_pos contMDiff_localScale pathDeriv
  pathDeriv_comp pathDeriv_mul pathDeriv_unit_eq_frameDeriv unit)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **Partitions of unity** by functions with small supports. -/
theorem exists_partition_isWithin
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ ρ, C ≤ ρ → ∃ (σ : Type) (χ : σ → ℝ × Y → ℝ),
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (χ i) ∧
        (∀ p, 0 ≤ χ i p ∧ ∀ k, |frameDeriv (cylinderFrame e) k (χ i) p| ≤ C * ρ) ∧
        ∀ p ∈ tsupport (χ i), ∀ q ∈ tsupport (χ i), IsWithin e (C / ρ) p q) ∧
      ∀ p, ∃ S : Finset σ, S.card ≤ N ∧ ∀ᶠ q in 𝓝 p, (∀ i ∉ S, χ i q = 0) ∧
        ∑ i ∈ S, χ i q = 1 := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  set v : Y → Fin 3 → ℝ := fun _ => Pi.single 0 1 with hv
  have hdir : direction he (e 0) = v := by
    funext y i
    simp [direction, he.coeff_self (mem_univ y), hv, Pi.single_apply, eq_comm]
  have hv1 (y : Y) : v y ⬝ᵥ v y = 1 := by simp [hv]
  obtain ⟨m, Φ, J, q, _, hbox, hcov⟩ := exists_boxes (he := he) (u := e 0) (v := v)
    (hdir ▸ contMDiff_const) (hdir ▸ hv1) contMDiff_const hv1
  choose hΦ _ _ _ using hbox
  obtain ⟨B, N, hpart⟩ := exists_partition_of_boxes he (U := fun _ : Fin m => ball (0 : ℂ × ℂ) 1)
    (fun _ => isOpen_ball) (fun j => ⟨(hΦ j).contMDiffOn.mono (ball_subset_ball one_le_two),
      (hΦ j).injOn.mono (ball_subset_ball one_le_two),
      fun p hp => (hΦ j).injective_boxDeriv p (ball_subset_ball one_le_two hp)⟩) hcov
  have h1 (j : Fin m) : ∃ A, ∀ x ∈ closedBall 0 1, ‖LargeField.boxQuaternion he (Φ j) x‖ ≤ A :=
    (isCompact_closedBall 0 1).exists_bound_of_continuousOn (f := LargeField.boxQuaternion he (Φ j))
      ((LargeField.continuousOn_boxQuaternion isOpen_ball (hΦ j).contMDiffOn).mono
        (closedBall_subset_ball one_lt_two))
  choose A hA using h1
  obtain ⟨A', hA'⟩ := Finite.exists_le A
  refine ⟨1 + |B| + 2 * |A'|, N, by positivity, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  obtain ⟨σ, χ, j, s, c, hχ, hχ1⟩ := hpart ρ (by linarith [le_abs_self B, abs_nonneg A'])
  refine ⟨σ, χ, fun i => ⟨(hχ i).2.1, fun p => ⟨((hχ i).2.2.2 p.1 p.2).1, fun k => ?_⟩,
    fun p hp q hq => ?_⟩, hχ1⟩
  · rw [← pathDeriv_unit_eq_frameDeriv (f := fun t y => χ i (t, y))
      ((hχ i).2.1.mdifferentiableAt (by simp))]
    refine (((hχ i).2.2.2 p.1 p.2).2 k).trans ?_
    gcongr
    linarith [le_abs_self B, abs_nonneg A']
  · obtain ⟨x, hx, rfl⟩ := (hχ i).2.2.1 hp
    obtain ⟨x', hx', rfl⟩ := (hχ i).2.2.1 hq
    have h1 : ball (c i) (1 / ρ) ⊆ ball 0 1 := ball_subset_closedBall.trans (hχ i).1
    have h2 := isWithin_of_chart (he := he) (e := e) (Φ := fun x => raise (s i) (Φ (j i) x))
      (C := |A'|) isOpen_ball ((hΦ (j i)).raise (s i)).contMDiffOn (convex_ball (c i) (1 / ρ))
      (h1.trans (ball_subset_ball one_le_two)) (fun y hy w => ?_) hx hx'
    · refine fun f hf hf1 => (h2 f hf hf1).trans ?_
      have h3 : dist x' x ≤ 1 / ρ + 1 / ρ :=
        (dist_triangle_right x' x (c i)).trans (add_le_add (mem_ball.1 hx').le (mem_ball.1 hx).le)
      rw [dist_eq_norm] at h3
      refine (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans ?_
      rw [← add_div, mul_div_assoc', one_add_one_eq_two]
      gcongr
      linarith [abs_nonneg B]
    · rw [boxQuaternion_raise]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      gcongr
      exact ((hA (j i) y (ball_subset_closedBall (h1 hy))).trans (hA' _)).trans (le_abs_self _)

/-- **A partition of unity** by functions whose supports have the size that belongs to the local
scale. -/
theorem exists_partition_localScale
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ {r : ℝ} {W : ℝ → Y → Fin 3 → ℝ}, C ≤ r →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => W p.1 p.2) →
      (∀ t y h, ‖VortexSurface.pathDeriv e W t y h‖ ≤ K * r * ‖h‖) →
      ∃ (ι : Type) (χ : ι → ℝ × Y → ℝ), (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (χ i) ∧
        (∀ p, 0 ≤ χ i p ∧ ∀ k, |frameDeriv (cylinderFrame e) k (χ i) p|
          ≤ C * localScale W r p.1 p.2) ∧
        ∀ p ∈ tsupport (χ i), ∀ q ∈ tsupport (χ i), IsWithin e (C / localScale W r p.1 p.2) p q) ∧
      ∀ p, ∃ S : Finset ι, S.card ≤ N ∧ ∀ᶠ q in 𝓝 p, (∀ i ∉ S, χ i q = 0) ∧
        ∑ i ∈ S, χ i q = 1 := by
  obtain ⟨C₀, N₀, hC₀, hpart⟩ := exists_partition_isWithin he
  obtain ⟨τ, hτ, hτ0, hτ1, hτT⟩ := exists_sum_sub_int_eq_one
  obtain ⟨B, hB⟩ := (hτ.continuous_deriv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx =>
      mem_closedBall_zero_iff.2 (not_lt.1 fun h => hx (hτ1 x h.le))).deriv
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨2 * C₀ + 2 * B * K / Real.log 2 + 8 * C₀ ^ 3, 4 * N₀, by positivity,
    fun {r W} hr hW hWK => ?_⟩
  have hBK : 0 ≤ 2 * B * K / Real.log 2 := by positivity
  have hC3 : 0 < 8 * C₀ ^ 3 := by positivity
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  set s : ℝ × Y → ℝ := fun p => localScale W r p.1 p.2 with hs
  have hs0 (p : ℝ × Y) : 0 < s p := localScale_pos hr0
  have hsC (p : ℝ × Y) : 2 * C₀ ≤ s p := by
    by_contra! h
    have h1 := pow_lt_pow_left₀ h (hs0 p).le three_ne_zero
    have h2 := VortexSurface.le_localScale_pow_three (w := W) (t := p.1) (y := p.2) hr0.le
    linarith [show (2 * C₀) ^ 3 = 8 * C₀ ^ 3 by ring]
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ s := contMDiff_localScale hr0 hW
  -- the scale as a power of two
  set L : ℝ × Y → ℝ := fun p => Real.log (s p) / Real.log 2 with hL
  have hLm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ L := fun p =>
    ((Real.contDiffAt_log.2 (hs0 p).ne').div_const _).comp_contMDiffAt (hsm p)
  set ρ : ℤ → ℝ := fun n => max C₀ (2 ^ n) with hρ
  have hLρ {p : ℝ × Y} {n : ℤ} (h : |L p - n| ≤ 1) : s p ≤ 2 * ρ n ∧ ρ n ≤ 2 * s p := by
    have h1 : s p = 2 ^ L p := (Real.rpow_logb two_pos (by norm_num) (hs0 p)).symm
    obtain ⟨h2, h3⟩ := abs_le.1 h
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
      rw [h1, ← Real.rpow_intCast, mul_comm, ← Real.rpow_add_one two_ne_zero]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    · refine max_le (by linarith [hsC p]) ?_
      rw [h1, ← Real.rpow_intCast, mul_comm, ← Real.rpow_add_one two_ne_zero]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  choose σ χ hχ using fun n => hpart (ρ n) (le_max_left _ _)
  choose S hS using fun n => (hχ n).2
  have hτL (n : ℤ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p => τ (L p - n) :=
    (hτ.comp (contDiff_id.sub contDiff_const)).comp_contMDiff hLm
  refine ⟨(n : ℤ) × σ n, fun i p => τ (L p - i.1) * χ i.1 i.2 p, fun i => ?_, fun p => ?_⟩
  · obtain ⟨n, i⟩ := i
    obtain ⟨h1, h2, h3⟩ := (hχ n).1 i
    have h4 : tsupport (fun p => τ (L p - n) * χ n i p) ⊆ {p | |L p - n| ≤ 1} ∩ tsupport (χ n i) :=
      subset_inter (closure_minimal (fun p hp => (not_le.1 fun h =>
        hp (mul_eq_zero_of_left (hτ1 _ h) _)).le)
        (isClosed_le (hLm.continuous.sub continuous_const).abs continuous_const))
        (tsupport_mul_subset_right (f := fun p => τ (L p - n)))
    refine ⟨(hτL n).mul h1, fun p => ⟨mul_nonneg (hτ0 _).1 (h2 p).1, fun k => ?_⟩,
      fun p hp q hq f hf hf1 => (h3 p (h4 hp).2 q (h4 hq).2 f hf hf1).trans ?_⟩
    · rw [← pathDeriv_unit_eq_frameDeriv (f := fun t y => τ (L (t, y) - n) * χ n i (t, y))
        (((hτL n).mul h1).mdifferentiableAt (by simp)), pathDeriv_mul (e := e)
        (c := fun t y => τ (L (t, y) - n)) ((hτL n).mdifferentiableAt (by simp))
        (h1.mdifferentiableAt (by simp))]
      have h5 : HasDerivAt (fun x => τ (Real.log x / Real.log 2 - n))
          (deriv τ (L p - n) * ((s p)⁻¹ / Real.log 2)) (s p) :=
        HasDerivAt.comp (h₂ := τ) (s p) (hτ.differentiable (by simp) _).hasDerivAt
          (((Real.hasDerivAt_log (hs0 p).ne').div_const _).sub_const _)
      have h6 := pathDeriv_comp (e := e) (f := localScale W r) (t := p.1) (y := p.2)
        (hsm.mdifferentiableAt (by simp)) h5.differentiableAt (unit k)
      have h7 := VortexSurface.abs_pathDeriv_localScale_le (e := e) (h := unit k) (t := p.1)
        (y := p.2) hr0 hW ((hWK _ _ _).trans_eq (by
          rw [← VortexSurface.unitBasis_apply, VortexSurface.unitBasis.norm_eq_one, mul_one]))
      have h8 : |pathDeriv e (fun t y => τ (L (t, y) - n)) p.1 p.2 (unit k)| ≤
          2 * B * K / Real.log 2 * s p := by
        refine (congrArg abs (h6.trans (fderiv_eq_smul_deriv _))).trans_le ?_
        rw [h5.deriv, smul_eq_mul, abs_mul, abs_mul, abs_of_pos (a := (s p)⁻¹ / Real.log 2)
          (div_pos (inv_pos.2 (hs0 p)) hl)]
        refine (mul_le_mul h7 (mul_le_mul_of_nonneg_right (hB _)
          (div_pos (inv_pos.2 (hs0 p)) hl).le) (mul_nonneg (abs_nonneg _)
            (div_pos (inv_pos.2 (hs0 p)) hl).le) (by positivity)).trans_eq ?_
        have h9 := (hs0 p).ne'
        simp only [hs] at h9 ⊢
        field_simp
      have h9 : χ n i p ≤ 1 := by
        obtain ⟨h9, h10⟩ := (hS n p).2.self_of_nhds
        by_cases hi : i ∈ S n p
        · exact h10 ▸ Finset.single_le_sum (f := fun i => χ n i p)
            (fun i _ => (((hχ n).1 i).2.1 p).1) hi
        · exact (h9 i hi).trans_le zero_le_one
      have h10 : |τ (L p - n) * pathDeriv e (fun t y => χ n i (t, y)) p.1 p.2 (unit k)| ≤
          2 * C₀ * s p := by
        by_cases h : |L p - n| ≤ 1
        · rw [pathDeriv_unit_eq_frameDeriv (h1.mdifferentiableAt (by simp)), abs_mul,
            abs_of_nonneg (hτ0 _).1]
          refine (mul_le_of_le_one_left (abs_nonneg _) (hτ0 _).2).trans (((h2 p).2 k).trans ?_)
          linarith [mul_le_mul_of_nonneg_left (hLρ h).2 hC₀.le]
        · rw [hτ1 _ (not_le.1 h).le, zero_mul, abs_zero]
          exact (mul_pos (by positivity) (hs0 p)).le
      refine (abs_add_le _ _).trans ((add_le_add (b := 2 * B * K / Real.log 2 * s p) ?_ h10).trans
        ?_)
      · rw [abs_mul, abs_of_nonneg (h2 p).1]
        exact (mul_le_of_le_one_right (abs_nonneg _) h9).trans h8
      · linarith [mul_pos hC3 (hs0 p)]
    · obtain ⟨h5, -⟩ := hLρ (h4 hp).1
      have h6 : 0 < ρ n := hC₀.trans_le (le_max_left _ _)
      rw [div_le_div_iff₀ h6 (hs0 p)]
      calc C₀ * s p ≤ C₀ * (2 * ρ n) := by gcongr
        _ = 2 * C₀ * ρ n := by ring
        _ ≤ _ := by gcongr; linarith
  · obtain ⟨T, hT, hT1⟩ := hτT (L p)
    refine ⟨T.sigma fun n => S n p, ?_, ?_⟩
    · rw [Finset.card_sigma]
      exact (Finset.sum_le_card_nsmul _ _ N₀ fun n _ => (hS n p).1).trans
        (by rw [smul_eq_mul]; gcongr)
    · filter_upwards [hLm.continuous.continuousAt.eventually hT1,
        (Filter.eventually_all_finset T).2 fun n _ => (hS n p).2] with q h1 h2
      refine ⟨?_, ?_⟩
      · rintro ⟨n, i⟩ hi
        by_cases hn : n ∈ T
        · rw [(h2 n hn).1 i fun h => hi (Finset.mem_sigma.2 ⟨hn, h⟩), mul_zero]
        · rw [h1.1 n hn, zero_mul]
      · rw [Finset.sum_sigma, ← h1.2]
        exact Finset.sum_congr rfl fun n hn =>
          (Finset.mul_sum _ _ (τ (L q - n))).symm.trans (by rw [(h2 n hn).2, mul_one])

end SeibergWitten.VortexPosition
