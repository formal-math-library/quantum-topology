/-
Solutions near the vacuum in the tube of a closed orbit.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.Vacuum
import Canon.Lemmas.SeibergWitten.VortexPosition.MovingTube

/-!
# The vacuum in a tube

In the tube of a closed orbit the field has length one and does not move. A solution of the expected
size there is near the vacuum at a distance from its zeros.

## Main result

* `SeibergWitten.VortexPosition.exists_vacuum_of_isBoundedOnTube`
-/

open EmbeddedContact.Ends Filter Manifold MeasureTheory Metric MonopoleFloer Quaternion Set Topology
open FurtherProofs.MonopoleKnot hiding isSmoothFunctionFamily_const
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn

/-- A solution of the expected size for a constant field is near the vacuum inside a compact set
near which it is not small. -/
private theorem exists_vacuum (κ : ℝ) {A B : Set (ℝ × Y)} (hB : IsCompact B) (hA : IsCompact A)
    (hAB : A ⊆ interior B) : ∃ K, 0 < K ∧ ∀ r, K ≤ r → ∀ z,
      (∀ p ∈ B, MovingPath.IsBoundedAt he u (fun _ _ => 1) (fun _ _ => ![1, 0, 0]) κ r z p.1 p.2 ∧
        3 / 4 ≤ ‖alphaPath he u (fun _ => ![1, 0, 0]) z p.1 p.2‖ ^ 2) → ∀ p ∈ A,
      r * |1 - ‖alphaPath he u (fun _ => ![1, 0, 0]) z p.1 p.2‖ ^ 2| ≤ K ∧
        gradientNorm he u (fun t => (z t).1) (alphaPath he u (fun _ => ![1, 0, 0]) z) p.1 p.2 ≤
          K := by
  have := isFiniteMeasure_frameVolume he
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun _ : Y => (![1, 0, 0] : Fin 3 → ℝ) :=
    contMDiff_const
  have hv1 (y : Y) : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by simp
  obtain ⟨C, hC, h1⟩ := MovingPath.exists_derivSize_const_le he
    (contMDiff_const (c := (1 : ℝ)) (I := 𝓡 3) (M := Y)) 3
  obtain ⟨C', hC', h2⟩ := MovingPath.exists_derivSize_const_le he hv 3
  have hf (t : ℝ) (y : Y) : MovingPath.IsFieldAt e (1 + C + C') (fun _ _ => 1)
      (fun _ _ => ![1, 0, 0]) t y :=
    ⟨contMDiff_const, contMDiff_const, .of_forall fun p => hv1 p.2, by linarith,
      (h1 t y).trans (by linarith), (h2 t y).trans (by linarith)⟩
  obtain ⟨S, hS, h3⟩ := MovingPath.exists_point_bounds (he := he) (u := u) hn (1 + C + C') κ
  obtain ⟨κ', hκ', h4⟩ := MovingPath.exists_vacuum_inside (he := he) (u := u) hdir hn (1 + C + C')
    (3 * (2 * S) ^ 2 * (volume.prod (frameVolume e)).real B) hB hA hAB
  obtain ⟨m, hm, h5⟩ := exists_gradientNorm_parts_le (M := {0}) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const (W := ℝ) he) (fun _ => hdir) (fun _ => hn)
    isCompact_singleton (isSmoothFunctionFamily_const hv) (fun _ => hv1)
  refine ⟨|κ| + S + 2 * κ' + 2 * m, by positivity, fun r hr z hz p hp => ?_⟩
  have hκ := abs_nonneg κ
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  -- the two parts of the curvature are at most of the size of `r`
  have h6 (q : ℝ × Y) (hq : q ∈ B) (k : Fin 3) :
      |deriv (fun s => (z s).1 q.2 k) q.1| ≤ 2 * S * r := by
    obtain ⟨-, -, h6, -, -, -, h7, h8⟩ := h3 r (by linarith) _ _ z q.1 q.2 (hf q.1 q.2) (hz q hq).1
      _ _ rfl rfl
    set s := 1 - ‖MovingPath.alphaField he u (fun _ _ => ![1, 0, 0]) z q.1 q.2‖ ^ 2 / 1 with hs
    have h9 : r * s ≤ r := by
      refine mul_le_of_le_one_right hr0.le ?_
      rw [hs, div_one]
      exact sub_le_self 1 (sq_nonneg _)
    have h10 : S * (r * s + S) ≤ S * (r + r) := by gcongr; linarith
    have h11 : S * √r ≤ S * r := by
      gcongr
      exact (Real.sqrt_le_left hr0.le).2 (le_self_pow₀ hr1 two_ne_zero)
    have h12 : 1 * r ≤ S * r := by gcongr
    have h13 := abs_le.1 ((abs_apply_le_norm_imQ _ k).trans h6)
    have h14 := abs_le.1 ((abs_apply_le_norm_imQ _ k).trans h7)
    simp only [antiSelfDual] at h14
    rw [abs_le]
    constructor <;> linarith [h13.1, h13.2, h14.1, h14.2]
  have h7 := h4 (fun _ _ => 1) (fun _ _ => ![1, 0, 0]) r z (by linarith) (fun q hq => ⟨hf q.1 q.2,
    (hz q hq).1.toIsPathAt, ?_⟩) ?_ p hp
  · obtain ⟨h10, h7, h8, h9, -⟩ := h7
    have h11 := norm_sq_spinor_eq (he := he) (u := u) (z := z) hn hv1 p.1 p.2
    rw [MovingPath.defect] at h7
    change r * ‖betaPath he u (fun _ => ![1, 0, 0]) z p.1 p.2‖ ≤ κ' at h8
    set b := ‖betaPath he u (fun _ => ![1, 0, 0]) z p.1 p.2‖
    have hb : b ≤ 1 := le_of_mul_le_mul_left (by linarith) hr0
    have h12 : r * b ^ 2 ≤ r * b :=
      mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) hb two_ne_zero) hr0.le
    have h13 (x : ℝ) : r * |x| = |r * x| := by rw [abs_mul, abs_of_pos hr0]
    rw [h13, abs_le] at h7
    constructor
    · have h14 : 0 ≤ r * b ^ 2 := by positivity
      rw [h11] at h7
      rw [h13, abs_le]
      constructor <;> linarith [h7.1, h7.2]
    · have h14 := (h5 0 rfl z h10.smooth p.1 p.2).1
      have h15 : ‖(z p.1).2 p.2‖ ≤ 2 := by
        refine (abs_le_of_sq_le_sq' (le_of_mul_le_mul_left ?_ hr0) zero_le_two).2
        linarith [h7.1, h7.2]
      have h16 := mul_le_mul_of_nonneg_left h15 hm
      linarith
  · have h7 := norm_sq_spinor_eq (he := he) (u := u) (z := z) hn hv1 q.1 q.2
    rw [MovingPath.defect]
    linarith [(hz q hq).2, sq_nonneg ‖betaPath he u (fun _ => ![1, 0, 0]) z q.1 q.2‖]
  · have h8 : 3 * (2 * S) ^ 2 * (volume.prod (frameVolume e)).real B * r ^ 2 =
        3 * (2 * S * r) ^ 2 * (volume.prod (frameVolume e)).real B := by ring
    rw [h8]
    refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const hB.measure_lt_top
      fun q hq => ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _)]
    refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => sq_le_sq' (abs_le.1 (h6 q hq k)).1
      (abs_le.1 (h6 q hq k)).2).trans_eq (by simp)

/-- **The vacuum in a tube**: bounds at a distance from the zeros. -/
theorem exists_vacuum_of_isBoundedOnTube (κ : ℝ) {d δ R : ℝ} (hδ : 0 < δ) (hd : d + δ ≤ R)
    (hR : R ≤ T.radius) : ∃ K, 0 < K ∧ ∀ r, K ≤ r → ∀ z, IsBoundedOnTube he u T κ R r z →
      ∀ s (p : ℝ × ℂ), ‖p.2‖ ≤ d → (∀ s', |s' - s| < δ → ∀ p' ∈ ball p δ,
        3 / 4 ≤ ‖alphaPath he u (fun _ => ![1, 0, 0]) z s' (T p')‖ ^ 2) →
      r * |1 - ‖alphaPath he u (fun _ => ![1, 0, 0]) z s (T p)‖ ^ 2| ≤ K ∧
        gradientNorm he u (fun t => (z t).1) (alphaPath he u (fun _ => ![1, 0, 0]) z) s (T p) ≤
          K := by
  let P (S : Set (ℝ × ℂ)) : Prop := ∃ K, 0 < K ∧ ∀ r, K ≤ r → ∀ z, IsBoundedOnTube he u T κ R r z →
    ∀ p ∈ S, (∀ s', |s'| < δ → ∀ p' ∈ ball p δ,
      3 / 4 ≤ ‖alphaPath he u (fun _ => ![1, 0, 0]) z s' (T p')‖ ^ 2) →
    r * |1 - ‖alphaPath he u (fun _ => ![1, 0, 0]) z 0 (T p)‖ ^ 2| ≤ K ∧
      gradientNorm he u (fun t => (z t).1) (alphaPath he u (fun _ => ![1, 0, 0]) z) 0 (T p) ≤ K
  have hc : IsCompact (Icc 0 T.period ×ˢ closedBall (0 : ℂ) d) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨K, hK, h1⟩ : P (Icc 0 T.period ×ˢ closedBall (0 : ℂ) d) := by
    refine hc.induction_on (p := P) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
    · rintro S S' hS ⟨K, hK, h⟩
      exact ⟨K, hK, fun r hr z hz p hp => h r hr z hz p (hS hp)⟩
    · rintro S S' ⟨K, hK, h⟩ ⟨K', hK', h'⟩
      refine ⟨K + K', by positivity, fun r hr z hz p hp hα => ?_⟩
      rcases hp with hp | hp
      · exact (h r (by linarith) z hz p hp hα).imp (·.trans (by linarith)) (·.trans (by linarith))
      · exact (h' r (by linarith) z hz p hp hα).imp (·.trans (by linarith)) (·.trans (by linarith))
    · intro p hp
      have hpd := mem_closedBall_zero_iff.1 hp.2
      have hpT : ‖p.2‖ < T.radius := hpd.trans_lt (by linarith)
      obtain ⟨Ψ, hΨp, hΨ⟩ := VortexSurface.exists_localInverse (he := he) T hpT
      have h1 : ∀ᶠ y in 𝓝 (T p), T (Ψ y) = y ∧ Ψ y ∈ ball p (δ / 2) := by
        refine (hΨ.mono fun y hy => hy.2).and (hΨ.self_of_nhds.1.continuousAt ?_)
        rw [hΨp]
        exact ball_mem_nhds p (by positivity)
      obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.1 h1
      have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
      obtain ⟨A, hA, hAV, hAc⟩ := local_compact_nhds (hVo.mem_nhds hpV)
      obtain ⟨B, hB, hAB, hBV⟩ := exists_compact_between hAc hVo hAV
      obtain ⟨K, hK, h2⟩ := exists_vacuum hdir hn κ ((isCompact_Icc (a := -(δ / 2))
        (b := δ / 2)).prod hB) (isCompact_singleton (x := (0 : ℝ)).prod hAc) (by
          rw [interior_prod_eq, interior_Icc]
          exact prod_mono (singleton_subset_iff.2 ⟨by linarith, by linarith⟩) hAB)
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (Filter.inter_mem
        ((LinearTube.contMDiffAt hpT).continuousAt hA) (ball_mem_nhds p (half_pos hδ))), K, hK,
        fun r hr z hz q hq hα => h2 r hr z (fun x hx => ?_) (0, T q) ⟨rfl, hq.1⟩⟩
      obtain ⟨h3, h4⟩ := hV (hBV hx.2)
      rw [← h3]
      have h5 := norm_le_norm_sub_add (Ψ x.2).2 p.2
      rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm (Ψ x.2).2] at h4
      refine ⟨hz.isBoundedAt x.1 (Ψ x.2) (by linarith [h4.2]),
        hα x.1 (abs_lt.2 ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩) (Ψ x.2) (mem_ball.2 ?_)⟩
      linarith [dist_triangle_right (Ψ x.2) q p, mem_ball.1 (hV (hBV hx.2)).2, mem_ball.1 hq.2]
  refine ⟨K, hK, fun r hr z hz s p hp hα => ?_⟩
  set k := toIcoDiv T.period_pos 0 p.1
  have h2 : p.1 = toIcoMod T.period_pos 0 p.1 + k * T.period := by
    rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
  have h3 := toIcoMod_mem_Ico T.period_pos 0 p.1
  have h4 := h1 r hr (fun t => z (t + s)) (hz.comp_add_const s) (toIcoMod T.period_pos 0 p.1, p.2)
    ⟨⟨h3.1, by simpa using h3.2.le⟩, by simpa using hp⟩ fun s' hs' q hq => ?_
  · have h5 := T.apply_add_int_mul (p := (toIcoMod T.period_pos 0 p.1, p.2)) k
      (hp.trans_lt (by linarith))
    have h6 := gradientNorm_comp_add_const (he := he) (u := u) (fun t => (z t).1)
      (alphaPath he u (fun _ => ![1, 0, 0]) z) s 0 (T p)
    rw [← h2] at h5
    rw [← h5] at h4
    rw [zero_add] at h6
    exact ⟨by simpa [alphaPath] using h4.1, h6.symm.trans_le h4.2⟩
  · rw [mem_ball, Prod.dist_eq, max_lt_iff] at hq
    have h5 := norm_le_norm_sub_add q.2 p.2
    rw [← dist_eq_norm] at h5
    have h6 := hα (s' + s) (by simpa using hs') (q.1 + k * T.period, q.2) (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, h2]
      simpa using hq)
    rwa [T.apply_add_int_mul k (by linarith [hq.2])] at h6

end SeibergWitten.VortexPosition
