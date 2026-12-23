/-
Solutions for a large field that moves differ by a phase where they have no zeros.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.NearZero
import Canon.Lemmas.SeibergWitten.MovingPath.PhaseOfLength

/-!
# Phases away from the zeros

Where its part along the vacuum has no zeros a solution has nearly the length of the vacuum. So two
such solutions differ by a phase.

## Main results

* `SeibergWitten.MovingPath.exists_abs_norm_alphaField_sub_le`: the length away from the zeros.
* `SeibergWitten.MovingPath.exists_hasPhaseNear_of_ne_zero`: the phase.
-/

open EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
include hdir hn

/-- **Away from its zeros** a solution has nearly the length of the vacuum. -/
theorem exists_abs_norm_alphaField_sub_le (D κ K : ℝ) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ) (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ)
      (z : ℝ → MonopoleFloer.Field Y) (Φ : ℂ × ℂ → ℝ × Y) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
      (c : ℂ × ℂ), C ≤ r → ball c t ⊆ ball 0 2 → IsFieldChart he v K (ball c t) Φ J →
      (∀ p ∈ ball c t, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
        IsBoundedAt he u l v κ r z (Φ p).1 (Φ p).2 ∧ alphaField he u v z (Φ p).1 (Φ p).2 ≠ 0) →
      ∫ p in ball c t, r * |defect l z (Φ p).1 (Φ p).2| ≤ K →
      ∀ p ∈ ball c (t / 4),
        |‖alphaField he u v z (Φ p).1 (Φ p).2‖ - √(l (Φ p).1 (Φ p).2)| ≤ ε := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_alphaField_eq_zero (he := he) hdir hn D κ K (half_pos ht)
  obtain ⟨C₂, hC₂, h2⟩ := exists_decay (he := he) hdir hn D κ K
  obtain ⟨s, hs, hs1, hst⟩ : ∃ s, 0 < s ∧ s ≤ 1 ∧ s < t / 4 :=
    ⟨min 1 (t / 8), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  have hsr : Tendsto (fun r : ℝ => √r * s) atTop atTop :=
    Real.tendsto_sqrt_atTop.atTop_mul_const hs
  have hr : Tendsto (fun r : ℝ => C₂ * (Real.exp (-(√r * s / C₂)) + 1 / r) + κ * D / r) atTop
      (𝓝 0) := by
    have h3 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hsr.atTop_div_const (one_pos.trans_le hC₂))
    simpa using ((h3.add (tendsto_id.const_div_atTop (1 : ℝ))).const_mul C₂).add
      (tendsto_id.const_div_atTop (κ * D))
  obtain ⟨C, hC⟩ := eventually_atTop.1 ((hr.eventually_le_const (u := ε / (|D| + 1))
    (by positivity)).and ((hsr.eventually_ge_atTop 1).and
      ((Real.tendsto_sqrt_atTop.const_div_atTop C₁).eventually_lt_const (half_pos ht))))
  refine ⟨C₁ + C₂ + |C|, by positivity, fun r l v z Φ J c hr hc hΦ hz hm p hp => ?_⟩
  obtain ⟨h3, h4, h5⟩ := hC r (by linarith [le_abs_self C])
  have hr1 : 1 ≤ r := by linarith [abs_nonneg C]
  have hz' : ∀ p ∈ ball c t, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
      IsBoundedAt he u l v κ r z (Φ p).1 (Φ p).2 := fun p hp => ⟨(hz p hp).1, (hz p hp).2.1⟩
  rw [mem_ball] at hp
  have hsub : closedBall p s ⊆ ball c (t / 2) := closedBall_subset_ball' (by linarith)
  have hpt : p ∈ ball c t := mem_ball.2 (by linarith)
  have h6 := (h2 r (by linarith [abs_nonneg C]) l v z (ball c t) Φ J isOpen_ball hΦ hz' p s h4 hs1
    (hsub.trans (ball_subset_ball (by linarith))) fun x hx => by
      by_contra! h6
      have h7 : ball x (t / 2) ⊆ ball c t := ball_subset_ball' (by linarith [mem_ball.1 (hsub hx)])
      have h8 := (hz x (h7 (mem_ball_self (half_pos ht)))).1.length_bounds.2.1
      obtain ⟨q, hq, hq0⟩ := h1 r l v z Φ J x (by linarith [abs_nonneg C]) (h7.trans hc)
        (hΦ.mono h7) (fun p hp => hz' p (h7 hp))
        ((setIntegral_defect_le hr1 isOpen_ball hc hΦ.contMDiffOn hz' h7).trans hm) (by linarith)
      exact (hz q (h7 (closedBall_subset_ball h5 hq))).2.2 hq0).1
  obtain ⟨h7, h8, -⟩ := hz p hpt
  obtain ⟨hD, hl, hlD⟩ := h7.length_bounds
  have hκ := h8.nonneg
  have h9 : ‖alphaField he u v z (Φ p).1 (Φ p).2‖ ^ 2 ≤ l (Φ p).1 (Φ p).2 + κ / r := by
    have h10 := h8.defect_nonneg
    have h11 : ‖(z (Φ p).1).2 (Φ p).2‖ ^ 2 = ‖alphaField he u v z (Φ p).1 (Φ p).2‖ ^ 2 +
        ‖betaField he u v z (Φ p).1 (Φ p).2‖ ^ 2 :=
      norm_sq_eq h7.eventually_dotProduct_self.self_of_nhds (hn _)
    rw [defect, h11] at h10
    linarith [sq_nonneg ‖betaField he u v z (Φ p).1 (Φ p).2‖]
  have h10 := h7.one_le
  rw [abs_of_pos (by linarith : 0 < D)] at h3
  set a := ‖alphaField he u v z (Φ p).1 (Φ p).2‖
  set L := l (Φ p).1 (Φ p).2
  set δ := ε / (D + 1)
  have h11 : 0 ≤ κ * D / r := by positivity
  have h12 : 0 < √L := Real.sqrt_pos.2 hl
  have h13 : √L * √L = L := Real.mul_self_sqrt hl.le
  have h14 : |a ^ 2 - L| ≤ L * δ := by
    rw [abs_sub_comm, abs_le]
    constructor
    · have h15 : κ / r ≤ L * (κ * D / r) := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right (by linarith)]
        nlinarith
      have h16 : L * (κ * D / r) ≤ L * δ := by
        gcongr
        linarith [Real.exp_pos (-(√r * s / C₂)), (by positivity :
          0 ≤ C₂ * (Real.exp (-(√r * s / C₂)) + 1 / r))]
      linarith
    · have h15 : L * (1 - a ^ 2 / L) ≤ L * δ := by
        gcongr
        linarith
      rwa [mul_sub, mul_one, mul_div_cancel₀ _ hl.ne'] at h15
  have h15 : |a - √L| * √L ≤ √L * δ * √L := by
    have h16 : √L ≤ |a + √L| := (le_add_of_nonneg_left (norm_nonneg _)).trans (le_abs_self _)
    calc |a - √L| * √L ≤ |a - √L| * |a + √L| := by gcongr
      _ = |a ^ 2 - L| := by rw [← abs_mul, mul_comm, ← sq_sub_sq, Real.sq_sqrt hl.le]
      _ ≤ L * δ := h14
      _ = √L * δ * √L := by rw [mul_right_comm, h13]
  refine (le_of_mul_le_mul_right h15 h12).trans ?_
  have h16 : √L ≤ D + 1 := by nlinarith
  calc √L * δ ≤ (D + 1) * δ := by gcongr
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- **Phases away from the zeros** of two solutions. -/
theorem exists_hasPhaseNear_of_ne_zero (D κ K : ℝ) {t : ℝ} (ht : 0 < t) : ∃ K' : ℝ, 0 < K' ∧
    ∀ {ε X : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (r s : ℝ) (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ)
      (z : Fin 2 → ℝ → MonopoleFloer.Field Y) (Φ : ℂ × ℂ → ℝ × Y) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
      (c : ℂ × ℂ), C ≤ r → s ≤ K * √r → √r ≤ K * s → ball c t ⊆ ball 0 2 →
      IsFieldChart he v K (ball c t) Φ J →
      let z' (j : Fin 2) (t : ℝ) : MonopoleFloer.Field Y := ((z j t).1, (√r)⁻¹ • (z j t).2)
      (∀ p ∈ ball c t, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧ ∀ j,
        IsBoundedAt he u l v κ r (z' j) (Φ p).1 (Φ p).2 ∧
        alphaField he u v (z j) (Φ p).1 (Φ p).2 ≠ 0) →
      (∀ j, ∫ p in ball c t, r * |defect l (z' j) (Φ p).1 (Φ p).2| ≤ K) →
      HasPhaseNear he u K' X ε s (z 0) (z 1) (Φ c) := by
  obtain ⟨K', hK', h1⟩ := exists_hasPhaseNear_of_norm_sub_le (he := he) hdir hn D κ K
    (t := t / 4) (by positivity)
  refine ⟨K', hK', fun {ε X} hε => ?_⟩
  obtain ⟨C₁, hC₁, h1⟩ := h1 (X := X) hε
  obtain ⟨C₂, hC₂, h2⟩ := exists_abs_norm_alphaField_sub_le (he := he) hdir hn D κ K ht
    (ε := 1 / (2 * C₁)) (by positivity)
  refine ⟨1 + C₁ + C₂, by positivity, fun r s l v z Φ J c hr hs hs' hc hΦ => ?_⟩
  intro z' hz hm
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < √r := Real.sqrt_pos.2 (by linarith)
  have hα (j : Fin 2) (p : ℂ × ℂ) : alphaField he u v (z' j) (Φ p).1 (Φ p).2 =
      (√r)⁻¹ • alphaField he u v (z j) (Φ p).1 (Φ p).2 := (alphaField_smul _).1
  have hb : ball c (t / 4) ⊆ ball c t := ball_subset_ball (by linarith)
  have h3 (j : Fin 2) := h2 r l v (z' j) Φ J c (by linarith) hc hΦ (fun p hp => ⟨(hz p hp).1,
    ((hz p hp).2 j).1, by
      rw [hα]
      exact smul_ne_zero (inv_ne_zero hr0.ne') ((hz p hp).2 j).2⟩) (hm j)
  refine h1 r s l v z Φ J c (by linarith) hs hs' (hb.trans hc) (hΦ.mono hb)
    (fun p hp => ⟨(hz p (hb hp)).1, fun j => ((hz p (hb hp)).2 j).1⟩)
    ((setIntegral_defect_le hr1 isOpen_ball hc hΦ.contMDiffOn (fun p hp => ⟨(hz p hp).1,
      ((hz p hp).2 0).1⟩) hb).trans (hm 0)) fun p hp => ?_
  have h4 := h3 0 p hp
  have h5 := h3 1 p hp
  rw [hα, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, ← div_eq_inv_mul] at h4 h5
  have h6 : |‖alphaField he u v (z 0) (Φ p).1 (Φ p).2‖ / √r -
      ‖alphaField he u v (z 1) (Φ p).1 (Φ p).2‖ / √r| ≤ 1 / C₁ := by
    have h7 := (abs_sub_le _ (√(l (Φ p).1 (Φ p).2)) _).trans
      (add_le_add h4 ((abs_sub_comm _ _).trans_le h5))
    refine h7.trans_eq ?_
    field_simp
    norm_num
  rwa [← sub_div, abs_div, abs_of_pos hr0, div_le_div_iff₀ hr0 hC₁, one_mul, mul_comm] at h6

end SeibergWitten.MovingPath
