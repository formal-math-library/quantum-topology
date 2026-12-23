/-
Solutions for a large field that moves differ by a phase along a surface near their zeros.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.NearZero
import Canon.Lemmas.SeibergWitten.MovingPath.PhaseOfLength
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisLength

/-!
# Phases along a surface

If the zeros of two solutions are near a surface, much nearer than `1 / √r`, then near the surface
the solutions have nearly the same length. So they differ by a phase.

## Main results

* `SeibergWitten.MovingPath.exists_abs_norm_alphaField_sub_norm_le`: the lengths.
* `SeibergWitten.MovingPath.exists_hasPhaseNear_of_isAxisChart`: the phase.
-/

open Complex EmbeddedContact Manifold MeasureTheory Metric Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

/-- The number of zeros over a point on a smaller scale. -/
private theorem setIntegral_windingForm_half {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
    (hw : ContDiffOn ℝ ∞ w (ball 0 2)) (hA : ContDiffOn ℝ ∞ A (ball 0 2))
    (h : ∀ z : ℂ, ‖z‖ < 1 → ‖w (0, z)‖ ^ 2 < 3 / 4 → ‖z‖ < 1 / 2) :
    ∫ z in ball 0 1, windingForm (fun p => w ((1 / 2 : ℝ) • p))
      (fun p => (A ((1 / 2 : ℝ) • p)).comp ((1 / 2 : ℝ) • .id ℝ (ℂ × ℂ))) (0, z)
        ![(0, 1), (0, I)] = ∫ z in ball 0 1, windingForm w A (0, z) ![(0, 1), (0, I)] := by
  have hb {z : ℂ} (hz : ‖z‖ < 1) : ((0 : ℂ), z) ∈ ball (0 : ℂ × ℂ) 2 := by
    simpa using hz.trans one_lt_two
  have h1 := setIntegral_windingForm_line isOpen_ball hw hA (p := 0)
    (N := (1 / 2 : ℝ) • .id ℝ (ℂ × ℂ)) (l := 0) (c := 1 / 2) (by norm_num)
    (fun t => by ext <;> simp) (B := 1) (fun z hz => hb (by
      have h2 : ‖(1 / 2 : ℂ)‖ * 1 ≤ 1 := by norm_num
      exact (mem_ball_zero_iff.1 hz).trans_le h2)) 0
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  simp only [pow_zero, mul_one, zero_add, zero_mul, Prod.fst_zero, Prod.snd_zero, h2,
    integral_complex_ofReal, ofReal_inj] at h1
  refine h1.trans (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
    (ball_subset_ball one_half_lt_one.le) fun z hz => ?_).symm
  have hz1 := mem_ball_zero_iff.1 hz.1
  rw [windingForm_eq_zero isOpen_ball hw hA (hb hz1) (not_lt.1 fun h3 =>
    hz.2 (mem_ball_zero_iff.2 (h z hz1 h3)))]
  rfl

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The bound of the derivatives is not important. -/
theorem IsAxisChart.of_le {v : ℝ → Y → Fin 3 → ℝ} {K K' : ℝ} {Z : Set (ℝ × Y)}
    {Ψ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (h : IsAxisChart he v K Z Ψ J)
    (hK : K ≤ K') : IsAxisChart he v K' Z Ψ J where
  contMDiffOn := h.contMDiffOn
  injOn := h.injOn
  contDiffOn := h.contDiffOn
  isNearlyStandard := h.isNearlyStandard.of_le hK
  boxQuaternion_apply := h.boxQuaternion_apply
  norm_le p hp x := (h.norm_le p hp x).trans (by gcongr)
  norm_iteratedFDeriv_le p hp k hk := (h.norm_iteratedFDeriv_le p hp k hk).trans hK
  apply_eq := h.apply_eq
  norm_iteratedFDeriv_structure_le p hp := (h.norm_iteratedFDeriv_structure_le p hp).trans hK
  mem_iff := h.mem_iff

variable [CompactSpace Y] [T2Space Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
include hdir hn

/-- **The lengths along a surface** of two solutions whose zeros are near it are nearly the same. -/
theorem exists_abs_norm_alphaField_sub_norm_le (D κ K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ (r : ℝ) (l : ℝ → Y → ℝ) (v v' : ℝ → Y → Fin 3 → ℝ) (z : Fin 2 → ℝ → MonopoleFloer.Field Y)
      (Z : Set (ℝ × Y)) (Ψ : ℂ × ℂ → ℝ × Y) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (q : ℂ × ℂ → ℍ[ℝ]),
      C ≤ r → IsAxisChart he v K Z Ψ J → (∀ p ∈ ball 0 2, (∀ x, ‖J p x - I • x‖ ≤ ‖x‖ / 16) ∧
        r * ‖v' (Ψ p).1 (Ψ p).2 - v (Ψ p).1 (Ψ p).2‖ ≤ K) →
      ContDiffOn ℝ ∞ q (ball 0 2) → (∀ p ∈ ball (0 : ℂ × ℂ) 2, ‖q p‖ = 1 ∧
        imQ (v' (Ψ p).1 (Ψ p).2) * q p = q p * imQ (direction he u (Ψ p).2)) →
      (∀ p ∈ ball 0 2, IsFieldAt e D l v' (Ψ p).1 (Ψ p).2 ∧
        ∀ j, IsBoundedAt he u l v' κ r (z j) (Ψ p).1 (Ψ p).2) →
      (∀ j, ∫ p in ball 0 2, r * |defect l (z j) (Ψ p).1 (Ψ p).2| ≤ K ∧
        ∫ x in ball 0 1, windingForm (fieldCoordinate he u l (z j) Ψ q)
          (lineConnection he u (fun t => (z j t).1) Ψ q) (0, x) ![(0, 1), (0, I)] = 1 ∧
        ∀ p ∈ ball (0 : ℂ × ℂ) 2, alphaField he u v' (z j) (Ψ p).1 (Ψ p).2 = 0 →
          C * √r * ‖p.2‖ ≤ 1) →
      ∀ p ∈ ball 0 (1 / 4), |‖alphaField he u v' (z 0) (Ψ p).1 (Ψ p).2‖ -
        ‖alphaField he u v' (z 1) (Ψ p).1 (Ψ p).2‖| ≤ ε := by
  obtain ⟨S, hS, hI⟩ := exists_setIntegral_comp_smul_le one_half_pos
  obtain ⟨K₁, hK₁, h1⟩ := exists_isSheetSection_of_isAxisChart (he := he) hdir hn D κ
    (|K| / (1 / 2) + S * |K|)
  obtain ⟨K₀, hK₀, hKK₀, hJ'⟩ := exists_isFieldChart_of_near he D K
  obtain ⟨C₀, hC₀, h0⟩ := exists_alphaField_eq_zero (he := he) hdir hn D κ K₀ one_pos
  obtain ⟨C₂, hC₂, h2⟩ := exists_abs_norm_sub_norm_le (2 * K₁ + |K|) (ε := ε / (|D| + 1))
    (by positivity)
  have hK := abs_nonneg K
  set δ := 2 * (1 + C₀)
  refine ⟨K₀ + K₁ + C₀ + 2 * C₂ + δ ^ 2 + (C₂ * δ) ^ 2, by positivity,
    fun r l v v' z Z Ψ J q hr hΨ hJ hq hq1 hz h p hp => ?_⟩
  have hδ := sq_nonneg (C₂ * δ)
  have hδ' := sq_nonneg δ
  have hr0 : 0 < √r := Real.sqrt_pos.2 (by linarith)
  have hδr : δ < √r := Real.lt_sqrt_of_sq_lt (by linarith)
  obtain ⟨h3, h4, -⟩ := hΨ.comp_smul_zero one_half_pos one_half_lt_one.le
  have hU {p : ℂ × ℂ} (hp : p ∈ ball 0 2) : (1 / 2 : ℝ) • p ∈ ball (0 : ℂ × ℂ) 1 := by
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg one_half_pos.le]
    linarith
  have hb : ball (0 : ℂ × ℂ) 1 ⊆ ball 0 2 := ball_subset_ball one_le_two
  have hr1 : 1 ≤ r := by linarith
  have h5 : 0 ≤ S * |K| := by positivity
  obtain ⟨J', hJ', -⟩ := hJ' r l v v' (ball 0 2) Ψ J (by linarith) isOpen_ball (convex_ball 0 2)
    hΨ.toIsFieldChart hJ fun p hp => (hz p hp).1
  obtain ⟨L, hL⟩ := h1 r l v v' Z _ _ (fun p => q ((1 / 2 : ℝ) • p)) (by linarith)
    (h3.of_le (K' := |K| / (1 / 2) + S * |K|) (by
      linarith [div_le_div_of_nonneg_right (le_abs_self K) one_half_pos.le]))
    (fun p hp => ⟨(hJ _ (hb (hU hp))).1, (hJ _ (hb (hU hp))).2.trans (by
      linarith [le_abs_self K, div_le_div_of_nonneg_right (le_abs_self K) one_half_pos.le])⟩)
    (hq.comp (contDiff_const_smul _).contDiffOn fun p hp => hb (hU hp))
    (fun p hp => hq1 _ (hb (hU hp))) fun p hp => (hz _ (hb (hU hp))).1
  have h6 (j : Fin 2) := hL (z j) (fun p hp => (hz _ (hb (hU hp))).2 j) (by
    have h7 := hI (fun p => r * |defect l (z j) (Ψ p).1 (Ψ p).2|) 0 (ball 0 2) (ball 0 2)
      measurableSet_ball measurableSet_ball (fun p hp => by simpa using hb (hU hp))
      (fun p => by positivity) (integrableOn_defect hr1 isOpen_ball subset_rfl hΨ.contMDiffOn
        fun p hp => ⟨(hz p hp).1, (hz p hp).2 j⟩)
    simp only [zero_add] at h7
    refine h7.trans ((mul_le_mul_of_nonneg_left ((h j).1.trans (le_abs_self K)) hS.le).trans ?_)
    exact le_add_of_nonneg_left (by positivity))
  have hwα (j : Fin 2) {p : ℂ × ℂ} (hp : p ∈ ball 0 2) : ‖fieldCoordinate he u l (z j) Ψ q p‖ ^ 2 =
      ‖alphaField he u v' (z j) (Ψ p).1 (Ψ p).2‖ ^ 2 / l (Ψ p).1 (Ψ p).2 := by
    rw [norm_fieldCoordinate hn (hz p hp).1.eventually_dotProduct_self.self_of_nhds (hq1 p hp).1
      (hq1 p hp).2, div_pow, Real.sq_sqrt (hz p hp).1.length_bounds.2.1.le]
  have h7 (j : Fin 2) {c : ℂ × ℂ} (hc : c ∈ ball 0 1) (hcα : ‖alphaField he u v' (z j) (Ψ c).1
      (Ψ c).2‖ ^ 2 < 3 / 4 * l (Ψ c).1 (Ψ c).2) : ‖c.2‖ ≤ δ / 2 / √r := by
    have h8 : ball c 1 ⊆ ball 0 2 := ball_subset_ball' (by linarith [mem_ball.1 hc])
    obtain ⟨x, hx, hx0⟩ := h0 r l v' (z j) Ψ J' c (by linarith) h8 (hJ'.mono h8)
      (fun p hp => ⟨(hz p (h8 hp)).1, (hz p (h8 hp)).2 j⟩)
      ((setIntegral_defect_le hr1 isOpen_ball subset_rfl hΨ.contMDiffOn (fun p hp => ⟨(hz p hp).1,
        (hz p hp).2 j⟩) h8).trans ((h j).1.trans hKK₀)) hcα
    have h9 := (h j).2.2 x (h8 (closedBall_subset_ball (by
      rw [div_lt_one hr0]
      linarith) hx)) hx0
    rw [mem_closedBall_iff_norm', le_div_iff₀ hr0] at hx
    rw [le_div_iff₀ hr0]
    have h10 := norm_le_norm_add_norm_sub x.2 c.2
    have h11 : ‖x.2 - c.2‖ ≤ ‖c - x‖ := by
      rw [norm_sub_rev]
      exact norm_snd_le (c - x)
    have h12 : 0 ≤ √r * ‖x.2‖ := by positivity
    have h13 : (1 : ℝ) * (√r * ‖x.2‖) ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith) h12).trans
      ((mul_assoc _ _ _).symm.trans_le h9)
    nlinarith
  have h8 (j : Fin 2) : IsNearAxis (fun p => J ((1 / 2 : ℝ) • p)) (2 * K₁ + |K|) r (δ / √r)
      (fieldCoordinate he u l (z j) (fun p => Ψ ((1 / 2 : ℝ) • p)) fun p => q ((1 / 2 : ℝ) • p))
      (lineConnection he u (fun t => (z j t).1) (fun p => Ψ ((1 / 2 : ℝ) • p))
        fun p => q ((1 / 2 : ℝ) • p)) := by
    refine ⟨(h6 j).isVortexSection.of_le (by linarith) ?_, (h6 j).hasSmallTorsion.of_le
      (h6 j).isVortexSection.contDiffOn.continuousOn (by linarith) (by linarith) (by linarith),
      (h6 j).integral_le.trans (by linarith), ?_, fun p hp hwp => ?_⟩
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · obtain ⟨h9, h10⟩ := hz 0 (mem_ball_self two_pos)
      have hw := contDiffOn_fieldCoordinate (he := he) hdir hΨ.contMDiffOn hq h9.smooth_length
        (fun p hp => (hz p hp).1.length_bounds.2.1) (h10 j).smooth
      have hA := contDiffOn_lineConnection (he := he) (a := fun t => (z j t).1) hdir isOpen_ball
        hΨ.contMDiffOn hq (h10 j).smooth.1
      have h11 := setIntegral_windingForm_half hw hA fun x hx hwx => by
        have h12 : (0, x) ∈ ball (0 : ℂ × ℂ) 1 := by simpa using hx
        rw [hwα j (hb h12), div_lt_iff₀ (hz _ (hb h12)).1.length_bounds.2.1] at hwx
        refine (h7 j h12 hwx).trans_lt ?_
        rw [div_lt_iff₀ hr0]
        linarith
      rw [(h j).2.1] at h11
      refine Eq.trans (setIntegral_congr_fun measurableSet_ball fun x hx => congrArg
        (fun T : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ => T ![(0, 1), (0, I)]) (windingForm_congr .rfl ?_)) h11
      have h12 : (0, x) ∈ ball (0 : ℂ × ℂ) 1 := by simpa using hx
      filter_upwards [isOpen_ball.mem_nhds (hb h12)] with p hp
      have h13 : HasFDerivAt (fun p : ℂ × ℂ => (1 / 2 : ℝ) • p) ((1 / 2 : ℝ) • .id ℝ (ℂ × ℂ)) p :=
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (ℂ × ℂ)).hasFDerivAt
      have h14 := isOpen_ball.mem_nhds (hb (hU hp))
      rw [← h13.fderiv]
      exact lineConnection_comp ((hΨ.contMDiffOn.contMDiffAt h14).of_le (by simp))
        h13.differentiableAt ((hq.contDiffAt h14).differentiableAt (by simp))
    · have h9 : ‖fieldCoordinate he u l (z j) Ψ q ((1 / 2 : ℝ) • p)‖ ^ 2 < 3 / 4 := hwp
      rw [hwα j (hb (hU hp)), div_lt_iff₀ (hz _ (hb (hU hp))).1.length_bounds.2.1] at h9
      have h10 := h7 j (hU hp) h9
      rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg one_half_pos.le, div_right_comm] at h10
      linarith
  have hp2 : ‖(2 : ℝ) • p‖ < 1 / 2 := by
    rw [norm_smul, Real.norm_two]
    linarith [mem_ball_zero_iff.1 hp]
  have h9 := h2 _ L r (δ / √r) _ _ (by linarith) ?_ ?_ (h4.mono ?_) (h6 0).apply_smul
    (fun j => ⟨h8 j, (h6 j).hasVortexTrace.of_le (by linarith) (by linarith), fun p hp hp0 => ?_⟩)
    ((2 : ℝ) • p) ?_
  · have h10 : (1 / 2 : ℝ) • (2 : ℝ) • p = p := by
      rw [smul_smul]
      norm_num
    have h11 := hp2.trans_le (by norm_num : (1 / 2 : ℝ) ≤ 2)
    have h12 := (hz p (mem_ball_zero_iff.2 (by linarith [mem_ball_zero_iff.1 hp]))).1.length_bounds
    rw [(h6 0).norm_eq _ (mem_ball_zero_iff.2 h11), (h6 1).norm_eq _ (mem_ball_zero_iff.2 h11), h10,
      ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      div_le_iff₀ (Real.sqrt_pos.2 h12.2.1)] at h9
    refine h9.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    rw [abs_of_nonneg (by linarith), Real.sqrt_le_left (by linarith)]
    nlinarith
  · rw [mul_div_assoc', div_le_one hr0]
    exact Real.le_sqrt_of_sq_le (by linarith)
  · rw [mul_assoc, div_mul_cancel₀ _ hr0.ne']
    nlinarith
  · linarith [le_abs_self K]
  · have h9 := hwα j (hb (hU (hb hp)))
    have h10 : fieldCoordinate he u l (z j) Ψ q ((1 / 2 : ℝ) • p) = 0 := hp0
    rw [h10, norm_zero, zero_pow two_ne_zero, eq_comm, div_eq_zero_iff, or_iff_left
      (hz _ (hb (hU (hb hp)))).1.length_bounds.2.1.ne', sq_eq_zero_iff, norm_eq_zero] at h9
    have h11 := (h j).2.2 _ (hb (hU (hb hp))) h9
    rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg one_half_pos.le] at h11
    have h12 : 2 * C₂ * (√r * ‖p.2‖) ≤ (K₀ + K₁ + C₀ + 2 * C₂ + δ ^ 2 + (C₂ * δ) ^ 2) *
        (√r * ‖p.2‖) := by
      gcongr
      linarith
    linarith
  · exact mem_ball_zero_iff.2 hp2

/-- **Phases along a surface**: two solutions whose zeros are near the surface. -/
theorem exists_hasPhaseNear_of_isAxisChart (D κ K : ℝ) : ∃ K' : ℝ, 0 < K' ∧ ∀ {ε X : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (r s : ℝ) (l : ℝ → Y → ℝ) (v v' : ℝ → Y → Fin 3 → ℝ)
      (z : Fin 2 → ℝ → MonopoleFloer.Field Y) (Z : Set (ℝ × Y)) (Ψ : ℂ × ℂ → ℝ × Y)
      (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (q : ℂ × ℂ → ℍ[ℝ]), C ≤ r → s ≤ K * √r → √r ≤ K * s →
      IsAxisChart he v K Z Ψ J →
      (∀ p ∈ ball 0 2, (∀ x, ‖J p x - I • x‖ ≤ ‖x‖ / 16) ∧
        r * ‖v' (Ψ p).1 (Ψ p).2 - v (Ψ p).1 (Ψ p).2‖ ≤ K) →
      ContDiffOn ℝ ∞ q (ball 0 2) → (∀ p ∈ ball (0 : ℂ × ℂ) 2, ‖q p‖ = 1 ∧
        imQ (v' (Ψ p).1 (Ψ p).2) * q p = q p * imQ (direction he u (Ψ p).2)) →
      let z' (j : Fin 2) (t : ℝ) : MonopoleFloer.Field Y := ((z j t).1, (√r)⁻¹ • (z j t).2)
      (∀ p ∈ ball 0 2, IsFieldAt e D l v' (Ψ p).1 (Ψ p).2 ∧
        ∀ j, IsBoundedAt he u l v' κ r (z' j) (Ψ p).1 (Ψ p).2) →
      (∀ j, ∫ p in ball 0 2, r * |defect l (z' j) (Ψ p).1 (Ψ p).2| ≤ K ∧
        ∫ x in ball 0 1, windingForm (fieldCoordinate he u l (z' j) Ψ q)
          (lineConnection he u (fun t => (z j t).1) Ψ q) (0, x) ![(0, 1), (0, I)] = 1 ∧
        ∀ p ∈ ball (0 : ℂ × ℂ) 2, alphaField he u v' (z j) (Ψ p).1 (Ψ p).2 = 0 →
          C * √r * ‖p.2‖ ≤ 1) →
      ∀ p ∈ ball 0 (1 / 8), HasPhaseNear he u K' X ε s (z 0) (z 1) (Ψ p) := by
  obtain ⟨K₀, hK₀, hKK₀, hJ'⟩ := exists_isFieldChart_of_near he D K
  obtain ⟨K', hK', h1⟩ := exists_hasPhaseNear_of_norm_sub_le (he := he) hdir hn D κ K₀
    (t := 1 / 8) (by norm_num)
  refine ⟨K', hK', fun {ε X} hε => ?_⟩
  obtain ⟨C₁, hC₁, h1⟩ := h1 (X := X) hε
  obtain ⟨C₂, hC₂, h2⟩ := exists_abs_norm_alphaField_sub_norm_le (he := he) hdir hn D κ K
    (ε := 1 / C₁) (by positivity)
  refine ⟨K₀ + C₁ + C₂, by positivity, fun r s l v v' z Z Ψ J q hr hs hs' hΨ hJ hq hq1 => ?_⟩
  intro z' hz h p hp
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < √r := Real.sqrt_pos.2 (by linarith)
  have hα (j : Fin 2) (p : ℂ × ℂ) : alphaField he u v' (z' j) (Ψ p).1 (Ψ p).2 =
      (√r)⁻¹ • alphaField he u v' (z j) (Ψ p).1 (Ψ p).2 := (alphaField_smul _).1
  have hb : ball p (1 / 8) ⊆ ball 0 (1 / 4) := ball_subset_ball' (by linarith [mem_ball.1 hp])
  have hb2 : ball p (1 / 8) ⊆ ball 0 2 := hb.trans (ball_subset_ball (by norm_num))
  have h3 := h2 r l v v' z' Z Ψ J q (by linarith) hΨ hJ hq hq1 hz fun j => ⟨(h j).1, (h j).2.1,
    fun p hp hp0 => ?_⟩
  · obtain ⟨J', hJ', -⟩ := hJ' r l v v' (ball 0 2) Ψ J (by linarith) isOpen_ball (convex_ball 0 2)
      hΨ.toIsFieldChart hJ fun p hp => (hz p hp).1
    have hK : 0 ≤ K := (norm_nonneg _).trans
      (hΨ.norm_iteratedFDeriv_le 0 (mem_ball_self two_pos) 0 (by simp))
    have hs0 : 0 < s := pos_of_mul_pos_right (hr0.trans_le hs') hK
    refine h1 r s l v' z Ψ J' p (by linarith) (hs.trans (by gcongr)) (hs'.trans (by gcongr)) hb2
      (hJ'.mono hb2) (fun p hp => hz p (hb2 hp)) ((setIntegral_defect_le hr1 isOpen_ball
        subset_rfl hΨ.contMDiffOn (fun p hp => ⟨(hz p hp).1, (hz p hp).2 0⟩) hb2).trans
          ((h 0).1.trans hKK₀)) fun x hx => ?_
    have h4 := h3 x (hb hx)
    rwa [hα, hα, norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.2 hr0), ← div_eq_inv_mul, div_le_div_iff₀ hr0 hC₁, one_mul,
      mul_comm] at h4
  · rw [hα, smul_eq_zero, or_iff_right (inv_ne_zero hr0.ne')] at hp0
    refine le_trans ?_ ((h j).2.2 p hp hp0)
    gcongr
    linarith

end SeibergWitten.MovingPath
