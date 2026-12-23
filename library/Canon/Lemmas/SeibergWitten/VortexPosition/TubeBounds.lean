/-
Bounds for solutions of the Seiberg-Witten equations near elliptic orbits.
-/
import Canon.Lemmas.SeibergWitten.LargeField.InteriorMaximum
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatCurvature
import Canon.Lemmas.SeibergWitten.VortexPosition.ThickBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeSection

/-!
# Bounds for solutions in tubes

The first part `α` of a solution of the Seiberg-Witten equations in a tube: where it has no zeros,
`1 - |α|²` is at most a multiple of `1 / r`; in flat coordinates its derivative is complex linear up
to the derivative of the second part.

## Main results

* `SeibergWitten.VortexPosition.exists_tube_one_sub_le`: away from the zeros.
* `SeibergWitten.VortexPosition.norm_covariantDeriv_flatBox_le`: the derivative of `α`.
* `SeibergWitten.VortexPosition.selfDual_le`: the self-dual part of the curvature.
-/

open Complex EmbeddedContact Manifold Metric FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface (orbitSpinor norm_orbitSpinor imQ_mul_orbitSpinor)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexPosition

/-- Exponentially small errors in terms of `√r` do not grow by powers of `r`. -/
theorem mul_exp_le_exp {C K K' r : ℝ} (hC : 0 ≤ C) (hK : 0 < K) (hK' : 2 * K + 384 * C * K ^ 4 ≤ K')
    (hr : K' ≤ r) : C * r * Real.exp (-(√r / K)) ≤ Real.exp (-(√r / K')) := by
  have h0 : 0 ≤ 384 * C * K ^ 4 := by positivity
  have hr0 : 0 < r := by linarith
  have h1 := Real.pow_div_factorial_le_exp (√r / (2 * K)) (by positivity) 4
  have h2 : (√r / (2 * K)) ^ 4 / (Nat.factorial 4 : ℝ) = r ^ 2 / (384 * K ^ 4) := by
    have h3 : √r ^ 4 = r ^ 2 := by rw [show √r ^ 4 = (√r ^ 2) ^ 2 by ring, Real.sq_sqrt hr0.le]
    rw [div_pow, h3]
    norm_num [Nat.factorial]
    ring
  have h3 : C * r ≤ r ^ 2 / (384 * K ^ 4) := by
    rw [le_div_iff₀ (by positivity)]
    have h4 : 384 * C * K ^ 4 * r ≤ r * r := by gcongr; linarith
    linarith
  calc C * r * Real.exp (-(√r / K)) ≤ Real.exp (√r / (2 * K)) * Real.exp (-(√r / K)) := by
        gcongr
        exact h3.trans (h2.symm.trans_le h1)
    _ = Real.exp (-(√r / (2 * K))) := by
        rw [← Real.exp_add]
        congr 1
        field_simp
        ring
    _ ≤ _ := by
        gcongr
        linarith

section

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb in
/-- **The derivative of the first part** of a solution whose zeros have bounded mass. -/
theorem exists_gradientNorm_alphaPath_le [MeasurableSpace Y] [BorelSpace Y] (E : ℝ) : ∃ K, 0 < K ∧
    ∀ r, K ≤ r → ∀ z, IsThickPath he u v b E r z → ∀ t y, ‖(z t).2 y‖ ^ 2 ≤ 2 ∧
      gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y ^ 2 ≤
        K * (r * (1 - ‖alphaPath he u v z t y‖ ^ 2) + K) := by
  obtain ⟨κ, hκ, h1⟩ := exists_isThickPath_bounds (he := he) hdir hn hv hv1 hb E
  obtain ⟨m, hm, h2⟩ := exists_gradientNorm_parts_le (he := fun _ => he) (u := fun _ => u)
    (isFrameFamily_const (W := ℝ) he) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    (LargeField.isSmoothFunctionFamily_const hv) (fun _ => hv1)
  refine ⟨2 * κ + 4 * m ^ 2 + 1, by positivity, fun r hr z hz t y => ?_⟩
  have hm2 := sq_nonneg m
  have hr0 : 0 < r := by linarith
  obtain ⟨h3, -, h4⟩ := h1 r (by linarith) z hz t y
  have h5 := norm_sq_spinor_eq (he := he) (u := u) (z := z) hn hv1 t y
  have h6 : κ / r ≤ 1 := (div_le_one hr0).2 (by linarith)
  have h7 := (h2 0 rfl z hz.smooth t y).1
  set X := r * (1 - ‖alphaPath he u v z t y‖ ^ 2) with hX
  set G := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y
  set N := ‖(z t).2 y‖
  have hG : G ^ 2 ≤ κ * (X + κ) := by
    rw [div_le_iff₀ hr0] at h4
    refine h4.trans_eq ?_
    rw [hX]
    field_simp
  have hXκ : 0 ≤ X + κ := by
    have h8 : ‖alphaPath he u v z t y‖ ^ 2 ≤ 1 + κ / r := by
      linarith [sq_nonneg ‖betaPath he u v z t y‖]
    have h9 := mul_le_mul_of_nonneg_left h8 hr0.le
    rw [mul_one_add, mul_div_cancel₀ _ hr0.ne'] at h9
    linarith
  refine ⟨by linarith, (pow_le_pow_left₀ (gradientNorm_nonneg _ _) h7 2).trans ?_⟩
  have h8 : (G + m * N) ^ 2 ≤ 2 * G ^ 2 + 2 * (m ^ 2 * N ^ 2) := by linarith [sq_nonneg (G - m * N)]
  have h9 : m ^ 2 * N ^ 2 ≤ m ^ 2 * 2 := by gcongr; linarith
  have h10 : 0 ≤ (4 * m ^ 2 + 1) * (X + κ) := by positivity
  have h11 : 0 ≤ (2 * κ + 4 * m ^ 2) * (κ + 4 * m ^ 2 + 1) := by positivity
  linarith

end

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (T : LinearTube e)

include hdir hn hv hv1 hb in
/-- **Inside an open set without zeros** a solution has nearly length one. -/
theorem exists_one_sub_le_inside {O A : Set (ℝ × Y)} (hO : IsOpen O) (hA : IsCompact A)
    (hAO : A ⊆ O) : ∃ K, 0 < K ∧ ∀ r, K ≤ r → ∀ z B, IsPath he u v b r z →
      (∀ t y, ‖(z t).2 y‖ ≤ B) → (∀ p ∈ O, 1 / 2 ≤ ‖alphaPath he u v z p.1 p.2‖ ^ 2) → ∀ p ∈ A,
        1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2 ≤ K / r := by
  obtain ⟨l, hl, h1⟩ := exists_norm_sq_spinor_le hdir hn hv hv1 hb
  obtain ⟨L, hL, h2⟩ := exists_le_pathLaplacian_decayFunction hdir hn hv hb
  obtain ⟨k, hk, h2⟩ := h2 l hl.le
  obtain ⟨C, hC, h3⟩ := exists_le_of_le_pathLaplacian (W := ℝ) (he := fun _ => he)
    (isFrameFamily_const he) isCompact_singleton hO hA hAO
  refine ⟨1 + l + k + C * (7 + L * 2) + (3 * k + 3), by positivity,
    fun r hr z B hz hB hα p hp => ?_⟩
  have hC0 : 0 ≤ C * (7 + L * 2) := by positivity
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have h4 (t : ℝ) (y : Y) : ‖(z t).2 y‖ ^ 2 ≤ 2 := by
    have : l / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    linarith [h1 r hr0 z B hz hB t y]
  have h5 (t : ℝ) (y : Y) := norm_sq_spinor_eq (he := he) (u := u) (z := z) hn hv1 t y
  have h6 := h3 0 rfl r hr1 _ (isSmoothFunctionFamily_decayFunction (he := he) hdir hv hz.smooth L)
    (7 + L * 2) k (by positivity) hk (fun q _ => decayFunction_le hL (by
      linarith [h4 q.1 q.2, h5 q.1 q.2, sq_nonneg ‖alphaPath he u v z q.1 q.2‖]))
    (fun q hq _ => h2 r (by linarith) z q.1 q.2 (hz.isPathAt _ _) (.of_forall hv1)
      (h1 r hr0 z B hz hB _ _) (hα q hq)) p hp
  have h7 : ‖alphaPath he u v z p.1 p.2‖ ^ 2 ≤ 3 := by
    linarith [h4 p.1 p.2, h5 p.1 p.2, sq_nonneg ‖betaPath he u v z p.1 p.2‖]
  refine (one_sub_norm_sq_le_decayFunction hL h7).trans (h6.trans ?_)
  have h8 : C * (7 + L * 2) / r ^ 2 ≤ C * (7 + L * 2) / r := by
    gcongr
    exact le_self_pow₀ hr1 two_ne_zero
  refine (add_le_add_left h8 _).trans ?_
  rw [← add_div]
  gcongr
  linarith

include hdir hn hv hv1 hb in
/-- **In a tube** a solution has nearly length one at a distance from its zeros. -/
theorem exists_tube_one_sub_le {d δ : ℝ} (hδ : 0 < δ) (hd : d + δ ≤ T.radius) : ∃ K, 0 < K ∧ ∀ r,
    K ≤ r → ∀ z B, IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ s (p : ℝ × ℂ), ‖p.2‖ ≤ d →
      (∀ s' p', |s' - s| < δ → p' ∈ ball p δ → 1 / 2 ≤ ‖alphaPath he u v z s' (T p')‖ ^ 2) →
        1 - ‖alphaPath he u v z s (T p)‖ ^ 2 ≤ K / r := by
  have hc : IsCompact (Icc 0 T.period ×ˢ closedBall (0 : ℂ) d) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨K, hK, h1⟩ : ∃ K, 0 < K ∧ ∀ r, K ≤ r → ∀ z B, IsPath he u v b r z →
      (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ p ∈ Icc 0 T.period ×ˢ closedBall (0 : ℂ) d,
      (∀ s' p', |s'| < δ → p' ∈ ball p δ → 1 / 2 ≤ ‖alphaPath he u v z s' (T p')‖ ^ 2) →
        1 - ‖alphaPath he u v z 0 (T p)‖ ^ 2 ≤ K / r := by
    refine hc.induction_on (p := fun S => ∃ K, 0 < K ∧ ∀ r, K ≤ r → ∀ z B, IsPath he u v b r z →
      (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ p ∈ S,
      (∀ s' p', |s'| < δ → p' ∈ ball p δ → 1 / 2 ≤ ‖alphaPath he u v z s' (T p')‖ ^ 2) →
        1 - ‖alphaPath he u v z 0 (T p)‖ ^ 2 ≤ K / r) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
    · rintro S S' hS ⟨K, hK, h⟩
      exact ⟨K, hK, fun r hr z B hz hB p hp => h r hr z B hz hB p (hS hp)⟩
    · rintro S S' ⟨K, hK, h⟩ ⟨K', hK', h'⟩
      refine ⟨K + K', by positivity, fun r hr z B hz hB p hp hα => ?_⟩
      have hr0 : 0 < r := by linarith
      rcases hp with hp | hp
      · refine (h r (by linarith) z B hz hB p hp hα).trans ?_
        gcongr
        linarith
      · refine (h' r (by linarith) z B hz hB p hp hα).trans ?_
        gcongr
        linarith
    · intro p hp
      have hpT : ‖p.2‖ < T.radius := (mem_closedBall_zero_iff.1 hp.2).trans_lt (by linarith)
      obtain ⟨Ψ, hΨp, hΨ⟩ := VortexSurface.exists_localInverse (he := he) T hpT
      have h1 : ∀ᶠ y in 𝓝 (T p), T (Ψ y) = y ∧ Ψ y ∈ ball p (δ / 2) := by
        refine (hΨ.mono fun y hy => hy.2).and (hΨ.self_of_nhds.1.continuousAt ?_)
        rw [hΨp]
        exact ball_mem_nhds p (by positivity)
      obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.1 h1
      have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
      obtain ⟨A, hA, hAV, hAc⟩ := local_compact_nhds (hVo.mem_nhds hpV)
      obtain ⟨K, hK, h2⟩ := exists_one_sub_le_inside hdir hn hv hv1 hb
        (isOpen_Ioo.prod hVo) (isCompact_singleton.prod hAc)
        (prod_mono (singleton_subset_iff.2 (⟨neg_lt_zero.2 hδ, hδ⟩ : (0 : ℝ) ∈ Ioo (-δ) δ)) hAV)
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (Filter.inter_mem
        ((LinearTube.contMDiffAt hpT).continuousAt hA) (ball_mem_nhds p (half_pos hδ))), K, hK,
        fun r hr z B hz hB q hq hα => h2 r hr z B hz hB (fun x hx => ?_) (0, T q) ⟨rfl, hq.1⟩⟩
      obtain ⟨h3, h4⟩ := hV hx.2
      rw [← h3]
      refine hα x.1 (Ψ x.2) (abs_lt.2 hx.1) (mem_ball.2 ?_)
      linarith [dist_triangle_right (Ψ x.2) q p, mem_ball.1 h4, mem_ball.1 hq.2]
  refine ⟨K, hK, fun r hr z B hz hB s p hp hα => ?_⟩
  set k := toIcoDiv T.period_pos 0 p.1
  have h2 : p.1 = toIcoMod T.period_pos 0 p.1 + k * T.period := by
    rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
  have h3 := toIcoMod_mem_Ico T.period_pos 0 p.1
  have h4 := h1 r hr (fun t => z (t + s)) B (hz.comp_add_const s) (fun t y => hB _ _)
    (toIcoMod T.period_pos 0 p.1, p.2) ⟨⟨h3.1, by simpa using h3.2.le⟩, by simpa using hp⟩
    fun s' q hs' hq => ?_
  · have h5 := T.apply_add_int_mul (p := (toIcoMod T.period_pos 0 p.1, p.2)) k
      (hp.trans_lt (by linarith))
    rw [← h2] at h5
    rw [← h5] at h4
    simpa [alphaPath] using h4
  · rw [mem_ball, Prod.dist_eq, max_lt_iff] at hq
    have h5 := norm_le_norm_sub_add q.2 p.2
    rw [← dist_eq_norm] at h5
    have h6 := hα (s' + s) (q.1 + k * T.period, q.2) (by simpa using hs') (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, h2]
      simpa using hq)
    rwa [T.apply_add_int_mul k (by linarith [hq.2])] at h6

omit [CompactSpace Y] [T2Space Y] in
include hn hv1 in
/-- **The self-dual part of the curvature** of a solution where `b` vanishes. -/
theorem selfDual_le {r t : ℝ} (hr : 0 ≤ r) {z : ℝ → MonopoleFloer.Field Y} {y : Y}
    (hz : IsPathAt he u v b r z t y) (hy : b y = 0) : ∃ P : ℍ[ℝ],
    (P = imQ fun k => deriv (fun s => (z s).1 y k) t +
      MonopoleFloer.starCurvature he u (z t).1 y k) ∧
    ‖P‖ ≤ r * (‖(z t).2 y‖ ^ 2 + 1) ∧
    ‖P * imQ (v y) - imQ (v y) * P‖ ≤
      4 * r * (‖alphaPath he u v z t y‖ * ‖betaPath he u v z t y‖) ∧
    ⟪P, imQ (v y)⟫ ≤ -(r * (1 - ‖alphaPath he u v z t y‖ ^ 2)) := by
  have hP : (imQ fun k => deriv (fun s => (z s).1 y k) t +
      MonopoleFloer.starCurvature he u (z t).1 y k) =
        r • (imQ (spinorVector (direction he u y) ((z t).2 y)) - imQ (v y)) := by
    simp only [← imQCLM_apply]
    rw [← map_sub, ← map_smul]
    congr 1
    funext k
    rw [hz.deriv_form.self_of_nhds k, hy]
    simp
  have hm := norm_imQ (hv1 y)
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · have h1 : ‖imQ (spinorVector (direction he u y) ((z t).2 y))‖ = ‖(z t).2 y‖ ^ 2 := by
      rw [imQ_spinorVector, norm_mul, norm_mul, norm_star, norm_imQ (hn y)]
      ring
    rw [hP, norm_smul, Real.norm_of_nonneg hr, ← h1, ← hm]
    gcongr
    exact norm_sub_le _ _
  · have h1 := mul_le_mul_of_nonneg_left
      (norm_commutator_spinorVector_le (hv1 y) (hn y) ((z t).2 y)) hr
    rw [hP, smul_mul_assoc, mul_smul_comm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr, sub_mul,
      mul_sub, sub_sub_sub_cancel_right]
    exact h1.trans_eq (by rw [alphaPath, betaPath]; ring)
  · have h1 : ⟪imQ (spinorVector (direction he u y) ((z t).2 y)), imQ (v y)⟫ =
        ‖alphaPath he u v z t y‖ ^ 2 - ‖betaPath he u v z t y‖ ^ 2 := by
      rw [inner_imQ, sum_spinorVector_mul (direction he u y) (v y) ((z t).2 y)]
      rfl
    rw [hP, real_inner_smul_left, inner_sub_left, h1, real_inner_self_eq_norm_sq, hm]
    have h2 : 0 ≤ r * ‖betaPath he u v z t y‖ ^ 2 := by positivity
    linarith

variable {T} (hT : T.IsAdapted he u v b) {ν : ℝ} (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)
  {p : ℂ × ℂ} (hp : ‖p.2‖ < T.radius)

omit [CompactSpace Y] [T2Space Y] in
include hdir hn hv hv1 hT hν hp in
/-- **The covariant derivative** of a solution in flat coordinates: it is complex linear up to the
derivative of the part `β`. -/
theorem norm_covariantDeriv_flatBox_le {r : ℝ} {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsPathAt he u v b r z (T.flatBox ν p).1 (T.flatBox ν p).2) (x : ℂ × ℂ) :
    let w := lineCoordinate he u v z (T.flatBox ν) fun _ => orbitSpinor 1
    let A := lineConnection he u (fun t => (z t).1) (T.flatBox ν) fun _ => orbitSpinor 1
    ‖covariantDeriv A w p x‖ ≤ 16 * gradientNorm he u (fun t => (z t).1) (alphaPath he u v z)
      (T.flatBox ν p).1 (T.flatBox ν p).2 * ‖x‖ ∧
    ‖covariantDeriv A w p (I • x) - I * covariantDeriv A w p x‖ ≤ 16 * gradientNorm he u
      (fun t => (z t).1) (betaPath he u v z) (T.flatBox ν p).1 (T.flatBox ν p).2 * ‖x‖ := by
  intro w A
  have hV : IsOpen {c : ℂ × ℂ | ‖c.2‖ < T.radius} := isOpen_lt continuous_snd.norm continuous_const
  have hq : ‖exp (ν * p.1.im * I) * p.2‖ < T.radius := (LinearTube.norm_exp_mul_snd ν p).trans_lt hp
  have hq1 : ‖orbitSpinor 1‖ = 1 := by rw [norm_orbitSpinor, norm_one]
  have hqv : imQ (v (T.flatBox ν p).2) * orbitSpinor 1 =
      orbitSpinor 1 * imQ (direction he u (T.flatBox ν p).2) := by
    have h1 : v (T.flatBox ν p).2 = _ := hT.field_eq _ hq
    have h2 : direction he u (T.flatBox ν p).2 = _ := hT.direction_eq _ hq
    rw [h1, h2, imQ_mul_orbitSpinor]
  have h1 (x : ℂ × ℂ) : covariantDeriv A w p x = spinorInner (direction he u (T.flatBox ν p).2)
      (∑ i, boxComponent he (T.flatBox ν) p i x • covariantPath he u (fun t => (z t).1) i
        (alphaPath he u v z) (T.flatBox ν p).1 (T.flatBox ν p).2) (orbitSpinor 1) :=
    covariantDeriv_spinorInner hdir hn (isSmoothFunctionFamily_alphaPath hdir hv hz.smooth)
      (imQ_mul_alphaPart (hv1 _) (hn _))
      (((T.contMDiffOn_flatBox ν).contMDiffAt (hV.mem_nhds hp)).mdifferentiableAt (by simp))
      (differentiableAt_const _) (.of_forall fun _ => hq1) hqv x
  have h2 := LinearTube.norm_boxQuaternion_flatBox_le (he := he) hν hp x
  constructor
  · rw [h1]
    refine (norm_spinorInner_le (hn _) _ hq1).trans ?_
    have h3 (i : Option (Fin 3)) : ‖boxComponent he (T.flatBox ν) p i x •
        covariantPath he u (fun t => (z t).1) i (alphaPath he u v z) (T.flatBox ν p).1
          (T.flatBox ν p).2‖ ≤ 2 * ‖x‖ * gradientNorm he u (fun t => (z t).1) (alphaPath he u v z)
            (T.flatBox ν p).1 (T.flatBox ν p).2 := by
      have h4 := abs_real_inner_le_norm (boxQuaternion he (T.flatBox ν) p x) (pathUnit i)
      rw [inner_boxQuaternion, norm_pathUnit, mul_one] at h4
      rw [norm_smul]
      exact mul_le_mul (h4.trans h2) (norm_covariantPath_le i _ _) (norm_nonneg _) (by positivity)
    have h4 := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => h3 i)
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at h4
    push_cast at h4
    linarith
  · rw [h1, h1, spinorInner_sub_I_mul (hn _)]
    refine (norm_spinorInner_le (hn _) _ hq1).trans ?_
    have h3 (i : Option (Fin 3)) := imQ_mul_covariantPath_alphaPath (he := he) (u := u) hdir hn hv
      hz.smooth i (T.flatBox ν p).1 (y := (T.flatBox ν p).2) (.of_forall hv1)
    have h4 := norm_sum_inner_smul_add_le (hv1 _) (hn _) h3
      (norm_dirac_alphaPath_le hdir hv hz) (boxQuaternion he (T.flatBox ν) p x)
    have h5 (i : Option (Fin 3)) : unitDeriv he i (fun y => imQ (v y)) (T.flatBox ν p).2 = 0 :=
      unitDeriv_tube hν hq hT hv i
    have h6 : imQ (v (T.flatBox ν p).2) = imQ ![1, 0, 0] := congrArg imQ (hT.field_eq _ hq)
    rw [h6, ← LinearTube.boxQuaternion_flatBox_I_smul hν hp] at h4
    simp only [inner_boxQuaternion, h5, norm_zero, Finset.sum_const_zero, zero_mul, add_zero] at h4
    have h7 := mul_le_mul_of_nonneg_right h2 (gradientNorm_nonneg (he := he) (u := u)
      (a := fun t => (z t).1) (f := betaPath he u v z) (T.flatBox ν p).1 (T.flatBox ν p).2)
    linarith

end SeibergWitten.VortexPosition
