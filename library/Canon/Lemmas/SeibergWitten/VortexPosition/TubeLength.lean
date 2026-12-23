/-
Solutions with the same zeros near an elliptic orbit have nearly the same length.
-/
import Canon.Lemmas.SeibergWitten.LargeField.WindingCount
import Canon.Lemmas.SeibergWitten.VortexPosition.Box
import Canon.Lemmas.SeibergWitten.VortexPosition.Dilation
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatBox
import Canon.Lemmas.SeibergWitten.VortexPosition.SameLength
import Canon.Lemmas.SeibergWitten.VortexPosition.ThickBox
import Canon.Lemmas.SeibergWitten.VortexPosition.TimeMove

/-!
# The length of solutions in flat tubes

Near an elliptic orbit two solutions of the Seiberg-Witten equations whose zeros are near the same
sheets have nearly the same length, if the sheets are nearly parallel to the orbit.

## Main result

* `SeibergWitten.VortexPosition.tendsto_norm_sub_norm_of_flatBox`
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Manifold MeasureTheory Metric Set
open SeibergWitten.LargeField SeibergWitten.VortexLine FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

open VortexSurface (leftMul orbitSpinor norm_orbitSpinor imQ_mul_orbitSpinor)

/-- Zeros near given points, in other coordinates. -/
theorem HasRootsNear.of_forall_eq {f g : ℂ → ℂ} {d ε σ : ℝ} {b : ℂ} {m : ℕ} {y : Fin m → ℂ}
    (h : HasRootsNear f d ε y) (hσ : 0 < σ) (hb : ‖b‖ + σ ≤ d)
    (hg : ∀ x ∈ ball (0 : ℂ) 1, g x = f (b + σ * x)) :
    HasRootsNear g 1 (ε / σ) fun i => (y i - b) / σ := by
  have hσ' : (σ : ℂ) ≠ 0 := ofReal_ne_zero.2 hσ.ne'
  have h1 {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) : b + σ * x ∈ ball 0 d := by
    rw [mem_ball_zero_iff] at hx ⊢
    have h2 := norm_add_le b (σ * x)
    rw [norm_mul, norm_real, Real.norm_of_nonneg hσ.le] at h2
    nlinarith
  have h2 (c x : ℂ) : ‖(c - b) / σ - x‖ = ‖c - (b + σ * x)‖ / σ := by
    rw [div_sub' hσ', norm_div, norm_real, Real.norm_of_nonneg hσ.le, sub_add_eq_sub_sub]
  refine ⟨fun x hx h0 => ?_, fun z s hs hz hy => ?_⟩
  · rw [hg x hx] at h0
    obtain ⟨i, hi⟩ := h.1 _ (h1 hx) h0
    refine ⟨i, ?_⟩
    rw [norm_sub_rev, h2, norm_sub_rev]
    gcongr
  · have h3 (t : ℝ) : g (z + s * exp (2 * Real.pi * t * I)) =
        f (b + σ * z + (σ * s : ℝ) * exp (2 * Real.pi * t * I)) := by
      have h4 : ‖exp (2 * Real.pi * t * I)‖ = 1 := by
        rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_mul, norm_exp_ofReal_mul_I]
      rw [hg _ (hz _)]
      · push_cast
        ring_nf
      · rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, h4, norm_real,
          Real.norm_of_nonneg hs.le, mul_one]
    have h4 (i : Fin m) : y i ∈ ball (b + σ * z) (σ * s) ↔ (y i - b) / σ ∈ ball z s := by
      rw [mem_ball_iff_norm, mem_ball_iff_norm, h2, div_lt_iff₀' hσ]
    have h5 := h.2 (b + σ * z) (σ * s) (by positivity) (fun x hx => ?_) fun i => ?_
    · rw [funext h3]
      convert h5 using 4
      exact (h4 _).symm
    · have h5 : (x - b) / σ ∈ closedBall z s := by
        rw [mem_closedBall_iff_norm, h2, div_le_iff₀' hσ]
        exact mem_closedBall_iff_norm.1 hx
      have h6 := h1 (hz h5)
      rwa [mul_div_cancel₀ _ hσ', add_sub_cancel] at h6
    · have h5 := hy i
      rwa [h2, div_sub' hσ.ne', abs_div, abs_of_pos hσ, div_lt_div_iff_of_pos_right hσ] at h5

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb

/-- Solutions in small balls of the tube, in flat coordinates. -/
private theorem exists_isVortexSection_tube {T : LinearTube e} (hT : T.IsAdapted he u v b) {ν : ℝ}
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (E : ℝ) {ρ σ : ℝ} (hρ : ρ < T.radius)
    (hσ : σ ∈ Ioc 0 1) (hσT : σ ≤ T.period / 8) (t : ℝ) : ∃ K, ∀ K' r, K ≤ K' → K ≤ r → ∀ z,
      IsThickPath he u v b E r z → ∀ (c x : ℂ) (k : ℤ), ‖x‖ + σ ≤ ρ →
        |c.im - k * T.period - t| ≤ T.period / 4 → ∃ w A,
          (∀ p ∈ ball (0 : ℂ × ℂ) 1, w p = lineCoordinate he u v z (T.flatBox ν)
            (fun _ => orbitSpinor 1) (c + σ * p.1, x + σ * p.2)) ∧
          let J := fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)
          let L := fun _ => ContinuousLinearMap.id ℝ (ℂ × ℂ)
          IsVortexSection J K' (σ ^ 2 * r) (ball 0 1) w A ∧
            HasSmallTorsion J K' (σ ^ 2 * r) (ball 0 1) w A ∧
            HasVortexTrace L K' (σ ^ 2 * r) (ball 0 1) w A ∧
            ∫ p in ball 0 1, ‖windingForm w A p‖ ≤ K' := by
  have hτ := T.period_pos
  set τ := T.period
  let U : Set (ℂ × ℂ) := ball (t * I) (3 / 8 * τ) ×ˢ ball 0 ρ
  let V : Set (ℂ × ℂ) := {c | ‖c.2‖ < T.radius ∧ |c.1.im - t| < τ / 2}
  have hU : IsOpen U := isOpen_ball.prod isOpen_ball
  have hUb : Bornology.IsBounded U := isBounded_ball.prod isBounded_ball
  have hUc : IsCompact (closure U) := hUb.isCompact_closure
  have hUV : closure U ⊆ V := by
    rw [closure_prod_eq]
    rintro c ⟨h1, h2⟩
    have h3 := (abs_im_le_norm _).trans
      (mem_closedBall_iff_norm.1 (closure_ball_subset_closedBall h1))
    have h4 := mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall h2)
    simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at h3
    exact ⟨h4.trans_lt hρ, h3.trans_lt (by linarith)⟩
  have hV : IsOpen V := (isOpen_lt continuous_snd.norm continuous_const).and
    (isOpen_lt ((continuous_im.comp continuous_fst).sub continuous_const).abs continuous_const)
  have hΦ := LinearTube.isBox_flatBox (he := he) hν hT.field_eq t
  have hq1 (p) (hp : p ∈ V) : ‖orbitSpinor 1‖ = 1 ∧ imQ (v (T.flatBox ν p).2) * orbitSpinor 1 =
      orbitSpinor 1 * imQ (direction he u (T.flatBox ν p).2) := by
    have h1 := (LinearTube.norm_exp_mul_snd ν p).trans_lt hp.1
    have h2 : v (T.flatBox ν p).2 = _ := hT.field_eq _ h1
    have h3 : direction he u (T.flatBox ν p).2 = _ := hT.direction_eq _ h1
    exact ⟨by rw [norm_orbitSpinor, norm_one], by rw [h2, h3, imQ_mul_orbitSpinor]⟩
  have hJ : IsNearlyStandard (fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) 0 U :=
    { apply_apply p _ x := by simp [smul_smul]
      norm_sub_smul_le p _ x := by
        change ‖I • x - I • x‖ ≤ _
        rw [sub_self, norm_zero]
        positivity
      norm_sub_le p q _ _ := by simp }
  obtain ⟨K₁, h1⟩ := exists_isVortexSection_of_isThickPath hdir hn hv hv1 hb hUc hUV hV hΦ
    contDiffOn_const hq1 hJ E
  obtain ⟨K₂, h2⟩ := exists_isVortexSection_of_box hdir hn hv hv1 hb hUc hUV hU hV hΦ
    contDiffOn_const hq1 hJ E
  refine ⟨2 * |K₁| + |K₂| / σ ^ 2 + 1, fun K' r hK' hr z hz c x k hx hc => ?_⟩
  have hσ0 := hσ.1
  have a1 : 0 ≤ |K₂| / σ ^ 2 := by positivity
  have a2 : |K₂| ≤ |K₂| / σ ^ 2 := le_div_self (abs_nonneg _) (by positivity)
    (pow_le_one₀ hσ0.le hσ.2)
  have a3 := abs_nonneg K₁
  have a4 := le_abs_self K₁
  have a5 := le_abs_self K₂
  have hr0 : 0 < r := by linarith
  have hz' := hz.comp_add_const c.re
  obtain ⟨g1, g2, g3⟩ := h1 r (by linarith) _ hz'
  have g4 := (h2 r (by linarith) _ hz').2
  specialize g3 (fun _ => ContinuousLinearMap.id ℝ (ℂ × ℂ)) fun p hp x => ⟨rfl,
    LinearTube.norm_sq_boxQuaternion_flatBox hν (hUV (subset_closure hp)).1 x⟩
  have hK : 0 < K₁ := by
    have h3 : ((t * I, 0) : ℂ × ℂ) ∈ U :=
      ⟨mem_ball_self (by positivity), mem_ball_self (by linarith [norm_nonneg x])⟩
    have h4 := ((g3 _ h3).1 (1, 0)).1
    simp only [ContinuousLinearMap.id_apply, Prod.norm_def, norm_one, norm_zero, zero_le_one,
      sup_of_le_left, mul_one] at h4
    linarith
  -- the new coordinates
  set w := lineCoordinate he u v (fun s => z (s + c.re)) (T.flatBox ν) fun _ => orbitSpinor 1
  set A := lineConnection he u (fun s => (z (s + c.re)).1) (T.flatBox ν) fun _ => orbitSpinor 1
  have hε : ‖exp (k * (ν * τ : ℝ) * I)‖ = 1 := by
    rw [← ofReal_intCast, ← ofReal_mul, norm_exp_ofReal_mul_I]
  set ε := exp (k * (ν * τ : ℝ) * I)
  have hα : ‖(σ : ℂ)‖ = σ := by rw [norm_real, Real.norm_of_nonneg hσ0.le]
  have hβ : ‖ε * σ‖ = σ := by rw [norm_mul, hε, one_mul, hα]
  obtain ⟨L, hL⟩ := exists_dilation (ofReal_ne_zero.2 hσ0.ne')
    (mul_ne_zero (exp_ne_zero _) (ofReal_ne_zero.2 hσ0.ne') : ε * σ ≠ 0)
  set a : ℂ × ℂ := ((c.im - k * τ : ℝ) * I, ε * x) with ha
  have haU : MapsTo (fun p => a + L p) (ball 0 1) U := fun p hp => by
    have h3 := (norm_fst_le p).trans_lt (mem_ball_zero_iff.1 hp)
    have h4 := (norm_snd_le p).trans_lt (mem_ball_zero_iff.1 hp)
    constructor
    · have h5 : (a + L p).1 - t * I = (c.im - k * τ - t : ℝ) * I + σ * p.1 := by
        rw [Prod.fst_add, hL, ha]
        push_cast
        ring
      have h6 := norm_add_le ((c.im - k * τ - t : ℝ) * I) (σ * p.1)
      rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, hα, Real.norm_eq_abs] at h6
      rw [mem_ball_iff_norm, h5]
      nlinarith
    · have h5 : (a + L p).2 = ε * (x + σ * p.2) := by
        rw [Prod.snd_add, hL, ha]
        ring
      have h6 := norm_add_le x (σ * p.2)
      rw [norm_mul, hα] at h6
      rw [mem_ball_zero_iff, h5, norm_mul, hε, one_mul]
      nlinarith
  refine ⟨fun p => w (a + L p), fun p => (A (a + L p)).comp L.toContinuousLinearMap,
    fun p hp => ?_, (isVortexSection_dilation hK hσ hL hα hβ (fun _ _ => rfl) hU haU g1).of_le
      (by positivity) (by linarith), hasSmallTorsion_dilation hK hσ hL hα hβ (fun _ _ => rfl) hU haU
        (by linarith) hr0 g1 g2, hasVortexTrace_dilation hK hσ hL hα hβ hU haU (fun _ _ => rfl)
          (by linarith) hr0 g1.contDiffOn_form g3, ?_⟩
  · have h3 : ‖x + σ * p.2‖ < T.radius := by
      have h4 := (norm_snd_le p).trans_lt (mem_ball_zero_iff.1 hp)
      have h5 := norm_add_le x (σ * p.2)
      rw [norm_mul, hα] at h5
      nlinarith
    have h4 : a + L p = ((c.im - k * τ : ℝ) * I + σ * p.1, ε * (x + σ * p.2)) := by
      rw [hL, ha]
      exact Prod.ext rfl (by simp; ring)
    have h5 : T.flatBox ν (c + σ * p.1, x + σ * p.2) =
        ((T.flatBox ν (a + L p)).1 + c.re, (T.flatBox ν (a + L p)).2) := by
      rw [h4, ← LinearTube.flatBox_add_zsmul T ν k _ h3]
      have h5 : (c.im - k * τ : ℝ) * I + σ * p.1 + k * τ * I = c.im * I + σ * p.1 := by
        push_cast
        ring
      rw [h5]
      simp [LinearTube.flatBox, add_comm]
    change _ = spinorInner (direction he u (T.flatBox ν (c + σ * p.1, x + σ * p.2)).2)
      (alphaPath he u v z (T.flatBox ν (c + σ * p.1, x + σ * p.2)).1
        (T.flatBox ν (c + σ * p.1, x + σ * p.2)).2) _
    rw [h5]
    rfl
  · have h3 := integral_norm_windingForm_dilation hσ hL hα hβ hU haU hr0 g1 hUb measurableSet_ball
    have h4 := (le_div_iff₀' (by positivity)).2 (h3.trans (g4.trans a5))
    linarith

/-- **Solutions in small balls** of the tube, in flat coordinates. -/
theorem exists_isVortexSection_flatBox {T : LinearTube e} (hT : T.IsAdapted he u v b) {ν : ℝ}
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (E : ℝ) {ρ σ : ℝ} (hρ : ρ < T.radius)
    (hσ : σ ∈ Ioc 0 1) (hσT : σ ≤ T.period / 8) : ∃ K, ∀ r, K ≤ r → ∀ z,
      IsThickPath he u v b E r z → ∀ c x : ℂ, ‖x‖ + σ ≤ ρ → ∃ w A,
        (∀ p ∈ ball (0 : ℂ × ℂ) 1, w p = lineCoordinate he u v z (T.flatBox ν)
          (fun _ => orbitSpinor 1) (c + σ * p.1, x + σ * p.2)) ∧
        let J := fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)
        let L := fun _ => ContinuousLinearMap.id ℝ (ℂ × ℂ)
        IsVortexSection J K (σ ^ 2 * r) (ball 0 1) w A ∧
          HasSmallTorsion J K (σ ^ 2 * r) (ball 0 1) w A ∧
          HasVortexTrace L K (σ ^ 2 * r) (ball 0 1) w A ∧
          ∫ p in ball 0 1, ‖windingForm w A p‖ ≤ K := by
  have hτ := T.period_pos
  obtain ⟨K₀, h0⟩ := exists_isVortexSection_tube hdir hn hv hv1 hb hT hν E hρ hσ hσT 0
  obtain ⟨K₁, h1⟩ := exists_isVortexSection_tube hdir hn hv hv1 hb hT hν E hρ hσ hσT
    (T.period / 2)
  refine ⟨max K₀ K₁, fun r hr z hz c x hx => ?_⟩
  have h2 (k : ℤ) (s : ℝ) (h : (round (c.im / (T.period / 2)) : ℝ) = 2 * k + s) :
      |c.im - k * T.period - T.period / 2 * s| ≤ T.period / 4 := by
    have h3 := abs_sub_round (c.im / (T.period / 2))
    have h4 : c.im - k * T.period - T.period / 2 * s =
        T.period / 2 * (c.im / (T.period / 2) - round (c.im / (T.period / 2))) := by
      rw [h]
      field_simp
      ring
    rw [h4, abs_mul, abs_of_pos (by positivity)]
    nlinarith
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (round (c.im / (T.period / 2)))
  · refine h0 _ r (le_max_left _ _) ((le_max_left _ _).trans hr) z hz c x k hx ?_
    simpa using h2 k 0 (by rw [hk]; push_cast; ring)
  · refine h1 _ r (le_max_right _ _) ((le_max_right _ _).trans hr) z hz c x k hx ?_
    simpa using h2 k 1 (by rw [hk]; push_cast; ring)

/-- **In flat tubes** two solutions with the same zeros have nearly the same length. -/
theorem tendsto_norm_sub_norm_of_flatBox {T : LinearTube e} (hT : T.IsAdapted he u v b) {ν : ℝ}
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {E : ℝ} {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ j n, IsThickPath he u v b E (r n) (z j n)) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 T.radius) {m : ℕ}
    {c : ℕ → ℂ} {y : ℕ → ℂ → Fin m → ℂ}
    (hy : ∀ η > 0, ∀ᶠ n in atTop, ∀ ζ ∈ ball (0 : ℂ) ρ, (∀ i, ‖y n ζ i - y n 0 i‖ ≤ η * ‖ζ‖) ∧
      ∀ j, HasRootsNear (fun x => lineCoordinate he u v (z j n) (T.flatBox ν)
        (fun _ => orbitSpinor 1) (c n + ζ, x)) ρ (η / √(r n)) (y n ζ))
    {x : ℕ → ℂ} (hx : ∀ n, ‖x n‖ ≤ ρ / 4) :
    Tendsto (fun n => let p := T.flatBox ν (c n, x n)
      ‖alphaPath he u v (z 0 n) p.1 p.2‖ - ‖alphaPath he u v (z 1 n) p.1 p.2‖) atTop (𝓝 0) := by
  have hτ := T.period_pos
  obtain ⟨σ, hσ0, hσ⟩ := exists_between
    (lt_min one_pos (lt_min (div_pos hτ (by norm_num : (0 : ℝ) < 8)) (half_pos hρ.1)))
  simp only [lt_min_iff] at hσ
  have hxσ (n : ℕ) : ‖x n‖ + σ ≤ ρ := by linarith [hx n, hρ.1]
  obtain ⟨K, hK⟩ := exists_isVortexSection_flatBox hdir hn hv hv1 hb hT hν E hρ.2 ⟨hσ0, hσ.1.le⟩
    hσ.2.1.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually_ge_atTop K)
  have hN' := tendsto_add_atTop_nat N
  choose w A hw hA using fun (j : Fin 2) n => hK (r (n + N)) (hN _ (by omega)) (z j (n + N))
    (hz j _) (c (n + N)) (x (n + N)) (hxσ _)
  have h := tendsto_norm_sub_norm_of_hasRootsNear (r := fun n => σ ^ 2 * r (n + N))
    ((hr.comp hN').const_mul_atTop (pow_pos hσ0 2)) (fun _ _ => ⟨rfl, rfl⟩) hA
    (y := fun n ζ i => (y (n + N) (σ * ζ) i - x (n + N)) / σ) (fun η hη => ?_) (z := fun _ => 0)
    (by simp)
  · refine (tendsto_add_atTop_iff_nat N).1 (h.congr fun n => ?_)
    have h1 (j : Fin 2) : ‖w j n (0, 0)‖ = ‖alphaPath he u v (z j (n + N))
        (T.flatBox ν (c (n + N), x (n + N))).1 (T.flatBox ν (c (n + N), x (n + N))).2‖ := by
      have h2 := (LinearTube.norm_exp_mul_snd ν (c (n + N), x (n + N))).trans_lt
        (((hx (n + N)).trans (by linarith [hρ.1])).trans_lt hρ.2)
      have h3 : v (T.flatBox ν (c (n + N), x (n + N))).2 = _ := hT.field_eq _ h2
      have h4 : direction he u (T.flatBox ν (c (n + N), x (n + N))).2 = _ := hT.direction_eq _ h2
      have h5 := hw j n (0, 0) (mem_ball_self one_pos)
      simp only [mul_zero, add_zero] at h5
      rw [h5]
      exact norm_lineCoordinate hn hv1 ⟨by rw [norm_orbitSpinor, norm_one],
        by rw [h3, h4, imQ_mul_orbitSpinor]⟩
    rw [h1, h1]
  · have hσ' : (σ : ℂ) ≠ 0 := ofReal_ne_zero.2 hσ0.ne'
    filter_upwards [hN'.eventually (hy η hη)] with n hn ζ hζ
    have h1 : ‖(σ * ζ : ℂ)‖ = σ * ‖ζ‖ := by rw [norm_mul, norm_real, Real.norm_of_nonneg hσ0.le]
    have h2 : σ * ζ ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff] at hζ ⊢
      nlinarith
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [← sub_div, sub_sub_sub_cancel_right, mul_zero, norm_div, norm_real,
        Real.norm_of_nonneg hσ0.le, div_le_iff₀ hσ0]
      exact ((hn _ h2).1 i).trans_eq (by rw [h1]; ring)
    · rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ0.le, mul_comm, ← div_div]
      exact ((hn _ h2).2 j).of_forall_eq hσ0 (hxσ _) fun x' hx' => hw j n (ζ, x')
        (mem_ball_zero_iff.2 (max_lt (mem_ball_zero_iff.1 hζ) (mem_ball_zero_iff.1 hx')))

end SeibergWitten.VortexPosition
