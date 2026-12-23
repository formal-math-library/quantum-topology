/-
The curvature of a solution for a large moving field, and that of paths near the vacuum.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentCurvature

/-!
# The curvature of a solution and of paths near the vacuum

In coordinates, the curvature of a solution for a large moving field and the two-form of its zeros
are compared with those of a path near the vacuum. The path need not be a solution: its Dirac
operator gives a one-form, and the derivative of this one-form enters.

## Main results

* `SeibergWitten.MovingPath.exists_abs_integral_windingForm_add_curvature_le`
* `SeibergWitten.MovingPath.connectionCurvature_boxOneForm`: the derivative of a one-form on the
  slices.
-/

open EmbeddedContact Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Quaternion Real

noncomputable section

namespace SeibergWitten.MovingPath


/-- The derivative of a one-form against a test function. -/
private theorem integral_mul_connectionCurvature {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    {T : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hT : ContDiffOn ℝ ∞ T V) {h : ℂ × ℂ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hs : tsupport h ⊆ V) (x y : ℂ × ℂ) :
    ∫ p, h p * connectionCurvature T p x y =
      (∫ p, fderiv ℝ h p y * T p x) - ∫ p, fderiv ℝ h p x * T p y := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hT' (y) : ContDiffOn ℝ 1 (fun p => T p y) V :=
    (hT.clm_apply contDiffOn_const).of_le (by simp)
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by simp)
  have hi (x y) : Integrable fun p => h p * fderiv ℝ (fun p => T p y) p x :=
    integrable_mul_of_tsupport_subset hh.continuous hc hs
      (((hT' y).continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const)
  rw [← neg_sub_neg, ← integral_mul_fderiv_of_tsupport_subset hh1 hc hV hs (hT' x),
    ← integral_mul_fderiv_of_tsupport_subset hh1 hc hV hs (hT' y), ← integral_sub (hi x y) (hi y x)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  by_cases hp : p ∈ tsupport h
  · have h1 (y) := fderiv_clm_apply ((hT.contDiffAt (hV.mem_nhds (hs hp))).differentiableAt
      (by simp)) (differentiableAt_const y)
    simp [connectionCurvature, h1, mul_sub]
  · simp [image_eq_zero_of_notMem_tsupport hp]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- **The curvature of a solution** and that of a path near the vacuum in coordinates. The one-form
`T` is twice the term from the Dirac operator. -/
theorem exists_abs_integral_windingForm_add_curvature_le (D κ K E S : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ) (z z' : ℝ → MonopoleFloer.Field Y) (V : Set (ℂ × ℂ))
      (Φ : ℂ × ℂ → ℝ × Y) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (q : ℂ × ℂ → ℍ[ℝ]) (h : ℂ × ℂ → ℝ)
      (T : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (M r δ : ℝ), 1 ≤ r → 0 ≤ δ → IsOpen V → V ⊆ ball 0 2 →
    IsFieldChart he v K V Φ J → ContDiffOn ℝ ∞ q V →
    (∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) →
    (∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧ IsBoundedAt he u l v κ r z (Φ p).1 (Φ p).2 ∧
      IsNearVacuumAt he u l v S δ z' (Φ p).1 (Φ p).2 ∧
        ∀ x, |2 * diracPhase he u l v z' Φ x p - T p x| ≤ S * δ * ‖x‖) →
    ∫ p in V, r * |defect l z (Φ p).1 (Φ p).2| ≤ E → ContDiffOn ℝ ∞ T V →
    ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ V →
    (∀ p, ‖h p‖ + ‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖ ≤ M) →
    let w z := fieldCoordinate he u l z Φ q
    let A (z : ℝ → MonopoleFloer.Field Y) := lineConnection he u (fun t => (z t).1) Φ q
    ∀ x y, |∫ p, h p * (2 * (2 * π * (windingForm (w z') (A z') p ![x, y] -
        windingForm (w z) (A z) p ![x, y]) + (connectionCurvature (A z') p x y -
          connectionCurvature (A z) p x y)) + connectionCurvature T p x y)| ≤
      C * ‖x‖ * ‖y‖ * M * (1 / r + δ) := by
  set S' := max S ((2 * κ + 2) * (D + κ))
  obtain ⟨C, hC, h1⟩ := exists_abs_integral_windingForm_sub_le (he := he) hdir hn D K S'
  obtain ⟨B, hB, h2⟩ := exists_setIntegral_abs_one_sub_le (he := he) hdir hn D κ E
  set b := volume.real (ball (0 : ℂ × ℂ) 2)
  have hb : 0 ≤ b := measureReal_nonneg
  refine ⟨2 * C * (B + b) + 2 * |S| * b, by positivity,
    fun l v z z' V Φ J q h T M r δ hr hδ hV hV2 hΦ hq hq1 H hm hT hh hc hs hM => ?_⟩
  intro w A x y
  have hr0 : 0 < r := one_pos.trans_le hr
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM 0)
  rcases V.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · obtain rfl : h = 0 := tsupport_eq_empty_iff.1 (subset_empty_iff.1 hs)
    simp
    positivity
  have hvol : volume V ≠ ⊤ := ((measure_mono hV2).trans_lt measure_ball_lt_top).ne
  have hvol' : volume.real V ≤ b := measureReal_mono hV2 measure_ball_lt_top.ne
  have hw := h2 r hr l v z V Φ q hV hV2 hΦ.contMDiffOn hq hq1
    (fun p hp => ⟨(H p hp).1, (H p hp).2.1⟩) hm
  let m p := |1 - ‖w z p‖ ^ 2| + (1 / r + δ)
  have hm0 p : 0 ≤ m p := by positivity
  have hn' p (hp : p ∈ V) : IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧ ∀ j,
      IsNearVacuumAt he u l v S' (m p) (![z, z'] j) (Φ p).1 (Φ p).2 := by
    obtain ⟨e1, e2, e3, -⟩ := H p hp
    have e4 := norm_fieldCoordinate (he := he) (l := l) (z := z) hn
      e1.eventually_dotProduct_self.self_of_nhds (hq1 p hp).1 (hq1 p hp).2
    refine ⟨e1, Fin.forall_fin_two.2
      ⟨(e2.hasBoundedSpinorAt.isNearVacuumAt hdir hn hr e1).mono (le_max_right _ _) ?_,
        e3.mono (le_max_left _ _) ?_⟩⟩
    · rw [← Real.sq_sqrt e1.length_bounds.2.1.le, ← div_pow, ← e4]
      exact add_le_add le_rfl (le_add_of_nonneg_right hδ)
    · have : 0 ≤ |1 - ‖w z p‖ ^ 2| + 1 / r := by positivity
      simp only [m]
      linarith
  have hv : IntegrableOn (fun _ : ℂ × ℂ => 1 / r + δ) V := integrableOn_const hvol
  have hI : ∫ p in V, (‖h p‖ + ‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) * m p ≤
      M * ((B + b) * (1 / r + δ)) := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun p => mul_nonneg (by positivity) (hm0 p))
      ((hw.2.1.add hv).const_mul M) (ae_of_all _ fun p =>
        mul_le_mul_of_nonneg_right (hM p) (hm0 p))).trans ?_
    rw [integral_const_mul, integral_add' hw.2.1 hv, setIntegral_const, smul_eq_mul, add_mul]
    gcongr
    exact hw.2.2.trans (by rw [div_eq_mul_one_div]; gcongr; linarith)
  let P x p := diracPhase he u l v z' Φ x p
  have h4 (x y : ℂ × ℂ) : ∫ p, fderiv ℝ h p x * (diracPhase he u l v (![z, z'] 1) Φ y p -
      diracPhase he u l v (![z, z'] 0) Φ y p) = ∫ p, fderiv ℝ h p x * P y p := by
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases hp : p ∈ V
    · simp [P, (H p hp).2.1.diracPhase_eq_zero]
    · simp [fderiv_of_notMem_tsupport ℝ fun h' => hp (hs h')]
  have hP x : ContinuousOn (P x) V := continuousOn_diracPhase (he := he) hdir hV hΦ
    (fun p hp => ⟨(hn' p hp).1, (hn' p hp).2 1⟩) x
  have hint {g : ℂ × ℂ → ℝ} (hg : ContinuousOn g V) (x : ℂ × ℂ) :
      Integrable fun p => fderiv ℝ h p x * g p :=
    integrable_mul_of_tsupport_subset ((hh.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ x) ((tsupport_fderiv_apply_subset ℝ x).trans hs) hg
  have hT' x : ContinuousOn (fun p => T p x) V := hT.continuousOn.clm_apply continuousOn_const
  have h5 (x y : ℂ × ℂ) : |2 * (∫ p, fderiv ℝ h p x * P y p) - ∫ p, fderiv ℝ h p x * T p y| ≤
      M * ‖x‖ * (|S| * δ * ‖y‖) * b := by
    have e1 : 2 * (∫ p, fderiv ℝ h p x * P y p) - ∫ p, fderiv ℝ h p x * T p y =
        ∫ p in V, fderiv ℝ h p x * (2 * P y p - T p y) := by
      rw [← integral_const_mul, ← integral_sub ((hint (hP y) x).const_mul 2) (hint (hT' y) x),
        setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          simp [fderiv_of_notMem_tsupport ℝ fun h' => hp (hs h')]]
      exact integral_congr_ae (.of_forall fun p => by ring)
    rw [e1, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const hvol.lt_top fun p hp => ?_).trans
      (mul_le_mul_of_nonneg_left hvol' (by positivity))
    rw [norm_mul]
    refine mul_le_mul (((fderiv ℝ h p).le_opNorm x).trans (mul_le_mul_of_nonneg_right ?_
      (norm_nonneg x))) (((H p hp).2.2.2 y).trans ?_) (norm_nonneg _) (by positivity)
    · linarith [hM p, norm_nonneg (h p), norm_nonneg (fderiv ℝ (fderiv ℝ h) p)]
    · gcongr
      exact le_abs_self S
  let G (p : ℂ × ℂ) : ℝ := 2 * π * (windingForm (w z') (A z') p ![x, y] -
    windingForm (w z) (A z) p ![x, y]) +
      (connectionCurvature (A z') p x y - connectionCurvature (A z) p x y)
  have hcur {T : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hT : ContDiffOn ℝ ∞ T V) :
      ContinuousOn (fun p => connectionCurvature T p x y) V := by
    have e1 := hT.continuousOn_fderiv_of_isOpen hV (by simp)
    exact ((e1.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
      ((e1.clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hG : ContinuousOn G V := by
    have e1 {z : ℝ → MonopoleFloer.Field Y} (hz : MonopoleFloer.IsSmoothFamily z) :
        ContDiffOn ℝ ∞ (A z) V :=
      contDiffOn_lineConnection (a := fun t => (z t).1) hdir hV hΦ.contMDiffOn hq hz.1
    have e2 {z : ℝ → MonopoleFloer.Field Y} (hz : MonopoleFloer.IsSmoothFamily z) :
        ContinuousOn (fun p => windingForm (w z) (A z) p ![x, y]) V :=
      (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).continuous.comp_continuousOn
        (contDiffOn_windingForm hV (contDiffOn_fieldCoordinate hdir hΦ.contMDiffOn hq
          (H p₀ hp₀).1.smooth_length (fun p hp => (H p hp).1.length_bounds.2.1) hz)
            (e1 hz)).continuousOn
    have e3 := (H p₀ hp₀).2.1.smooth
    have e4 := (H p₀ hp₀).2.2.1.smooth
    exact (continuousOn_const.mul ((e2 e4).sub (e2 e3))).add ((hcur (e1 e4)).sub (hcur (e1 e3)))
  have i1 := integrable_mul_of_tsupport_subset (μ := volume) hh.continuous hc hs hG
  have i2 := integrable_mul_of_tsupport_subset (μ := volume) hh.continuous hc hs (hcur hT)
  have h6 := integral_add (i1.const_mul 2) i2
  rw [integral_const_mul, integral_mul_connectionCurvature hV hT hh hc hs] at h6
  have h7 : |(∫ p, h p * G p) + ((∫ p, fderiv ℝ h p y * P x p) - ∫ p, fderiv ℝ h p x * P y p)| ≤
      C * ‖x‖ * ‖y‖ * (M * ((B + b) * (1 / r + δ))) := by
    rw [← h4, ← h4]
    exact (h1 l v ![z, z'] V Φ J q h m hV hΦ hq hq1 hn' (hw.1.add continuousOn_const) hh hc hs
      x y).trans (mul_le_mul_of_nonneg_left hI (by positivity))
  have h8 : ∫ p, h p * (2 * G p + connectionCurvature T p x y) = _ :=
    (integral_congr_ae (.of_forall fun p => by ring)).trans h6
  change |∫ p, h p * (2 * G p + connectionCurvature T p x y)| ≤ _
  have h9 := h5 x y
  have h10 := h5 y x
  have h11 : 0 ≤ 2 * |S| * b * ‖x‖ * ‖y‖ * M * (1 / r) := by positivity
  rw [h8]
  rw [abs_le] at h7 h9 h10 ⊢
  constructor <;> linarith

/-- The derivative of a one-form in coordinates, along the frame. -/
theorem connectionCurvature_boxOneForm [T2Space Y] {f : ℝ → Y → ℝ} {a : ℝ → Y → Fin 3 → ℝ}
    (hf : IsSmoothFunctionFamily f) (ha : IsSmoothFunctionFamily a) {Φ : ℂ × ℂ → ℝ × Y}
    {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V) {p : ℂ × ℂ} (hp : p ∈ V)
    (hi : Function.Injective (boxDeriv Φ p)) (k : Fin 3) :
    connectionCurvature (boxOneForm he f a Φ) p (LargeField.boxFrame he Φ (some (k + 1)) p)
      (LargeField.boxFrame he Φ (some (k + 2)) p) =
        frameCurl he (fun i y => a (Φ p).1 y i) k (Φ p).2 := by
  have hΦ' : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p :=
    (hΦ.contMDiffAt (hV.mem_nhds hp)).mdifferentiableAt (by simp)
  have hX (i : Option (Fin 3)) : DifferentiableAt ℝ (fun q => boxComponent he Φ q i) p :=
    ((contDiffOn_boxComponent he hV hΦ i).contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)
  have hak (k : Fin 3) : IsSmoothFunctionFamily fun t y => a t y k := contMDiff_pi_space.1 ha k
  have h0 := ((hasFDerivAt_comp_box he hf hΦ').smul (hX none).hasFDerivAt).add
    (HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
      (hasFDerivAt_comp_box he (hak k) hΦ').smul (hX (some k)).hasFDerivAt)
  have h1 (x y : ℂ × ℂ) : fderiv ℝ (boxOneForm he f a Φ) p x y = _ :=
    congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ => L x y) h0.fderiv
  have h2 := boxComponent_boxFrame (he := he) hi
  have h3 (j : Fin 3) := fderiv_boxComponent_sub he hV hΦ hp j
    (LargeField.boxFrame he Φ (some (k + 1)) p) (LargeField.boxFrame he Φ (some (k + 2)) p)
  have h4 (x y : ℂ × ℂ) : fderiv ℝ (fun q => boxComponent he Φ q none) p x y =
      fderiv ℝ (fun q => boxComponent he Φ q none) p y x := by
    have h4 : ContDiffAt ℝ ∞ (fun q => (Φ q).1) p :=
      (contMDiffOn_iff_contDiffOn.1 (contMDiff_fst.comp_contMDiffOn hΦ)).contDiffAt
        (hV.mem_nhds hp)
    exact (h4.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)) x y
  simp only [h2] at h3
  simp at h3
  have h5 := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) =>
    congrArg (a (Φ p).1 (Φ p).2 j * ·) (h3 j)
  simp only [mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib] at h5
  rw [connectionCurvature, h1, h1, frameCurl]
  simp only [mul_comm (structureFunction he _ _ _ _)]
  simp [h2, h4, Finset.sum_add_distrib, pathDeriv]
  linarith

end SeibergWitten.MovingPath
