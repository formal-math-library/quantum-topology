/-
The clock of solutions near a surface sees the displacement of their zeros.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.ClockForm
import Canon.Lemmas.SeibergWitten.MovingPath.SectionPair
import Canon.Lemmas.SeibergWitten.MovingPath.SurfaceDisplacement
import Canon.Lemmas.SeibergWitten.VortexPosition.ZeroVariationLimit

/-!
# The clock sees the displacement

The clock of a solution is a mean of its curvature, which is concentrated near the zeros. If two
solutions have the same clock and the zeros of one of them are near a surface, then the displacement
of the zeros of the other one does not change the clock.

## Main result

* `SeibergWitten.MovingPath.HasDisplacement.clockVariation_eq_zero`
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexPosition
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

/-- Closed sets in the image of a ball lie in that of a smaller ball. -/
private theorem exists_subset_image_smul {Z : Type*} [TopologicalSpace Z] {Ψ : ℂ × ℂ → Z}
    (hc : ContinuousOn Ψ (ball 0 2)) (hi : InjOn Ψ (ball 0 2)) {Q : Set Z} (hQ : IsClosed Q)
    (hs : Q ⊆ Ψ '' ball 0 1) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Q ⊆ (fun p => Ψ (t • p)) '' ball 0 1 := by
  have h12 := closedBall_subset_ball (x := (0 : ℂ × ℂ)) one_lt_two
  obtain ⟨t, ht, h1⟩ := exists_pos_lt_subset_ball one_pos
    ((hc.mono h12).preimage_isClosed_of_isClosed isClosed_closedBall hQ) fun x hx => by
      obtain ⟨y, hy, h2⟩ := hs hx.2
      rwa [← hi (h12 (ball_subset_closedBall hy)) (h12 hx.1) h2]
  refine ⟨t, ht.1, ht.2, fun p hp => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hs hp
  refine ⟨t⁻¹ • y, ?_, congrArg Ψ (smul_inv_smul₀ ht.1.ne' y)⟩
  rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg ht.1.le, inv_mul_lt_one₀ ht.1]
  exact mem_ball_zero_iff.1 (h1 ⟨ball_subset_closedBall hy, hp⟩)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {d : ℝ → Y → Fin 3 → ℝ}
  {S : Set (ℝ × Y)}

/-- The clock does not see points off the supports of its weights. -/
private theorem clockField_fst_eq_zero {b : ℝ → ℝ} {η : Y → Fin 3 → ℝ} {p : ℝ × Y}
    (h : p ∉ tsupport b ×ˢ tsupport η) : (clockField he b η p.1 p.2).fst = 0 := by
  change (2 * b p.1) • imQ (fun k => frameCurl he (fun i y => η y i) k p.2) = 0
  rcases not_and_or.1 h with h | h
  · rw [image_eq_zero_of_notMem_tsupport h, mul_zero, zero_smul]
  · have h1 : η =ᶠ[𝓝 p.2] 0 := notMem_tsupport_iff_eventuallyEq.1 h
    have h2 : (fun k => frameCurl he (fun i y => η y i) k p.2) = 0 := funext fun k => by
      rw [frameCurl_congr he (μ' := fun _ _ => 0) (fun i => h1.mono fun y hy => congrFun hy i) k]
      simp [frameCurl, frameDeriv_fun_const]
    rw [h2, show imQ 0 = 0 from map_zero imQCLM, smul_zero]

/-- The variation of the clock in coordinates on a smaller ball. -/
private theorem clockVariation_comp_smul {b : ℝ → ℝ} {η : Y → Fin 3 → ℝ} {K : ℝ}
    {Ψ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hΨ : IsAxisChart he d K S Ψ J) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hs : tsupport b ×ˢ tsupport η ⊆ (fun p => Ψ (t • p)) '' ball 0 1) (V : ℝ × Y → ℍ[ℝ]) :
    clockVariation he d b η (fun p => Ψ (t • p)) V = clockVariation he d b η Ψ V := by
  let f (ζ : ℂ) : ℝ := let p := Ψ (ζ, 0)
    lineVolume (d p.1 p.2) (clockField he b η p.1 p.2).fst (V p) (boxQuaternion he Ψ (ζ, 0) (1, 0))
  have h1 : clockVariation he d b η (fun p => Ψ (t • p)) V =
      ∫ ζ in ball (0 : ℂ) 1, t ^ 2 * f (t • ζ) := by
    refine setIntegral_congr_fun measurableSet_ball fun ζ hζ => ?_
    have h2 := boxQuaternion_comp_smul hΨ ht0 (ζ := 0) (by simpa using ht1) (p := (ζ, 0)) (by
      simpa [Prod.norm_def] using (mem_ball_zero_iff.1 hζ).trans one_lt_two)
    simp only [Prod.mk_zero_zero, zero_add] at h2
    dsimp only
    rw [h2]
    simp only [f, lineVolume, smul_apply, Prod.smul_mk, smul_zero, mul_smul_comm, inner_smul_right,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp
    ring
  have h3 (ζ) (hζ : ζ ∈ ball (0 : ℂ) 1 \ ball 0 t) : f ζ = 0 := by
    have h4 : Ψ (ζ, 0) ∉ tsupport b ×ˢ tsupport η := fun h4 => by
      obtain ⟨p, hp, h5⟩ := hs h4
      rw [mem_ball_zero_iff] at hp
      have h6 : ‖t • p‖ < t := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le]
        exact mul_lt_of_lt_one_right ht0 hp
      have h7 := hΨ.injOn (mem_ball_zero_iff.2 (by linarith)) (mem_ball_zero_iff.2 (by
        simpa [Prod.norm_def] using (mem_ball_zero_iff.1 hζ.1).trans one_lt_two)) h5
      rw [h7] at h6
      exact hζ.2 (mem_ball_zero_iff.2 ((norm_fst_le (ζ, (0 : ℂ))).trans_lt h6))
    simp [f, clockField_fst_eq_zero h4, lineVolume]
  rw [h1, integral_const_mul, Measure.setIntegral_comp_smul_of_pos _ _ _ ht0,
    smul_unitBall_of_pos ht0, finrank_real_complex, smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity)]
  exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
    (ball_subset_ball ht1) h3).symm

variable {u : (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [T2Space Y] (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {ι : Type*} {r : ℕ → ℝ}
  {W : ℕ → ℝ → Y → Fin 3 → ℝ} {O : Set Y} {z : ι → ℕ → ℝ → MonopoleFloer.Field Y}
  (hr : Tendsto r atTop atTop) (hz : HaveBoundsOver he u r W d O z) {N : ℕ}
  {κ : Y → EuclideanSpace ℝ (Fin N)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))

include hdir hn hr hz hκ

/-- **The clock**: if two solutions have the same clock and the zeros of one of them are near the
surface, then the displacement of the others does not change the clock. -/
theorem HasDisplacement.clockVariation_eq_zero {i j : ι}
    (hi : CountsOneOver he u r W d S O (z i)) (hj : CountsOneOver he u r W d S O (z j))
    (h0 : ∀ A, IsCompact A → A ⊆ O → ∀ η > 0, ∀ᶠ n in atTop,
      IsNearOver κ A (η / √(r n)) (zeroSet he u (W n) (z i n)) S ∧
        IsNearOver κ A η (zeroSet he u (W n) (z j n)) S)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝[>] 0)) {E : ℝ}
    (hδr : ∀ᶠ n in atTop, 1 ≤ E * δ n * √(r n)) {V : ℝ × Y → ℍ[ℝ]}
    (hV : HasDisplacement he (fun _ => d) d (fun _ => S)
      (fun n => zeroSet he u (W n) (z j n)) S O δ V) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) {η : Y → Fin 3 → ℝ} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
    {K : ℝ} {Ψ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hΨ : IsAxisChart he d K S Ψ J)
    (hΨJ : ∀ p ∈ ball (0 : ℂ × ℂ) 2, (Ψ p).2 ∈ O ∧ ∀ x, ‖J p x - I • x‖ ≤ ‖x‖ / 16)
    (hΨq : ∀ᶠ n in atTop, ∃ q, IsUnitSection he u (W n) Ψ q)
    (hs : tsupport b ×ˢ tsupport η ⊆ Ψ '' ball 0 1)
    (h1 : ∀ᶠ n in atTop, curvatureMean he u b η (z i n) = curvatureMean he u b η (z j n)) :
    clockVariation he d b η Ψ V = 0 := by
  obtain ⟨k, rfl, rfl⟩ : ∃ k : Fin 2 → ι, k 0 = i ∧ k 1 = j := ⟨![i, j], rfl, rfl⟩
  obtain ⟨t, ht0, ht1, hst⟩ := exists_subset_image_smul hΨ.contMDiffOn.continuousOn hΨ.injOn
    ((isClosed_tsupport b).prod (isClosed_tsupport η)) hs
  have hΨO (p) (hp : p ∈ ball (0 : ℂ × ℂ) 2) := (hΨJ p hp).1
  have ht2 : 1 + t < 2 := by linarith
  rw [← clockVariation_comp_smul hΨ ht0 ht1.le hst]
  obtain ⟨hΦ, -, -⟩ := hΨ.comp_smul_zero ht0 ht1.le
  obtain ⟨θ, hθ, hθc, hθs, hθd, hclock⟩ := hΦ.exists_clockForm hdir hn hb hbc hη hst
  obtain ⟨M, hM, hMint⟩ := exists_abs_integral_sub_integral_le hθ hθc isOpen_ball
    (hθs.trans (ball_subset_ball one_le_two))
  -- the zeros
  obtain ⟨C, hC⟩ := hV.exists_eventually_norm_snd_le hκ hΨ hδ
    (fun A hA hAO η hη => (h0 A hA hAO η hη).mono fun n h => h.2) hΨO ht2
  have hi0 (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, ∀ x ∈ closedBall (0 : ℂ × ℂ) (1 + t),
      Ψ x ∈ zeroSet he u (W n) (z (k 0) n) → ‖x.2‖ ≤ η * δ n := by
    obtain ⟨C, ε, hε, a1⟩ := hΨ.exists_norm_snd_le hκ ht2
    have hb := closedBall_subset_ball (x := (0 : ℂ × ℂ)) ht2
    have hc : 0 < η / (|C| * |E| + 1) := by positivity
    have a2 := (Real.tendsto_sqrt_atTop.comp hr).eventually_ge_atTop (η / (|C| * |E| + 1) / ε)
    filter_upwards [h0 ((fun x => (Ψ x).2) '' closedBall 0 (1 + t))
      ((isCompact_closedBall _ _).image_of_continuousOn
        (continuous_snd.comp_continuousOn (hΨ.contMDiffOn.continuousOn.mono hb)))
      (image_subset_iff.2 fun x hx => hΨO x (hb hx)) _ hc, a2, hδr, hr.eventually_gt_atTop 0,
      (tendsto_nhdsWithin_iff.1 hδ).2] with n a3 (a4 : _ ≤ √(r n)) a5 a6 (a7 : 0 < δ n) x hx hX
    obtain ⟨q, hq, a8⟩ := a3.1 _ hX (mem_image_of_mem _ hx)
    have a9 : 0 < √(r n) := Real.sqrt_pos.2 a6
    have a10 : 1 / √(r n) ≤ |E| * δ n := by
      rw [div_le_iff₀ a9]
      exact a5.trans (by gcongr; exact le_abs_self E)
    refine (a1 x hx q hq (a8.trans ?_)).trans ?_
    · rwa [div_le_comm₀ a9 hε]
    · calc _ ≤ |C| * (η / (|C| * |E| + 1) / √(r n)) :=
            mul_le_mul (le_abs_self C) a8 dist_nonneg (abs_nonneg C)
        _ = |C| * (η / (|C| * |E| + 1)) * (1 / √(r n)) := by ring
        _ ≤ |C| * (η / (|C| * |E| + 1)) * (|E| * δ n) := by gcongr
        _ = (|C| * |E|) / (|C| * |E| + 1) * (η * δ n) := by ring
        _ ≤ 1 * (η * δ n) := by
          gcongr
          exact (div_le_one (by positivity)).2 (le_add_of_nonneg_right zero_le_one)
        _ = _ := one_mul _
  obtain ⟨D, K', hD, hJ, hev⟩ := exists_eventually_isNearAxis hdir hn hr hz k
    (Fin.forall_fin_two.2 ⟨hi, hj⟩) hΨ hΨJ hΨq ht0 ht1 hδ (C := max C 1) hδr (by
      filter_upwards [hi0 1 one_pos, hC, (tendsto_nhdsWithin_iff.1 hδ).2] with n a1 a2
        (a3 : 0 < δ n)
      exact Fin.forall_fin_two.2 ⟨fun x hx hX => (a1 x hx hX).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) a3.le), fun x hx hX => (a2 x hx hX).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) a3.le)⟩)
  obtain ⟨κ₀, hκ₀⟩ := hz {(Ψ 0).2} isCompact_singleton
    (singleton_subset_iff.2 (hΨO 0 (mem_ball_self two_pos)))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hev.and (h1.and hκ₀))
  choose hK' q w L hq hL hA hcurv using fun n => (hn₀ (n + n₀) (by omega)).1
  have ha := tendsto_add_atTop_nat n₀
  obtain ⟨hδ0, hδ1⟩ := tendsto_nhdsWithin_iff.1 (hδ.comp ha)
  have hδ' : Tendsto (fun n => D * δ (n + n₀)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hδ0.const_mul D, hδ1.mono fun n hn => mul_pos hD hn⟩
  have hball {ζ x : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (hx : x ∈ ball (0 : ℂ) 1) :
      (ζ, x) ∈ ball (0 : ℂ × ℂ) 1 := by
    rw [mem_ball_zero_iff] at hζ hx ⊢
    exact max_lt hζ hx
  have h12 := ball_subset_ball (x := (0 : ℂ × ℂ)) one_le_two
  have hinv {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) := isInvertible_boxQuaternion he
    (hΦ.toIsFieldChart.isBox.injective_boxDeriv (ζ, 0) (h12 (hball hζ (mem_ball_self one_pos))))
  have hsmall {ζ x : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (hx : x ∈ ball (0 : ℂ) 1) :
      t • (ζ, x) ∈ closedBall (0 : ℂ × ℂ) (1 + t) := by
    have a1 := mem_ball_zero_iff.1 (hball hζ hx)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht0.le]
    nlinarith
  have hG0 (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) (y : ℕ → ℂ)
      (hy : ∀ᶠ n in atTop, y n ∈ ball (0 : ℂ) 1 ∧ w n 0 (ζ, y n) = 0) :
      Tendsto (fun n => (D * δ (n + n₀))⁻¹ • y n) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hy, ha.eventually (hi0 (t * D * (ε / 2)) (by positivity)), hδ1]
      with n a1 a2 (a3 : 0 < δ (n + n₀))
    have a4 := a2 _ (hsmall hζ a1.1) ((hA n 0).2.2 _ (h12 (hball hζ a1.1)) a1.2)
    rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg ht0.le] at a4
    have a5 : ‖y n‖ ≤ ε / 2 * (D * δ (n + n₀)) :=
      le_of_mul_le_mul_left (a4.trans_eq (by ring)) ht0
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_lt_iff₀ (by positivity), mul_comm]
    exact a5.trans_lt (by gcongr; linarith)
  have hG1 (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) (y : ℕ → ℂ)
      (hy : ∀ᶠ n in atTop, y n ∈ ball (0 : ℂ) 1 ∧ w n 1 (ζ, y n) = 0) :
      Tendsto (fun n => (D * δ (n + n₀))⁻¹ • y n) atTop (𝓝 (D⁻¹ •
        ((boxQuaternion he (fun p => Ψ (t • p)) (ζ, 0)).inverse (V (Ψ (t • (ζ, 0))))).2)) := by
    refine (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_
    have a1 : ∀ᶠ n in (g : Filter ℕ), (D * δ (n + n₀))⁻¹ • y n ∈ closedBall (0 : ℂ) 1 := by
      filter_upwards [hg hy, hg hδ1] with n a1 (a2 : 0 < δ (n + n₀))
      have a3 := (hA n 1).1.norm_le _ (h12 (hball hζ a1.1)) (by rw [a1.2]; norm_num)
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
      exact inv_mul_le_one_of_le₀ a3 (by positivity)
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
      (g.map fun n => (D * δ (n + n₀))⁻¹ • y n) (le_principal_iff.2 a1)
    have a2 : Tendsto (fun n => (D * δ (n + n₀))⁻¹ • y n) g (𝓝 c) := hc
    obtain ⟨a, ha'⟩ := hV.exists_eq hκ hΦ hδ (h12 (hball hζ (mem_ball_self one_pos)))
      (hΨO _ (closedBall_subset_ball ht2 (hsmall hζ (mem_ball_self one_pos))))
      (l := map (· + n₀) (g : Filter ℕ)) (ha.mono_left hg) (x := fun m => y (m - n₀)) (c := D • c)
      (by
        rw [eventually_map]
        filter_upwards [hg hy] with n a3
        rw [Nat.add_sub_cancel]
        exact (hA n 1).2.2 _ (h12 (hball hζ a3.1)) a3.2)
      (by
        rw [tendsto_map'_iff]
        refine (a2.const_smul D).congr fun n => ?_
        simp only [Function.comp_apply, Nat.add_sub_cancel, mul_inv, smul_smul]
        rw [mul_inv_cancel_left₀ hD.ne'])
    rw [← ha', (hinv hζ).inverse_apply_self, smul_smul, inv_mul_cancel₀ hD.ne', one_smul]
    exact a2
  have T0 := tendsto_integral_formProduct (hr.comp ha) hJ hL (fun n => (hA n 0).1)
    (fun n => (hA n 0).2.1) hδ' hK' hG0 hθ hθc hθs
  have T1 := tendsto_integral_formProduct (hr.comp ha) hJ hL (fun n => (hA n 1).1)
    (fun n => (hA n 1).2.1) hδ' hK' hG1 hθ hθc hθs
  let A n m := lineConnection he u (fun s => (z (k m) (n + n₀) s).1) (fun p => Ψ (t • p)) (q n)
  have hdiff (n : ℕ) : |(∫ p, formProduct (fun x y => θ p ![x, y]) fun x y =>
      windingForm (w n 1) (A n 1) p ![x, y]) - ∫ p, formProduct (fun x y => θ p ![x, y])
          fun x y => windingForm (w n 0) (A n 0) p ![x, y]| ≤ K' / r (n + n₀) * M := by
    refine hMint (w n) (A n) _ (fun m => ⟨(hA n m).1.isVortexSection.contDiffOn,
      (hA n m).1.isVortexSection.contDiffOn_form⟩) (hcurv n) ?_
    obtain ⟨-, a1, l, v, -, a2⟩ := hn₀ (n + n₀) (by omega)
    refine (hclock (fun m s => ((z (k m) (n + n₀) s).1,
      (√(r (n + n₀)))⁻¹ • (z (k m) (n + n₀) s).2)) (q n) (fun m =>
        ((a2 (k m)).1 0 _ rfl).smooth) (hq n).1 fun p hp => ((hq n).2 p hp).1).symm.trans ?_
    exact sub_eq_zero.2 a1.symm
  have hzero := (T1.sub T0).congr fun n => by
    rw [← mul_sub, sub_sub_sub_cancel_right]
  have hle : ∀ᶠ n in atTop, ‖(D * δ (n + n₀))⁻¹ * ((∫ p, formProduct (fun x y => θ p ![x, y])
      fun x y => windingForm (w n 1) (A n 1) p ![x, y]) - ∫ p, formProduct (fun x y => θ p ![x, y])
        fun x y => windingForm (w n 0) (A n 0) p ![x, y])‖ ≤ K' * K' * M / √(r (n + n₀)) := by
    filter_upwards [hδ1] with n (a1 : 0 < δ (n + n₀))
    have a3 : 0 < D * δ (n + n₀) := by positivity
    have a4 : (D * δ (n + n₀))⁻¹ ≤ K' * √(r (n + n₀)) := by
      rw [inv_le_iff_one_le_mul₀ a3]
      exact (hK' n).trans_eq (by ring)
    rw [norm_mul, norm_inv, Real.norm_of_nonneg a3.le]
    refine (mul_le_mul a4 (hdiff n) (abs_nonneg _) ((inv_pos.2 a3).le.trans a4)).trans_eq ?_
    rw [div_eq_mul_inv _ √(r (n + n₀)), ← Real.sqrt_div_self]
    ring
  have key := tendsto_nhds_unique hzero (squeeze_zero_norm' hle (tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (hr.comp ha))))
  have hfin (ζ : ℂ) : _root_.extDeriv θ (ζ, 0) ![(0, 0), (1, 0), (I, 0)] = 0 :=
    (_root_.extDeriv θ (ζ, 0)).map_coord_zero 0 rfl
  simp only [hfin, integral_zero, sub_zero] at key
  rw [← mul_zero D, ← key, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun ζ hζ => ?_
  have a1 := (hinv hζ).self_apply_inverse (V (Ψ (t • (ζ, 0))))
  set x := (boxQuaternion he (fun p => Ψ (t • p)) (ζ, 0)).inverse (V (Ψ (t • (ζ, 0))))
  have a2 := hθd ζ hζ x.1 x.2
  rw [Prod.mk.eta, a1] at a2
  refine a2.symm.trans ?_
  have a3 : ((0, x.2) : ℂ × ℂ) = D • (0, D⁻¹ • x.2) := by
    rw [Prod.smul_mk, smul_zero, smul_inv_smul₀ hD.ne']
  rw [a3, ContinuousAlternatingMap.vecCons_smul, smul_eq_mul]

end SeibergWitten.MovingPath
