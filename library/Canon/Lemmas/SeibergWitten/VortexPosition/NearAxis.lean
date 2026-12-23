/-
The zeros of solutions near a simple holomorphic curve are one sheet.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisCount
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisSection
import Canon.Lemmas.SeibergWitten.VortexPosition.EmbeddedChart
import Canon.Lemmas.SeibergWitten.VortexPosition.NearZero
import Canon.Lemmas.SeibergWitten.VortexPosition.SmallerChart

/-!
# One sheet of zeros

The zeros of a sequence of solutions of the Seiberg-Witten equations converge to a holomorphic curve
of multiplicity one, and they are near surfaces that converge to this curve, too. In small
coordinates along these surfaces the solutions are sections whose zeros are one sheet near the axis.

## Main result

* `SeibergWitten.VortexPosition.eventually_exists_isNearAxis`
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold MeasureTheory Metric Set
open SeibergWitten.LargeField FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

/-- Vortex sections on smaller sets. -/
theorem EmbeddedContact.IsVortexSection.mono {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K r : ℝ}
    {U V : Set (ℂ × ℂ)} {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
    (h : IsVortexSection J K r U w A) (hV : V ⊆ U) : IsVortexSection J K r V w A where
  contDiffOn := h.contDiffOn.mono hV
  contDiffOn_form := h.contDiffOn_form.mono hV
  norm_le p hp := h.norm_le p (hV hp)
  norm_covariantDeriv_le p hp := h.norm_covariantDeriv_le p (hV hp)
  norm_sub_le p hp := h.norm_sub_le p (hV hp)
  abs_curvature_le p hp := h.abs_curvature_le p (hV hp)
  curvature_le p hp := h.curvature_le p (hV hp)
  abs_curvature_sub_le p hp := h.abs_curvature_sub_le p (hV hp)
  le_neg_curvature p hp := h.le_neg_curvature p (hV hp)
  exists_norm_sq_lt p hp := h.exists_norm_sq_lt p (hp.trans hV)

namespace SeibergWitten.VortexPosition

open VortexSurface (IsReebFrame leftMul)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb

/-- Solutions in small coordinates along a surface. -/
private theorem exists_section (E K : ℝ) : ∃ s₀ > (0 : ℝ), ∀ s, 0 < s → s ≤ s₀ → ∃ K', ∀ r,
    K' ≤ r → ∀ z Z Ψ J, IsThickPath he u v b E r z → IsAxisChart he v K Z Ψ J →
      ∃ (w : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ),
        (∀ p ∈ ball (0 : ℂ × ℂ) 2, ‖w p‖ = ‖alphaPath he u v z (Ψ (s • p)).1 (Ψ (s • p)).2‖) ∧
        (∀ τ, IsWindingForm he u v z τ → ∀ p ∈ ball (0 : ℂ × ℂ) 2,
          boxForm (fun p => Ψ (s • p)) τ p = windingForm w A p) ∧
        (∀ ζ x, ‖ζ‖ < 2 → L (ζ, 0) (I • x) = I • L (ζ, 0) x ∧
          ‖boxQuaternion he (fun p => Ψ (s • p)) (ζ, 0) (L (ζ, 0) x)‖ ^ 2 =
            ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) ∧
        1 ≤ K' ∧ IsAlongAxis (fun p => J (s • p)) K' ∧
        IsVortexSection (fun p => J (s • p)) K' r (ball 0 2) w A ∧
        HasSmallTorsion (fun p => J (s • p)) K' r (ball 0 2) w A ∧
        HasVortexTrace L K' r (ball 0 2) w A ∧ ∫ p in ball 0 2, ‖windingForm w A p‖ ≤ K' := by
  obtain ⟨c, hc, h⟩ := exists_isVortexSection_of_isAxisChart hdir hn hv hv1 hb E
  have hK := abs_nonneg K
  refine ⟨min 1 (min (1 / (|K| + 1)) (c / (|K| + 1))), by positivity, fun s hs hs₀ => ?_⟩
  simp only [le_inf_iff] at hs₀
  obtain ⟨hs1, hsK, hsc⟩ := hs₀
  rw [le_div_iff₀ (by positivity)] at hsK hsc
  obtain ⟨K', h⟩ := h (K / s)
  refine ⟨K', fun r hr z Z Ψ J hz hΨ => ?_⟩
  have hK' := le_abs_self K
  obtain ⟨h1, h2, h3⟩ := hΨ.comp_smul_zero hs hs1
  obtain ⟨q, L, hq, hq1, hL, hw, ht, htr, hm⟩ := h r hr z Z _ _ hz h1 fun p hp x =>
    (h3 p hp x).trans (by
      gcongr
      nlinarith)
  have h4 : 1 ≤ K' := by
    have h5 := (htr 0 (mem_ball_self two_pos)).1 (1, 0)
    have h6 : ‖((1 : ℂ), (0 : ℂ))‖ = 1 := by simp
    rw [h6] at h5
    have h7 := norm_nonneg (L 0 (1, 0))
    nlinarith
  refine ⟨lineCoordinate he u v z (fun p => Ψ (s • p)) q,
    lineConnection he u (fun t => (z t).1) (fun p => Ψ (s • p)) q, L,
    fun p hp => norm_lineCoordinate hn hv1 (hq1 p hp), fun τ hτ p hp => ?_, hL, h4,
    h2.mono ?_, hw, ht, htr, hm⟩
  · exact hτ _ q _ isOpen_ball h1.isBox.contMDiffOn hq hq1 p hp
  · nlinarith

/-- Small points in small coordinates are near zeros. -/
private theorem exists_near_zero (E K : ℝ) : ∃ s₀ > (0 : ℝ), ∃ C, 0 ≤ C ∧ ∀ r, C ≤ r → ∀ z Z Ψ J,
    IsThickPath he u v b E r z → IsAxisChart he v K Z Ψ J → ∀ p ∈ ball (0 : ℂ × ℂ) s₀,
      ‖alphaPath he u v z (Ψ p).1 (Ψ p).2‖ ^ 2 < 3 / 4 →
        ∃ q ∈ closedBall p (C / √r), alphaPath he u v z (Ψ q).1 (Ψ q).2 = 0 := by
  obtain ⟨s₁, hs₁, h⟩ := exists_section hdir hn hv hv1 hb E K
  obtain ⟨K', h⟩ := h s₁ hs₁ le_rfl
  obtain ⟨C, hC⟩ := exists_eq_zero_of_norm_sq_lt K'
  obtain ⟨K₁, hK₁⟩ := exists_isThickCurve_of_isVortexSection K'
  have hC' := abs_nonneg C
  have hK' := abs_nonneg K'
  have hK₁' := abs_nonneg K₁
  refine ⟨s₁ / 2, half_pos hs₁, s₁ * |C| + |C| + C ^ 2 + |K'| + |K₁| + 1, by positivity,
    fun r hr z Z Ψ J hz hΨ p hp hpw => ?_⟩
  have hC2 := sq_nonneg C
  have hsC : 0 ≤ s₁ * |C| := by positivity
  have hr0 : 0 < √r := Real.sqrt_pos.2 (by linarith)
  have hCr : C / √r ≤ 1 := (div_le_one hr0).2 (Real.le_sqrt_of_sq_le (by linarith))
  obtain ⟨w, A, L, hw, -, -, -, hJ, hwA, -, -, hm⟩ :=
    h r (by linarith [le_abs_self K']) z Z Ψ J hz hΨ
  have hps : ‖s₁⁻¹ • p‖ < 1 / 2 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs₁.le, inv_mul_lt_iff₀ hs₁]
    linarith [mem_ball_zero_iff.1 hp]
  have hb12 : ball (0 : ℂ × ℂ) 1 ⊆ ball 0 2 := ball_subset_ball one_le_two
  have hi := (hK₁ _ r (ball 0 2) w A (by linarith [le_abs_self K₁]) isOpen_ball
    hJ.isNearlyStandard hwA).integrableOn
  obtain ⟨q, hq, hq0⟩ := hC _ r w A (by linarith [le_abs_self C]) (hJ.isNearlyStandard.mono hb12)
    (hwA.mono hb12)
    ((setIntegral_mono_set hi.norm (.of_forall fun _ => norm_nonneg _) hb12.eventuallyLE).trans hm)
    (s₁⁻¹ • p) (mem_ball_zero_iff.2 hps) (by
      rw [hw _ (mem_ball_zero_iff.2 (by linarith)), smul_inv_smul₀ hs₁.ne']
      exact hpw)
  rw [mem_closedBall_iff_norm] at hq
  refine ⟨s₁ • q, mem_closedBall_iff_norm.2 ?_, ?_⟩
  · have h1 : s₁ • q - p = s₁ • (q - s₁⁻¹ • p) := by rw [smul_sub, smul_inv_smul₀ hs₁.ne']
    rw [h1, norm_smul, Real.norm_of_nonneg hs₁.le]
    refine (mul_le_mul_of_nonneg_left hq hs₁.le).trans ?_
    rw [← mul_div_assoc]
    gcongr
    nlinarith [le_abs_self C]
  · have h1 : q ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_zero_iff.2 (by
      linarith [norm_le_norm_add_norm_sub' q (s₁⁻¹ • p)])
    rw [← norm_eq_zero, ← hw q h1, hq0, norm_zero]

/-- **One sheet of zeros**: in small coordinates along surfaces near the zeros, solutions whose
zeros converge to a curve of multiplicity one have one sheet of zeros near the axis. -/
theorem eventually_exists_isNearAxis {o : Manifold.Orientation (𝓡 3) Y}
    {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsReebFrame o he α v) {N : ℕ}
    {κ : Y → EuclideanSpace ℝ (Fin N)}
    (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
      ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
    {E B K : ℝ} {r δ a : ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y} {Z : ℕ → Set (ℝ × Y)}
    {Z' Ω : Set (ℝ × Y)} {c : ℕ → (ℂ → ℝ × Y) → ℤ} {m : ℝ × Y → ℕ} (hr : Tendsto r atTop atTop)
    (hz : ∀ n, IsThickPath he u v b E (r n) (z n))
    (hc : ∀ n, IsDiscCount (smallSet he u v (z n)) (c n) ∧
      ∃ τ, IsWindingForm he u v (z n) τ ∧ IsCountingForm (smallSet he u v (z n)) (c n) τ)
    (hΩ : IsOpen Ω) (hm : ∀ p ∈ Ω, (p ∈ Z' → m p = 1) ∧ (p ∉ Z' → m p = 0))
    (hlim : TendstoCurve α (leftMul he v) Ω (fun n => smallSet he u v (z n)) c a m)
    {Ψ : ℕ → ℂ × ℂ → ℝ × Y} {Ψ' : ℂ × ℂ → ℝ × Y} {J : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (h' : IsAxisChart he v K Z' Ψ' J')
    (h : ∀ᶠ n in atTop, IsAxisChart he v K (Z n) (Ψ n) (J n))
    (hΨ : ∀ p ∈ ball (0 : ℂ × ℂ) 2, Tendsto (fun n => Ψ n p) atTop (𝓝 (Ψ' p))) (h0 : Ψ' 0 ∈ Ω)
    (hδ : Tendsto δ atTop (𝓝 0)) (hδr : ∀ᶠ n in atTop, 0 < δ n ∧ 1 ≤ B * δ n * √(r n))
    (h1 : ∀ Q, IsCompact Q → Q ⊆ Ω → ∀ᶠ n in atTop, ∀ p ∈ Q,
      alphaPath he u v (z n) (p.1 + a n) p.2 = 0 →
        ∃ q ∈ Z n, dist (p.1, κ p.2) (q.1, κ q.2) ≤ δ n) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ K' C, ∀ᶠ n in atTop, ∃ (w : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ)
      (L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ),
        (∀ p ∈ ball (0 : ℂ × ℂ) 2, Ψ n (s • p) ∈ Ω ∧
          ‖w p‖ = ‖alphaPath he u v (z n) ((Ψ n (s • p)).1 + a n) (Ψ n (s • p)).2‖) ∧
        (∀ ζ x, ‖ζ‖ < 2 → L (ζ, 0) (I • x) = I • L (ζ, 0) x ∧
          ‖boxQuaternion he (fun p => Ψ n (s • p)) (ζ, 0) (L (ζ, 0) x)‖ ^ 2 =
            ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) ∧
        IsAlongAxis (fun p => J n (s • p)) K' ∧ 1 ≤ K' * (C * δ n) * √(r n) ∧
        IsNearAxis (fun p => J n (s • p)) K' (r n) (C * δ n) w A ∧
        HasVortexTrace L K' (r n) (ball 0 2) w A := by
  obtain ⟨s₁, hs₁, hsec⟩ := exists_section hdir hn hv hv1 hb E K
  obtain ⟨s₂, hs₂, C₂, hC₂, hzero⟩ := exists_near_zero hdir hn hv hv1 hb E K
  obtain ⟨C₃, hnear⟩ := exists_eventually_norm_snd_le hκ h' h hΨ hδ
  have hb0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
  -- the images of small balls lie in a compact subset
  obtain ⟨Q, hQ, hQ0, hQΩ⟩ := exists_compact_subset hΩ h0
  obtain ⟨P, hP, P', hP', hPQ⟩ := eventually_prod_iff.1
    ((tendsto_axisChart h hΨ hb0).eventually_mem (mem_interior_iff_mem_nhds.1 hQ0))
  obtain ⟨s₄, hs₄, hs₄'⟩ := Metric.eventually_nhds_iff_ball.1 hP'
  choose hc τ hτ hτc using hc
  have hs₀ : 0 < min (min (1 / 4) s₁) (min (s₂ / 2) (s₄ / 4)) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hs₀] with s hs
  simp only [mem_Ioo, lt_inf_iff] at hs
  obtain ⟨hs, ⟨hs4, hss₁⟩, hss₂, hss₄⟩ := hs
  have hs1 : s ≤ 1 := by linarith
  obtain ⟨K', hsec⟩ := hsec s hs hss₁.le
  have hsb {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) 2) : ‖s • p‖ < 2 * s := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, mul_comm]
    gcongr
    exact mem_ball_zero_iff.1 hp
  have hsb2 {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) 2) : s • p ∈ ball (0 : ℂ × ℂ) 2 :=
    mem_ball_zero_iff.2 ((hsb hp).trans (by linarith))
  have hΨs : TendstoAxisChart he v Z Z' (fun n p => Ψ n (s • p)) fun p => Ψ' (s • p) :=
    ⟨K / s, _, _, (h'.comp_smul_zero hs hs1).1,
      h.mono fun n hn => (hn.comp_smul_zero hs hs1).1, fun p hp => hΨ _ (hsb2 hp)⟩
  have hΩs : MapsTo (fun p => Ψ' (s • p)) (ball 0 2) Ω := fun p hp => by
    refine hQΩ (hQ.isClosed.mem_of_tendsto (hΨ _ (hsb2 hp)) ?_)
    filter_upwards [hP] with n hn
    exact hPQ hn (hs₄' _ (mem_ball_zero_iff.2 ((hsb hp).trans (by linarith))))
  have hint := eventually_integral_eq_one hlim hm hΨs hΩs hα hc hτc
  have hrC : Tendsto (fun n => C₂ / √(r n)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hr).const_div_atTop C₂
  refine ⟨K', max B ((C₃ + C₂ * B) / s), ?_⟩
  filter_upwards [h, hint, hr.eventually_ge_atTop (max 1 (max K' C₂)), hnear 1 one_lt_two,
    h1 Q hQ hQΩ, hP, hδr, hrC.eventually_lt_const (mul_pos two_pos hs)]
    with n hn hint hr hnear h1 hP hδr hrC
  obtain ⟨hδ0, hδr⟩ := hδr
  simp only [sup_le_iff] at hr
  obtain ⟨hr1, hrK, hrC₂⟩ := hr
  have hr0 : 0 < √(r n) := Real.sqrt_pos.2 (one_pos.trans_le hr1)
  have hz' := (hz n).comp_add_const (a n)
  obtain ⟨w, A, L, hw, hwτ, hL, hK', hJ, hwA, ht, htr, hmass⟩ :=
    hsec (r n) hrK _ (Z n) (Ψ n) (J n) hz' hn
  refine ⟨w, A, L, fun p hp => ⟨hQΩ (hPQ hP (hs₄' _ (mem_ball_zero_iff.2 ((hsb hp).trans
    (by linarith))))), hw p hp⟩, hL, hJ, ?_, ⟨hwA, ht, hmass, ?_, fun p hp hwp => ?_⟩, htr⟩
  · have h2 : 1 ≤ max B ((C₃ + C₂ * B) / s) * δ n * √(r n) := hδr.trans (by
      gcongr
      exact le_max_left _ _)
    rw [mul_assoc K']
    exact h2.trans (le_mul_of_one_le_left (one_pos.le.trans h2) hK')
  · rw [boxForm_raise] at hint
    refine (setIntegral_congr_fun measurableSet_ball fun x hx => ?_).trans hint
    rw [hwτ _ ((hτ n).comp_raise (a n)) (0, x) (by
      simpa using (mem_ball_zero_iff.1 hx).trans one_lt_two)]
  · rw [hw p hp] at hwp
    obtain ⟨q, hq, hq0⟩ := hzero (r n) hrC₂ _ (Z n) (Ψ n) (J n) hz' hn (s • p)
      (mem_ball_zero_iff.2 ((hsb hp).trans (by linarith))) hwp
    rw [mem_closedBall_iff_norm] at hq
    have hq4 : ‖q‖ < 4 * s := by linarith [norm_le_norm_add_norm_sub' q (s • p), hsb hp]
    obtain ⟨q', hq', hqq'⟩ := h1 _ (hPQ hP (hs₄' q (mem_ball_zero_iff.2 (by linarith)))) hq0
    have h2 := hnear q (mem_closedBall_zero_iff.2 (by linarith)) q' hq' hqq'
    have h3 := (norm_snd_le (q - s • p)).trans hq
    have h4 := norm_le_norm_add_norm_sub q.2 (s • p.2)
    rw [norm_smul, Real.norm_of_nonneg hs.le] at h4
    have h5 : C₂ / √(r n) ≤ C₂ * B * δ n := by
      rw [div_le_iff₀ hr0, mul_assoc, mul_assoc, ← mul_assoc B]
      exact le_mul_of_one_le_right hC₂ hδr
    have h6 : ‖p.2‖ ≤ (C₃ + C₂ * B) / s * δ n := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hs, add_mul]
      exact h4.trans (add_le_add h2 (h3.trans h5))
    exact h6.trans (by gcongr; exact le_max_right _ _)

end SeibergWitten.VortexPosition
