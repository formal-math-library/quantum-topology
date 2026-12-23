/-
The zeros in the tube about the short orbit, for a limit of solutions for a field of the plug.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.FibreSum
import Canon.Lemmas.FloerAnalysis.SheetCurves.DiscZeros
import Canon.Lemmas.FloerAnalysis.SheetCurves.PeriodicPolynomial
import Canon.Lemmas.FloerAnalysis.SheetCurves.PolynomialOrder
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LimitOrders
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LimitPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TubeWinding

/-!
# Zeros in the tube about the short orbit

In the end let the solutions for a field of the plug have `k` zeros in each disc across the short
orbit, and none near the boundary of the tube. In the coordinates of the tube their limit consists
of the zeros of polynomials of degree `k`. Over one period the zeros turn by the angle `2π / T`,
where `T` is the length of the long orbit. If `k` is less than `T`, the coefficients are functions
of the exponential of the complex time.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.tubeMap_sub_one`: one period of the tube is a rotation.
* `SeibergWitten.HeegaardPlug.exists_polynomial_of_tendstoAt_tubeMap`: the polynomials.
-/

open Complex EmbeddedContact Filter FloerAnalysis MeasureTheory Metric Set SymmetricProductSpace
open Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

namespace PlugField

variable (F : PlugField o ι a b c thin T L)

/-- The coordinates near the short orbit are smooth. -/
theorem contMDiffOn_tubeMap : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F.tubeMap
    {x | ‖x.2‖ < F.short.radius} := fun x hx =>
  ((F.isBox_tubeMap x.1.re).contMDiffOn.contMDiffAt ((isOpen_tubeBox _ _ _).mem_nhds
    ⟨hx, by simpa using half_pos F.short.period_pos⟩)).contMDiffWithinAt

/-- The points of the coordinates near the short orbit. -/
theorem exists_tubeMap_eq_short (x : ℂ × ℂ) :
    ∃ t w, ‖w‖ = ‖x.2‖ ∧ F.tubeMap x = (x.1.im, F.short (t, w)) := by
  refine ⟨_, _, ?_, rfl⟩
  have h1 := norm_exp_ofReal_mul_I (-(x.1.re * F.short.rotation 0))
  push_cast at h1
  rw [norm_mul, h1, one_mul]

/-- **One period** of the tube is a rotation. -/
theorem tubeMap_sub_one (ζ : ℂ) {w : ℂ} (hw : ‖w‖ < F.short.radius) :
    F.tubeMap (ζ - 1, w) = F.tubeMap (ζ, exp (2 * π * I / T) * w) := by
  obtain ⟨k, hk⟩ := F.short_rotation
  have h1 : exp (2 * π * I / T) = exp (F.short.rotation 0 * I) := by
    rw [hk]
    refine exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩
    push_cast
    ring
  have h2 (t : ℝ) : ‖exp (t * I) * w‖ < F.short.radius := by
    rwa [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have h3 : exp (-(((ζ - 1).re : ℝ) * F.short.rotation 0) * I) * w =
      exp ((-(ζ.re * F.short.rotation 0) + F.short.rotation 0 : ℝ) * I) * w := by
    congr 2
    rw [sub_re, one_re]
    push_cast
    ring
  have h4 : exp (-(ζ.re * F.short.rotation 0) * I) * (exp (2 * π * I / T) * w) =
      exp ((-(ζ.re * F.short.rotation 0) + F.short.rotation 0 : ℝ) * I) * w := by
    rw [h1, ← mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  refine Prod.ext (by simp [tubeMap]) ?_
  change F.short (_, _) = F.short (_, _)
  rw [h3, h4]
  exact (F.short.eq_iff _ _ (h2 _) (h2 _)).2 ⟨rfl, -1, by
    rw [F.short_period, sub_re, one_re]
    push_cast
    ring⟩

end PlugField

variable {P : PathSequence o} {D : ℝ} {F : PlugField o ι a b c thin T L} {N' : ℂ → ℂ → ℕ∞}
  (hN' : ∀ q : ℂ × ℂ, ‖q.2‖ < F.short.radius → P.TendstoAt F.tubeMap N' q)

include hN'

/-- Over one period the zeros in the tube turn. -/
theorem eq_of_tendstoAt_tubeMap (ζ : ℂ) {w : ℂ} (hw : ‖w‖ < F.short.radius) :
    N' (ζ - 1) w = N' ζ (exp (2 * π * I / T) * w) := by
  set u := exp (2 * π * I / T)
  have hu : u ≠ 0 := exp_ne_zero _
  have hu1 : ‖u * w‖ < F.short.radius := by
    have h1 := norm_exp_ofReal_mul_I (2 * π / T)
    rw [norm_mul, show u = exp ((2 * π / T : ℝ) * I) by simp only [u]; congr 1; push_cast; ring, h1,
      one_mul]
    exact hw
  let Θ (x : ℂ × ℂ) : ℂ × ℂ := (x.1 + 1, u * x.2)
  have hΘ0 : Θ (ζ - 1, w) = (ζ, u * w) := by simp [Θ]
  have hΘ : HasFDerivAt Θ ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod (u • .snd ℂ ℂ ℂ)) (ζ - 1, w) :=
    (hasFDerivAt_fst.add_const 1).prodMk (hasFDerivAt_snd.const_mul u)
  have hi : Function.Injective (fderiv ℂ Θ (ζ - 1, w)) := by
    rw [hΘ.fderiv, injective_iff_map_eq_zero]
    rintro ⟨v, v'⟩ hv
    simpa [hu] using hv
  have he : F.tubeMap =ᶠ[𝓝 (ζ - 1, w)] F.tubeMap ∘ Θ := by
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).eventually_mem
      (show ‖((ζ - 1, w) : ℂ × ℂ).2‖ < F.short.radius from hw)] with x hx
    have h3 := F.tubeMap_sub_one (x.1 + 1) hx
    rwa [add_sub_cancel_right] at h3
  obtain ⟨f, hf, -, h1, h2⟩ := (hN' (ζ - 1, w) hw).exists_eventually_eq_comp
    (hN' (Θ (ζ - 1, w)) hu1) ((analyticAt_fst.add analyticAt_const).prod
      (analyticAt_const.mul analyticAt_snd)) hi he
  rw [hΘ0] at h1
  have h3 := analyticOrderAt_comp_of_deriv_ne_zero (f := fun w => f (ζ, w)) (g := fun w => u * w)
    (z₀ := w) (by fun_prop) (by simpa using hu)
  refine h2.self_of_nhds.trans (Eq.trans ?_ (h3.trans h1.self_of_nhds.symm))
  simp [Θ, Function.comp_def]

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {k : ℕ}
  (hD : ∀ x ∈ F.short.image F.short.radius, P.IsSteadyAt D x)
  (h1 : ∀ s₁, ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 s₁, ∀ t w, F.short.radius / 4 ≤ ‖w‖ →
    ‖w‖ ≤ F.short.radius / 2 → (s, F.short (t, w)) ∉ P.smallSet n)

include hD h1

/-- Between the two radii there are no zeros. -/
theorem eq_zero_of_tendstoAt_tubeMap {ζ w : ℂ} (hζ : 0 < ζ.im) (hw : F.short.radius / 4 < ‖w‖)
    (hw' : ‖w‖ < F.short.radius / 2) : N' ζ w = 0 := by
  have hr := F.short.radius_pos
  have hwr : ‖w‖ < F.short.radius := by linarith
  have h2 : map F.tubeMap (𝓝 (ζ, w)) = 𝓝 (F.tubeMap (ζ, w)) :=
    (F.isBox_tubeMap ζ.re).map_nhds (PlugField.isOpen_tubeBox _ _ _)
      ⟨hwr, by simpa using half_pos F.short.period_pos⟩
  obtain ⟨t, w', h3, h4⟩ := F.exists_tubeMap_eq_short (ζ, w)
  refine ((hN' (ζ, w) hwr).eq_zero_iff (hD _ (h4 ▸ ⟨(t, w'), h3.trans_lt hwr, rfl⟩)) h2).2 ?_
  have h5 : ∀ᶠ x : ℂ × ℂ in 𝓝 (ζ, w), x.1.im ∈ Ioo 0 (ζ.im + 1) ∧
      ‖x.2‖ ∈ Ioo (F.short.radius / 4) (F.short.radius / 2) :=
    ((by fun_prop : Continuous fun x : ℂ × ℂ => x.1.im).continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds ⟨hζ, lt_add_one _⟩)).and ((by fun_prop : Continuous fun x : ℂ × ℂ =>
        ‖x.2‖).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ⟨hw, hw'⟩))
  rw [← h2]
  refine ((h1 (ζ.im + 1)).prod_mk (image_mem_map h5)).mono ?_
  rintro ⟨n, _⟩ ⟨hn, x, hx, rfl⟩
  obtain ⟨t, w', h6, h7⟩ := F.exists_tubeMap_eq_short x
  simp only [h7]
  exact hn _ hx.1 _ _ (h6 ▸ hx.2.1.le) (h6 ▸ hx.2.2.le)

variable (h2 : ∀ s₁, ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 s₁, ∫ w in ball 0 1, discDensity (P.form n)
    (fun w => (s, F.short (0, F.short.radius / 2 * w))) w = k)

include h2

/-- The number of zeros in a disc across the short orbit. -/
theorem card_eq_of_tendstoAt_tubeMap {m : Multiset ℂ} (hm : ∀ w ∈ m, ‖w‖ ≤ F.short.radius / 4)
    (hmN : ∀ w ∈ ball 0 (F.short.radius / 2), N' I w = m.count w) : m.card = k := by
  have hr := F.short.radius_pos
  have hsub (w : ℂ) (hw : w ∈ closedBall 0 (F.short.radius / 2)) : ‖w‖ < F.short.radius :=
    (mem_closedBall_zero_iff.1 hw).trans_lt (half_lt_self hr)
  have hc : ContinuousOn (fun w => (F.tubeMap (I, w)).2) (closedBall 0 (F.short.radius / 2)) :=
    fun w hw => (ContinuousAt.comp (g := F.tubeMap) (f := fun w => (I, w))
      (F.continuousAt_tubeMap (hsub w hw) I) (by fun_prop)).snd.continuousWithinAt
  obtain ⟨D', n₀, O, hO, hAO⟩ := PathSequence.exists_isSteadyOn
    ((isCompact_closedBall _ _).image_of_continuousOn hc) (forall_mem_image.2 fun w hw => by
      obtain ⟨t, w', h3, h4⟩ := F.exists_tubeMap_eq_short (I, w)
      exact hD _ (h4 ▸ ⟨(t, w'), h3.trans_lt (hsub w hw), rfl⟩))
  set W : Set (ℂ × ℂ) := {x | ‖x.2‖ < F.short.radius} ∩ (fun x => (F.tubeMap x).2) ⁻¹' O
  have hU : IsOpen {x : ℂ × ℂ | ‖x.2‖ < F.short.radius} :=
    isOpen_lt continuous_snd.norm continuous_const
  have hW : IsOpen W := ContinuousOn.isOpen_inter_preimage (fun x hx =>
    (F.continuousAt_tubeMap hx _).snd.continuousWithinAt) hU hO.isOpen
  have hIW (w : ℂ) (hw : w ∈ closedBall 0 (F.short.radius / 2)) : (I, w) ∈ W :=
    ⟨hsub w hw, hAO (mem_image_of_mem _ hw)⟩
  set ρ := 3 / 8 * F.short.radius
  have hρ : closedBall (0 : ℂ) ρ ⊆ ball 0 (F.short.radius / 2) :=
    closedBall_subset_ball (by simp only [ρ]; linarith)
  obtain ⟨-, A, hA, h3⟩ := exists_eventually_setIntegral_eq_sum (W := W) (x := I) (w := 0) (r := ρ)
    (Z := fun n => F.tubeMap ⁻¹' P.smallSet n) (τ := fun n => boxForm F.tubeMap (P.form n))
    (N := N' I) (hO.eventually_form_eq_zero.mono fun n hn =>
      ⟨(hn.2 _ W hW (F.contMDiffOn_tubeMap.mono inter_subset_left) fun x hx => hx.2).1.continuousOn,
      fun x hx => by
        rw [boxForm, hn.1 _ hx.1.2 hx.2]
        rfl⟩)
    (fun z hz => by
      obtain ⟨V, f, hV, hzV, hf, hN⟩ := (hN' (I, z)
        (hsub z (ball_subset_closedBall (hρ hz)))).exists_tendstoZeros_plane
      exact ⟨V ∩ W, inter_subset_right, f, hV.inter hW,
        ⟨hzV, hIW z (ball_subset_closedBall (hρ hz))⟩, hf.mono inter_subset_left,
        fun v hv => hN _ hv.1⟩)
    fun z hz => by
      have h3 := mem_sphere_zero_iff_norm.1 hz
      exact eq_zero_of_tendstoAt_tubeMap hN' hD h1 (by simp) (by rw [h3]; simp only [ρ]; linarith)
        (by rw [h3]; simp only [ρ]; linarith)
  obtain ⟨n, h4, h5, h6, h7, -⟩ := (h3.and ((h1 2).and ((h2 2).and
    hO.eventually_form_eq_zero))).exists
  let G (w : ℂ) : ℝ := boxForm F.tubeMap (P.form n) (I, w) ![(0, 1), (0, I)]
  have hF (w : ℂ) (hw : w ∈ closedBall 0 (F.short.radius / 2)) :
      ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 F.tubeMap (I, w) :=
    (F.contMDiffOn_tubeMap.contMDiffAt (hU.mem_nhds (hsub w hw))).of_le (by simp)
  have h8 (w : ℂ) (hw : w ∈ closedBall 0 (F.short.radius / 2)) :
      discDensity (P.form n) (fun w => F.tubeMap (I, w)) w = G w := by
    have h8 : HasFDerivAt (fun w : ℂ => (I, w)) (.inr ℝ ℂ ℂ) w :=
      (hasFDerivAt_const I w).prodMk (hasFDerivAt_id w)
    rw [discDensity_comp (Ψ := fun w => (I, w)) (hF w hw) h8.differentiableAt, h8.fderiv]
    rfl
  have h9 (w : ℂ) (hw : w ∈ ball 0 1) : discDensity (P.form n)
      (fun w => (1, F.short (0, F.short.radius / 2 * w))) w =
        (F.short.radius / 2) ^ 2 * G ((F.short.radius / 2) • w) := by
    have h9 : (F.short.radius / 2) • w ∈ closedBall 0 (F.short.radius / 2) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (mem_ball_zero_iff.1 hw).le
    have h10 : (fun w : ℂ => ((1 : ℝ), F.short (0, F.short.radius / 2 * w))) =
        fun w => F.tubeMap (I, (F.short.radius / 2) • w) := by
      funext w
      simp [PlugField.tubeMap]
    have h11 : HasFDerivAt (fun w : ℂ => (F.short.radius / 2) • w)
        ((F.short.radius / 2) • ContinuousLinearMap.id ℝ ℂ) w :=
      ((F.short.radius / 2) • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
    rw [h10, discDensity_comp_plane (D := fun w => F.tubeMap (I, w)) ?_ h11.differentiableAt,
      h8 _ h9, h11.fderiv]
    · have h12 (a : ℝ) : (starRingEnd ℂ (a • (1 : ℂ)) * a • I).im = a ^ 2 := by simp [sq]
      exact congrArg (· * _) (h12 _)
    · exact ContMDiffAt.comp _ (hF _ h9) (contMDiffAt_const.prodMk_space contMDiffAt_id)
  have h10 : ∫ w in ball 0 1, (F.short.radius / 2) ^ 2 * G ((F.short.radius / 2) • w) =
      ∫ w in ball 0 ρ, G w := by
    rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos _ _ _ (half_pos hr),
      Complex.finrank_real_complex, smul_eq_mul, mul_inv_cancel_left₀ (by positivity),
      smul_unitBall_of_pos (half_pos hr)]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
      (ball_subset_closedBall.trans hρ) fun w hw => ?_
    obtain ⟨t, w', h10, h11⟩ := F.exists_tubeMap_eq_short (I, w)
    have h12 : F.tubeMap (I, w) ∉ P.smallSet n := by
      rw [h11]
      refine h5 1 (by simp) t w' (h10 ▸ ?_) (h10 ▸ (mem_ball_zero_iff.1 hw.1).le)
      have h13 := not_lt.1 (mt mem_ball_zero_iff.2 hw.2)
      simp only [ρ] at h13
      linarith
    simp only [G]
    rw [boxForm, h7 _ (hIW w (ball_subset_closedBall hw.1)).2 h12]
    rfl
  have h11 : ∑ z ∈ A, ((N' I z).toNat : ℝ) = m.card := by
    have h11 (z : ℂ) (hz : z ∈ A) : (N' I z).toNat = m.count z := by
      rw [hmN z (hρ (ball_subset_closedBall ((hA z).1 hz).1)), ENat.toNat_natCast]
    rw [← Multiset.sum_count_eq_card (s := A) (m := m) fun z hz => (hA z).2 ?_]
    · push_cast
      exact Finset.sum_congr rfl fun z hz => congrArg _ (h11 z hz)
    · have h12 : z ∈ ball 0 ρ := by
        rw [mem_ball_zero_iff]
        exact (hm z hz).trans_lt (by simp only [ρ]; linarith)
      refine ⟨h12, ?_⟩
      rw [hmN z (hρ (ball_subset_closedBall h12))]
      exact_mod_cast (Multiset.count_pos.2 hz).ne'
  have h12 := h6 1 (by simp)
  rw [setIntegral_congr_fun measurableSet_ball h9, h10, h4, h11] at h12
  exact_mod_cast h12

/-- The zeros in the tube are those of monic polynomials with holomorphic coefficients. -/
theorem exists_coefficients_of_tendstoAt_tubeMap : ∃ e : ℂ → Fin k → ℂ,
    DifferentiableOn ℂ e {ζ | 0 < ζ.im} ∧ ∀ ζ : ℂ, 0 < ζ.im →
      (∀ w ∈ (monicPolynomial (e ζ)).roots, ‖w‖ ≤ F.short.radius / 4) ∧
        ∀ w ∈ ball 0 (F.short.radius / 2), N' ζ w = (monicPolynomial (e ζ)).roots.count w := by
  have hr := F.short.radius_pos
  obtain ⟨k', e, he, heN⟩ := exists_coefficients_of_zeros (N := N')
    (isOpen_lt continuous_const continuous_im) (convex_halfSpace_im_gt 0).isPreconnected
    (by linarith : F.short.radius / 4 < F.short.radius / 2) (fun ζ hζ w hw => by
      obtain ⟨W, f, hW, hqW, hf, hN⟩ := (hN' (ζ, w) ((mem_ball_zero_iff.1 hw).trans
        (half_lt_self hr))).exists_tendstoZeros_plane
      exact ⟨f, hf.analyticOnNhd _ hqW, hf.frequently_ne _ hqW,
        eventually_of_mem (hW.mem_nhds hqW) hN⟩)
    fun ζ hζ w hw hw' => eq_zero_of_tendstoAt_tubeMap hN' hD h1 hζ hw' (mem_ball_zero_iff.1 hw)
  obtain ⟨hI, hI'⟩ := heN I (by simp)
  obtain rfl : k' = k := (card_roots_monicPolynomial (e I)).symm.trans
    (card_eq_of_tendstoAt_tubeMap hN' hD h1 h2 hI hI')
  exact ⟨e, he, heN⟩

/-- **The zeros in the tube** are those of a polynomial in the exponential of the complex time. -/
theorem exists_polynomial_of_tendstoAt_tubeMap (hk : k < T) {k₀ : ℂ} (hk₀ : k₀ ≠ 0) :
    ∃ h : ℂ → Polynomial ℂ, (∀ X ∈ ball 0 1, (h X).Monic ∧ (h X).natDegree = k) ∧
      (∀ j, AnalyticOnNhd ℂ (fun X => (h X).coeff j) (ball 0 1)) ∧
      ∀ Z w : ℂ, 0 < Z.re → ‖w‖ < F.short.radius / 2 → N' (I * Z) w =
        analyticOrderAt (fun w => (h (exp (-(2 * π * Z)))).eval (exp (2 * π * Z / T) * w / k₀)) w :=
    by
  have hr := F.short.radius_pos
  obtain ⟨e, he, heN⟩ := exists_coefficients_of_tendstoAt_tubeMap hN' hD h1 h2
  have hI (Z : ℂ) (hZ : 0 < Z.re) : 0 < (I * Z).im := by simpa using hZ
  have hp (Z : ℂ) (hZ : 0 < Z.re) : (monicPolynomial (e (I * (Z + I)))).scaleRoots
      (exp (2 * π * I / T)) = monicPolynomial (e (I * Z)) := by
    have hu := exp_ne_zero (2 * π * I / T)
    have hu1 : ‖exp (2 * π * I / T)‖ = 1 := by
      rw [show (2 * π * I / T : ℂ) = (2 * π / T : ℝ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
    have h3 : I * (Z + I) = I * Z - 1 := by linear_combination I_mul_I
    have h4 := hI (Z + I) (by simpa using hZ)
    have h5 : ((monicPolynomial (e (I * (Z + I)))).scaleRoots (exp (2 * π * I / T))).roots =
        (monicPolynomial (e (I * Z))).roots := by
      rw [Polynomial.roots_scaleRoots _ hu.isUnit]
      refine Multiset.ext.2 fun a => ?_
      obtain ⟨w, rfl⟩ : ∃ w, exp (2 * π * I / T) * w = a := ⟨_, mul_inv_cancel_left₀ hu a⟩
      rw [Multiset.count_map_eq_count' _ _ (mul_right_injective₀ hu)]
      by_cases hw : ‖w‖ < F.short.radius / 2
      · have h6 := (heN _ h4).2 w (mem_ball_zero_iff.2 hw)
        have h7 := (heN _ (hI Z hZ)).2 (exp (2 * π * I / T) * w)
          (mem_ball_zero_iff.2 (by rwa [norm_mul, hu1, one_mul]))
        rw [h3, eq_of_tendstoAt_tubeMap hN' _ (hw.trans (half_lt_self hr)), h7] at h6
        rw [h3]
        exact_mod_cast h6.symm
      · rw [Multiset.count_eq_zero_of_notMem, Multiset.count_eq_zero_of_notMem]
        · intro h6
          have h7 := (heN _ (hI Z hZ)).1 _ h6
          rw [norm_mul, hu1, one_mul] at h7
          linarith
        · intro h6
          linarith [(heN _ h4).1 _ h6]
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic ((Polynomial.monic_scaleRoots_iff _).2
      (monic_monicPolynomial _)), h5, prod_roots_monicPolynomial]
  obtain ⟨h, hh, hhc, hhZ⟩ := exists_polynomial_of_periodic hk (e := fun Z => e (I * Z))
    (he.comp (by fun_prop) hI) (fun Z hZ => (heN _ (hI Z hZ)).1) hp (inv_ne_zero hk₀)
  refine ⟨h, hh, hhc, fun Z w hZ hw => ?_⟩
  set u := exp (2 * π * Z / T) * k₀⁻¹ with hu
  have hu0 : u ^ k ≠ 0 := pow_ne_zero _ (mul_ne_zero (exp_ne_zero _) (inv_ne_zero hk₀))
  have h3 (w : ℂ) : (h (exp (-(2 * π * Z)))).eval (exp (2 * π * Z / T) * w / k₀) =
      u ^ k * (monicPolynomial (e (I * Z))).eval w := by
    rw [hhZ Z hZ, show exp (2 * π * Z / T) * w / k₀ = u * w by rw [hu]; ring,
      Polynomial.scaleRoots_eval_mul, natDegree_monicPolynomial]
  have h4 := analyticOrderAt_mul (f := fun _ => u ^ k) (z₀ := w) analyticAt_const
    (AnalyticOnNhd.eval_polynomial (monicPolynomial (e (I * Z))) w (mem_univ w))
  rw [analyticAt_const.analyticOrderAt_eq_zero.2 hu0, zero_add, analyticOrderAt_eval
    (monic_monicPolynomial _).ne_zero, ← Polynomial.count_roots,
    ← (heN _ (hI Z hZ)).2 w (mem_ball_zero_iff.2 hw)] at h4
  simp only [h3]
  exact h4.symm

end SeibergWitten.HeegaardPlug
