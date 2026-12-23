/-
Solutions for moving fields in small balls of the tube of an orbit.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.ChartSection
import Canon.Lemmas.SeibergWitten.MovingPath.StaticField
import Canon.Lemmas.SeibergWitten.MovingPath.VortexSection
import Canon.Lemmas.SeibergWitten.VortexPosition.Dilation
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatBox
import Canon.Lemmas.SeibergWitten.VortexPosition.MovingTube

/-!
# Small balls in the tube of an orbit

In the flat coordinates of a small ball in the tube of an orbit, a solution for a field that does
not move is a vortex section. The constants do not depend on the ball.

## Main results

* `SeibergWitten.VortexPosition.exists_isFieldChart_flatBox`: the flat coordinates.
* `SeibergWitten.VortexPosition.exists_setIntegral_flatBox_le`: the mass of the zeros.
* `SeibergWitten.VortexPosition.exists_isVortexSection_of_isBoundedOnTube`: the section.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface (orbitSpinor norm_orbitSpinor imQ_mul_orbitSpinor)
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

/-- The derivatives of a family of linear maps after a linear map that does not increase norms. -/
private theorem norm_iteratedFDeriv_comp_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : E → F →L[ℝ] G} {p : E} (hB : ContDiffAt ℝ ∞ B p) {L : F →L[ℝ] F}
    (hL : ∀ v, ‖L v‖ ≤ ‖v‖) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun p => (B p).comp L) p‖ ≤ ‖iteratedFDeriv ℝ k B p‖ := by
  let A : (F →L[ℝ] G) →L[ℝ] F →L[ℝ] G := (ContinuousLinearMap.compL ℝ F F G).flip L
  have hA : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun f => by
    rw [one_mul]
    exact (f.comp L).opNorm_le_bound (norm_nonneg f) fun v =>
      (f.le_opNorm (L v)).trans (mul_le_mul_of_nonneg_left (hL v) (norm_nonneg f))
  exact (A.norm_iteratedFDeriv_comp_left hB (n := k) (by exact_mod_cast le_top)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hA)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {ν : ℝ}

/-- The differential of the flat coordinates about another point. -/
private theorem boxQuaternion_flatBox_add {c x : ℂ} {p : ℂ × ℂ} (hp : ‖x + p.2‖ < T.radius) :
    boxQuaternion he (fun p => T.flatBox ν (c + p.1, x + p.2)) p =
      boxQuaternion he (T.flatBox ν) (c + p.1, x + p.2) := by
  have hU : IsOpen {p : ℂ × ℂ | ‖p.2‖ < T.radius} := isOpen_lt continuous_snd.norm continuous_const
  have h1 : HasFDerivAt (fun p : ℂ × ℂ => (c + p.1, x + p.2)) (.id ℝ (ℂ × ℂ)) p :=
    (hasFDerivAt_id p).const_add (c, x)
  have h2 := boxQuaternion_comp (he := he) (Φ := T.flatBox ν) (g := fun p => (c + p.1, x + p.2))
    (p := p) (((T.contMDiffOn_flatBox ν).contMDiffAt (hU.mem_nhds hp)).of_le (by simp))
    h1.differentiableAt
  rw [h2, h1.fderiv, ContinuousLinearMap.comp_id]

/-- **Flat coordinates** of small balls in the tube. The bounds do not depend on the ball. -/
theorem exists_isFieldChart_flatBox (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {σ : ℝ}
    (hσ : σ < T.radius) (hσT : σ ≤ T.period / 2) : ∃ K, ∀ c x : ℂ, ‖x‖ + σ ≤ T.radius →
      MovingPath.IsFieldChart he (fun _ _ => ![1, 0, 0]) K (ball 0 σ)
        (fun p => T.flatBox ν (c + p.1, x + p.2))
        fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  have hU : IsOpen {p : ℂ × ℂ | ‖p.2‖ < T.radius} := isOpen_lt continuous_snd.norm continuous_const
  have hB : ContDiffOn ℝ ∞ (boxQuaternion he (T.flatBox ν)) {p | ‖p.2‖ < T.radius} :=
    ContDiffOn.sum fun i _ =>
      (contDiffOn_boxComponent he hU (T.contMDiffOn_flatBox ν) i).smulRight contDiffOn_const
  have hM : closedBall (0 : ℂ × ℂ) σ ⊆ {p | ‖p.2‖ < T.radius} := fun p hp =>
    ((norm_snd_le p).trans (mem_closedBall_zero_iff.1 hp)).trans_lt hσ
  have h2 (k : ℕ) : ∃ C, ∀ p ∈ closedBall (0 : ℂ × ℂ) σ,
      ‖iteratedFDeriv ℝ k (boxQuaternion he (T.flatBox ν)) p‖ ≤ C := by
    refine (isCompact_closedBall 0 σ).exists_bound_of_continuousOn (ContinuousOn.mono ?_ hM)
    exact (hB.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
      hU.uniqueDiffOn).congr fun p hp => (iteratedFDerivWithin_of_isOpen k hU hp).symm
  choose C hC using h2
  refine ⟨max 1 (max (C 0) (max (C 1) (C 2))), fun c x hx => ?_⟩
  have hp {p : ℂ × ℂ} (hp : p ∈ ball 0 σ) : ‖x + p.2‖ < T.radius := by
    have h1 := (norm_snd_le p).trans_lt (mem_ball_zero_iff.1 hp)
    linarith [norm_add_le x p.2]
  have hb {p : ℂ × ℂ} (hpσ : p ∈ ball 0 σ) :=
    boxQuaternion_flatBox_add (he := he) (ν := ν) (c := c) (hp hpσ)
  -- the coordinates differ by a rotation
  have h1 : ‖exp (ν * c.im * I)‖ = 1 := by rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  obtain ⟨L, hL⟩ := exists_dilation one_ne_zero (exp_ne_zero (ν * c.im * I))
  have hLn (v : ℂ × ℂ) : ‖L v‖ = ‖v‖ := (norm_dilation hL norm_one h1 v).trans (one_mul _)
  have hbG {p : ℂ × ℂ} (hpσ : p ∈ ball 0 σ) :
      boxQuaternion he (fun p => T.flatBox ν (c + p.1, x + p.2)) p =
        (boxQuaternion he (T.flatBox ν) p).comp L.toContinuousLinearMap := by
    refine (hb hpσ).trans (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨a1, a2, a3, a4⟩ := LinearTube.boxQuaternion_flatBox (he := he) hν
      (p := (c + p.1, x + p.2)) (hp hpσ) v
    obtain ⟨b1, b2, b3, b4⟩ := LinearTube.boxQuaternion_flatBox (he := he) hν (p := p)
      (hM (ball_subset_closedBall hpσ)) (L v)
    have h2 : exp (ν * (c + p.1).im * I) * v.2 = exp (ν * p.1.im * I) * (L v).2 := by
      rw [hL, ← mul_assoc, ← exp_add, add_im]
      push_cast
      ring_nf
    show _ = boxQuaternion he (T.flatBox ν) p (L v)
    refine Quaternion.ext _ _ ?_ ?_ ?_ ?_
    · rw [a1, b1, hL, one_mul]
    · rw [a2, b2, hL, one_mul]
    · rw [a3, b3, h2]
    · rw [a4, b4, h2]
  have hV : MapsTo (fun p : ℂ × ℂ => (c + p.1, x + p.2)) (ball 0 σ)
      {p | ‖p.2‖ < T.radius ∧ |p.1.im - c.im| < T.period / 2} := fun p hpσ => by
    refine ⟨hp hpσ, ?_⟩
    have h2 := (norm_fst_le p).trans_lt (mem_ball_zero_iff.1 hpσ)
    have h3 := abs_im_le_norm p.1
    simp only [add_im, add_sub_cancel_left]
    linarith
  have hbox := LinearTube.isBox_flatBox (he := he) (v := fun _ => ![1, 0, 0]) hν (fun _ _ => rfl)
    c.im
  have hc : ContDiff ℝ ∞ fun p : ℂ × ℂ => (c + p.1, x + p.2) := by fun_prop
  refine ⟨hbox.contMDiffOn.comp hc.contMDiff.contMDiffOn hV,
    hbox.injOn.comp (fun p _ q _ h => ?_) hV, contDiffOn_const,
    ⟨fun p _ v => by simp [smul_smul], fun p _ v => ?_, fun p q _ _ => ?_⟩,
    fun p hpσ v => ?_, fun p hpσ v => ?_, fun p hpσ k hk => ?_⟩
  · simp only [Prod.mk.injEq, add_right_inj] at h
    exact Prod.ext h.1 h.2
  · change ‖I • v - I • v‖ ≤ _
    rw [sub_self, norm_zero]
    positivity
  · rw [sub_self, norm_zero]
    positivity
  · rw [hb hpσ]
    exact LinearTube.boxQuaternion_flatBox_I_smul hν (hp hpσ) v
  · rw [hb hpσ]
    have h2 := LinearTube.norm_sq_boxQuaternion_flatBox (he := he) hν
      (p := (c + p.1, x + p.2)) (hp hpσ) v
    refine (le_of_sq_le_sq ?_ (norm_nonneg _)).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    rw [h2, Prod.norm_def]
    rcases max_choice ‖v.1‖ ‖v.2‖ with h | h <;> rw [h] <;> linarith [sq_nonneg ‖v.1‖,
      sq_nonneg ‖v.2‖]
  · have h2 : boxQuaternion he (fun p => T.flatBox ν (c + p.1, x + p.2)) =ᶠ[𝓝 p] fun p =>
        (boxQuaternion he (T.flatBox ν) p).comp L.toContinuousLinearMap :=
      eventually_of_mem (isOpen_ball.mem_nhds hpσ) fun p hpσ => hbG hpσ
    have hpσ' := ball_subset_closedBall hpσ
    rw [(h2.iteratedFDeriv ℝ k).self_of_nhds]
    refine ((norm_iteratedFDeriv_comp_le (hB.contDiffAt (hU.mem_nhds (hM hpσ')))
      (fun v => (hLn v).le) k).trans (hC k p hpσ')).trans ?_
    interval_cases k <;> simp

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {κ R r : ℝ}

/-- The defect of a solution is continuous, so it can be integrated over bounded intervals. -/
private theorem IsBoundedOnTube.integrableOn_defect {z : ℝ → MonopoleFloer.Field Y}
    (h : IsBoundedOnTube he u T κ R r z) (hR : 0 < R) {S : Set (ℝ × Y)} {a b : ℝ}
    (hS : S ⊆ Icc a b ×ˢ univ) :
    IntegrableOn (fun p : ℝ × Y => r * |MovingPath.defect (fun _ _ => 1) z p.1 p.2|) S
      (volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  have h1 : Continuous fun p : ℝ × Y => (z p.1).2 p.2 :=
    (h.isBoundedAt 0 (0, 0) (by simpa using hR)).smooth.2.continuous
  have h2 : Continuous fun p : ℝ × Y => r * |MovingPath.defect (fun _ _ => 1) z p.1 p.2| :=
    continuous_const.mul (continuous_const.sub (h1.norm.pow 2)).abs
  exact (h2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set hS

/-- The mass of the zeros over an interval of length two. -/
private theorem IsBoundedOnTube.setIntegral_defect_le {z : ℝ → MonopoleFloer.Field Y}
    (h : IsBoundedOnTube he u T κ R r z) (hR : 0 < R) (hr : 0 ≤ r) {S : Set (ℝ × Y)} {a : ℝ}
    (hS : S ⊆ Icc (a - 1) (a + 1) ×ˢ T.image R) :
    ∫ p in S, r * |MovingPath.defect (fun _ _ => 1) z p.1 p.2| ∂(volume.prod (frameVolume e)) ≤
      2 * κ := by
  have h1 : S ⊆ (Icc (a - 1) (a - 1 + 1) ×ˢ T.image R) ∪ (Icc a (a + 1) ×ˢ T.image R) :=
    fun p hp => by
      obtain ⟨h1, h2⟩ := hS hp
      rcases le_total p.1 a with h3 | h3
      · exact .inl ⟨⟨h1.1, by linarith⟩, h2⟩
      · exact .inr ⟨⟨h3, h1.2⟩, h2⟩
  let f : ℝ × Y → ℝ := fun p => r * |MovingPath.defect (fun _ _ => 1) z p.1 p.2|
  let μ : Measure (ℝ × Y) := volume.prod (frameVolume e)
  have i1 : Integrable f (μ.restrict (Icc (a - 1) (a - 1 + 1) ×ˢ T.image R)) :=
    h.integrableOn_defect hR (prod_mono subset_rfl (subset_univ _))
  have i2 : Integrable f (μ.restrict (Icc a (a + 1) ×ˢ T.image R)) :=
    h.integrableOn_defect hR (prod_mono subset_rfl (subset_univ _))
  refine (integral_mono_measure ((Measure.restrict_mono h1 le_rfl).trans
    (Measure.restrict_union_le _ _)) (.of_forall fun p => mul_nonneg hr (abs_nonneg _))
      (i1.add_measure i2)).trans ?_
  rw [integral_add_measure i1 i2]
  linarith [h.mass_le (a - 1), h.mass_le a]

/-- **The mass of the zeros** in small balls of the tube. -/
theorem exists_setIntegral_flatBox_le (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (κ : ℝ)
    {σ R : ℝ} (hσ : σ ∈ Ioc 0 1) (hσT : σ ≤ T.period / 2) (hR : R ≤ T.radius) :
    ∃ C, ∀ r, 0 ≤ r → ∀ z, IsBoundedOnTube he u T κ R r z → ∀ c x : ℂ, ‖x‖ + 2 * σ ≤ R →
      let Φ := fun p : ℂ × ℂ => T.flatBox ν (c + p.1, x + p.2)
      ∫ p in ball 0 σ, r * |MovingPath.defect (fun _ _ => 1) z (Φ p).1 (Φ p).2| ≤ C := by
  have hσ0 := hσ.1
  by_cases hσR : σ < T.radius
  swap
  · exact ⟨0, fun r _ z _ c x hx => absurd (by linarith [norm_nonneg x]) hσR⟩
  obtain ⟨K₀, h0⟩ := exists_isFieldChart_flatBox (he := he) hν hσR hσT
  obtain ⟨C, hC, h1⟩ := MovingPath.exists_setIntegral_chart_le he K₀
  refine ⟨C * (2 * κ), fun r hr z hz c x hx => ?_⟩
  intro Φ
  have hR0 : 0 < R := by linarith [norm_nonneg x]
  have h2 : Φ '' ball 0 σ ⊆ Icc (c.re - 1) (c.re + 1) ×ˢ T.image R := by
    rintro _ ⟨p, hp, rfl⟩
    have h2 := (abs_re_le_norm _).trans ((norm_fst_le p).trans (mem_ball_zero_iff.1 hp).le)
    have h3 : (Φ p).1 = c.re + p.1.re := rfl
    refine ⟨?_, _, (LinearTube.norm_exp_mul_snd ν (c + p.1, x + p.2)).trans_lt ?_, rfl⟩
    · rw [abs_le] at h2
      rw [h3]
      constructor <;> linarith [hσ.2]
    · have h4 := (norm_snd_le p).trans_lt (mem_ball_zero_iff.1 hp)
      linarith [norm_add_le x p.2]
  refine (h1 _ _ Φ _ isOpen_ball (h0 c x (by linarith)) _
    (fun _ => mul_nonneg hr (abs_nonneg _)) (hz.integrableOn_defect hR0 (h2.trans
      (prod_mono subset_rfl (subset_univ _))))).trans ?_
  exact mul_le_mul_of_nonneg_left (hz.setIntegral_defect_le hR0 hr h2) hC.le

/-- **Sections in small balls** of the tube. -/
theorem exists_isVortexSection_of_isBoundedOnTube
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hT : T.IsAdapted he u (fun _ => ![1, 0, 0]) 0)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (κ : ℝ) {σ R : ℝ} (hσ : σ ∈ Ioc 0 1)
    (hσT : σ ≤ T.period / 8) (hR : R ≤ T.radius) : ∃ K, 0 < K ∧ ∀ r, K ≤ r → ∀ z,
      IsBoundedOnTube he u T κ R r z → ∀ c x : ℂ, ‖x‖ + 2 * σ ≤ R → ∃ A,
        let w := fun p => tubeSection he u T ν z (c + σ * p.1, x + σ * p.2)
        let J := fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)
        let L := fun _ => ContinuousLinearMap.id ℝ (ℂ × ℂ)
        IsVortexSection J K (σ ^ 2 * r) (ball 0 1) w A ∧
          HasSmallTorsion J K (σ ^ 2 * r) (ball 0 1) w A ∧
          HasVortexTrace L K (σ ^ 2 * r) (ball 0 1) w A ∧
          ∫ p in ball 0 1, ‖windingForm w A p‖ ≤ K := by
  have hσ0 := hσ.1
  by_cases hσR : σ < T.radius
  swap
  · exact ⟨1, one_pos, fun r _ z _ c x hx => absurd (by linarith [norm_nonneg x]) hσR⟩
  have hv1 (_ : Y) : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by simp
  obtain ⟨D, hD⟩ := MovingPath.exists_isFieldAt_const he (l := fun _ => 1)
    (v := fun _ => ![1, 0, 0]) contMDiff_const contMDiff_const (fun _ => one_pos) hv1
  obtain ⟨K₀, h0⟩ := exists_isFieldChart_flatBox (he := he) hν hσR (by linarith [T.period_pos])
  obtain ⟨K₁, h1⟩ := MovingPath.exists_isVortexSection hdir hn D κ K₀
  obtain ⟨C, h2⟩ := exists_setIntegral_flatBox_le (he := he) (u := u) hν κ hσ
    (by linarith [T.period_pos]) hR
  obtain ⟨K₂, h3⟩ := MovingPath.exists_integral_windingForm_le hn D κ C K₁
  refine ⟨2 * |K₁| + |K₂| / σ ^ 2 + 1, by positivity, fun r hr z hz c x hx => ?_⟩
  have a1 : 0 ≤ |K₂| / σ ^ 2 := by positivity
  have a2 := abs_nonneg K₁
  have a3 := le_abs_self K₁
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  set K' := 2 * |K₁| + |K₂| / σ ^ 2 + 1
  let Φ : ℂ × ℂ → ℝ × Y := fun p => T.flatBox ν (c + p.1, x + p.2)
  have hΦ := h0 c x (by linarith)
  have hxR {p : ℂ × ℂ} (hp : p ∈ ball 0 σ) : ‖x + p.2‖ < R := by
    have h4 := (norm_snd_le p).trans_lt (mem_ball_zero_iff.1 hp)
    linarith [norm_add_le x p.2]
  have hpR {p : ℂ × ℂ} (hp : p ∈ ball 0 σ) := (LinearTube.norm_exp_mul_snd ν
    (c + p.1, x + p.2)).trans_lt (hxR hp)
  have hq (p) (hp : p ∈ ball (0 : ℂ × ℂ) σ) : ‖orbitSpinor 1‖ = 1 ∧
      imQ ![1, 0, 0] * orbitSpinor 1 = orbitSpinor 1 * imQ (direction he u (Φ p).2) := by
    have h4 : direction he u (Φ p).2 = _ := hT.direction_eq _ ((hpR hp).trans_le hR)
    exact ⟨by rw [norm_orbitSpinor, norm_one], by rw [h4, imQ_mul_orbitSpinor]⟩
  have hz' (p) (hp : p ∈ ball (0 : ℂ × ℂ) σ) :=
    And.intro (hD (Φ p).1 (Φ p).2) (hz.isBoundedAt (Φ p).1
      ((c + p.1).im, exp (ν * (c + p.1).im * I) * (x + p.2)) (hpR hp))
  have hσ2 : ball (0 : ℂ × ℂ) σ ⊆ ball 0 2 := ball_subset_ball (by linarith [hσ.2])
  obtain ⟨g1, g2, g3⟩ := h1 r (by linarith) _ _ z _ Φ _ (fun _ => orbitSpinor 1) isOpen_ball
    (convex_ball _ _) hσ2 hΦ contDiffOn_const hq hz'
  have g5 := h3 r hr1 _ _ z _ Φ _ (fun _ => orbitSpinor 1) isOpen_ball hσ2 hΦ.contMDiffOn hq hz'
    (h2 r hr0.le z hz c x hx) g1
  specialize g3 (fun _ => ContinuousLinearMap.id ℝ (ℂ × ℂ)) fun p hp y => ⟨rfl, by
    rw [one_mul, ContinuousLinearMap.id_apply, boxQuaternion_flatBox_add ((hxR hp).trans_le hR)]
    exact LinearTube.norm_sq_boxQuaternion_flatBox hν ((hxR hp).trans_le hR) y⟩
  have hK : 0 < K₁ := by
    have h4 := ((g3 0 (mem_ball_self hσ0)).1 (1, 0)).1
    simp only [ContinuousLinearMap.id_apply, Prod.norm_def, norm_one, norm_zero, zero_le_one,
      sup_of_le_left, mul_one] at h4
    linarith
  -- the dilation
  have hα : ‖(σ : ℂ)‖ = σ := by rw [norm_real, Real.norm_of_nonneg hσ0.le]
  have hσ' : (σ : ℂ) ≠ 0 := ofReal_ne_zero.2 hσ0.ne'
  obtain ⟨L, hL⟩ := exists_dilation hσ' hσ'
  have hLσ : MapsTo (fun p => 0 + L p) (ball 0 1) (ball 0 σ) := fun p hp => by
    rw [mem_ball_zero_iff] at hp ⊢
    simpa only [zero_add, norm_dilation hL hα hα] using mul_lt_of_lt_one_right hσ0 hp
  set W := MovingPath.fieldCoordinate he u (fun _ _ => 1) z Φ fun _ => orbitSpinor 1
  set A := lineConnection he u (fun t => (z t).1) Φ fun _ => orbitSpinor 1
  have hw : EqOn (fun p : ℂ × ℂ => tubeSection he u T ν z (c + σ * p.1, x + σ * p.2))
      (fun p => W (0 + L p)) (ball 0 1) := fun p hp => by
    have h4 := MovingPath.fieldCoordinate_eq (l := fun _ _ => 1) (v := fun _ _ => ![1, 0, 0])
      (z := z) (Φ := Φ) (q := fun _ => orbitSpinor 1) hn (hv1 (Φ p).2) (hq _ (hLσ hp)).2
    have h5 : Φ (0 + L p) = T.flatBox ν (c + σ * p.1, x + σ * p.2) := by
      simp only [Φ, zero_add, hL]
    refine Eq.trans ?_ h4.symm
    rw [h5, Real.sqrt_one, ofReal_one, div_one]
    rfl
  have g6 := integral_norm_windingForm_dilation hσ hL hα hα isOpen_ball hLσ hr0 g1 isBounded_ball
    measurableSet_ball
  have g7 := (le_div_iff₀' (by positivity)).2 (g6.trans (g5.trans (le_abs_self K₂)))
  refine ⟨fun p => (A (0 + L p)).comp L.toContinuousLinearMap,
    ((isVortexSection_dilation hK hσ hL hα hα (fun _ _ => rfl) isOpen_ball hLσ g1).of_le
      (by positivity) (by linarith)).congr (by positivity) isOpen_ball hw fun _ _ => rfl,
    (hasSmallTorsion_dilation hK hσ hL hα hα (fun _ _ => rfl) isOpen_ball hLσ (by linarith) hr0 g1
      g2).congr isOpen_ball hw fun _ _ => rfl,
    (hasVortexTrace_dilation hK hσ hL hα hα isOpen_ball hLσ (fun _ _ => rfl) (by linarith) hr0
      g1.contDiffOn_form g3).congr isOpen_ball hw fun _ _ => rfl, ?_⟩
  refine (setIntegral_congr_fun measurableSet_ball fun p hp => ?_).trans_le (g7.trans (by linarith))
  exact congrArg norm (windingForm_congr (hw.eventuallyEq_of_mem (isOpen_ball.mem_nhds hp)) .rfl)

end SeibergWitten.VortexPosition
