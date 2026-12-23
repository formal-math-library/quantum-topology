/-
Canonical neighbourhoods near controlled balls of the solutions on one horizon.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BallBack
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.RelativeNeighbourhoods.Main
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.RelativeNoncollapsing
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.SolutionBase

/-!
# Canonical neighbourhoods near controlled balls

Let a ball of radius `r` be controlled for the time `r²` and have volume at least `w r³`.  If `r`
is large against the scale of surgery, with a bound that may depend on the horizon and on the
threshold, then near the trajectory of its centre the points with `R` at least a multiple of `r⁻²`
have canonical neighbourhoods, with constants of `w` and the distance alone.

* `Riemannian.Surgery.History.exists_forallBack_scal_le_near`: the curvature near the centre.
* `Geometrisation.exists_noncollapsed_horizon`: non-collapsing on the solutions on one horizon.
* `Geometrisation.exists_canonicalBack`: the neighbourhoods.

Route: `Riemannian.Surgery.exists_forallBack_isCanonicalAt` at the centre, which is controlled at
a fixed part of the radius by comparison of slices with the last stage.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open Riemannian Riemannian.Surgery

noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace Riemannian.Surgery.History

/-- **The curvature near the centre.** Where `R ≤ r⁻²` along the trajectories of a ball of radius
`r` for the time `r²`, it is so on balls of a fixed part of the radius about the trajectory of the
centre for three quarters of that time. -/
theorem exists_forallBack_scal_le_near : ∃ c ∈ Ioc (0 : ℝ) (1 / 2), ∀ {P : SurgeryParams}
    {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → ∀ (x : S.space.carrier) (r : ℝ), 0 < r →
      r ^ 2 ≤ S.finish →
      (∀ z ∈ Riemannian.ball (S.metric S.finish) x r,
        H.ScalLEBack (S.finish - r ^ 2) (fun _ => (r ^ 2)⁻¹) z) →
      H.ForallBack (fun B t y => ∀ z ∈ Riemannian.ball (B.metric t) y (c * r),
        Global.scal (B.metric t) z ≤ (r ^ 2)⁻¹) (S.finish - 3 * r ^ 2 / 4) x := by
  set l := 36 + 6 * Real.exp 4 with hl
  have hl0 : 0 < l := by positivity
  set c := Real.exp (-(12 * l)) with hc_def
  have hc : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine ⟨c / 2, ⟨half_pos hc, by linarith⟩, fun {P S H} hH x r hr hrS hback => ?_⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  refine forallBack_of_forall_isSlice hH (U := Riemannian.ball (S.metric S.finish) x r)
    (fun z hz => ((hback z hz).mono_time (by linarith)).isUnscathed)
    (Riemannian.mem_ball_self _ x hr) fun A Φ t hA ht _ _ w hw => ?_
  have hU : IsOpen (Riemannian.ball (S.metric S.finish) x r) := isOpen_ball _ _ _
  have ht0 : r ^ 2 / 4 ≤ t := by linarith [ht.1]
  have hQ : 1 ≤ 4 / r ^ 2 * (1 + t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr2]
    linarith
  have hB : ∀ z ∈ Riemannian.ball (S.metric S.finish) x r,
      H.ScalLEBack t (fun _ => 2 * (4 / r ^ 2)) z := fun z hz =>
    ((hback z hz).mono_time (by linarith [ht.1])).mono fun _ _ => by
      rw [inv_eq_one_div, mul_div_assoc']
      exact div_le_div_of_nonneg_right (by norm_num) hr2.le
  have hexp : Real.exp (6 * (l * (4 / r ^ 2)) * (S.finish - t)) ≤ c⁻¹ ^ 2 := by
    rw [hc_def, ← Real.exp_neg, neg_neg, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left
      (show S.finish - t ≤ r ^ 2 by linarith [ht.1]) (by positivity)).trans_eq ?_)
    push_cast
    field_simp
    ring
  have hcmp : ∀ z ∈ Riemannian.ball (S.metric S.finish) x r, ∀ v,
      c ^ 2 * (S.metric S.finish).inner z v v ≤ Global.comapForm (A.metric t) Φ z v v ∧
        Global.comapForm (A.metric t) Φ z v v ≤ c⁻¹ ^ 2 * (S.metric S.finish).inner z v v := by
    intro z hz v
    obtain ⟨h1, h2⟩ :=
      hA.comapForm_le hH hU (le_trans (by positivity) ht0) ht.2 hQ hB hz v
    have hpos : 0 ≤ (S.metric S.finish).inner z v v := by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact ((S.metric S.finish).pos z v hv).le
    have hpos' : 0 ≤ Global.comapForm (A.metric t) Φ z v v :=
      nonneg_of_mul_nonneg_right (hpos.trans h2) (Real.exp_pos _)
    refine ⟨?_, h1.trans (mul_le_mul_of_nonneg_right hexp hpos)⟩
    have h3 := h2.trans (mul_le_mul_of_nonneg_right hexp hpos')
    rwa [inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hc 2), mul_comm] at h3
  obtain ⟨hpre, -⟩ := exists_preimage_and_mem_ball hA.contMDiffOn hU hA.subset_source hc hcmp
    (half_pos hr) (ball_subset_ball (by linarith))
  obtain ⟨z, hz, rfl⟩ := hpre w (by rwa [show c * (r / 2) = c / 2 * r by ring])
  exact hA.scal_le hH hU (le_trans (by positivity) ht0) ⟨le_rfl, ht.2⟩
    (fun z hz => (hback z hz).mono_time (by linarith [ht.1])) (ball_subset_ball (by linarith) hz)

end Riemannian.Surgery.History

namespace Geometrisation

/-- **No local collapsing on the solutions on one horizon.** Near the trajectory of the centre of a
controlled ball of radius `r`, `2 r² ≤ t`, balls are not collapsed, with constants of the volume
ratio, the distance and the horns alone, if `r` is large against the scale of surgery. -/
theorem exists_noncollapsed_horizon (ε C₀ : ℝ) {w : ℝ} (hw : 0 < w) (A : ℝ) :
    ∃ κ > (0 : ℝ), ∀ D : HorizonData, ∃ δ₀ > 0, ∀ E, ∃ θ > 0,
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        H.IsBubblingOff P → IsHorizonSolution ε C₀ D E P S H →
      ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier]
        (x : S.space.carrier) (r : ℝ), 0 < r → P.h < θ * r → 2 * r ^ 2 ≤ S.finish →
        (∀ z ∈ Riemannian.ball (S.metric S.finish) x r,
          H.ScalLEBack (S.finish - r ^ 2) (fun _ => (r ^ 2)⁻¹) z) →
        w * r ^ 3 ≤ (Riemannian.volumeMeasure (S.metric S.finish)).real
          (Riemannian.ball (S.metric S.finish) x r) →
        H.ForallBack (fun B u y => ∀ z ∈ Riemannian.ball (B.metric u) y (A * r),
          ∀ s, 0 < s → s ≤ r → B.IsNoncollapsedAt κ u z s) (S.finish - r ^ 2 / 2) x := by
  obtain ⟨δ₀, hδ₀, h⟩ := History.exists_noncollapsed_near.{u}
  obtain ⟨κ, hκ, h⟩ := h hw A C₀
  refine ⟨κ, hκ, fun D => ⟨δ₀, hδ₀, fun E => ?_⟩⟩
  obtain ⟨θ, hθ, h⟩ := h √(D.T / 2) D.μ D.Λ D.ρ D.R₀ E D.one_le_ρ D.pow_ρ_le D.R₀_nonneg
  refine ⟨θ, hθ, fun P S H hδ hδle hh hH hsol _ _ x r hr hhr hrS hback hvol => ?_⟩
  have hT : 2 * √(D.T / 2) ^ 2 = D.T := by
    rw [Real.sq_sqrt (by linarith [D.T_pos]), mul_div_cancel₀ _ two_ne_zero]
  have hfin : S.finish ≤ D.T := hH.isValid.finish_le.trans hsol.T_le
  have : IsFiniteMeasure (Riemannian.volumeMeasure (S.metric S.finish)) :=
    isFiniteMeasure_volumeMeasure _
  exact h hh hδ hδle hsol.exp_le hsol.threshold_le (by rw [hT]; exact hsol.horn) hH
    (hsol.canonical S.finish) S.start_lt_finish (by rw [hT]; exact hsol.entropy) r
    ⟨hr, Real.le_sqrt_of_sq_le (by linarith)⟩ hhr.le (by linarith [sq_nonneg r]) x hback
    ((ENNReal.ofReal_le_ofReal hvol).trans (ofReal_measureReal (measure_ne_top _ _)).le)

/-- **Canonical neighbourhoods near controlled balls.** If the points of blow-up sequences have
canonical neighbourhoods (`hcore`), then near the trajectory of the centre of a controlled ball
large curvature has them, with constants of the volume ratio and the distance alone, for surgeries
fine against the radius. -/
theorem exists_canonicalBack
    (hcore : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∃ C' > (0 : ℝ), ∀ C > C',
      ∀ Q : BlowUpSequence.{u} ε C κ, ∀ᶠ k in atTop,
        IsCanonicalAt ((Q.S k).metric (Q.S k).finish) (ε / 2) C' (Q.x k)) :
    ∃ ε₀ > 0, ∀ ε C₀ : ℝ, 0 < ε → ε ≤ ε₀ → ∀ w A : ℝ, 0 < w → 0 < A →
      ∃ C K₁ τ₀ rbar : ℝ, 1 ≤ C ∧ 1 ≤ K₁ ∧ 0 < τ₀ ∧ 0 < rbar ∧
        ∀ D : HorizonData, ∃ δ₀ > 0, ∀ E, ∃ h₀ > 0, ∃ θ > 0,
        ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
          P.h ≤ h₀ → H.IsBubblingOff P → IsHorizonSolution ε C₀ D E P S H →
        ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier]
          (x : S.space.carrier) (r : ℝ), 0 < r → P.h < θ * r → r ≤ rbar * √S.finish →
          (∀ z ∈ Riemannian.ball (S.metric S.finish) x r,
            H.ScalLEBack (S.finish - r ^ 2) (fun _ => (r ^ 2)⁻¹) z) →
          w * r ^ 3 ≤ (Riemannian.volumeMeasure (S.metric S.finish)).real
            (Riemannian.ball (S.metric S.finish) x r) →
          H.ForallBack (fun S' v z => S'.start < v →
            ∀ y ∈ Riemannian.ball (S'.metric v) z (A * r),
              K₁ / r ^ 2 ≤ Global.scal (S'.metric v) y → IsCanonicalAt (S'.metric v) ε C y)
            (S.finish - τ₀ * r ^ 2) x := by
  obtain ⟨δa, hδa, ca, hca, havoid⟩ := exists_avoidsCaps_of_scal_lt.{u}
  obtain ⟨cb, hcb, hnear⟩ := History.exists_forallBack_scal_le_near.{u}
  obtain ⟨ε₁, hε₁, hcan⟩ := exists_forallBack_isCanonicalAt hcore
    (ι := HorizonData × ℝ × ℝ) (ι' := ℝ)
    (Good := fun i E P S H => IsHorizonSolution.{u} i.2.1 i.2.2 i.1 E P S H)
    (fun i E P => isTruncationStable_isHorizonSolution i.2.1 i.2.2 i.1 E P)
    (fun i => ⟨i.1.C, i.1.r, i.1.r_pos,
      fun _ _ S _ h => ⟨h.C_nonneg, h.C_le, h.le_r, h.canonical S.finish⟩⟩)
    (fun _ E => ⟨E, fun _ _ _ h => ⟨h.exp_le, h.threshold_le⟩⟩)
  refine ⟨ε₁, hε₁, fun ε C₀ hε hεε w A hw hA => ?_⟩
  obtain ⟨κ, hκ, hnc⟩ := exists_noncollapsed_horizon.{u} ε C₀ hw (A + 1)
  obtain ⟨C₁, hC₁, hcan⟩ := hcan ε ⟨hε, hεε⟩ κ hκ
  -- the radius `cb r` serves the distance `A r`
  set A' := (A + 1) / cb - 1 with hA'
  have hAc : A < (A + 1) / cb := (lt_add_one A).trans_le
    (le_div_self (by positivity) hcb.1 (hcb.2.trans (by norm_num)))
  have hA'0 : 0 < A' := by
    have : A + 1 ≤ (A + 1) / cb := le_div_self (by positivity) hcb.1 (hcb.2.trans (by norm_num))
    linarith
  have hA'r : ∀ r : ℝ, (A' + 1) * (cb * r) = (A + 1) * r := fun r => by
    rw [hA', sub_add_cancel, ← mul_assoc, div_mul_cancel₀ _ hcb.1.ne']
  have hAA : ∀ r : ℝ, 0 ≤ r → A * r ≤ A' * (cb * r) := fun r hr => by
    nlinarith [hA'r r, mul_le_of_le_one_left hr (hcb.2.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))]
  obtain ⟨K, hK, hcan⟩ := hcan A' hA'0
  refine ⟨max C₁ 1, max (K / cb ^ 2) 1, cb ^ 2 / 2, 1 / 2, le_max_right _ _, le_max_right _ _,
    by have := hcb.1; positivity, half_pos one_pos, fun D => ?_⟩
  obtain ⟨δn, hδn, hnc⟩ := hnc D
  obtain ⟨δc, hδc, hcan⟩ := hcan (D, ε, C₀)
  refine ⟨min δn (min δa δc), lt_min hδn (lt_min hδa hδc), fun E => ?_⟩
  obtain ⟨θn, hθn, hnc⟩ := hnc E
  obtain ⟨θc, hθc, hc₀, hhc₀, hcan⟩ := hcan E
  refine ⟨hc₀, hhc₀, min θn (min √ca (cb * θc)), lt_min hθn (lt_min (Real.sqrt_pos.2 hca)
    (mul_pos hcb.1 hθc)), fun P S H hδ hδle hh hhle hH hsol _ _ x r hr hhr hrt hback hvol => ?_⟩
  simp only [le_min_iff] at hδle
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hrS2 : 2 * r ^ 2 ≤ S.finish := by
    have h : 2 * r ≤ √S.finish := by linarith
    have := (Real.le_sqrt (by linarith) (Real.sqrt_pos.1 (by linarith)).le).1 h
    linarith [mul_pow (2 : ℝ) r 2]
  have hrS : r ^ 2 ≤ S.finish := by linarith
  have hθ : ∀ θ, min θn (min √ca (cb * θc)) ≤ θ → P.h < θ * r := fun θ h =>
    hhr.trans_le (mul_le_mul_of_nonneg_right h hr.le)
  have hlow : (r ^ 2)⁻¹ < ca * (P.h ^ 2)⁻¹ := by
    have h1 := pow_lt_pow_left₀ (hθ _ ((min_le_right _ _).trans (min_le_left _ _))) hh.le
      two_ne_zero
    rw [mul_pow, Real.sq_sqrt hca.le] at h1
    rw [inv_eq_one_div, ← div_eq_mul_inv, div_lt_div_iff₀ hr2 (pow_pos hh 2), one_mul]
    exact h1
  have hr₀ : 0 < cb * r := mul_pos hcb.1 hr
  have hle : cb * r ≤ r := mul_le_of_le_one_left hr.le (hcb.2.trans (by norm_num))
  have hsq : (cb * r) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr₀.le hle 2
  have hnear' := hnear hH x r hr hrS hback
  have hcentre : H.ForallBack (IsControlledCentreAt P κ (cb * r) ((A' + 1) * (cb * r)))
      (S.finish - r ^ 2 / 2) x :=
    ((hnc P S H hδ hδle.1 hh hH hsol x r hr (hθ _ (min_le_left _ _)) hrS2 hback hvol).and
      (hnear'.mono_time (by linarith))).imp fun B t y h =>
      ⟨havoid hδ hδle.2.1 hh (lt_of_le_of_lt
          (h.2 y (Riemannian.mem_ball_self _ y hr₀)) hlow),
        fun z hz => (h.2 z hz).trans (inv_anti₀ (pow_pos hr₀ 2) hsq),
        fun z hz s hs hsr => h.1 z (by rwa [hA'r r] at hz) s hs (hsr.trans hle)⟩
  have hh' : P.h ≤ θc * (cb * r) := by
    rw [← mul_assoc, mul_comm θc]
    exact (hθ _ ((min_le_right _ _).trans (min_le_right _ _))).le
  have hsq2 : (cb * r) ^ 2 ≤ r ^ 2 / 2 := by
    have h := pow_le_pow_left₀ hr₀.le (mul_le_mul_of_nonneg_right hcb.2 hr.le) 2
    rw [mul_pow (1 / 2 : ℝ)] at h
    linarith
  refine ((hcan P S H hδ hδle.2.2 hh hhle hH hsol hr₀ hh' (hsq.trans hrS)
    (hcentre.mono_time (by linarith))).mono_time (by rw [mul_pow]; linarith)).imp
    fun B t y h hlt z hz hR => ?_
  have hc2 : 0 < cb ^ 2 := pow_pos hcb.1 2
  have hKz : K / (cb * r) ^ 2 ≤ Global.scal (B.metric t) z := by
    refine le_trans ?_ hR
    rw [mul_pow, ← div_div]
    exact div_le_div_of_nonneg_right (le_max_left _ _) hr2.le
  exact (h hlt z (ball_subset_ball (hAA r hr.le) hz) hKz).mono
    ((div_pos hK (pow_pos hr₀ 2)).trans_le hKz) le_rfl (le_max_left _ _)

end Geometrisation

end
