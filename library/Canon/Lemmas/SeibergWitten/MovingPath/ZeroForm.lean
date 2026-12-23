/-
The two-form of the zeros of a path of spinors is smooth and closed.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.BoxStokes
import Canon.Lemmas.SeibergWitten.MovingPath.FieldCoordinate
import Canon.Lemmas.SeibergWitten.MovingPath.FieldLength
import Canon.Lemmas.SeibergWitten.MovingPath.StaticField
import Canon.Lemmas.SeibergWitten.MovingPath.UnitSection
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The two-form of the zeros

Off the zeros of the field the two-form of the zeros of a path of spinors is smooth and closed, and
it vanishes where the spinor is long.

## Main results

* `SeibergWitten.MovingPath.IsZeroForm.exists_isBox`: coordinates in which the form is smooth and
  closed.
* `SeibergWitten.MovingPath.IsZeroForm.eq_zero`
* `SeibergWitten.MovingPath.IsZeroForm.contMDiffAt`
* `SeibergWitten.MovingPath.IsZeroForm.integral_ofOneForm_wedge`: the form is closed.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {f : ℝ → Y → ℝ}
  {α : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {w : ℝ → Y → Fin 3 → ℝ}
  {z : ℝ → MonopoleFloer.Field Y} {τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
  (h : IsZeroForm he u w z τ) (hw : IsSmoothFunctionFamily w) (hz : MonopoleFloer.IsSmoothFamily z)

include hdir hn h hw hz

/-- Near each point off the zeros of the field there are coordinates in which the two-form of the
zeros is smooth and closed. -/
theorem IsZeroForm.exists_isBox [CompactSpace Y] [T2Space Y] {x : ℝ × Y} (h0 : w x.1 x.2 ≠ 0) :
    ∃ Φ, IsBox (fun _ => .id ℝ _) (ball 0 2) Φ (fun _ => .id ℝ _) ∧ Φ 0 = x ∧
      ContDiffOn ℝ ∞ (boxForm Φ τ) (ball 0 2) ∧
      (∀ p ∈ ball 0 2, _root_.extDeriv (boxForm Φ τ) p = 0) ∧
      (3 / 4 * √(w x.1 x.2 ⬝ᵥ w x.1 x.2) ≤ ‖alphaPart ((√(w x.1 x.2 ⬝ᵥ w x.1 x.2))⁻¹ • w x.1 x.2)
        (direction he u x.2) ((z x.1).2 x.2)‖ ^ 2 → boxForm Φ τ 0 = 0) := by
  let _ := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨t, y⟩ := x
  have hm : 0 < √(w t y ⬝ᵥ w t y) := Real.sqrt_pos.2
    ((Finset.sum_nonneg fun k _ => mul_self_nonneg (w t y k)).lt_of_ne'
      (dotProduct_self_eq_zero.not.2 h0))
  obtain ⟨D, hD⟩ := exists_isFieldAt he (half_pos hm) (derivSize e 3 w t y)
  obtain ⟨l, v, hlv, hl⟩ := hD w hw
  obtain ⟨-, hF⟩ := hl t y (half_le_self hm.le)
  replace hF := hF le_rfl
  have hls := hF.smooth_length
  have hvs := hF.smooth_direction
  have hW : ∀ᶠ p in 𝓝 (t, y), √(w t y ⬝ᵥ w t y) / 2 < √(w p.1 p.2 ⬝ᵥ w p.1 p.2) ∧
      ‖imQ (v p.1 p.2) - imQ (v t y)‖ + ‖imQ (direction he u p.2) - imQ (direction he u y)‖ < 1 ∧
        v p.1 p.2 ⬝ᵥ v p.1 p.2 = 1 := by
    have c1 : Continuous fun p : ℝ × Y => √(w p.1 p.2 ⬝ᵥ w p.1 p.2) :=
      (hw.continuous.dotProduct hw.continuous).sqrt
    have c2 : Continuous fun p : ℝ × Y => ‖imQ (v p.1 p.2) - imQ (v t y)‖ +
        ‖imQ (direction he u p.2) - imQ (direction he u y)‖ :=
      ((imQCLM.continuous.comp hvs.continuous).sub continuous_const).norm.add
        (((imQCLM.continuous.comp hdir.continuous).comp continuous_snd).sub continuous_const).norm
    exact (c1.continuousAt.eventually (lt_mem_nhds (half_lt_self hm))).and
      ((c2.continuousAt.eventually (gt_mem_nhds (by simp))).and hF.eventually_dotProduct_self)
  obtain ⟨K, Φ, J, hΦ, hΦW, hΦ0, -⟩ := exists_isFieldChart_const he hdir hn (t, y) hW
  have hp : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
  obtain ⟨q, hq, hq1⟩ := exists_unit_section hdir hn hvs hΦ.contMDiffOn
    (fun p hp => (hΦW hp).2.2) hp fun p hp => by rw [hΦ0]; exact (hΦW hp).2.1.le
  have hlp (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) : l (Φ p).1 (Φ p).2 =
      √(w (Φ p).1 (Φ p).2 ⬝ᵥ w (Φ p).1 (Φ p).2) := (hl _ _ (hΦW hp).1.le).1
  have h3 := h Φ q (ball 0 2) isOpen_ball hΦ.contMDiffOn hq fun p hp => by
    refine ⟨fun h4 => ?_, (hq1 p hp).1, ?_⟩
    · have h5 := hlp p hp
      rw [h4, dotProduct_zero, Real.sqrt_zero] at h5
      exact (hlv _ _).1.ne' h5
    · rw [← hlp p hp, ← (hlv _ _).2, ← (hq1 p hp).2, ← smul_mul_assoc]
      exact congrArg (· * q p) (map_smul imQCLM _ _)
  have h4 (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) : boxForm Φ τ p =
      windingForm (fieldCoordinate he u l z Φ q) (lineConnection he u (fun t => (z t).1) Φ q) p :=
    (h3 p hp).trans (windingForm_congr (eventually_of_mem (isOpen_ball.mem_nhds hp) fun p hp => by
      simp only [fieldCoordinate, hlp p hp]) .rfl)
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  have h5 := contDiffOn_fieldCoordinate hdir hΦ.contMDiffOn hq hls (fun p _ => (hlv _ _).1) hz
  have h6 := contDiffOn_lineConnection hdir isOpen_ball hΦ.contMDiffOn hq ha
  refine ⟨Φ, hΦ.isBox, hΦ0, (contDiffOn_windingForm isOpen_ball h5 h6).congr h4, fun p hp => ?_,
    fun h7 => ?_⟩
  · exact (Filter.EventuallyEq.extDeriv_eq (eventually_of_mem (isOpen_ball.mem_nhds hp) h4)).trans
      (extDeriv_windingForm isOpen_ball h5 h6 hp)
  · refine (h4 0 hp).trans (windingForm_eq_zero isOpen_ball h5 h6 hp ?_)
    rw [norm_fieldCoordinate hn (hΦW hp).2.2 (hq1 0 hp).1 (hq1 0 hp).2, div_pow,
      Real.sq_sqrt (hlv _ _).1.le, le_div_iff₀ (hlv _ _).1, hΦ0]
    rw [← hΦ0, ← hlp 0 hp, hΦ0, ← (hlv t y).2, inv_smul_smul₀ (hlv t y).1.ne'] at h7
    exact h7

/-- The two-form of the zeros vanishes where the spinor is long. -/
theorem IsZeroForm.eq_zero [CompactSpace Y] [T2Space Y] {t : ℝ} {y : Y} (h0 : w t y ≠ 0)
    (h1 : 3 / 4 * √(w t y ⬝ᵥ w t y) ≤ ‖alphaPart ((√(w t y ⬝ᵥ w t y))⁻¹ • w t y)
      (direction he u y) ((z t).2 y)‖ ^ 2) : τ (t, y) = 0 := by
  obtain ⟨Φ, hΦ, hΦ0, -, -, h2⟩ := h.exists_isBox hdir hn hw hz (x := (t, y)) h0
  have h3 : Function.Surjective (boxDeriv Φ 0) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (boxDeriv Φ 0).toLinearMap)
      (by simp)).1 (hΦ.injective_boxDeriv 0 (mem_ball_self two_pos))
  rw [← hΦ0]
  refine ContinuousAlternatingMap.ext fun m => ?_
  choose x hx using fun i => h3 (m i)
  rw [← funext hx]
  exact congrArg (fun τ : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ => τ x) (h2 h1)

/-- The two-form of the zeros is smooth off the zeros of the field. -/
theorem IsZeroForm.contMDiffAt [CompactSpace Y] [T2Space Y] {t : ℝ} {y : Y} (h0 : w t y ≠ 0) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) ∞ (fun p : ℝ × Y =>
      ((PathForm.ofForm e τ).1 p.1 p.2, (PathForm.ofForm e τ).2 p.1 p.2)) (t, y) := by
  obtain ⟨Φ, hΦ, hΦ0, hτ, -⟩ := h.exists_isBox hdir hn hw hz (x := (t, y)) h0
  have hW : IsOpen (ball (0 : ℂ × ℂ) 2) := isOpen_ball
  have h1 (i : Fin 4) : ContDiffOn ℝ ∞ (fun p => boxForms he Φ p i) (ball 0 2) :=
    Fin.cases (contDiffOn_boxComponent he hW hΦ.contMDiffOn none)
      (fun k => contDiffOn_boxComponent he hW hΦ.contMDiffOn (some k)) i
  have h2 : ContDiffOn ℝ ∞ (fun p => (boxMatrix he Φ p).det) (ball 0 2) := by
    simp only [Matrix.det_apply]
    exact ContDiffOn.sum fun σ _ => (contDiffOn_prod fun i _ =>
      (h1 _).clm_apply contDiffOn_const).const_smul _
  -- the products with constant two-forms
  have h3 (η ζ : Fin 3 → ℝ) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y =>
      PathForm.wedge (fun _ _ => η, fun _ _ => ζ) (.ofForm e τ) p.1 p.2) (t, y) := by
    obtain ⟨θ, hθ⟩ : ∃ θ : PathForm Y, θ = (fun _ _ => η, fun _ _ => ζ) := ⟨_, rfl⟩
    have c1 (i : Fin 4) (u : ℂ × ℂ) : ContDiffOn ℝ ∞ (fun p => boxForms he Φ p i u) (ball 0 2) :=
      (h1 i).clm_apply contDiffOn_const
    have c2 (u v : ℂ × ℂ) : ContDiffOn ℝ ∞ (fun p => boxForm Φ τ p ![u, v]) (ball 0 2) :=
      (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![u, v]).contDiff.comp_contDiffOn hτ
    have c3 (u v : ℂ × ℂ) : ContDiffOn ℝ ∞
        (fun p => θ.apply he (Φ p) (boxDeriv Φ p u) (boxDeriv Φ p v)) (ball 0 2) := by
      have h4 (p : ℂ × ℂ) : θ.apply he (Φ p) (boxDeriv Φ p u) (boxDeriv Φ p v) =
          boxForms he Φ p 0 u * (η ⬝ᵥ fun k => boxForms he Φ p (Fin.succ k) v) -
            boxForms he Φ p 0 v * (η ⬝ᵥ fun k => boxForms he Φ p (Fin.succ k) u) +
              ζ ⬝ᵥ ((fun k => boxForms he Φ p (Fin.succ k) u) ⨯₃
                fun k => boxForms he Φ p (Fin.succ k) v) := hθ ▸ rfl
      simp only [h4, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      fun_prop
    have c4 : ContDiffOn ℝ ∞ (fun p => wedgePairing
        (fun u v => θ.apply he (Φ p) (boxDeriv Φ p u) (boxDeriv Φ p v))
        (fun u v => boxForm Φ τ p ![u, v]) / (boxMatrix he Φ p).det) (ball 0 2) := by
      refine ContDiffOn.div ?_ h2 fun p hp =>
        (isUnit_det_boxMatrix he (hΦ.injective_boxDeriv p hp)).ne_zero
      unfold wedgePairing
      fun_prop
    have c5 := hΦ.contMDiffAt_invFunOn hW ⟨0, mem_ball_self two_pos, hΦ0⟩
    have c6 : Function.invFunOn Φ (ball 0 2) (t, y) = 0 :=
      hΦ0 ▸ hΦ.injOn.leftInvOn_invFunOn (mem_ball_self two_pos)
    have c7 := (c4.contDiffAt (hW.mem_nhds (mem_ball_self two_pos))).contMDiffAt
    rw [← c6] at c7
    refine (ContMDiffAt.comp (t, y) c7 c5).congr_of_eventuallyEq ?_
    filter_upwards [(hΦ.isOpen_image hW hW subset_rfl).mem_nhds ⟨0, mem_ball_self two_pos, hΦ0⟩]
    rintro _ ⟨p, hp, rfl⟩
    rw [Function.comp_apply, hΦ.injOn.leftInvOn_invFunOn hp, ← hθ, eq_div_iff
      (isUnit_det_boxMatrix he (hΦ.injective_boxDeriv p hp)).ne_zero, mul_comm,
      ← PathForm.wedgePairing_apply]
    simp only [PathForm.apply_ofForm, boxForm, comp_apply_pair]
  refine ContMDiffAt.prodMk_space (contMDiffAt_pi_space.2 fun k => ?_)
    (contMDiffAt_pi_space.2 fun k => ?_)
  · refine (h3 0 (Pi.single k 1)).congr_of_eventuallyEq (.of_forall fun p => ?_)
    simp [PathForm.wedge]
  · refine (h3 (Pi.single k 1) 0).congr_of_eventuallyEq (.of_forall fun p => ?_)
    simp [PathForm.wedge]

/-- **The two-form of the zeros is closed.** -/
theorem IsZeroForm.integral_ofOneForm_wedge [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] (hf : IsSmoothFunctionFamily f)
    (hα : IsSmoothFunctionFamily fun t => formField e (α t))
    (h0 : ∃ R, ∀ t, R ≤ |t| → f t = 0 ∧ α t = 0)
    (h1 : ∃ c > 0, ∀ t y, w t y ⬝ᵥ w t y < c → f t y = 0 ∧ α t y = 0) :
    ∫ p : ℝ × Y, (PathForm.ofOneForm e f α).wedge (.ofForm e τ) p.1 p.2
      ∂(volume.prod (frameVolume e)) = 0 := by
  obtain ⟨R, hR⟩ := h0
  obtain ⟨c, hc, h1⟩ := h1
  obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × Y), K = {p | |p.1| ≤ R ∧ c ≤ w p.1 p.2 ⬝ᵥ w p.1 p.2} := ⟨_, rfl⟩
  have hKc : IsCompact K := hK ▸ (isCompact_Icc.prod isCompact_univ).of_isClosed_subset
    ((isClosed_le continuous_fst.abs continuous_const).inter (isClosed_le continuous_const
      (hw.continuous.dotProduct hw.continuous))) fun p hp => ⟨abs_le.1 hp.1, trivial⟩
  have hK0 (p : ℝ × Y) (hp : p ∈ K) : w p.1 p.2 ≠ 0 := fun h2 => by
    rw [hK] at hp
    have h3 := hp.2
    rw [h2, dotProduct_zero] at h3
    exact hc.not_ge h3
  choose! Φ hΦ hΦ0 hτ hd _ using fun p (hp : p ∈ K) => h.exists_isBox hdir hn hw hz (hK0 p hp)
  have h12 : ball (0 : ℂ × ℂ) 1 ⊆ ball 0 2 := ball_subset_ball one_le_two
  have hU (p : ℝ × Y) (hp : p ∈ K) : IsOpen (Φ p '' ball 0 1) :=
    (hΦ p hp).isOpen_image isOpen_ball isOpen_ball h12
  obtain ⟨S, hSK, hS⟩ := hKc.elim_nhds_subcover (fun p => Φ p '' ball 0 1) fun p hp =>
    (hU p hp).mem_nhds ⟨0, mem_ball_self one_pos, hΦ0 p hp⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ).prod (𝓡 3)) hKc.isClosed
    (fun p : S => Φ p '' ball 0 1) (fun p => hU p (hSK p p.2)) (hS.trans
      (iUnion₂_subset fun p hp => subset_iUnion (fun p : S => Φ p '' ball 0 1) ⟨p, hp⟩))
  have h2 (i : S) : IsSmoothFunctionFamily fun t y => ρ i (t, y) := (ρ i).contMDiff
  have h3 (i : S) := integral_wedge_of_isBox he isOpen_ball (convex_ball _ _).isPreconnected
    (hΦ i (hSK i i.2)) ((hτ i (hSK i i.2)).of_le (by norm_cast)) (hd i (hSK i i.2)) hf hα (h2 i)
    (isCompact_closedBall 0 1) (closedBall_subset_ball one_lt_two) fun p hp =>
      image_eq_zero_of_notMem_tsupport fun h4 => hp (image_mono ball_subset_closedBall (hρ i h4))
  have h4 (T : Finset S) : IsSmoothFunctionFamily (fun t y => ∑ i ∈ T, ρ i (t, y)) ∧
      Integrable (fun p : ℝ × Y => (PathForm.ofOneForm e (fun t y => (∑ i ∈ T, ρ i (t, y)) * f t y)
        fun t y => (∑ i ∈ T, ρ i (t, y)) • α t y).wedge (.ofForm e τ) p.1 p.2)
          (volume.prod (frameVolume e)) ∧
      ∫ p : ℝ × Y, (PathForm.ofOneForm e (fun t y => (∑ i ∈ T, ρ i (t, y)) * f t y)
        fun t y => (∑ i ∈ T, ρ i (t, y)) • α t y).wedge (.ofForm e τ) p.1 p.2
          ∂(volume.prod (frameVolume e)) = 0 := by
    classical
    induction T using Finset.induction_on with
    | empty =>
      have e1 : PathForm.ofOneForm e (fun _ _ => 0) (fun _ _ => 0) = 0 := by
        have e0 : IsSmoothFunctionFamily fun (_ : ℝ) => formField e fun _ => 0 :=
          (contMDiff_const : ContMDiff _ _ ∞ fun _ : ℝ × Y => (0 : Fin 3 → ℝ))
        have e2 (t : ℝ) (y : Y) := ofOneForm_apply_eq_zero he (f := fun _ _ => 0)
          (α := fun _ _ => 0) (t := t) (y := y) e0 (.of_forall fun _ => ⟨rfl, rfl⟩)
        exact Prod.ext (funext₂ fun t y => (e2 t y).1) (funext₂ fun t y => (e2 t y).2)
      have e2 (p : ℝ × Y) : (0 : PathForm Y).wedge (.ofForm e τ) p.1 p.2 = 0 := by
        simp [PathForm.wedge]
      simp only [Finset.sum_empty, zero_mul, zero_smul, e1, e2]
      exact ⟨contMDiff_const, integrable_zero _ _ _, integral_zero _ _⟩
    | insert i T hi ih =>
      obtain ⟨c1, c2, c3⟩ := ih
      obtain ⟨b2, b3⟩ := h3 i
      have e1 : PathForm.ofOneForm e (fun t y => (∑ j ∈ insert i T, ρ j (t, y)) * f t y)
          (fun t y => (∑ j ∈ insert i T, ρ j (t, y)) • α t y) =
          PathForm.ofOneForm e (fun t y => ρ i (t, y) * f t y) (fun t y => ρ i (t, y) • α t y) +
            PathForm.ofOneForm e (fun t y => (∑ j ∈ T, ρ j (t, y)) * f t y)
              fun t y => (∑ j ∈ T, ρ j (t, y)) • α t y := by
        simp only [Finset.sum_insert hi, add_mul, add_smul]
        exact ofOneForm_add he ((h2 i).mul hf) (c1.mul hf) ((h2 i).smul hα) (c1.smul hα)
      have e2 (θ θ' : PathForm Y) (t : ℝ) (y : Y) : (θ + θ').wedge (.ofForm e τ) t y =
          θ.wedge (.ofForm e τ) t y + θ'.wedge (.ofForm e τ) t y := by
        simp only [PathForm.wedge, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_dotProduct]
        exact add_add_add_comm _ _ _ _
      simp only [e1, e2]
      refine ⟨?_, b2.add c2, (integral_add b2 c2).trans (by rw [b3, c3, add_zero])⟩
      simp only [Finset.sum_insert hi]
      exact (h2 i).add c1
  have h5 : (fun t y => (∑ i, ρ i (t, y)) * f t y) = f ∧
      (fun t y => (∑ i, ρ i (t, y)) • α t y) = α := by
    have e1 (t : ℝ) (y : Y) : ∑ i, ρ i (t, y) = 1 ∨ f t y = 0 ∧ α t y = 0 := by
      by_cases h5 : (t, y) ∈ K
      · exact .inl ((finsum_eq_sum_of_fintype _).symm.trans (ρ.sum_eq_one h5))
      · rw [hK] at h5
        by_cases h6 : |t| ≤ R
        · exact .inr (h1 t y (not_le.1 fun h7 => h5 ⟨h6, h7⟩))
        · obtain ⟨h7, h8⟩ := hR t (not_le.1 h6).le
          exact .inr ⟨by rw [h7]; rfl, by rw [h8]; rfl⟩
    constructor <;> funext t y <;> rcases e1 t y with e1 | ⟨e1, e2⟩
    · rw [e1, one_mul]
    · rw [e1, mul_zero]
    · rw [e1, one_smul]
    · rw [e2, smul_zero]
  have h6 := (h4 Finset.univ).2.2
  rwa [h5.1, h5.2] at h6

end SeibergWitten.MovingPath
