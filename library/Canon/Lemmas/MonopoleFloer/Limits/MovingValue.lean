/-
Values along monopole trajectories of perturbations near a one-form that moves.
-/
import Canon.Lemmas.MonopoleFloer.Levels.SlowGrowth
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Weighted
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Continuity
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LocalAverage

/-!
# Values for a moving one-form

A perturbation is near a one-form that moves.  Along its trajectories the value for the one-form
grows by little more than the part that comes from the motion: while the perturbation and the
one-form rest, the value for the perturbation decreases, and the two values are nearly equal where
the gradient is small.

## Main result

* `FurtherProofs.MonopoleKnot.exists_forall_perturbedValue_le`: values along trajectories.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten (contMDiff_direction isFiniteMeasure_frameVolume)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include he in
/-- Functions with a gradient are continuous along smooth families that converge. -/
private theorem tendsto_apply_of_tendsToField {f : MonopoleFloer.Field Y → ℝ}
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hf : IsGradientOf e f q)
    (hq : IsSmoothMap q) {l : Filter ℝ} [l.IsCountablyGenerated]
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (h : TendsToField e l z x) :
    Tendsto (fun t => f (z t)) l (𝓝 (f x)) := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y⟩⟩
  · exact tendsto_const_nhds.congr fun t =>
      congrArg f (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  let c : MonopoleFloer.Field Y := (0, fun _ => 1 - x.2 y)
  have hc : IsSmoothField c := ⟨contMDiff_const, contMDiff_const⟩
  have hs := isSmoothField_slice hz
  refine tendsto_of_seq_tendsto fun s hs' => ?_
  have h1 := tendsto_of_continuous_comp he (F := fun w => f (w - c)) (x := fun n => z (s n) + c)
    (x₀ := x + c) (fun w hw _ => continuous_iff_continuousAt.2 fun t =>
      (hf.hasDerivAt_comp he hq (z := fun t => w t - c) ⟨hw.1.sub (hc.1.comp contMDiff_snd),
        hw.2.sub (hc.2.comp contMDiff_snd)⟩ t).continuousAt)
    (fun n => ⟨(hs _).1.add hc.1, (hs _).2.add hc.2⟩) ⟨hx.1.add hc.1, hx.2.add hc.2⟩
    (fun h0 => by simpa [c] using congrFun h0 y) fun k => by
      simp only [add_sub_add_right_eq_sub]
      exact ((tendsToField_iff he hs hx).1 h k).comp hs'
  simp only [add_sub_cancel_right] at h1
  exact h1

omit [CompactSpace Y] [T2Space Y] in
/-- The value for a one-form. -/
private theorem perturbedValue_form (w : Y → Fin 3 → ℝ) (x : MonopoleFloer.Field Y) :
    perturbedValue he u (fun _ => (w, 0)) x = chernSimonsDirac he u x + fieldInner e (w, 0) x := by
  simp [perturbedValue]

include hu hu0

/-- The spinor is bounded by the gradient with a bounded one-form. -/
private theorem exists_sqrt_add_one_le (K : ℝ) : ∃ A ≥ 1, ∀ {w : Y → Fin 3 → ℝ},
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w → (∀ y k, |w y k| ≤ K) → ∀ {x : MonopoleFloer.Field Y},
      IsSmoothField x → fieldNorm e 0 ((w, 0) : MonopoleFloer.Field Y) ≤ A ∧
        √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1 ≤
          A * (1 + fieldNorm e 0 (gradient he u (fun _ => (w, 0)) x)) := by
  have := isFiniteMeasure_frameVolume he
  have hdir := contMDiff_direction he u hu hu0
  set S := (frameVolume e).real univ
  have hS : 0 ≤ S := measureReal_nonneg
  obtain ⟨C, hC, h⟩ := exists_sliceEnergy_le_of_linear he u hu hu0 (√(3 * K ^ 2 * S))
  refine ⟨2 * (C + S + 1) + √(3 * K ^ 2 * S), by linarith [Real.sqrt_nonneg (3 * K ^ 2 * S)],
    fun {w} hw hwK {x} hx => ?_⟩
  have hwN : fieldNorm e 0 ((w, 0) : MonopoleFloer.Field Y) ≤ √(3 * K ^ 2 * S) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [fieldNorm_zero_sq]
    refine (integral_mono_of_nonneg (g := fun _ => 3 * K ^ 2) (ae_of_all _ fun y => by positivity)
      (integrable_const _) (ae_of_all _ fun y => ?_)).trans_eq ?_
    · have h2 (i : Fin 3) : w y i ^ 2 ≤ K ^ 2 :=
        sq_le_sq' (by linarith [abs_le.1 (hwK y i)]) (abs_le.1 (hwK y i)).2
      simp only [Fin.sum_univ_three, Pi.zero_apply, norm_zero]
      linarith [h2 0, h2 1, h2 2]
    · rw [integral_const, smul_eq_mul, mul_comm]
  refine ⟨hwN.trans (by linarith), ?_⟩
  have h1 := h x (w, 0) hx ⟨hw, contMDiff_const⟩
    (hwN.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) (by simp)))
  have h2 := integral_norm_sq_le he hdir hx one_pos
  set N := ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e
  have hN : 0 ≤ N := integral_nonneg fun y => sq_nonneg _
  set G := fieldNorm e 0 (gradient he u (fun _ => (w, 0)) x)
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  set r := √(3 * K ^ 2 * S)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have h3 : N + 1 ≤ (C + S + 1) * (1 + G ^ 2) := by nlinarith [mul_nonneg hS (sq_nonneg G)]
  have h4 : √N + 1 ≤ 2 * (C + S + 1) * (1 + G) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h5 : (√N + 1) ^ 2 ≤ 2 * (N + 1) := by nlinarith [Real.sq_sqrt hN, sq_nonneg (√N - 1)]
    have h6 : 1 + G ^ 2 ≤ (1 + G) ^ 2 := by nlinarith
    have h7 : 2 * (C + S + 1) ≤ (2 * (C + S + 1)) ^ 2 := by nlinarith
    rw [mul_pow]
    exact (h5.trans (by linarith)).trans (mul_le_mul h7 h6 (by positivity) (by positivity))
  exact h4.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- A perturbation near a bounded one-form hardly changes the gradient. -/
private theorem exists_neg_fieldInner_le (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0,
    ∀ {w : Y → Fin 3 → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w → (∀ y k, |w y k| ≤ K) →
      ∀ {x v : MonopoleFloer.Field Y}, IsSmoothField x → IsSmoothField v →
        fieldNorm e 0 (v - (w, 0)) ≤ ρ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1) →
        let G := gradient he u (fun _ => (w, 0)) x
        let g := gradient he u (fun _ => v) x
        fieldNorm e 0 G ^ 2 / 8 ≤ fieldInner e G g + ε ∧
          fieldInner e g g / 256 ≤ fieldInner e G g + ε ∧
            fieldNorm e 0 G ^ 2 ≤ 16 * fieldInner e g g + 1 := by
  have hdir := contMDiff_direction he u hu hu0
  obtain ⟨A, hA, h⟩ := exists_sqrt_add_one_le (he := he) hu hu0 K
  set κ := min (1 / 64) (ε / 4)
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 64 := min_le_left _ _
  have hκ2 : κ ≤ ε / 4 := min_le_right _ _
  refine ⟨κ / A, by positivity, fun {w} hw hwK {x v} hx hv hvw => ?_⟩
  intro G g
  have hG : IsSmoothField G := by
    have h1 := isSmoothField_gradient he hdir hx
    rw [show G = _ from gradient_eq_add he u _ x]
    exact ⟨h1.1.add hw, h1.2.add contMDiff_const⟩
  set s := v - (w, 0)
  have hs : IsSmoothField s := ⟨hv.1.sub hw, hv.2.sub contMDiff_const⟩
  have hg : g = G + s := by
    rw [show g = _ from gradient_eq_add he u _ x, show G = _ from gradient_eq_add he u _ x,
      add_assoc, add_sub_cancel]
  have h1 : fieldNorm e 0 s ≤ κ * (1 + fieldNorm e 0 G) := by
    refine hvw.trans ((mul_le_mul_of_nonneg_left (h hw hwK hx).2 (by positivity)).trans_eq ?_)
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  have hgs : IsSmoothField g := hg ▸ ⟨hG.1.add hs.1, hG.2.add hs.2⟩
  have h2 := fieldNorm_zero_sq_le_fieldInner he hG
  have h3 := fieldNorm_zero_sq_le_fieldInner he hgs
  have h4 := fieldInner_le_half_add he hgs hgs
  have h5 := abs_le.1 (abs_fieldInner_le he hG hs)
  have h6 := fieldNorm_add_le he 0 hG hs
  have h7 := fieldNorm_add_le he 0 hgs (y := -s) ⟨hs.1.neg, hs.2.neg⟩
  have h8 : fieldInner e G g = fieldInner e G G + fieldInner e G s := by
    rw [hg, fieldInner_add_right he hG hG hs]
  have h9 : fieldNorm e 0 (-s) = fieldNorm e 0 s := by simp [fieldNorm, derivNormSq]
  rw [← hg] at h6
  rw [h9, hg, add_neg_cancel_right, ← hg] at h7
  have hG0 : 0 ≤ fieldNorm e 0 G := Real.sqrt_nonneg _
  have hg0 : 0 ≤ fieldNorm e 0 g := Real.sqrt_nonneg _
  have hs0 : 0 ≤ fieldNorm e 0 s := Real.sqrt_nonneg _
  generalize fieldNorm e 0 G = a at *
  generalize fieldNorm e 0 g = b at *
  generalize fieldNorm e 0 s = c at *
  have h10 : a * c ≤ κ + a ^ 2 / 32 := by
    have h11 := mul_le_mul_of_nonneg_left h1 hG0
    have h12 := mul_le_mul_of_nonneg_right hκ1 (sq_nonneg a)
    nlinarith [mul_nonneg hκ.le (sq_nonneg (a - 1))]
  have h11 : b ≤ 65 / 64 * a + κ := by nlinarith
  have h12 : a ≤ 64 / 63 * (b + κ) := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · have h13 : b ^ 2 ≤ 3 * a ^ 2 + κ := by
      refine (pow_le_pow_left₀ hg0 h11 2).trans ?_
      nlinarith [sq_nonneg (a - κ)]
    linarith
  · have h13 : a ^ 2 ≤ 4 * b ^ 2 + 1 := by
      refine (pow_le_pow_left₀ hG0 h12 2).trans ?_
      nlinarith [sq_nonneg (b - κ)]
    linarith

/-- The value of a perturbation near a bounded one-form. -/
private theorem exists_abs_perturbedValue_sub_le (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0,
    ∀ {w : Y → Fin 3 → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w →
      (∀ y k, |w y k| ≤ K) → IsTame he u (fun _ => (w, 0)) → ∀ {q}, IsTame he u q →
      (∀ x, IsSmoothField x → fieldNorm e 0 (q x - (w, 0)) ≤
        ρ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1)) → ∀ {x}, IsSmoothField x →
        |perturbedValue he u q x - perturbedValue he u (fun _ => (w, 0)) x| ≤
          ε * (1 + fieldNorm e 0 (gradient he u (fun _ => (w, 0)) x) ^ 2) := by
  obtain ⟨A, hA, h⟩ := exists_sqrt_add_one_le (he := he) hu hu0 K
  obtain ⟨C, hC, h'⟩ := exists_abs_sub_zero_le he hu hu0 A one_pos
  set ρ := ε / (C + 1) with hρ₀
  have hρ : 0 < ρ := by positivity
  refine ⟨ρ, hρ, fun {w} hw hwK hwt {q} hq hqw {x} hx => ?_⟩
  obtain ⟨f, hf, hfq⟩ := hq.exists_gradient
  obtain ⟨g, hg, hgw⟩ := hwt.exists_gradient
  rw [perturbedValue_eq hfq hq.smooth hx, perturbedValue_eq hgw hwt.smooth hx]
  have hs {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) : IsSmoothField (q x - (w, 0)) :=
    ⟨(isSmoothField_apply hq.smooth hx).1.sub hw,
      (isSmoothField_apply hq.smooth hx).2.sub contMDiff_const⟩
  have h0 (x : MonopoleFloer.Field Y) (hx : IsSmoothField x) :
      fieldNorm e 0 (ρ⁻¹ • (q x - (w, 0))) ≤ √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1 := by
    rw [fieldNorm_smul he 0 (hs hx), abs_of_pos (by positivity), inv_mul_le_iff₀ hρ]
    exact hqw x hx
  have h1 := h' (fun x => ρ⁻¹ * (f x - g x)) (fun x => ρ⁻¹ • (q x - (w, 0))) (fun _ => (w, 0))
    (fun γ hγ x hx => by rw [hf γ hγ x hx, hg γ hγ x hx]) (fun x v hx hv => ?_)
    (fun x hx => ⟨(contMDiff_const (c := ρ⁻¹) (I' := 𝓘(ℝ))).smul (hs hx).1,
      (contMDiff_const (c := ρ⁻¹) (I' := 𝓘(ℝ))).smul (hs hx).2⟩)
    (fun x hx => (h0 x hx).trans (le_mul_of_one_le_left (by positivity) hA))
    (fun _ _ => ⟨hw, contMDiff_const⟩)
    (fun x hx => (h hw hwK hx).1.trans (le_mul_of_one_le_right (by linarith) (by simp))) x hx
  · set G := fieldNorm e 0 (gradient he u (fun _ => (w, 0)) x)
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ hρ] at h1
    have h2 : chernSimonsDirac he u x + (f x - f 0) - (chernSimonsDirac he u x + (g x - g 0)) =
        f x - g x - (f 0 - g 0) := by ring
    rw [h2]
    refine h1.trans ?_
    have h3 : ρ * (C + 1) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith [mul_nonneg (mul_nonneg hρ.le hC) (sq_nonneg G)]
  · refine (((hfq x v hx hv).sub (hgw x v hx hv)).const_mul ρ⁻¹).congr_deriv ?_
    rw [fieldInner_smul_left, fieldInner_sub_left he (isSmoothField_apply hq.smooth hx)
      ⟨hw, contMDiff_const⟩ hv]

/-- **The value for a one-form along a trajectory** of a perturbation near it. -/
private theorem hasDerivAt_perturbedValue_form {w : ℝ → Y → Fin 3 → ℝ}
    (hw : IsSmoothFunctionFamily w) {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {t : ℝ}
    {g : MonopoleFloer.Field Y} (hg : timeDeriv 1 z t = -g) :
    HasDerivAt (fun t => perturbedValue he u (fun _ => (w t, 0)) (z t))
      (fieldInner e (z t) (timeDeriv 1 (fun t => (w t, 0)) t) -
        fieldInner e (gradient he u (fun _ => (w t, 0)) (z t)) g) t := by
  have hdir := contMDiff_direction he u hu hu0
  have hzt := isSmoothField_slice hz t
  have hwf : IsSmoothFamily fun t => ((w t, 0) : MonopoleFloer.Field Y) := ⟨hw, contMDiff_const⟩
  have hz' := isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) t
  refine (((isGradientOf_chernSimonsDirac he u hu hu0).hasDerivAt_comp he
    (isSmoothMap_gradient hdir fun _ _ _ => ⟨contMDiff_const, contMDiff_const⟩) hz t).add
      (hasDerivAt_fieldInner_path he hwf hz t)).congr_deriv ?_ |>.congr_of_eventuallyEq
        (.of_forall fun t => perturbedValue_form (w t) (z t))
  have h1 := fieldInner_add_left he (isSmoothField_gradient he hdir hzt)
    (isSmoothField_slice hwf t) hz'
  rw [← gradient_eq_add he u (fun _ => (w t, 0))] at h1
  rw [add_left_comm, ← h1, hg, fieldInner_comm _ (-g), ← neg_one_smul ℝ g, fieldInner_smul_left,
    fieldInner_comm g, fieldInner_comm (timeDeriv _ _ _)]
  ring

/-- The value along a trajectory. -/
private theorem hasDerivAt_perturbedValue {q} (hq : IsTame he u q)
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {t : ℝ}
    (hg : timeDeriv 1 z t = -gradient he u q (z t)) :
    HasDerivAt (fun t => perturbedValue he u q (z t))
      (-fieldInner e (gradient he u q (z t)) (gradient he u q (z t))) t := by
  obtain ⟨f, -, hf⟩ := hq.exists_gradient
  refine (((IsGradientOf.chernSimonsDirac_add hu hu0 hf hq.smooth).hasDerivAt_comp he
    (isSmoothMap_gradient (contMDiff_direction he u hu hu0) hq.smooth) hz t).sub_const
      (f 0)).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun t => ?_)
  · rw [hg, fieldInner_comm, ← neg_one_smul ℝ (gradient he u q (z t)), fieldInner_smul_left,
      neg_one_mul]
  · exact (perturbedValue_eq hf hq.smooth (isSmoothField_slice hz t)).trans
      (add_sub_assoc _ _ _).symm

/-- The value is continuous. -/
private theorem tendsto_perturbedValue {q} (hq : IsTame he u q) {l : Filter ℝ}
    [l.IsCountablyGenerated] {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (h : TendsToField e l z x) :
    Tendsto (fun t => perturbedValue he u q (z t)) l (𝓝 (perturbedValue he u q x)) := by
  obtain ⟨f, -, hf⟩ := hq.exists_gradient
  have h1 := tendsto_apply_of_tendsToField (he := he)
    (IsGradientOf.chernSimonsDirac_add hu hu0 hf hq.smooth)
    (isSmoothMap_gradient (contMDiff_direction he u hu hu0) hq.smooth) hz hx h
  rw [perturbedValue_eq hf hq.smooth hx, ← add_sub_assoc]
  refine (h1.sub_const (f 0)).congr fun t => ?_
  rw [perturbedValue_eq hf hq.smooth (isSmoothField_slice hz t), ← add_sub_assoc]

/-- While a perturbation near a bounded one-form rests. -/
private theorem exists_rest (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ {w : Y → Fin 3 → ℝ},
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w → (∀ y k, |w y k| ≤ K) → IsTame he u (fun _ => (w, 0)) →
      ∀ {q}, IsTame he u q → (∀ x, IsSmoothField x → fieldNorm e 0 (q x - (w, 0)) ≤
        ρ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1)) → ∀ {z}, IsSmoothFamily z → ∀ {t},
        timeDeriv 1 z t = -gradient he u q (z t) →
        let k := fieldInner e (gradient he u q (z t)) (gradient he u q (z t))
        (∃ c ≤ ε - k / 256,
          HasDerivAt (fun t => perturbedValue he u (fun _ => (w, 0)) (z t)) c t) ∧
        |perturbedValue he u q (z t) - perturbedValue he u (fun _ => (w, 0)) (z t)| ≤
          ε * (1 + 4 * k) := by
  obtain ⟨ρ₁, hρ₁, h₁⟩ := exists_neg_fieldInner_le (he := he) hu hu0 K hε
  obtain ⟨ρ₂, hρ₂, h₂⟩ := exists_abs_perturbedValue_sub_le (he := he) hu hu0 K
    (show 0 < ε / 4 by positivity)
  refine ⟨min ρ₁ ρ₂, by positivity, fun {w} hw hwK hwt {q} hq hqw {z} hz {t} ht => ?_⟩
  intro k
  have hzt := isSmoothField_slice hz t
  have hn {ρ : ℝ} (hρ : min ρ₁ ρ₂ ≤ ρ) (x : MonopoleFloer.Field Y) (hx : IsSmoothField x) :
      fieldNorm e 0 (q x - (w, 0)) ≤ ρ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1) :=
    (hqw x hx).trans (mul_le_mul_of_nonneg_right hρ (by positivity))
  obtain ⟨-, h3, h4⟩ := h₁ hw hwK hzt (isSmoothField_apply hq.smooth hzt)
    (hn (min_le_left _ _) _ hzt)
  refine ⟨⟨_, ?_, hasDerivAt_perturbedValue_form hu hu0 (w := fun _ => w)
    (isSmoothFunctionFamily_const hw) hz ht⟩,
      (h₂ hw hwK hwt hq (hn (min_le_right _ _)) hzt).trans ?_⟩
  · have h5 : fieldInner e (z t) (timeDeriv 1 (fun _ => (w, 0)) t) = 0 := by
      simp [fieldInner, timeDeriv]
    rw [h5, zero_sub]
    change k / 256 ≤ _ at h3
    change -fieldInner e _ (gradient he u (fun _ => q (z t)) (z t)) ≤ _
    linarith
  · change _ ≤ 16 * k + 1 at h4
    nlinarith

/-- **The value along a trajectory** for perturbations near a one-form that moves. -/
theorem exists_forall_perturbedValue_le (K : ℝ) (n : ℕ) {η : ℝ} (hη : 0 < η) : ∃ ρ > 0,
    ∀ {w : ℝ → Y → Fin 3 → ℝ}, IsSmoothFunctionFamily w → (∀ t, IsTame he u fun _ => (w t, 0)) →
      (∀ t y k, |w t y k| ≤ K) → ∀ {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y},
      (∀ t x, IsSmoothField x → fieldNorm e 0 (p t x - (w t, 0)) ≤
        ρ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1)) →
      (∃ c : Fin n → ℝ, ∀ a b, a ≤ b → (∀ i, c i + 1 < a ∨ b < c i) →
        ∃ q, IsTame he u q ∧ ∀ t ∈ Icc a b, p t = q ∧ w t = w a) →
      ∀ {M : ℝ → ℝ}, Integrable M → (∀ t, 0 ≤ M t) → (∀ t x, IsSmoothField x →
        fieldInner e x (timeDeriv 1 (fun t => (w t, 0)) t) ≤
          M t + fieldNorm e 0 (gradient he u (fun _ => (w t, 0)) x) ^ 2 / 16) →
      ∀ {q q' x y z}, IsTame he u q → IsTame he u q' → (∀ᶠ t in atBot, p t = q) →
        (∀ᶠ t in atTop, p t = q') → IsFlowOn he u p univ z → IsSmoothField x → IsSmoothField y →
        TendsToField e atBot z x → TendsToField e atTop z y →
          perturbedValue he u q' y ≤ perturbedValue he u q x + (∫ t, M t) + η := by
  have hdir := contMDiff_direction he u hu hu0
  set ε := min (1 / 1024) (η / (12 * 2 ^ n))
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 1024 := min_le_left _ _
  obtain ⟨ρ₁, hρ₁, h₁⟩ := exists_neg_fieldInner_le (he := he) hu hu0 K hε
  obtain ⟨ρ₂, hρ₂, h₂⟩ := exists_rest (he := he) hu hu0 K hε
  refine ⟨min ρ₁ ρ₂, by positivity, ?_⟩
  intro w hw hwt hwK p hpw ⟨c, hc⟩ M hM hM0 hwM q q' x y z hq hq' hpq hpq' hz hx hy hzx hzy
  have hn {ρ : ℝ} (hρ : min ρ₁ ρ₂ ≤ ρ) (t : ℝ) (x : MonopoleFloer.Field Y) (hx : IsSmoothField x) :
      fieldNorm e 0 (p t x - (w t, 0)) ≤ ρ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1) :=
    (hpw t x hx).trans (mul_le_mul_of_nonneg_right hρ (by positivity))
  have hs := isSmoothField_slice hz.1
  have hwx (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (w t) :=
    hw.comp (contMDiff_const.prodMk contMDiff_id)
  set F : ℝ → ℝ := fun t => perturbedValue he u (fun _ => (w t, 0)) (z t)
  -- the growth at all times
  have hF (t : ℝ) : ∃ c ≤ M t + ε, HasDerivAt F c t := by
    refine ⟨_, ?_, hasDerivAt_perturbedValue_form hu hu0 hw hz.1 (hz.2 t trivial)⟩
    have h3 : IsSmoothField (p t (z t)) := by
      have h4 := isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz.1 1) t
      have h5 := isSmoothField_gradient he hdir (hs t)
      have h6 : p t (z t) = -timeDeriv 1 z t - gradient he u (fun _ => 0) (z t) := by
        rw [hz.2 t trivial, neg_neg, gradient_eq_add he u (p t), add_sub_cancel_left]
      exact h6 ▸ ⟨h4.1.neg.sub h5.1, h4.2.neg.sub h5.2⟩
    have h4 := (h₁ (hwx t) (hwK t) (hs t) h3 (hn (min_le_left _ _) t _ (hs t))).1
    change _ ≤ fieldInner e _ (gradient he u (p t) (z t)) + ε at h4
    have h5 := hwM t (z t) (hs t)
    linarith [sq_nonneg (fieldNorm e 0 (gradient he u (fun _ => (w t, 0)) (z t)))]
  -- rests
  have hrest {a b : ℝ} {q} (hq : IsTame he u q) (h : ∀ t ∈ Icc a b, p t = q ∧ w t = w a) :
      ∀ t ∈ Icc a b, _ := fun t ht =>
    h₂ (hwx a) (hwK a) (hwt a) hq (fun x hx => (h t ht).1 ▸ (h t ht).2 ▸
      hn (min_le_right _ _) t x hx) hz.1 ((h t ht).1 ▸ hz.2 t trivial)
  have hV {q} (hq : IsTame he u q) (t : ℝ) (ht : p t = q) :=
    hasDerivAt_perturbedValue hu hu0 hq hz.1 (ht ▸ hz.2 t trivial)
  have hk (q) (t : ℝ) : 0 ≤ fieldInner e (gradient he u q (z t)) (gradient he u q (z t)) :=
    fieldInner_self_nonneg _ _
  set f : ℝ → ℝ := fun t => F t - ∫ s in (0 : ℝ)..t, M s
  have hMi (a b : ℝ) : IntervalIntegrable M volume a b := hM.intervalIntegrable
  have hf (a b : ℝ) : F b - F a = f b - f a + ∫ s in a..b, M s := by
    rw [← intervalIntegral.integral_interval_sub_left (hMi 0 b) (hMi 0 a)]
    simp only [f]
    ring
  have h3 (a b : ℝ) (hab : a ≤ b) (hb : b ≤ a + 2) : f b ≤ f a + 2 * (4 * ε) := by
    choose F' hF' hFF' using hF
    have h4 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
      (fun t _ => (hFF' t).continuousAt.continuousWithinAt)
      (fun t _ => (hFF' t).hasDerivWithinAt)
      (φ := fun t => M t + ε) (hM.integrableOn.add (integrableOn_const (by simp)))
      fun t _ => hF' t
    rw [intervalIntegral.integral_add (hMi a b) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, hf] at h4
    nlinarith
  have h4 (a b : ℝ) (hab : a ≤ b) (hi : ∀ i, c i + 1 < a ∨ b < c i) : f b ≤ f a + 4 * ε := by
    obtain ⟨q, hq, h⟩ := hc a b hab hi
    have h5 := le_add_of_rest hε.le hε1 hab (fun t ht => (hrest hq h t ht).1)
      (fun t ht => hV hq t (h t ht).1) (hk q) fun t ht => (hrest hq h t ht).2
    have h6 := hf a b
    have h7 := intervalIntegral.integral_nonneg (μ := volume) hab fun t _ => hM0 t
    simp only [F, (h b ⟨hab, le_rfl⟩).2] at h6
    linarith
  -- the ends
  obtain ⟨m, hm⟩ := (finite_range fun i => |c i|).bddAbove
  have hcm (i : Fin n) : |c i| ≤ |m| := (hm ⟨i, rfl⟩).trans (le_abs_self m)
  obtain ⟨a₀, ha₀⟩ := eventually_atBot.1 hpq
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 hpq'
  set a := min a₀ (-|m| - 1) - 1
  set b := max b₀ (|m| + 2)
  have ha : a + 1 ≤ min a₀ (-|m| - 1) := (sub_add_cancel _ 1).le
  have ha1 : a + 1 ≤ -|m| - 1 := ha.trans (min_le_right _ _)
  have hb : |m| + 2 ≤ b := le_max_right _ _
  have hm0 := abs_nonneg m
  have hV0 {q} (hq : IsTame he u q) {a b : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Icc a b, p t = q) :
      perturbedValue he u q (z b) ≤ perturbedValue he u q (z a) := by
    have h5 := le_add_mul_of_hasDerivAt (C := 0) hab fun t ht =>
      ⟨_, neg_nonpos.2 (hk q t), hV hq t (h t ht)⟩
    rwa [zero_mul, add_zero] at h5
  have h5 : F (a + 1) ≤ perturbedValue he u q x + 2 * ε := by
    obtain ⟨q₁, hq₁, h⟩ := hc a (a + 1) (by linarith) fun i =>
      .inr (by linarith [neg_abs_le (c i), hcm i])
    obtain rfl : q₁ = q := (h (a + 1) ⟨by linarith, le_rfl⟩).1.symm.trans
      (ha₀ _ (ha.trans (min_le_left _ _)))
    have h6 := (le_add_of_hasDerivAt hε.le hε1 (fun t ht => (hrest hq h t ht).1)
      (fun t ht => hV hq t (h t ht).1) (hk q₁) fun t ht => (hrest hq h t ht).2).1
    have h7 := ge_of_tendsto (tendsto_perturbedValue hu hu0 hq hz.1 hx hzx)
      ((eventually_le_atBot a).mono fun t ht => hV0 hq ht fun s hs => ha₀ s
        (hs.2.trans (by linarith [min_le_left a₀ (-|m| - 1)])))
    simp only [F, (h (a + 1) ⟨by linarith, le_rfl⟩).2]
    linarith
  have h6 : perturbedValue he u q' y ≤ F b + 2 * ε := by
    obtain ⟨q₁, hq₁, h⟩ := hc b (b + 1) (by linarith) fun i =>
      .inl (by linarith [le_abs_self (c i), hcm i])
    obtain rfl : q₁ = q' := (h b ⟨le_rfl, by linarith⟩).1.symm.trans (hb₀ _ (le_max_left _ _))
    have h6 := (le_add_of_hasDerivAt hε.le hε1 (fun t ht => (hrest hq' h t ht).1)
      (fun t ht => hV hq' t (h t ht).1) (hk q₁) fun t ht => (hrest hq' h t ht).2).2
    have h7 := le_of_tendsto (tendsto_perturbedValue hu hu0 hq' hz.1 hy hzy)
      ((eventually_ge_atTop (b + 1)).mono fun t ht => hV0 hq' ht fun s hs => hb₀ s
        (by linarith [hs.1, le_max_left b₀ (|m| + 2)]))
    exact h7.trans h6
  have h7 := le_add_of_forall_le (c := c) (ε := 4 * ε) (by positivity) h3 h4 Finset.univ (a + 1) b
    (by linarith) (by simp)
  have h8 := hf (a + 1) b
  have h9 : ∫ t in (a + 1)..b, M t ≤ ∫ t, M t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hM (ae_of_all _ hM0)
  have h10 : 12 * 2 ^ n * ε ≤ η := by
    have h11 := mul_le_mul_of_nonneg_left (min_le_right (1 / 1024) (η / (12 * 2 ^ n)))
      (show (0 : ℝ) ≤ 12 * 2 ^ n by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at h11
  rw [Finset.card_univ, Fintype.card_fin] at h7
  linarith

end FurtherProofs.MonopoleKnot
