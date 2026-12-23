/-
The energy of monopole trajectories for perturbations near a one-form.
-/
import Canon.Lemmas.MonopoleFloer.Levels.NearEquations
import Canon.Lemmas.MonopoleFloer.Lines.Blends

/-!
# The energy of trajectories for near perturbations

Let a perturbation of the monopole equations be near a one-form at all times, and let it change
during a bounded number of intervals of length one only. Then the energy of its trajectories is
bounded by the fall of the functional of the one-form.  The one-form itself may move, too.

Blends of perturbations near a fixed one-form are of this kind.  If a trajectory leads from a
stationary pair for one of them to one for another one, the fall of the value bounds the energy.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.fall`: the fall of the functional along a path.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_abs_functional_sub_le`: the functional.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_integral_sq_le_fall`: the energy.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_integral_sq_le`: the energy, if the
  one-form does not move.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_integral_sq_le_of_isBlend`: trajectories
  for blends.
-/

open scoped ContDiff Manifold Topology
open Filter Manifold MeasureTheory MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- A function that falls with the rate `n`, up to small errors, also during long intervals which do
not meet finitely many intervals of length one. -/
private theorem mul_integral_le {F n : ℝ → ℝ} (hn : Continuous n) (hn0 : ∀ t, 0 ≤ n t) {ε κ : ℝ}
    (hκ : 0 ≤ κ) (hκε : 4 * κ ≤ ε) (hF : ∀ t, ∃ d ≤ κ * (1 + 2 * n t) - n t, HasDerivAt F d t)
    {N : ℕ} {s : Fin N → ℝ} (hE : ∀ a b, a ≤ b → (∀ i, s i + 1 < a ∨ b < s i) → ∃ E : ℝ → ℝ,
      ∀ t ∈ Icc a b, |E t - F t| ≤ κ * (1 + n t) ∧ ∃ d ≤ -n t, HasDerivAt E d t) {a b : ℝ}
    (hab : a ≤ b) : (1 - ε) * ∫ t in a..b, n t ≤ F a - F b + 3 * 2 ^ N * ε := by
  set Φ := fun t => ∫ τ in (0 : ℝ)..t, n τ
  have hΦ (t : ℝ) : HasDerivAt Φ (n t) t := (hn.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hΦn (a b : ℝ) : ∫ t in a..b, n t = Φ b - Φ a :=
    (intervalIntegral.integral_interval_sub_left (hn.intervalIntegrable _ _)
      (hn.intervalIntegrable _ _)).symm
  have hΦm : Monotone Φ := monotone_of_deriv_nonneg (fun t => (hΦ t).differentiableAt) fun t =>
    (hΦ t).deriv.symm ▸ hn0 t
  have h0 (a b : ℝ) (hab : a ≤ b) :
      F b + (1 - ε / 2) * Φ b ≤ F a + (1 - ε / 2) * Φ a + κ * (b - a) :=
    le_add_mul_of_hasDerivAt (f := fun t => F t + (1 - ε / 2) * Φ t) hab fun t _ => by
      obtain ⟨d, hd, h⟩ := hF t
      refine ⟨_, ?_, h.add ((hΦ t).const_mul (1 - ε / 2))⟩
      nlinarith [hn0 t]
  have h1 := le_add_of_forall_le (f := fun t => F t + (1 - ε) * Φ t) (c := s) (ε := ε)
    (by linarith) (fun a b hab hb => ?_) (fun a b hab hi => ?_) Finset.univ a b hab (by simp)
  · rw [hΦn]
    rw [Finset.card_univ, Fintype.card_fin] at h1
    linarith
  · have h1 := h0 a b hab
    have h2 := hΦm hab
    show F b + (1 - ε) * Φ b ≤ F a + (1 - ε) * Φ a + 2 * ε
    nlinarith
  · show F b + (1 - ε) * Φ b ≤ F a + (1 - ε) * Φ a + ε
    obtain hba | hba := le_or_gt b (a + 2)
    · have h1 := h0 a b hab
      have h2 := hΦm hab
      nlinarith
    obtain ⟨E, hE⟩ := hE a b hab hi
    obtain ⟨a', ha', h1⟩ := exists_mul_le_integral hn (show a ≤ a + 1 by linarith)
    obtain ⟨b', hb', h2⟩ := exists_mul_le_integral hn (show b - 1 ≤ b by linarith)
    rw [hΦn] at h1 h2
    have hab' : a' ≤ b' := by linarith [ha'.2, hb'.1]
    have h3 : E b' + Φ b' ≤ E a' + Φ a' + 0 * (b' - a') :=
      le_add_mul_of_hasDerivAt (f := fun t => E t + Φ t) hab' fun t ht => by
        obtain ⟨d, hd, h⟩ := (hE t ⟨ha'.1.trans ht.1, ht.2.trans hb'.2⟩).2
        exact ⟨_, by linarith, h.add (hΦ t)⟩
    have h4 := abs_le.1 (hE a' ⟨ha'.1, hab'.trans hb'.2⟩).1
    have h5 := abs_le.1 (hE b' ⟨ha'.1.trans hab', hb'.2⟩).1
    have h6 := h0 a a' ha'.1
    have h7 := h0 b' b hb'.2
    have h8 := hΦm ha'.1
    have h9 := hΦm hb'.2
    have h10 := hΦm hab'
    have h11 := hΦm ha'.2
    have h12 := hΦm hb'.1
    have h13 := hΦm (show a + 1 ≤ b - 1 by linarith)
    have h14 : κ * n a' ≤ ε / 4 * (Φ (a + 1) - Φ a) := by
      nlinarith [hn0 a']
    have h15 : κ * n b' ≤ ε / 4 * (Φ b - Φ (b - 1)) := by
      nlinarith [hn0 b']
    nlinarith [ha'.2, hb'.1]

variable (D : SliceDatum)

/-- A perturbation near a one-form and its function are bounded by the perturbed gradient. -/
theorem exists_forall_abs_functional_sub_le (M : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {q₀}
    (hq₀ : IsTame D.isLocalFrameOn D.field q₀) {c : D.Slice → Fin 3 → ℝ}, q₀ = (fun _ => (c, 0)) →
      fieldNorm D.frame 0 (c, 0) ≤ M → ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ x, IsSmoothField x →
        (∀ w, IsSmoothField w → fieldNorm D.frame 0 (w - (c, 0)) ≤
          ρ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1) →
            fieldNorm D.frame 0 (w - (c, 0)) ≤ ρ * (C * (1 + fieldNorm D.frame 0
              (gradient D.isLocalFrameOn D.field (fun _ => w) x)))) ∧
        ∀ q (hq : IsTame D.isLocalFrameOn D.field q),
          (∀ x, IsSmoothField x → fieldNorm D.frame 0 (q x - (c, 0)) ≤
            ρ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1)) →
          |(D.perturb hq).value x 0 - (D.perturb hq₀).value x 0| ≤
            ρ * (C * (1 + fieldNorm D.frame 0 (gradient D.isLocalFrameOn D.field q x) ^ 2)) := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hdir := SeibergWitten.contMDiff_direction he D.field hu hu0
  obtain ⟨K, hK0, hK⟩ := exists_sliceEnergy_le_of_linear he D.field hu hu0 (M + 1)
  obtain ⟨L, hL0, hL⟩ := exists_fieldNorm_gaugeField_sq_le he hu0 hu
  set V := (frameVolume D.frame).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨√(K + V) + 1 + (2 * (K + V + L * (1 + K)) + 1), by positivity,
    fun {q₀} hq₀ {c} hc hcM ρ hρ x hx => ?_⟩
  have hcs : IsSmoothField ((c, 0) : MonopoleFloer.Field D.Slice) := by
    have := isSmoothField_apply hq₀.smooth (x := 0) ⟨contMDiff_const, contMDiff_const⟩
    rwa [hc] at this
  have h0 : 0 ≤ ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame := integral_nonneg fun y => sq_nonneg _
  have h1 : ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame ≤ sliceEnergy he D.field x + V := by
    have h1 := integral_norm_sq_le he hdir hx one_pos
    linarith
  have h2 (w : MonopoleFloer.Field D.Slice) (hw : IsSmoothField w)
      (h : fieldNorm D.frame 0 (w - (c, 0)) ≤
        ρ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1)) : sliceEnergy he D.field x ≤
          K * (1 + fieldNorm D.frame 0 (gradient he D.field (fun _ => w) x) ^ 2) := by
    refine hK x w hx hw ?_
    have h3 := fieldNorm_add_le he 0 (x := w - (c, 0)) ⟨hw.1.sub hcs.1, hw.2.sub hcs.2⟩ hcs
    rw [sub_add_cancel] at h3
    have h4 : 0 ≤ √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) := Real.sqrt_nonneg _
    have h5 : 0 ≤ fieldNorm D.frame 0 ((c, 0) : MonopoleFloer.Field D.Slice) := Real.sqrt_nonneg _
    have h6 := mul_le_mul_of_nonneg_right hρ.2 (add_nonneg h4 zero_le_one)
    linarith [mul_nonneg (h5.trans hcM) h4]
  constructor
  · intro w hw h
    have h3 := h2 w hw h
    set N := fieldNorm D.frame 0 (gradient he D.field (fun _ => w) x)
    have hN : 0 ≤ N := Real.sqrt_nonneg _
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hρ.1)
    have h4 : √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) ≤ √(K + V) * (1 + N) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [mul_nonneg hK0 hN, mul_nonneg hV hN, mul_nonneg hV (sq_nonneg N)]
    have h5 : 0 ≤ (2 * (K + V + L * (1 + K)) + 1) * (1 + N) := by positivity
    linarith
  · intro q hq h
    have h3 : sliceEnergy he D.field x ≤
        K * (1 + fieldNorm D.frame 0 (gradient he D.field q x) ^ 2) :=
      h2 (q x) (isSmoothField_apply hq.smooth hx) (h x hx)
    obtain ⟨g, hg, h4⟩ := hL x hx
    have h5 : ∫ y, ∑ k, starCurvature he D.field x.1 y k ^ 2 ∂frameVolume D.frame ≤
        sliceEnergy he D.field x := integral_mono_of_nonneg (.of_forall fun y => by positivity)
      (integrable_sliceDensity he hdir hx) (.of_forall fun y =>
        le_add_of_nonneg_left (by positivity))
    have h6 := abs_value_perturb_sub_le (D := D.perturb hq₀) hq hρ.1 (by subst hc; exact h)
      (isSmoothField_gaugeField hdir hg hx) 0
    have h7 : (D.perturb hq).value x 0 - (D.perturb hq₀).value x 0 =
        (D.perturb hq).value (gaugeField he D.field g x) 0 -
          (D.perturb hq₀).value (gaugeField he D.field g x) 0 := by
      have h8 := hq₀.exists_gradient.choose_spec.1 g hg x hx
      have h9 := hq.exists_gradient.choose_spec.1 g hg x hx
      simp only [value, functional]
      linarith
    rw [h7]
    refine h6.trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left ?_ hρ.1))
    set N := fieldNorm D.frame 0 (gradient he D.field q x)
    set Z := fieldNorm D.frame 0 (gaugeField he D.field g x)
    have h8 : 0 ≤ √(K + V) * (1 + N ^ 2) := by positivity
    have h9 := mul_le_mul_of_nonneg_left (h5.trans h3) hL0
    nlinarith [sq_nonneg (Z - 1), mul_nonneg hV (sq_nonneg N), mul_nonneg hL0 (sq_nonneg N)]

/-- How much the functional of the one-form `w` falls along the path `z`, not counting the motion of
the one-form: the energy of `z`, if `z` solves the equations for `w`. -/
def fall (w : ℝ → D.Slice → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field D.Slice) (a b : ℝ) : ℝ :=
  -∫ t in a..b, fieldInner D.frame (gradient D.isLocalFrameOn D.field (fun _ => (w t, 0)) (z t))
    (timeDeriv 1 z t)

variable {D} in
theorem continuous_fieldInner_gradient {w : ℝ → D.Slice → Fin 3 → ℝ}
    (hw : IsSmoothFamily fun t => ((w t, 0) : MonopoleFloer.Field D.Slice))
    {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z) :
    Continuous fun t => fieldInner D.frame (gradient D.isLocalFrameOn D.field (fun _ => (w t, 0))
      (z t)) (timeDeriv 1 z t) := by
  have he := D.isLocalFrameOn
  have h1 := isSmoothFamily_gradient he (SeibergWitten.contMDiff_direction he D.field
    D.contMDiff_field D.field_ne_zero) hz
  simp only [gradient_eq_add he D.field fun _ => (w _, 0)]
  exact (contDiff_fieldInner he ⟨h1.1.add hw.1, h1.2.add hw.2⟩
    (MonopoleFloer.isSmoothFamily_timeDeriv hz 1)).continuous

/-- **The energy of trajectories for near perturbations**: let the perturbations be near a moving
one-form, and let them change during a bounded number of intervals of length one only. Then the fall
of the functional of the one-form bounds the energy. -/
theorem exists_forall_integral_sq_le_fall (M : ℝ) (N : ℕ) :
    ∃ ρ > 0, ∀ {w : ℝ → D.Slice → Fin 3 → ℝ},
      IsSmoothFamily (fun t => ((w t, 0) : MonopoleFloer.Field D.Slice)) →
      (∀ t, IsTame D.isLocalFrameOn D.field fun _ => (w t, 0)) →
      (∀ t, fieldNorm D.frame 0 (w t, 0) ≤ M) →
      ∀ p : ℝ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice,
      (∀ t x, IsSmoothField x → fieldNorm D.frame 0 (p t x - (w t, 0)) ≤
        ρ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1)) →
      (∃ s : Fin N → ℝ, ∀ a b, a ≤ b → (∀ i, s i + 1 < a ∨ b < s i) →
        ∃ r, IsTame D.isLocalFrameOn D.field r ∧ ∀ t ∈ Icc a b, p t = r ∧ w t = w a) →
      ∀ z, IsFlowOn D.isLocalFrameOn D.field p univ z → ∀ a b, a ≤ b →
        ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ 5 * D.fall w z a b + 1 := by
  have he := D.isLocalFrameOn
  have hdir := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  obtain ⟨C, hC, h⟩ := exists_forall_abs_functional_sub_le D M
  set ε : ℝ := 1 / (5 * 2 ^ N)
  have hε : 0 < ε := by positivity
  refine ⟨min 1 (ε / (16 * (C + 1))), by positivity,
    fun {w} hw ht hM p hp ⟨s, hs⟩ z hz a b hab => ?_⟩
  set ρ := min 1 (ε / (16 * (C + 1)))
  have hρ : ρ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, min_le_left _ _⟩
  have hρε : 4 * (4 * (ρ * C)) ≤ ε := by
    have h1 : ρ * (16 * (C + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith [hρ.1]
  have hzs := isSmoothField_slice hz.1
  have hws := isSmoothField_slice hw
  have hz' := MonopoleFloer.isSmoothFamily_timeDeriv hz.1 1
  have hv := isSmoothField_slice hz'
  have hflow (t : ℝ) : gradient he D.field (p t) (z t) = -timeDeriv 1 z t :=
    (neg_eq_iff_eq_neg.2 (hz.2 t (mem_univ t))).symm
  have hN (t : ℝ) : fieldNorm D.frame 0 (gradient he D.field (p t) (z t)) =
      fieldNorm D.frame 0 (timeDeriv 1 z t) := by
    have h1 := fieldNorm_smul he 0 (hv t) (-1)
    rwa [neg_one_smul, abs_neg, abs_one, one_mul, ← hflow] at h1
  have hn (t : ℝ) := fieldNorm_zero_sq_le_fieldInner he (hv t)
  -- the rate of the functional
  let G (t : ℝ) : ℝ := fieldInner D.frame (gradient he D.field (fun _ => (w t, 0)) (z t))
    (timeDeriv 1 z t)
  have hG : Continuous G := continuous_fieldInner_gradient hw hz.1
  have hF (t : ℝ) : HasDerivAt (fun t => 4 * ∫ τ in (0 : ℝ)..t, G τ) (4 * G t) t :=
    (hG.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul 4
  have h1 := mul_integral_le (F := fun t => 4 * ∫ τ in (0 : ℝ)..t, G τ) (s := s)
    (MonopoleFloer.continuous_fieldNorm_sq he hz' 0) (fun t => sq_nonneg _)
    (mul_nonneg zero_le_four (mul_nonneg hρ.1 hC)) hρε (fun t => ?_) (fun a b hab hi => ?_) hab
  · have h2 : 3 * 2 ^ N * ε = 3 / 5 := by
      simp only [ε]
      field_simp
    have h3 : ε ≤ 1 / 5 := by
      have h3 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ one_le_two
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h4 : 0 ≤ ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
    have h5 : D.fall w z a b = (∫ τ in (0 : ℝ)..a, G τ) - ∫ τ in (0 : ℝ)..b, G τ := by
      rw [intervalIntegral.integral_interval_sub_left (hG.intervalIntegrable _ _)
        (hG.intervalIntegrable _ _), intervalIntegral.integral_symm]
      rfl
    nlinarith
  · refine ⟨_, ?_, hF t⟩
    have h2 : gradient he D.field (fun _ => (w t, 0)) (z t) =
        -(timeDeriv 1 z t + (p t (z t) - (w t, 0))) := by
      have h2 := hflow t
      rw [gradient_eq_add] at h2 ⊢
      rw [eq_sub_of_add_eq h2]
      abel
    have h3 : IsSmoothField (p t (z t) - (w t, 0)) := by
      have h3 := isSmoothField_gradient he hdir (hzs t)
      have h4 := hflow t
      rw [gradient_eq_add] at h4
      rw [eq_sub_of_add_eq' h4]
      exact ⟨((hv t).1.neg.sub h3.1).sub (hws t).1, ((hv t).2.neg.sub h3.2).sub (hws t).2⟩
    have h4 : IsSmoothField (p t (z t)) := by
      have h4 : p t (z t) = p t (z t) - (w t, 0) + (w t, 0) := (sub_add_cancel _ _).symm
      rw [h4]
      exact ⟨h3.1.add (hws t).1, h3.2.add (hws t).2⟩
    simp only [G]
    rw [h2, fieldInner_comm, fieldInner_neg_right, fieldInner_comm,
      fieldInner_add_left he (hv t) h3 (hv t)]
    have h5 := (h (ht t) rfl (hM t) ρ hρ (z t) (hzs t)).1 _ h4 (hp t _ (hzs t))
    have h6 : fieldNorm D.frame 0 (MonopoleFloer.gradient he D.field (fun _ => p t (z t)) (z t)) =
      fieldNorm D.frame 0 (timeDeriv 1 z t) := hN t
    rw [h6] at h5
    have h7 := (abs_le.1 (abs_fieldInner_le he h3 (hv t))).1
    have h8 := hn t
    set n := fieldNorm D.frame 0 (timeDeriv 1 z t)
    have h9 : 0 ≤ n := Real.sqrt_nonneg _
    have h10 := mul_le_mul_of_nonneg_right h5 h9
    have h11 := mul_nonneg (mul_nonneg hρ.1 hC) (sq_nonneg (n - 1 / 2))
    have h12 := mul_nonneg hρ.1 hC
    nlinarith
  · obtain ⟨r, hr, hpr⟩ := hs a b hab hi
    have hd {q} (hq : IsTame D.isLocalFrameOn D.field q) :=
      (D.perturb hq).isGradientOf_functional.hasDerivAt_comp he
        (isSmoothMap_gradient hdir hq.smooth) hz.1
    refine ⟨fun t => 4 * ((D.perturb hr).value (z t) 0 + ((∫ τ in (0 : ℝ)..a, G τ) -
      (D.perturb (ht a)).value (z a) 0)), fun t hta => ?_⟩
    have h2 := ((h (ht a) rfl (hM a) ρ hρ (z t) (hzs t)).2 r hr
      ((hpr t hta).1 ▸ (hpr t hta).2 ▸ hp t)).trans_eq
        (congrArg (fun q => ρ * (C * (1 + fieldNorm D.frame 0
          (MonopoleFloer.gradient he D.field q (z t)) ^ 2))) (hpr t hta).1.symm)
    refine ⟨?_, _, ?_, ((hd hr t).sub_const _ |>.add_const _ |>.add_const _).const_mul 4⟩
    · have h3 : (∫ τ in (0 : ℝ)..t, G τ) - ∫ τ in (0 : ℝ)..a, G τ =
          (D.perturb (ht a)).value (z t) 0 - (D.perturb (ht a)).value (z a) 0 := by
        rw [intervalIntegral.integral_interval_sub_left (hG.intervalIntegrable _ _)
          (hG.intervalIntegrable _ _), intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t => (D.perturb (ht a)).functional (z t)) (fun τ hτ => ?_)
              (hG.intervalIntegrable _ _)]
        · simp only [value]
          ring
        · rw [uIcc_of_le hta.1] at hτ
          refine (hd (ht a) τ).congr_deriv ?_
          simp only [G, (hpr τ ⟨hτ.1, hτ.2.trans hta.2⟩).2]
      rw [hN] at h2
      rw [← mul_sub, abs_mul, abs_of_pos four_pos, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_of_eq_of_le (congrArg abs ?_) h2) zero_le_four
      linarith
    · have h3 : MonopoleFloer.gradient he D.field r (z t) = -timeDeriv 1 z t :=
        (hpr t hta).1 ▸ hflow t
      have h4 : fieldInner D.frame (MonopoleFloer.gradient he D.field r (z t)) (timeDeriv 1 z t) =
          -fieldInner D.frame (timeDeriv 1 z t) (timeDeriv 1 z t) := by
        rw [h3, fieldInner_comm, fieldInner_neg_right]
      have h5 := hn t
      change 4 * fieldInner D.frame (MonopoleFloer.gradient he D.field r (z t))
        (timeDeriv 1 z t) ≤ _
      rw [h4]
      linarith

variable {c : D.Slice → Fin 3 → ℝ}

/-- **The energy of trajectories for perturbations near a one-form** that does not move. -/
theorem exists_forall_integral_sq_le (hc : D.perturbation = fun _ => (c, 0)) (N : ℕ) :
    ∃ ρ > 0, ∀ p : ℝ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice,
      (∀ t x, IsSmoothField x → fieldNorm D.frame 0 (p t x - (c, 0)) ≤
        ρ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1)) →
      (∃ s : Fin N → ℝ, ∀ a b, a ≤ b → (∀ i, s i + 1 < a ∨ b < s i) →
        ∃ r, IsTame D.isLocalFrameOn D.field r ∧ ∀ t ∈ Icc a b, p t = r) →
      ∀ z, IsFlowOn D.isLocalFrameOn D.field p univ z → ∀ a b, a ≤ b →
        ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤
          5 * (D.functional (z a) - D.functional (z b)) + 1 := by
  have he := D.isLocalFrameOn
  have hdir := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  have ht : IsTame he D.field fun _ => (c, 0) := hc ▸ D.isTame
  have hcs : IsSmoothFamily fun _ : ℝ => ((c, 0) : MonopoleFloer.Field D.Slice) :=
    IsSmoothMap.isSmoothFamily (q := fun _ => (c, 0)) ht.smooth (z := fun _ => 0)
      ⟨contMDiff_const, contMDiff_const⟩
  obtain ⟨ρ, hρ, h⟩ := D.exists_forall_integral_sq_le_fall (fieldNorm D.frame 0 (c, 0)) N
  refine ⟨ρ, hρ, fun p hp ⟨s, hs⟩ z hz a b hab => (h hcs (fun _ => ht) (fun _ => le_rfl) p hp
    ⟨s, fun a b hab hi => ?_⟩ z hz a b hab).trans_eq ?_⟩
  · obtain ⟨r, hr, hpr⟩ := hs a b hab hi
    exact ⟨r, hr, fun t ht => ⟨hpr t ht, rfl⟩⟩
  · have h1 := D.isGradientOf_functional.hasDerivAt_comp he (isSmoothMap_gradient hdir
      D.isTame.smooth) hz.1
    rw [hc] at h1
    rw [fall, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t)
      ((continuous_fieldInner_gradient hcs hz.1).intervalIntegrable _ _), neg_sub]

section

variable {D} {κ : Type*} [Fintype κ] {N : ℕ} {B : ℕ → ℝ} {ρ : ℝ}
  {q : κ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {p : ℝ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}

/-- Blends of perturbations with near values have near values. -/
private theorem fieldNorm_sub_le_of_isBlend (hp : IsBlend D.frame q B N ρ p) (hρ : 0 < ρ)
    {x y : MonopoleFloer.Field D.Slice} (hx : ∀ i, IsSmoothField (q i x)) (hy : IsSmoothField y)
    {R : ℝ} (h : ∀ i, fieldNorm D.frame 0 (q i x - y) ≤ R) (t : ℝ) :
    fieldNorm D.frame 0 (p t x - y) ≤ R + ρ := by
  obtain ⟨c, w, b, hw, hb, hp⟩ := hp
  have he := D.isLocalFrameOn
  have h1 (i) : IsSmoothField (w i t • (q i x - y)) :=
    isSmoothField_smul ⟨(hx i).1.sub hy.1, (hx i).2.sub hy.2⟩ _
  have h2 (s : Finset κ) : IsSmoothField (∑ i ∈ s, w i t • (q i x - y)) ∧
      fieldNorm D.frame 0 (∑ i ∈ s, w i t • (q i x - y)) ≤ (∑ i ∈ s, w i t) * R := by
    classical
    induction s using Finset.induction with
    | empty => exact ⟨⟨contMDiff_const, contMDiff_const⟩, by simp [fieldNorm_zero_right]⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_mul]
      refine ⟨⟨(h1 i).1.add ih.1.1, (h1 i).2.add ih.1.2⟩, (fieldNorm_add_le he 0 (h1 i) ih.1).trans
        (add_le_add ?_ ih.2)⟩
      rw [fieldNorm_smul he 0 ⟨(hx i).1.sub hy.1, (hx i).2.sub hy.2⟩, abs_of_nonneg (hw.nonneg i t)]
      exact mul_le_mul_of_nonneg_left (h i) (hw.nonneg i t)
  have h3 : p t x - y = ∑ i, w i t • (q i x - y) + (b t, 0) := by
    simp only [hp, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw.sum_eq_one, one_smul]
    abel
  have h4 : timeDeriv 0 (fun s => ((b s, 0) : MonopoleFloer.Field D.Slice)) t = (b t, 0) := by
    simp only [timeDeriv, iteratedDeriv_zero]
  have h5 := hb.fieldNorm_timeDeriv_le 0 0 t (by simpa using hρ.le)
  have h6 := (h2 Finset.univ).2
  rw [hw.sum_eq_one, one_mul] at h6
  rw [h3]
  exact (fieldNorm_add_le he 0 (h2 _).1
    ⟨hb.contMDiff.comp (contMDiff_const.prodMk contMDiff_id), contMDiff_const⟩).trans
      (add_le_add h6 (h4 ▸ h5))

/-- Between the intervals a blend of tame perturbations is one of them. -/
private theorem exists_isTame_of_isBlend (hp : IsBlend D.frame q B N ρ p)
    (hq : ∀ i, IsTame D.isLocalFrameOn D.field (q i)) : ∃ s : Fin N → ℝ, ∀ a b, a ≤ b →
      (∀ i, s i + 1 < a ∨ b < s i) →
        ∃ r, IsTame D.isLocalFrameOn D.field r ∧ ∀ t ∈ Icc a b, p t = r := by
  obtain ⟨c, w, b, hw, hb, hp⟩ := hp
  refine ⟨c, fun a b' hab h => ⟨∑ i, w i a • q i, ?_, fun t ht => funext fun x => ?_⟩⟩
  · exact Finset.sum_induction _ (IsTame D.isLocalFrameOn D.field)
      (fun _ _ => isTame_add D.contMDiff_field D.field_ne_zero) D.unperturbed.isTame
      fun i _ => (hq i).smul _
  · have h1 (t) (ht : t ∈ Icc a b') (j) : t ∉ Icc (c j) (c j + 1) := fun h2 =>
      (h j).elim (fun h3 => by linarith [ht.1, h2.2]) fun h3 => by linarith [ht.2, h2.1]
    have h2 (i) : w i t = w i a := constant_of_has_deriv_right_zero
      (hw.contDiff i).continuous.continuousOn (fun t ht =>
        (hw.deriv_eq_zero i (h1 t (Ico_subset_Icc_self ht)) ▸
          ((hw.contDiff i).differentiable (by simp) t).hasDerivAt).hasDerivWithinAt) t ht
    rw [hp, hb.eq_zero (h1 t ht)]
    simp [h2]

end

/-- **The energy of trajectories for blends**: let perturbations be near a one-form.  The energy of
a trajectory for a blend of them, which leads from a stationary pair for one of them to one for
another one, is bounded by the fall of the value. -/
theorem exists_forall_integral_sq_le_of_isBlend (hc : D.perturbation = fun _ => (c, 0)) (N : ℕ) :
    ∃ ρ₀ > 0, ∀ {κ : Type} [Fintype κ]
      {q : κ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
      (hq : ∀ i, IsTame D.isLocalFrameOn D.field (q i)),
      (∀ i x, IsSmoothField x → fieldNorm D.frame 0 (q i x - (c, 0)) ≤
        ρ₀ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1)) →
      ∀ {ρ}, 0 < ρ → ρ ≤ ρ₀ → ∀ {B p z}, IsBlend D.frame q B N ρ p →
        IsFlowOn D.isLocalFrameOn D.field p univ z → ∀ {i j x y},
          IsStationary D.isLocalFrameOn D.field (q i) x →
          IsStationary D.isLocalFrameOn D.field (q j) y → TendsToField D.frame atBot z x →
          TendsToField D.frame atTop z y → ∀ a b, a ≤ b →
            ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤
              5 * ((D.perturb (hq i)).value x 0 - (D.perturb (hq j)).value y 0) + 2 := by
  have he := D.isLocalFrameOn
  have hcs : IsSmoothField ((c, 0) : MonopoleFloer.Field D.Slice) := by
    have := isSmoothField_apply D.isTame.smooth (x := 0) ⟨contMDiff_const, contMDiff_const⟩
    rwa [hc] at this
  obtain ⟨ρ₁, hρ₁, h₁⟩ := D.exists_forall_integral_sq_le hc N
  obtain ⟨C, hC, h₂⟩ := exists_forall_abs_functional_sub_le D (fieldNorm D.frame 0 (c, 0))
  refine ⟨min (ρ₁ / 2) (min 1 (1 / (10 * (C + 1)))), by positivity,
    fun {κ _ q} hq hn ρ hρ hρ₀ B p z hp hz i j x y hx hy hzx hzy a b hab => ?_⟩
  set ρ₀ := min (ρ₁ / 2) (min 1 (1 / (10 * (C + 1))))
  have hρ₂ : ρ₀ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (min_le_right _ _).trans (min_le_left _ _)⟩
  have hzs := isSmoothField_slice hz.1
  have h3 {l : Filter ℝ} {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
      (h : TendsToField D.frame l z x) : Tendsto (fun t => D.functional (z t)) l
        (𝓝 (D.functional x)) :=
    D.tendsto_functional hzs hx ((tendsToField_iff he hzs hx).1 h)
  have h4 (t : ℝ) (x : MonopoleFloer.Field D.Slice) (hx : IsSmoothField x) :
      fieldNorm D.frame 0 (p t x - (c, 0)) ≤
        ρ₁ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1) := by
    have h5 := fieldNorm_sub_le_of_isBlend hp hρ (fun i => isSmoothField_apply (hq i).smooth hx) hcs
      (fun i => hn i x hx) t
    have h6 : 0 ≤ √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) := Real.sqrt_nonneg _
    have h7 : ρ₀ ≤ ρ₁ / 2 := min_le_left _ _
    nlinarith
  have h5 : ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤
      5 * (D.functional x - D.functional y) + 1 := by
    refine ge_of_tendsto (((((h3 hx.smooth hzx).comp tendsto_neg_atTop_atBot).sub
      (h3 hy.smooth hzy)).const_mul 5).add_const 1) ?_
    filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop b] with T ha hb
    exact (intervalIntegral.integral_mono_interval (by linarith) hab hb
      (ae_of_all _ fun _ => sq_nonneg _) ((MonopoleFloer.continuous_fieldNorm_sq he
        (MonopoleFloer.isSmoothFamily_timeDeriv hz.1 1) 0).intervalIntegrable _ _)).trans
          (h₁ p h4 (exists_isTame_of_isBlend hp hq) z hz (-T) T (by linarith))
  have h6 {i : κ} {x : MonopoleFloer.Field D.Slice}
      (hx : IsStationary D.isLocalFrameOn D.field (q i) x) :
      |(D.perturb (hq i)).value x 0 - D.value x 0| ≤ 1 / 10 := by
    refine ((h₂ D.isTame hc le_rfl ρ₀ hρ₂ x hx.smooth).2 (q i) (hq i) (hn i)).trans ?_
    rw [hx.gradient_eq_zero, fieldNorm_zero_right]
    have h7 : ρ₀ * (10 * (C + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1
      ((min_le_right _ _).trans (min_le_right _ _))
    linarith [hρ₂.1]
  have h7 := abs_le.1 (h6 hx)
  have h8 := abs_le.1 (h6 hy)
  have h9 : D.value x 0 - D.value y 0 = D.functional x - D.functional y := by
    simp only [value]
    ring
  linarith

end FurtherProofs.MonopoleKnot.SliceDatum
