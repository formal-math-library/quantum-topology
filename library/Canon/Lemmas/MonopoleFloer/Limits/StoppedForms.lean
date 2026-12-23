/-
Paths of one-forms that are stopped near the ends of an interval.
-/
import Canon.Lemmas.Analysis.SmoothWave
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SliceGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FamilyBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.Flux
import Mathlib.MeasureTheory.Integral.IntervalAverage

/-!
# Stopped paths of forms

A path of connections on an interval is changed near the ends of the interval, such that it is
constant outside.  The velocity and the curvature of the new path are bounded by those of the old
one.

## Main results

* `MonopoleFloer.gradient_form`: the gradient at a connection.
* `MonopoleFloer.exists_stoppedForms`: **stopped paths**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- A continuous function is at most its integral at some time of an interval of length one. -/
theorem exists_mem_Icc_le_of_integral_le {G : ℝ → ℝ} (hG : Continuous G) (hG0 : ∀ t, 0 ≤ G t)
    {a b A s : ℝ} (hA : ∫ t in a..b, G t ≤ A) (hs : a ≤ s) (hs' : s + 1 ≤ b) :
    ∃ t ∈ Icc s (s + 1), G t ≤ A := by
  obtain ⟨t, ht, h1⟩ := exists_eq_interval_average (f := G) (a := s) (b := s + 1) (by simp)
    hG.continuousOn
  rw [uIoo_of_le (by simp), interval_average_eq, add_sub_cancel_left, inv_one, one_smul] at *
  exact ⟨t, Ioo_subset_Icc_self ht, h1.trans_le ((intervalIntegral.integral_mono_interval hs
    (by linarith) hs' (ae_of_all _ hG0) (hG.intervalIntegrable _ _)).trans hA)⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The gradient of the functional at a connection is the curvature. -/
theorem gradient_form (a : Y → Fin 3 → ℝ) :
    gradient he u (fun _ => 0) (a, 0) = (starCurvature he u a, 0) := by
  have h4 : diracOperator he u a 0 = 0 := funext fun y => by
    have h5 := diracOperator_smul (he := he) (u := u) a 0 (φ := 0) contMDiff_const y
    rwa [zero_smul, zero_smul] at h5
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · simp [gradient, SeibergWitten.im_quadratic_eq_cliffordCLM]
  · simp [gradient, h4]

/-- The gradient on the line through two connections. -/
theorem gradient_form_add_smul {a b : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (s : ℝ) :
    gradient he u (fun _ => 0) (a + s • (b - a), 0) = (1 - s) • gradient he u (fun _ => 0) (a, 0) +
      s • gradient he u (fun _ => 0) (b, 0) := by
  simp only [gradient_form]
  refine Prod.ext (funext fun y => funext fun k => ?_) (by simp)
  have hd (i j : Fin 3) : frameDeriv e i (fun z => (a + s • (b - a)) z j) y =
      (1 - s) * frameDeriv e i (fun z => a z j) y + s * frameDeriv e i (fun z => b z j) y := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← frameDeriv_comb
      ((contMDiff_pi_space.1 ha j).mdifferentiableAt (by simp))
      ((contMDiff_pi_space.1 hb j).mdifferentiableAt (by simp))]
    congr 1
    funext z
    simp
    ring
  change starCurvature he u _ y k =
    (1 - s) * starCurvature he u a y k + s * starCurvature he u b y k
  simp only [starCurvature_eq_frameCurl_sub, frameCurl, hd]
  simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

include he in
/-- The velocity and the curvature of a path that moves to a connection. -/
theorem fieldNorm_add_smul_sub_le (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {f : ℝ → Y → Fin 3 → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => f p.1 p.2)
    {c : Y → Fin 3 → ℝ} (hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) {t : ℝ} (h0 : σ t ∈ Icc 0 1) :
    fieldNorm e 0 (timeDeriv 1 (fun t => (f t + σ t • (c - f t), 0)) t) +
      fieldNorm e 0 (gradient he u (fun _ => 0) (f t + σ t • (c - f t), 0)) ≤
        (1 - σ t) * (fieldNorm e 0 (timeDeriv 1 (fun t => (f t, 0)) t) +
          fieldNorm e 0 (gradient he u (fun _ => 0) (f t, 0))) +
        |deriv σ t| * fieldNorm e 0 (f t - c, 0) +
          σ t * fieldNorm e 0 (gradient he u (fun _ => 0) (c, 0)) := by
  have hz : IsSmoothFamily fun t => ((f t, 0) : Field Y) := ⟨hf, contMDiff_const⟩
  have hs (t : ℝ) := (isSmoothField_slice hz t).1
  have h1 : timeDeriv 1 (fun t => ((f t + σ t • (c - f t), 0) : Field Y)) t =
      (1 - σ t) • timeDeriv 1 (fun t => ((f t, 0) : Field Y)) t +
        (-deriv σ t) • ((f t - c, 0) : Field Y) := by
    rw [timeDeriv_one]
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · have h1 := (hasDerivAt_timeDeriv hz t y).1
      have h2 := (hσ.differentiable (by simp) t).hasDerivAt
      refine (h1.add (h2.smul (h1.const_sub (c y)))).deriv.trans ?_
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
      module
    · simp [timeDeriv_one]
  have h2 : IsSmoothField (timeDeriv 1 (fun t => ((f t, 0) : Field Y)) t) :=
    isSmoothField_slice (isSmoothFamily_timeDeriv hz 1) t
  have h3 : IsSmoothField ((f t - c, 0) : Field Y) := ⟨(hs t).sub hc, contMDiff_const⟩
  have h4 := fieldNorm_add_le he 0 (isSmoothField_smul h2 (1 - σ t))
    (isSmoothField_smul h3 (-deriv σ t))
  have h5 := isSmoothField_gradient (u := u) he hn (isSmoothField_slice hz t)
  have h6 := isSmoothField_gradient (u := u) he hn (x := (c, 0)) ⟨hc, contMDiff_const⟩
  have h7 := fieldNorm_add_le he 0 (isSmoothField_smul h5 (1 - σ t)) (isSmoothField_smul h6 (σ t))
  rw [← h1, fieldNorm_smul he 0 h2, fieldNorm_smul he 0 h3, abs_neg,
    abs_of_nonneg (sub_nonneg.2 h0.2)] at h4
  rw [← gradient_form_add_smul he (hs t) hc, fieldNorm_smul he 0 h5, fieldNorm_smul he 0 h6,
    abs_of_nonneg (sub_nonneg.2 h0.2), abs_of_nonneg h0.1] at h7
  linarith

/-- A bound for the sum of two squares. -/
private theorem sq_add_sq_le {s s' n n' m k k' p p' q q' R : ℝ} (hs : s ∈ Icc 0 1)
    (hs' : s' ∈ Icc 0 1) (hk : 0 ≤ k) (hk' : 0 ≤ k') (hq : q ≤ R) (hq' : q' ≤ R) (hp : p ≤ 60 * R)
    (hp' : p' ≤ 60 * R) (hR : 0 ≤ R)
    (h : m ≤ (1 - s) * (n + n') + p + s * q) (h' : k + k' ≤ (1 - s') * m + p' + s' * q') :
    k ^ 2 + k' ^ 2 ≤ 4 * ((1 - s') * (1 - s)) * (n ^ 2 + n' ^ 2) + 30000 * R ^ 2 := by
  have h0 : 0 ≤ 1 - s' := sub_nonneg.2 hs'.2
  have h1 : (1 - s') * m ≤ (1 - s') * ((1 - s) * (n + n') + 61 * R) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hq hs.1, hs.2]) h0
  have h2 : (1 - s') * (61 * R) ≤ 61 * R := by nlinarith [hs'.1]
  have h3 : s' * q' ≤ R := by nlinarith [mul_le_mul_of_nonneg_left hq' hs'.1, hs'.2]
  set c := (1 - s') * (1 - s) with hc
  have hc0 : 0 ≤ c := mul_nonneg h0 (sub_nonneg.2 hs.2)
  have hc1 : c ≤ 1 := mul_le_one₀ (sub_le_self _ hs'.1) (sub_nonneg.2 hs.2) (sub_le_self _ hs.1)
  have h4 : k + k' ≤ c * (n + n') + 122 * R := by
    rw [hc]
    linarith
  have h5 := pow_le_pow_left₀ (by positivity) h4 2
  have h6 : c ^ 2 * (n ^ 2 + n' ^ 2) ≤ c * (n ^ 2 + n' ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  nlinarith [mul_nonneg hk hk', sq_nonneg (c * (n - n')), sq_nonneg (c * (n + n') - 122 * R)]

/-- **Stopped paths**: a path of connections on an interval is changed near the ends, such that it
is constant outside, with bounds for the velocity and the curvature on windows. -/
theorem exists_stoppedForms (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (D A : ℝ) :
    ∃ M, ∀ (f : ℝ → Y → Fin 3 → ℝ) (G : ℝ → ℝ) (a b : ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => f p.1 p.2) →
      Continuous G → (∀ t, 0 ≤ G t) → a + 2 ≤ b → ∫ t in a..b, G t ≤ A →
      (∀ t ∈ Icc a b, fieldNorm e 0 (timeDeriv 1 (fun t => (f t, 0)) t) ^ 2 +
        fieldNorm e 0 (gradient he u (fun _ => 0) (f t, 0)) ^ 2 ≤ D * (1 + G t)) →
      ∃ f' : ℝ → Y → Fin 3 → ℝ, ∃ c c' : Y → Fin 3 → ℝ,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => f' p.1 p.2) ∧
        (∀ t ∈ Icc (a + 1) (b - 1), f' t = f t) ∧ (∀ t ≤ a, f' t = c) ∧ (∀ t ≥ b, f' t = c') ∧
        ∀ s, ∫ t in s..(s + 1), (fieldNorm e 0 (timeDeriv 1 (fun t => (f' t, 0)) t) ^ 2 +
          fieldNorm e 0 (gradient he u (fun _ => 0) (f' t, 0)) ^ 2) ≤ M := by
  set R := √(D * (1 + A))
  refine ⟨4 * D * (1 + A) + 30000 * R ^ 2, fun f G a b hf hG hG0 hab hA hD => ?_⟩
  have hz : IsSmoothFamily fun t => ((f t, 0) : Field Y) := ⟨hf, contMDiff_const⟩
  have hD0 : 0 ≤ D := by
    have h1 := (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hD a ⟨le_rfl, by linarith⟩)
    exact nonneg_of_mul_nonneg_left h1 (by linarith [hG0 a])
  have hGi {s : ℝ} (hs : a ≤ s) (hs' : s + 1 ≤ b) : ∫ t in s..(s + 1), G t ≤ A :=
    (intervalIntegral.integral_mono_interval hs (by linarith) hs' (ae_of_all _ hG0)
      (hG.intervalIntegrable _ _)).trans hA
  have hgood {s : ℝ} (hs : a ≤ s) (hs' : s + 1 ≤ b) : ∃ t ∈ Icc s (s + 1),
      fieldNorm e 0 (gradient he u (fun _ => 0) (f t, 0)) ≤ R := by
    obtain ⟨t, ht, h1⟩ := exists_mem_Icc_le_of_integral_le hG hG0 hA hs hs'
    refine ⟨t, ht, Real.le_sqrt_of_sq_le ?_⟩
    have h2 := hD t ⟨hs.trans ht.1, ht.2.trans hs'⟩
    nlinarith [sq_nonneg (fieldNorm e 0 (timeDeriv 1 (fun t => (f t, 0)) t))]
  have hclose {s : ℝ} (hs : a ≤ s) (hs' : s + 1 ≤ b) {t t' : ℝ} (ht : t ∈ Icc s (s + 1))
      (ht' : t' ∈ Icc s (s + 1)) : fieldNorm e 0 (f t' - f t, 0) ≤ 4 * R := by
    have h1 := fieldNorm_sub_le_sqrt he hz (E := D * (1 + A)) (a := s) (b := s + 1) ?_ ht ht'
    · rw [add_sub_cancel_left, Real.sqrt_one, one_mul] at h1
      exact (congrArg (fieldNorm e 0) (by simp)).trans_le h1
    have h2 := continuous_fieldNorm_family he (isSmoothFamily_timeDeriv hz 1) 0
    refine (intervalIntegral.integral_mono_on (by linarith)
      ((h2.fun_pow 2).intervalIntegrable _ _) (((hG.const_add 1).const_mul D).intervalIntegrable
        _ _) fun t ht => ?_).trans ?_
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans (hD t ⟨hs.trans ht.1, ht.2.trans hs'⟩)
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        intervalIntegrable_const (hG.intervalIntegrable _ _)]
      simp only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
      exact mul_le_mul_of_nonneg_left (add_le_add_right (hGi hs hs') _) hD0
  obtain ⟨t₁, ht₁, h₁⟩ := hgood le_rfl (by linarith)
  obtain ⟨t₂, ht₂, h₂⟩ := hgood (s := b - 1) (by linarith) (by linarith)
  rw [sub_add_cancel] at ht₂
  set σ₁ : ℝ → ℝ := fun t => Real.smoothTransition (a + 1 - t)
  set σ₂ : ℝ → ℝ := fun t => Real.smoothTransition (t - (b - 1))
  have hσ₁ : ContDiff ℝ ∞ σ₁ := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hσ₂ : ContDiff ℝ ∞ σ₂ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hI (t : ℝ) : Real.smoothTransition t ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hmix {f : ℝ → Y → Fin 3 → ℝ}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => f p.1 p.2)
      {c : Y → Fin 3 → ℝ} (hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c) {σ : ℝ → ℝ}
      (hσ : ContDiff ℝ ∞ σ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
        fun p : ℝ × Y => (f p.1 + σ p.1 • (c - f p.1)) p.2 :=
    hf.add ((hσ.contMDiff.comp contMDiff_fst).smul ((hc.comp contMDiff_snd).sub hf))
  set g : ℝ → Y → Fin 3 → ℝ := fun t => f t + σ₁ t • (f t₁ - f t)
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => g p.1 p.2 :=
    hmix hf (isSmoothField_slice hz t₁).1 hσ₁
  refine ⟨fun t => g t + σ₂ t • (f t₂ - g t), f t₁, f t₂, hmix hg (isSmoothField_slice hz t₂).1 hσ₂,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun s => ?_⟩
  · simp [g, σ₁, σ₂, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht.1),
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht.2)]
  · simp [g, σ₁, σ₂, Real.smoothTransition.one_of_one_le (x := a + 1 - t) (by linarith),
      Real.smoothTransition.zero_of_nonpos (x := t - (b - 1)) (by linarith)]
  · simp [σ₂, Real.smoothTransition.one_of_one_le (x := t - (b - 1)) (by linarith)]
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hN (x : Field Y) : 0 ≤ fieldNorm e 0 x := Real.sqrt_nonneg _
  have hd (t : ℝ) : |deriv Real.smoothTransition t| ≤ 15 :=
    (abs_of_nonneg (Real.deriv_smoothTransition_nonneg t)).trans_le
      (Real.deriv_smoothTransition_le t)
  have hb₁ (t : ℝ) : |deriv σ₁ t| * fieldNorm e 0 (f t - f t₁, 0) ≤ 60 * R := by
    have h1 : |deriv σ₁ t| = |deriv Real.smoothTransition (a + 1 - t)| := by
      rw [deriv_comp_const_sub, abs_neg]
    rw [h1]
    rcases le_total t a with ht | ht
    · rw [Real.deriv_smoothTransition_of_one_le (by linarith), abs_zero, zero_mul]
      positivity
    rcases le_total (a + 1) t with ht' | ht'
    · rw [Real.deriv_smoothTransition_of_nonpos (by linarith), abs_zero, zero_mul]
      positivity
    nlinarith [hd (a + 1 - t), hclose le_rfl (by linarith) ht₁ ⟨ht, ht'⟩, hN (f t - f t₁, 0)]
  have hb₂ (t : ℝ) : |deriv σ₂ t| * fieldNorm e 0 (g t - f t₂, 0) ≤ 60 * R := by
    have h1 : |deriv σ₂ t| = |deriv Real.smoothTransition (t - (b - 1))| := by
      rw [deriv_comp_sub_const]
    rw [h1]
    rcases le_total t (b - 1) with ht | ht
    · rw [Real.deriv_smoothTransition_of_nonpos (by linarith), abs_zero, zero_mul]
      positivity
    rcases le_total b t with ht' | ht'
    · rw [Real.deriv_smoothTransition_of_one_le (by linarith), abs_zero, zero_mul]
      positivity
    have h2 : g t = f t := by simp [g, σ₁, Real.smoothTransition.zero_of_nonpos
      (x := a + 1 - t) (by linarith)]
    rw [h2]
    have h3 := hclose (s := b - 1) (by linarith) (by linarith) (t := t₂) (t' := t)
      (by rwa [sub_add_cancel]) ⟨ht, by linarith⟩
    nlinarith [hd (t - (b - 1)), hN (f t - f t₂, 0)]
  have hpt (t : ℝ) : fieldNorm e 0 (timeDeriv 1 (fun t => (g t + σ₂ t • (f t₂ - g t), 0)) t) ^ 2 +
      fieldNorm e 0 (gradient he u (fun _ => 0) (g t + σ₂ t • (f t₂ - g t), 0)) ^ 2 ≤
        4 * D * (1 + (Icc a b).indicator G t) + 30000 * R ^ 2 := by
    have h3 := fieldNorm_add_smul_sub_le he (u := u) hn hf (isSmoothField_slice hz t₁).1 hσ₁
      (hI (a + 1 - t))
    have h4 := fieldNorm_add_smul_sub_le he (u := u) hn hg (isSmoothField_slice hz t₂).1 hσ₂
      (hI (t - (b - 1)))
    refine (sq_add_sq_le (hI _) (hI _) (hN _) (hN _) h₁ h₂ (hb₁ t) (hb₂ t) hR h3
      h4).trans (add_le_add_left ?_ _)
    rw [mul_assoc, mul_assoc 4 D]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_four
    by_cases ht : t ∈ Icc a b
    · rw [indicator_of_mem ht]
      exact (mul_le_of_le_one_left (by positivity) (mul_le_one₀ (sub_le_self _ (hI _).1)
        (sub_nonneg.2 (hI _).2) (sub_le_self _ (hI _).1))).trans (hD t ht)
    · have h10 : (1 - Real.smoothTransition (t - (b - 1))) *
          (1 - Real.smoothTransition (a + 1 - t)) = 0 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with ht | ht
        · simp [Real.smoothTransition.one_of_one_le (x := a + 1 - t) (by linarith)]
        · simp [Real.smoothTransition.one_of_one_le (x := t - (b - 1)) (by linarith)]
      rw [indicator_of_notMem ht, h10]
      linarith
  have hgi : Integrable ((Icc a b).indicator G) :=
    hG.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hw : IsSmoothFamily fun t => ((g t + σ₂ t • (f t₂ - g t), 0) : Field Y) :=
    ⟨hmix hg (isSmoothField_slice hz t₂).1 hσ₂, contMDiff_const⟩
  have h3 := continuous_fieldNorm_family he (isSmoothFamily_timeDeriv hw 1) 0
  have h4 := continuous_fieldNorm_family he (isSmoothFamily_gradient he hn hw) 0
  refine (intervalIntegral.integral_mono_on (by linarith)
    (((h3.fun_pow 2).add (h4.fun_pow 2)).intervalIntegrable _ _)
    ((((intervalIntegrable_const (c := (1 : ℝ))).add hgi.intervalIntegrable).const_mul (4 * D)).add
      intervalIntegrable_const) fun t _ => hpt t).trans ?_
  rw [intervalIntegral.integral_add (((intervalIntegrable_const).add
    hgi.intervalIntegrable).const_mul (4 * D)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
      hgi.intervalIntegrable]
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
  refine add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)) _
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine (setIntegral_le_integral hgi (ae_of_all _ fun t =>
    indicator_nonneg (fun t _ => hG0 t) t)).trans ?_
  rwa [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]

end MonopoleFloer
