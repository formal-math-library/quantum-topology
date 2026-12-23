/-
The zeros of the sheets of a current are simple.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Start
import Canon.Lemmas.SeibergWitten.VortexSurface.CoreQuotient
import Canon.Lemmas.SeibergWitten.VortexSurface.PolynomialEnd
import Canon.Lemmas.SeibergWitten.VortexSurface.TransverseZeros

/-!
# Simple zeros at the ends

Where a current consists of sheets over a closed orbit, the zeros of a section on the discs across
the orbit are simple.

## Main result

* `SeibergWitten.VortexSurface.eventually_exists_hasDerivAt`
-/

open Complex EmbeddedContact.Ends Filter Polynomial Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexEnd VortexLine

/-- If the derivative of a product is not zero at a zero, then only one factor vanishes. -/
private theorem exists_fderiv_prod_eq_mul {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype κ] {g : κ → E → ℂ} {x : E} (hg : ∀ j, DifferentiableAt ℝ (g j) x) {L : ℂ → E}
    {a : ℂ} (ha : a ≠ 0) (hL : ∀ j w, fderiv ℝ (g j) x (L w) = a * w) (h0 : ∏ j, g j x = 0)
    (h1 : fderiv ℝ (fun y => ∏ j, g j y) x ≠ 0) :
    ∃ b ≠ 0, ∀ w, fderiv ℝ (fun y => ∏ j, g j y) x (L w) = b * w := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h0
  have h2 := (HasFDerivAt.finsetProd (u := Finset.univ) fun j _ => (hg j).hasFDerivAt).fderiv
  rw [Finset.sum_eq_single i (fun j _ hj => by
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj.symm, Finset.mem_univ i⟩) hi]
    exact ContinuousLinearMap.ext fun w => zero_mul _) fun h => absurd (Finset.mem_univ i) h] at h2
  refine ⟨(∏ j ∈ Finset.univ.erase i, g j x) * a, mul_ne_zero (fun h3 => h1 ?_) ha, fun w => ?_⟩
  · rw [h2, h3]
    exact ContinuousLinearMap.ext fun w => zero_mul _
  · rw [h2, smul_apply, hL, smul_eq_mul, mul_assoc]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {k m : ℕ}
  {C : Set (ℝ × Y)} {σ : ℝ → Y → ℍ[ℝ]} {c : Fin m → ℝ × ℝ → ℂ}

/-- **The zeros of the sheets are simple.** -/
theorem eventually_exists_hasDerivAt
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hσ : ∀ s, ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → (s, T p) ∈ C → ∃ h, pathDeriv e σ s (T p) h ≠ 0)
    (hk : ∀ s t, k ≠ 0 → (s, T (t, 0)) ∉ C) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (hc : ∀ j, ∃ δ > 0, HasDecay δ (c j)) {d : ℤ}
    (hx : ∀ᶠ s in atTop, ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius / 2 → σ (ς * s) (T p) =
      orbitSpinor (exp (2 * Real.pi * I * d * p.1 / T.period) * endPolynomial T c s p)) {ν S : ℝ}
    {a : Fin m → ℂ → ℂ} (ha : HasSheets T ν ς S c a) {F : ℝ × ℝ × ℂ → ℂ}
    (hF : ∀ x : ℝ × ℝ × ℂ, ‖x.2.2‖ < T.radius → ContDiffAt ℝ ∞ F x ∧
      σ x.1 (T x.2) = orbitSpinor (F x * x.2.2 ^ k) ∧ (F x = 0 ↔ (x.1, T x.2) ∈ C)) :
    ∀ᶠ s in atTop, ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius / 2 → F (ς * s, p) = 0 →
      ∃ b ≠ 0, HasDerivAt (fun z => F (ς * s, p.1, z)) b p.2 := by
  have hςς (s : ℝ) : ς * (ς * s) = s := by rcases hς with rfl | rfl <;> ring
  obtain ⟨s₀, h1⟩ := eventually_atTop.1 ((hx.and (eventually_gt_atTop S)).and
    (eventually_norm_lt_of_endPolynomial_eq_zero (T := T) hc))
  filter_upwards [eventually_gt_atTop s₀] with s hs p hp h0
  have hp' : ‖p.2‖ < T.radius := hp.trans (by linarith [T.radius_pos])
  obtain ⟨hF1, hF2, hF3⟩ := hF (ς * s, p) hp'
  have hpC := hF3.1 h0
  -- the section near the point as a product
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℂ, E = fun t : ℝ => exp (-(ν * t * I)) := ⟨_, rfl⟩
  set g : Fin m → ℝ × ℝ × ℂ → ℂ := fun j y =>
    E y.2.1 * y.2.2 - a j ⟨ς * y.1, ς * y.2.1⟩ with hg
  set θ : ℝ × ℝ × ℂ → ℂ := fun y =>
    exp (2 * Real.pi * I * d * y.2.1 / T.period) * exp (m * ν * y.2.1 * I) with hθ
  have h2 : ∀ᶠ y in 𝓝 (ς * s, p), F y * y.2.2 ^ k = θ y * ∏ j, g j y := by
    have h3 {y : ℝ × ℝ × ℂ} (hy : s₀ ≤ ς * y.1) (hy' : ‖y.2.2‖ < T.radius / 2) :
        F y * y.2.2 ^ k = exp (2 * Real.pi * I * d * y.2.1 / T.period) *
          endPolynomial T c (ς * y.1) y.2 := by
      have h4 := (h1 _ hy).1.1 y.2 hy'
      rw [hςς, (hF y (by linarith [T.radius_pos])).2.1] at h4
      exact orbitSpinor_injective h4
    have h4 : ‖p.2‖ < T.radius / 6 := by
      refine (h1 s hs.le).2 p hp' ?_
      have h5 := h3 (y := (ς * s, p)) (by simpa [hςς] using hs.le) hp
      rw [h0, zero_mul, hςς] at h5
      exact (mul_eq_zero.1 h5.symm).resolve_left (exp_ne_zero _)
    filter_upwards [(continuous_const.mul continuous_fst).continuousAt.eventually_const_lt
      (show s₀ < ς * (ς * s, p).1 by rwa [hςς]), (continuous_snd.comp
      continuous_snd).norm.continuousAt.eventually_lt_const (show ‖(ς * s, p).2.2‖ < _ from h4)]
      with y hy hy'
    have hy'' : ‖y.2.2‖ < T.radius / 6 := hy'
    have h5 := ha.eval_eq (ς * y.1) y.2.1 y.2.2 (h1 _ hy.le).1.2
    rw [h3 hy.le (by linarith [T.radius_pos]), endPolynomial,
      T.cutoff_eq_one (by simpa using (by linarith : 2 * ‖y.2.2‖ ≤ T.radius / 3)),
      one_smul]
    simp only [hθ, hg, hE]
    rw [sheetPolynomial, eval_prod] at h5
    simp only [eval_sub, eval_X, eval_C, ofReal_one, one_mul] at h5
    rw [h5]
    simp only [mul_assoc]
    rw [← mul_assoc (exp (m * _)), ← Complex.exp_add, add_neg_cancel, exp_zero, one_mul]
  have h3 (j) : DifferentiableAt ℝ (g j) (ς * s, p) ∧
      ∀ w, fderiv ℝ (g j) (ς * s, p) (0, 0, w) = E p.1 * w := by
    set M : ℝ × ℝ × ℂ →L[ℝ] ℂ := ς • (ofRealCLM ∘L .fst ℝ ℝ (ℝ × ℂ)) +
      (ς * I) • (ofRealCLM ∘L .fst ℝ ℝ ℂ ∘L .snd ℝ ℝ (ℝ × ℂ)) with hM
    have hM' (y : ℝ × ℝ × ℂ) : M y = ⟨ς * y.1, ς * y.2.1⟩ := by
      apply Complex.ext <;> simp [hM]
    have h4 : DifferentiableAt ℂ (a j) (M (ς * s, p)) := by
      refine (ha.isSheets.differentiableOn j).differentiableAt
        ((isOpen_lt continuous_const continuous_re).mem_nhds ?_)
      simpa [hM', hςς] using (h1 s hs.le).1.2
    have h5 := (h4.hasFDerivAt.restrictScalars ℝ).comp (ς * s, p) M.hasFDerivAt
    have h6 : DifferentiableAt ℝ E p.1 := by
      rw [hE]
      fun_prop
    have h7 : HasFDerivAt (fun y : ℝ × ℝ × ℂ => y.2) (.snd ℝ ℝ (ℝ × ℂ)) (ς * s, p) :=
      hasFDerivAt_snd
    have h8 := ((HasFDerivAt.comp (g := E) (ς * s, p) h6.hasFDerivAt h7.fst).mul h7.snd).sub h5
    have h9 : g j = fun y => E y.2.1 * y.2.2 - a j (M y) := funext fun y => by rw [hM']
    rw [h9]
    refine ⟨h8.differentiableAt, fun w => ?_⟩
    refine (congrArg (fun L : ℝ × ℝ × ℂ →L[ℝ] ℂ => L (0, 0, w)) h8.fderiv).trans ?_
    simp [hM]
  -- the product has a derivative, so that only one factor vanishes
  have h4 : DifferentiableAt ℝ θ (ς * s, p) := by
    simp only [hθ]
    fun_prop
  have h5 : DifferentiableAt ℝ (fun y => ∏ j, g j y) (ς * s, p) :=
    (HasFDerivAt.finsetProd fun j _ => (h3 j).1.hasFDerivAt).differentiableAt
  have h6 : θ (ς * s, p) ≠ 0 := mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)
  have h7 : ∏ j, g j (ς * s, p) = 0 := by
    have h8 := h2.self_of_nhds
    rw [h0, zero_mul] at h8
    exact (mul_eq_zero.1 h8.symm).resolve_left h6
  have h8 : fderiv ℝ (fun y => ∏ j, g j y) (ς * s, p) ≠ 0 := fun h8 => by
    obtain ⟨h, h9⟩ := hσ _ _ hp' hpC
    have h10 : (fun x : ℝ × ℝ × ℂ => σ x.1 (T x.2)) =ᶠ[𝓝 (ς * s, p)]
        fun y => orbitSpinor (θ y * ∏ j, g j y) := by
      filter_upwards [h2, (continuous_snd.comp continuous_snd).norm.continuousAt.eventually_lt_const
        (show ‖(ς * s, p).2.2‖ < _ from hp')] with y hy hy'
      rw [(hF y hy').2.1, hy]
    have h11 := fderiv_orbitSpinor (h4.mul h5)
    refine h9 ((pathDeriv_tube (he := he) (q := (ς * s, p)) T hp'
      (h11.1.congr_of_eventuallyEq h10) h).trans ?_)
    rw [h10.fderiv_eq]
    refine (h11.2 _).trans ((congrArg orbitSpinor (fderiv_mul_of_eq_zero h4 h5 h7 _)).trans ?_)
    rw [h8]
    exact norm_eq_zero.1 ((norm_orbitSpinor _).trans (by simp))
  obtain ⟨b, hb, h9⟩ := exists_fderiv_prod_eq_mul (fun j => (h3 j).1) (L := fun w => (0, 0, w))
    (a := E p.1) (by rw [hE]; exact exp_ne_zero _) (fun j => (h3 j).2) h7 h8
  have h10 : p.2 ^ k ≠ 0 := fun h10 => by
    obtain ⟨h11, h12⟩ := pow_eq_zero_iff'.1 h10
    exact hk (ς * s) p.1 h12 (by rwa [← h11])
  have h11 (w : ℂ) : p.2 ^ k * fderiv ℝ F (ς * s, p) (0, 0, w) = θ (ς * s, p) * (b * w) := by
    have h12 : DifferentiableAt ℝ (fun y : ℝ × ℝ × ℂ => y.2.2 ^ k) (ς * s, p) := by fun_prop
    rw [← h9, ← fderiv_mul_of_eq_zero h4 h5 h7, ← Filter.EventuallyEq.fderiv_eq h2,
      ← fderiv_mul_of_eq_zero h12 (hF1.differentiableAt (by simp)) h0]
    simp only [mul_comm]
  refine ⟨(p.2 ^ k)⁻¹ * (θ (ς * s, p) * b), mul_ne_zero (inv_ne_zero h10) (mul_ne_zero h6 hb),
    (hasDerivAt_disc_iff (q := (ς * s, p)) (hF1.differentiableAt (by simp))).2 fun w => ?_⟩
  rw [mul_assoc, mul_assoc, ← h11, inv_mul_cancel_left₀ h10]

end SeibergWitten.VortexSurface
