/-
The energy of the connection zero for one-forms that differ by a differential.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowthRules
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VacuumFlux
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Variant

/-!
# The energy of the connection zero and differentials

The vacua of an exact field have no flux for a function that vanishes to the second order at the
zeros of the field, because near the zeros we can replace it by zero. So the energy of the
connection zero does not change if we add the differential of such a function to the one-form.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.field_eq_of_differential`: the field.
* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.isZeroEnergy`: the energy.
-/

open Manifold MeasureTheory MonopoleFloer SeibergWitten.LargeField Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {G : ExactField o}

/-- The field does not change if we add a differential to the one-form. -/
theorem ExactField.field_eq_of_differential {G' : ExactField o} (h : G'.frame = G.frame)
    {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hG : G'.form = G.form + differential (𝓡 3) f) :
    G'.field = G.field := funext₂ fun x k => by
  rw [G.field_apply, G'.field_apply, h, hG,
    extDeriv_add G.isSmoothForm (isSmoothForm_differential hf), differential,
    extDeriv_extDeriv (isSmoothForm_functionForm hf), add_zero]

variable (G) in
private theorem ExactField.continuous_gradient {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    Continuous (G.gradient f) := continuous_pi fun k =>
  (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn G.isFrame k) hf).continuous

variable [CompactSpace M] [T2Space M]

/-- Near a function that vanishes to the second order on a closed set there are functions that
vanish near this set. -/
private theorem ExactField.exists_norm_gradient_sub_le {u : M → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) {Z : Set M} (hZ : IsClosed Z)
    (h0 : ∀ x ∈ Z, u x = 0 ∧ G.gradient u x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x ∈ Z, ∀ᶠ y in 𝓝 x, f y = 0) ∧
      ∀ x, ‖G.gradient u x - G.gradient f x‖ ≤ δ := by
  -- a bounded function on the line that is the identity near zero
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ (t : ℝ) : ℝ := t * b t
  have hφ : ContDiff ℝ ∞ φ := contDiff_id.mul b.contDiff
  have hφc : HasCompactSupport φ := b.hasCompactSupport.mul_left
  obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨D, hD⟩ := (hφ.continuous_deriv (by simp)).bounded_above_of_compact_support hφc.deriv
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  -- a function with support near the closed set
  have hU : IsOpen {x | ‖G.gradient u x‖ < δ / (2 * (D + 1))} :=
    isOpen_lt (G.continuous_gradient hu).norm continuous_const
  have hZU : Z ⊆ {x | ‖G.gradient u x‖ < δ / (2 * (D + 1))} := fun x hx => by
    simp only [mem_ofPred_eq, (h0 x hx).2, norm_zero]
    positivity
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) (𝓡 3) hZ
    (hU.interior_eq.symm ▸ hZU)
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    (G.continuous_gradient χ.contMDiff).continuousOn
  obtain ⟨ε, hε, hεK⟩ : ∃ ε > 0, ε * (C * |K|) ≤ δ / 2 := by
    refine ⟨δ / (2 * (C * |K| + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_nonneg hC0 (abs_nonneg K)]
  let θ (t : ℝ) : ℝ := ε * φ (t / ε)
  have hθ (t : ℝ) : HasDerivAt θ (deriv φ (t / ε)) t := by
    have h1 := ((hφ.differentiable (by simp) (t / ε)).hasDerivAt.comp t
      ((hasDerivAt_id t).div_const ε)).const_mul ε
    exact h1.congr_deriv (by field_simp)
  have hθu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => θ (u x) :=
    (contDiff_const.mul (hφ.comp (contDiff_id.div_const ε))).comp_contMDiff hu
  have hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => χ x * θ (u x) := χ.contMDiff.mul hθu
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => u x - χ x * θ (u x) := hu.sub hp
  refine ⟨_, hf, fun x hx => ?_, fun x => ?_⟩
  · have h1 : ∀ᶠ y in 𝓝 x, |u y| < ε :=
      hu.continuous.abs.continuousAt.eventually (gt_mem_nhds (by simpa [(h0 x hx).1]))
    filter_upwards [h1, eventually_nhdsSet_iff_forall.1 hχ1 x hx] with y hy hy'
    have h2 : b (u y / ε) = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hε.le,
        div_le_one hε]
      exact hy.le)
    simp [hy', θ, φ, h2, mul_div_cancel₀ _ hε.ne']
  · have h1 := G.gradient_add hf hp x
    simp only [sub_add_cancel] at h1
    have h2 : G.gradient (fun x => χ x * θ (u x)) x =
        (χ x * deriv φ (u x / ε)) • G.gradient u x + θ (u x) • G.gradient χ x := funext fun k => by
      refine (frameDeriv_mul_of_contMDiff χ.contMDiff hθu k x).trans ?_
      rw [FrameHodge.frameDeriv_comp_fderiv (hu.mdifferentiableAt (by simp))
        (hθ _).differentiableAt, (hθ _).hasFDerivAt.fderiv]
      simp [gradient]
      ring
    rw [h1, add_sub_cancel_left, h2]
    refine (norm_add_le _ _).trans ((add_le_add (b := δ / 2) (d := δ / 2) ?_ ?_).trans_eq
      (add_halves δ))
    · rw [norm_smul, norm_mul, Real.norm_of_nonneg (hχI x).1]
      by_cases h3 : ‖G.gradient u x‖ < δ / (2 * (D + 1))
      · refine (mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (hχI x).2).trans (hD _)) h3.le
          (norm_nonneg _) hD0).trans ?_
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
      · rw [hχ0 x h3, zero_mul, zero_mul]
        positivity
    · rw [norm_smul, norm_mul, Real.norm_of_nonneg hε.le, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (hC _) ((hK x trivial).trans (le_abs_self K))
        (norm_nonneg _) hC0) hε.le).trans hεK

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M}

/-- A function that vanishes to the second order at the zeros has no flux. -/
private theorem PlugField.IsVariant.integral_gradient_dotProduct [MeasurableSpace M] [BorelSpace M]
    (h : F.IsVariant A G E μ) {n : M → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {W : M → Fin 3 → ℝ} {τ : M → Fin 3 → Fin 3 → ℝ}
    (hW : IsVacuumData G.isFrame (fun x => G.vector (n x) x) G.field W τ)
    (hWi : Integrable W (frameVolume G.frame)) {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hf0 : ∀ x, G.field x = 0 → f x = 0 ∧ G.gradient f x = 0) :
    ∫ x, G.gradient f x ⬝ᵥ W x ∂frameVolume G.frame = 0 := by
  set w := ∫ x, ‖W x‖ ∂frameVolume G.frame
  have hw : 0 ≤ w := integral_nonneg fun x => norm_nonneg _
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
  obtain ⟨f', hf', hf'0, hff'⟩ := ExactField.exists_norm_gradient_sub_le hf
    (isClosed_eq G.contMDiff.continuous continuous_const) hf0 (δ := ε / (3 * (w + 1)))
    (by positivity)
  have hs (j : Fin g ⊕ Fin g) : Sum.elim (fun _ => (-1 : SignType)) (fun _ => 1) j ≠ 0 ∧
      G.IsSimpleZero (Sum.elim (fun _ => -1) (fun _ => 1) j)
        (Sum.elim (fun i => F.lower i 0) (fun i => F.upper i 0) j) := by
    obtain i | i := j
    exacts [⟨by simp, h.isSimpleZero_lower i⟩, ⟨by simp, h.isSimpleZero_upper i⟩]
  have h1 := G.integral_gradient_dotProduct h.injective_zero hs (fun x hx => by
    obtain ⟨i, hi | hi⟩ := h.eq_of_field_eq_zero x hx
    exacts [⟨.inl i, hi⟩, ⟨.inr i, hi⟩]) hn hn1 hW hWi hf' fun j => by
      have h1 := hf'0 _ (hs j).2.1
      exact h1.mono fun x hx => hx.trans h1.self_of_nhds.symm
  simp only [(hf'0 _ (hs _).2.1).self_of_nhds, mul_zero, Finset.sum_const_zero] at h1
  have h2 := integral_sub (integrable_dotProduct (G.continuous_gradient hf) hWi)
    (integrable_dotProduct (G.continuous_gradient hf') hWi)
  rw [h1, sub_zero] at h2
  rw [zero_add, ← h2]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (g := fun x => ε / (w + 1) * ‖W x‖) (.of_forall fun x => abs_nonneg _) (hWi.norm.const_mul _)
    (.of_forall fun x => ?_)).trans ?_)
  · simp only [← sub_dotProduct]
    refine (abs_dotProduct_le _ _).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hff' x) zero_le_three).trans_eq
      ?_) (norm_nonneg _)
    field_simp
  · rw [integral_const_mul, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

/-- **The energy of the connection zero** stays the same if we add the differential of a function to
the one-form. -/
theorem PlugField.IsVariant.isZeroEnergy (h : F.IsVariant A G E μ) {G₀ : ExactField o}
    (hG₀ : G₀.frame = G.frame) {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hG : G.form = G₀.form + differential (𝓡 3) f)
    (hf0 : ∀ x, G.field x = 0 → f x = 0 ∧ differential (𝓡 3) f x = 0) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {e : ℝ}
    (he : G₀.IsZeroEnergy n e) : G.IsZeroEnergy n e := by
  borelize M
  have hfield : G₀.field = G.field := (ExactField.field_eq_of_differential hG₀.symm hf hG).symm
  obtain ⟨W, τ, hW, hWi, he⟩ := he
  obtain ⟨hW, hWi, he⟩ : IsVacuumData G.isFrame (fun x => G.vector (n x) x) G.field W τ ∧
      Integrable W (frameVolume G.frame) ∧ VortexLine.energy G.isFrame (fun x => G.vector (n x) x)
        (fun x k => G₀.form x fun _ => G.frame k x) W 0 = e := by
    obtain ⟨_, _, _, _, _, _, _⟩ := G
    obtain ⟨_, _, _, _, _, _, _⟩ := G₀
    subst hG₀ hfield
    exact ⟨hW, hWi, he⟩
  have hd := G.direction_eq hn1
  let κ := starCurvature G.isFrame (fun x => G.vector (n x) x) 0
  have hκ (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => κ x k :=
    (isSmoothFunctionFamily_starCurvature (hd.symm ▸ hn)
      (isSmoothFunctionFamily_const (P := ℝ) contMDiff_const) k).contMDiff 0
  have hκi : Integrable κ (frameVolume G.frame) :=
    .of_eval fun k => integrable_frameVolume G.isFrame (hκ k).continuous
  have hg := G.continuous_gradient hf
  have hfg (x : M) (k : Fin 3) : differential (𝓡 3) f x (fun _ => G.frame k x) =
      G.gradient f x k := by
    have h1 := differential_apply (hf.mdifferentiable (by simp) x) (G.frame k x)
    rwa [show ![G.frame k x] = fun _ => G.frame k x by ext i; fin_cases i; rfl] at h1
  have h1 : ∫ x, G.gradient f x ⬝ᵥ (W x - κ x) ∂frameVolume G.frame = 0 := by
    simp only [dotProduct_sub]
    rw [integral_sub (integrable_dotProduct hg hWi) (integrable_dotProduct hg hκi),
      h.integral_gradient_dotProduct hn hn1 hW hWi hf fun x hx => ⟨(hf0 x hx).1, funext fun k => by
        rw [← hfg, (hf0 x hx).2]
        rfl⟩, zero_sub, neg_eq_zero]
    exact (integral_sum_frameDeriv_mul_eq_zero G.isFrame hf hκ (sum_frameDeriv_starCurvature
      (hd.symm ▸ hn) (fun x => by rw [hd, hn1]) contMDiff_const)).2
  have h2 (x : M) : (fun k => G₀.form x fun _ => G.frame k x) =
      (fun k => G.form x fun _ => G.frame k x) - G.gradient f x := funext fun k => by
    rw [Pi.sub_apply, ← hfg, hG]
    exact (add_sub_cancel_right _ _).symm
  have h3 := integral_sub (integrable_dotProduct G.contMDiff_form.continuous (hWi.sub hκi))
    (integrable_dotProduct hg (hWi.sub hκi))
  refine ⟨W, τ, hW, hWi, he ▸ ?_⟩
  simp only [VortexLine.energy, h2, sub_dotProduct]
  exact congrArg _ (h3.trans ((congrArg _ h1).trans (sub_zero _))).symm

end SeibergWitten.HeegaardPlug
