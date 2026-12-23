/-
Stokes' theorem for two-forms on the product of the line with a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentExtension
import Canon.Lemmas.SeibergWitten.MovingPath.WedgeIntegral

/-!
# Stokes' theorem in coordinates

The derivative of a one-form on `ℝ × Y`, given by its components in a frame, is in coordinates the
derivative of the one-form in coordinates. So the integral of its product with a two-form that is
closed in these coordinates is zero, if the one-form has compact support.

## Main results

* `SeibergWitten.MovingPath.ofOneForm_apply_boxDeriv`: the derivative in coordinates.
* `SeibergWitten.MovingPath.integral_wedge_of_isBox`: Stokes' theorem.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The one-form `f dt + a` in coordinates, where `a` is given by its components. -/
def boxOneForm (f : ℝ → Y → ℝ) (a : ℝ → Y → Fin 3 → ℝ) (Φ : ℂ × ℂ → ℝ × Y) (p : ℂ × ℂ) :
    ℂ × ℂ →L[ℝ] ℝ :=
  f (Φ p).1 (Φ p).2 • boxComponent he Φ p none +
    ∑ k, a (Φ p).1 (Φ p).2 k • boxComponent he Φ p (some k)

variable {f : ℝ → Y → ℝ} {α : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {Φ : ℂ × ℂ → ℝ × Y} {p : ℂ × ℂ} {W : Set (ℂ × ℂ)}

/-- The derivative of a one-form in coordinates. -/
theorem ofOneForm_apply_boxDeriv [CompactSpace Y] [T2Space Y] (hf : IsSmoothFunctionFamily f)
    (hα : IsSmoothFunctionFamily fun t => formField e (α t)) (hW : IsOpen W)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W) (hp : p ∈ W) (x y : ℂ × ℂ) :
    (PathForm.ofOneForm e f α).apply he (Φ p) (boxDeriv Φ p x) (boxDeriv Φ p y) =
      fderiv ℝ (boxOneForm he f (fun t => formField e (α t)) Φ) p x y -
        fderiv ℝ (boxOneForm he f (fun t => formField e (α t)) Φ) p y x := by
  have hΦ' : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p :=
    (hΦ.contMDiffAt (hW.mem_nhds hp)).mdifferentiableAt (by simp)
  have hX (i : Option (Fin 3)) : DifferentiableAt ℝ (fun q => boxComponent he Φ q i) p :=
    ((contDiffOn_boxComponent he hW hΦ i).contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)
  have hak (k : Fin 3) : IsSmoothFunctionFamily fun t y => formField e (α t) y k :=
    contMDiff_pi_space.1 hα k
  have h0 := ((hasFDerivAt_comp_box he hf hΦ').smul (hX none).hasFDerivAt).add
    (HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
      (hasFDerivAt_comp_box he (hak k) hΦ').smul (hX (some k)).hasFDerivAt)
  have h1 (x y : ℂ × ℂ) : fderiv ℝ (boxOneForm he f (fun t => formField e (α t)) Φ) p x y = _ :=
    congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ => L x y) h0.fderiv
  have h2 (k : Fin 3) := fderiv_boxComponent_sub he hW hΦ hp k x y
  have h3 : fderiv ℝ (fun q => boxComponent he Φ q none) p x y =
      fderiv ℝ (fun q => boxComponent he Φ q none) p y x := by
    have h4 : ContDiffAt ℝ ∞ (fun q => (Φ q).1) p :=
      (contMDiffOn_iff_contDiffOn.1 (contMDiff_fst.comp_contMDiffOn hΦ)).contDiffAt
        (hW.mem_nhds hp)
    exact (h4.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)) x y
  have h4 (k : Fin 3) := (frameCurl_formField he
    (isSmoothForm_of_formField he (hα.contMDiff (Φ p).1)) k (Φ p).2).symm
  have h5 (k : Fin 3) := structureFunction_swap he 0 1 k (Φ p).2
  have h6 (k : Fin 3) := structureFunction_swap he 0 2 k (Φ p).2
  have h7 (k : Fin 3) := structureFunction_swap he 1 2 k (Φ p).2
  have h8 : (PathForm.ofOneForm e f α).apply he (Φ p) (boxDeriv Φ p x) (boxDeriv Φ p y) =
      boxComponent he Φ p none x * ((fun k => deriv (fun s => formField e (α s) (Φ p).2 k) (Φ p).1 -
        frameDeriv e k (f (Φ p).1) (Φ p).2) ⬝ᵥ fun k => boxComponent he Φ p (some k) y) -
      boxComponent he Φ p none y * ((fun k => deriv (fun s => formField e (α s) (Φ p).2 k) (Φ p).1 -
        frameDeriv e k (f (Φ p).1) (Φ p).2) ⬝ᵥ fun k => boxComponent he Φ p (some k) x) +
      curlField e (α (Φ p).1) (Φ p).2 ⬝ᵥ ((fun k => boxComponent he Φ p (some k) x) ⨯₃
        fun k => boxComponent he Φ p (some k) y) := rfl
  have h9 (i k : Fin 3) : structureFunction he i i k (Φ p).2 = 0 :=
    self_eq_neg.1 (structureFunction_swap he i i k (Φ p).2)
  rw [h8, h1, h1]
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, h4, frameCurl,
    FurtherProofs.MonopoleKnot.pathDeriv, Fintype.sum_option, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul] at h2 ⊢
  have h20 := h2 0
  have h21 := h2 1
  have h22 := h2 2
  simp only [show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl,
    show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl, zero_add, h9, h5, h6, h7]
    at h20 h21 h22 ⊢
  clear h0 h1 h2 h4 h5 h6 h7 h8 h9 hX hak
  linear_combination (-f (Φ p).1 (Φ p).2) * h3 - formField e (α (Φ p).1) (Φ p).2 0 * h20 -
    formField e (α (Φ p).1) (Φ p).2 1 * h21 - formField e (α (Φ p).1) (Φ p).2 2 * h22

include he in
/-- The derivative of a one-form is zero where the one-form is. -/
theorem ofOneForm_apply_eq_zero (hα : IsSmoothFunctionFamily fun t => formField e (α t)) {t : ℝ}
    {y : Y} (h0 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), f p.1 p.2 = 0 ∧ α p.1 p.2 = 0) :
    (PathForm.ofOneForm e f α).1 t y = 0 ∧ (PathForm.ofOneForm e f α).2 t y = 0 := by
  have h1 : ∀ᶠ s in 𝓝 t, α s y = 0 :=
    ((Continuous.prodMk_left y).continuousAt.eventually h0).mono fun s hs => hs.2
  have h2 : ∀ᶠ x in 𝓝 y, f t x = 0 ∧ α t x = 0 :=
    (Continuous.prodMk_right t).continuousAt.eventually h0
  constructor <;> funext k
  · have h3 : deriv (fun s => formField e (α s) y k) t = 0 :=
      (EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) (h1.mono fun s hs => by
        rw [formField, hs]; rfl)).trans (deriv_const _ _)
    have h4 : frameDeriv e k (f t) y = 0 := frameDeriv_eq_zero_of_notMem_tsupport e k
      (notMem_tsupport_iff_eventuallyEq.2 (h2.mono fun x hx => hx.1))
    exact (congrArg₂ (· - ·) h3 h4).trans (sub_zero 0)
  · change curlField e (α t) y k = 0
    rw [← frameCurl_formField he (isSmoothForm_of_formField he (hα.contMDiff t)),
      frameCurl_congr he (μ' := fun _ _ => 0) fun l => h2.mono fun x hx => by
        rw [formField, hx.2]; rfl]
    simp [frameCurl, frameDeriv_fun_const]

include he in
/-- The derivative of a sum of one-forms. -/
theorem ofOneForm_add {f' : ℝ → Y → ℝ}
    {α' : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hf : IsSmoothFunctionFamily f)
    (hf' : IsSmoothFunctionFamily f') (hα : IsSmoothFunctionFamily fun t => formField e (α t))
    (hα' : IsSmoothFunctionFamily fun t => formField e (α' t)) :
    PathForm.ofOneForm e (fun t y => f t y + f' t y) (fun t y => α t y + α' t y) =
      PathForm.ofOneForm e f α + PathForm.ofOneForm e f' α' := by
  have h1 (t : ℝ) (k : Fin 3) (y : Y) :
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => formField e (α t) y k) y :=
    (contMDiff_pi_space.1 (hα.contMDiff t) k).mdifferentiableAt (by simp)
  have h1' (t : ℝ) (k : Fin 3) (y : Y) :
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => formField e (α' t) y k) y :=
    (contMDiff_pi_space.1 (hα'.contMDiff t) k).mdifferentiableAt (by simp)
  have h2 (t : ℝ) : IsSmoothForm (𝓡 3) (α t) := isSmoothForm_of_formField he (hα.contMDiff t)
  have h2' (t : ℝ) : IsSmoothForm (𝓡 3) (α' t) := isSmoothForm_of_formField he (hα'.contMDiff t)
  have h3 (t : ℝ) : IsSmoothForm (𝓡 3) fun y => α t y + α' t y :=
    isSmoothForm_of_formField he ((hα.contMDiff t).add (hα'.contMDiff t))
  refine Prod.ext ?_ ?_ <;> ext t y k
  · have h5 : deriv (fun s => formField e (α s) y k + formField e (α' s) y k) t = _ :=
      deriv_fun_add (differentiableAt_pi.1 (hα.differentiableAt y t) k)
        (differentiableAt_pi.1 (hα'.differentiableAt y t) k)
    have h6 := frameDeriv_fun_add (e := e) k ((hf.contMDiff t).mdifferentiableAt (x := y) (by simp))
      ((hf'.contMDiff t).mdifferentiableAt (by simp))
    exact (congrArg₂ (· - ·) h5 h6).trans (add_sub_add_comm _ _ _ _)
  · change curlField e (fun y => α t y + α' t y) y k =
      curlField e (α t) y k + curlField e (α' t) y k
    rw [← frameCurl_formField he (h3 t), ← frameCurl_formField he (h2 t),
      ← frameCurl_formField he (h2' t)]
    have h7 (i j : Fin 3) := frameDeriv_fun_add (e := e) i (h1 t j y) (h1' t j y)
    have h8 (y : Y) (k : Fin 3) : formField e (fun y => α t y + α' t y) y k =
      formField e (α t) y k + formField e (α' t) y k := rfl
    simp only [h8, frameCurl, h7, mul_add, Finset.sum_add_distrib]
    ring

/-- Stokes' theorem for forms in coordinates. -/
private theorem setIntegral_wedgePairing [CompactSpace Y] [T2Space Y] (hW : IsOpen W)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W) (hinj : InjOn Φ W)
    {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (hτ : ContDiffOn ℝ 1 τ W)
    (hd : ∀ x ∈ W, _root_.extDeriv τ x = 0) (hf : IsSmoothFunctionFamily f)
    (hα : IsSmoothFunctionFamily fun t => formField e (α t)) {χ : ℝ → Y → ℝ}
    (hχ : IsSmoothFunctionFamily χ) {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hKW : K ⊆ W)
    (hχK : ∀ p ∉ Φ '' K, χ p.1 p.2 = 0) : ∫ p in W, wedgePairing
      (fun u v => (PathForm.ofOneForm e (fun t y => χ t y * f t y) fun t y => χ t y • α t y).apply
        he (Φ p) (boxDeriv Φ p u) (boxDeriv Φ p v)) (fun u v => τ p ![u, v]) = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : ℂ × ℂ → ℝ, g = W.indicator fun p => χ (Φ p).1 (Φ p).2 := ⟨_, rfl⟩
  have g1 (p : ℂ × ℂ) (hp : p ∈ W) : g =ᶠ[𝓝 p] fun p => χ (Φ p).1 (Φ p).2 :=
    hg ▸ eqOn_indicator.eventuallyEq_of_mem (hW.mem_nhds hp)
  have g0 (p : ℂ × ℂ) (hp : p ∉ K) : g p = 0 := by
    rw [hg]
    by_cases h1 : p ∈ W
    · rw [indicator_of_mem h1]
      exact hχK _ fun ⟨q, hq, h2⟩ => hp (hinj (hKW hq) h1 h2 ▸ hq)
    · exact indicator_of_notMem h1 _
  have g2 : tsupport g ⊆ K := closure_minimal
    (fun p (hp : g p ≠ 0) => by_contra fun h1 => hp (g0 p h1)) hK.isClosed
  have g3 : ContDiff ℝ 1 g := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p ∈ W
    · exact (((contDiffOn_comp_box hχ hΦ).contDiffAt (hW.mem_nhds hp)).of_le
        (by norm_cast)).congr_of_eventuallyEq (g1 p hp)
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 fun h1 =>
        hp (hKW (g2 h1)))
  obtain ⟨β, hβ⟩ : ∃ β, β = boxOneForm he f (fun t => formField e (α t)) Φ := ⟨_, rfl⟩
  have w1 : ContDiffOn ℝ 1 β W := by
    have h1 (k : Fin 3) : IsSmoothFunctionFamily fun t y => formField e (α t) y k :=
      contMDiff_pi_space.1 hα k
    have h2 : ContDiffOn ℝ ∞ β W := hβ ▸
      ((contDiffOn_comp_box hf hΦ).smul (contDiffOn_boxComponent he hW hΦ none)).add
        (ContDiffOn.sum fun k _ => (contDiffOn_comp_box (h1 k) hΦ).smul
          (contDiffOn_boxComponent he hW hΦ (some k)))
    exact h2.of_le (by norm_cast)
  have hf' : IsSmoothFunctionFamily fun t y => χ t y * f t y := hχ.mul hf
  have hα' : IsSmoothFunctionFamily fun t => formField e fun y => χ t y • α t y := hχ.smul hα
  have h2 := (integral_wedgePairing hW hτ hd g3 (.intro hK g0) (g2.trans hKW) w1).2
  refine (setIntegral_congr_fun hW.measurableSet fun p hp => ?_).trans
    ((setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_).trans h2)
  · refine congrArg (wedgePairing · _) (funext₂ fun x y => ?_)
    rw [ofOneForm_apply_boxDeriv he hf' hα' hW hΦ hp]
    have h3 : boxOneForm he (fun t y => χ t y * f t y) (fun t => formField e fun y => χ t y • α t y)
        Φ =ᶠ[𝓝 p] g • β := by
      filter_upwards [g1 p hp] with q hq
      rw [Pi.smul_apply', hq, hβ, boxOneForm, boxOneForm, smul_add, Finset.smul_sum, smul_smul]
      exact congrArg₂ _ rfl (Finset.sum_congr rfl fun k _ => (smul_smul _ _ _).symm)
    have h4 := (g3.differentiable one_ne_zero p).hasFDerivAt.smul
      ((w1.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
    rw [(h4.congr_of_eventuallyEq h3).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul]
    ring
  · have h3 : g =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h1 => hp (hKW (g2 h1))
    simp [wedgePairing, h3.self_of_nhds, h3.fderiv_eq]

include he in
/-- **Stokes' theorem** in coordinates. -/
theorem integral_wedge_of_isBox [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] (hW : IsOpen W) (hWc : IsPreconnected W) (hΦ : IsBox (fun _ => .id ℝ _) W Φ
      fun _ => .id ℝ _)
    {τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : ContDiffOn ℝ 1 (boxForm Φ τ) W) (hd : ∀ x ∈ W, _root_.extDeriv (boxForm Φ τ) x = 0)
    (hf : IsSmoothFunctionFamily f) (hα : IsSmoothFunctionFamily fun t => formField e (α t))
    {χ : ℝ → Y → ℝ} (hχ : IsSmoothFunctionFamily χ) {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hKW : K ⊆ W) (hχK : ∀ p ∉ Φ '' K, χ p.1 p.2 = 0) :
    Integrable (fun p : ℝ × Y => (PathForm.ofOneForm e (fun t y => χ t y * f t y)
      fun t y => χ t y • α t y).wedge (.ofForm e τ) p.1 p.2) (volume.prod (frameVolume e)) ∧
    ∫ p : ℝ × Y, (PathForm.ofOneForm e (fun t y => χ t y * f t y)
      fun t y => χ t y • α t y).wedge (.ofForm e τ) p.1 p.2 ∂(volume.prod (frameVolume e)) = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hKc : IsCompact (Φ '' K) := hK.image_of_continuousOn (hΦ.contMDiffOn.continuousOn.mono hKW)
  have hf' : IsSmoothFunctionFamily fun t y => χ t y * f t y := hχ.mul hf
  have hα' : IsSmoothFunctionFamily fun t => formField e fun y => χ t y • α t y := hχ.smul hα
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = PathForm.ofOneForm e (fun t y => χ t y * f t y)
    fun t y => χ t y • α t y := ⟨_, rfl⟩
  have h0 (p : ℝ × Y) (hp : p ∉ Φ '' K) : θ.1 p.1 p.2 = 0 ∧ θ.2 p.1 p.2 = 0 := by
    rw [hθ]
    refine ofOneForm_apply_eq_zero he hα' ?_
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hp] with q hq
    simp [hχK q hq]
  obtain ⟨R, hR⟩ := hKc.exists_bound_of_continuousOn continuous_fst.continuousOn
  have hθt : θ.IsTest := hθ ▸ isTest_ofOneForm he hf' hα' ⟨R + 1, fun t ht => by
    have h1 (y : Y) : χ t y = 0 := hχK (t, y) fun h2 => by
      have h3 := hR _ h2
      rw [Real.norm_eq_abs] at h3
      linarith
    exact ⟨funext fun y => by simp [h1], funext fun y => by simp [h1]⟩⟩
  rw [← hθ]
  have hdet (p : ℂ × ℂ) (hp : p ∈ W) : (boxMatrix he Φ p).det ≠ 0 :=
    (isUnit_det_boxMatrix he (hΦ.injective_boxDeriv p hp)).ne_zero
  have hdc := continuousOn_det_boxMatrix he hW hΦ.contMDiffOn
  have hw (p : ℂ × ℂ) : (boxMatrix he Φ p).det * θ.wedge (.ofForm e τ) (Φ p).1 (Φ p).2 =
      wedgePairing (fun u v => θ.apply he (Φ p) (boxDeriv Φ p u) (boxDeriv Φ p v))
        fun u v => boxForm Φ τ p ![u, v] := by
    rw [← PathForm.wedgePairing_apply]
    simp only [PathForm.apply_ofForm, boxForm, comp_apply_pair]
  have hwc : Continuous fun p : ℝ × Y => θ.wedge (.ofForm e τ) p.1 p.2 := by
    have c1 (u v : ℂ × ℂ) : ContinuousOn (fun p => boxForm Φ τ p ![u, v]) W :=
      (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![u, v]).continuous.comp_continuousOn
        hτ.continuousOn
    have c2 := PathForm.continuousOn_apply he hW hΦ.contMDiffOn hθt
    have c3 : ContinuousOn (fun p => wedgePairing
        (fun u v => θ.apply he (Φ p) (boxDeriv Φ p u) (boxDeriv Φ p v))
        (fun u v => boxForm Φ τ p ![u, v]) / (boxMatrix he Φ p).det) W := by
      refine ContinuousOn.div ?_ hdc hdet
      unfold wedgePairing
      fun_prop
    have c4 : tsupport (fun p : ℝ × Y => θ.wedge (.ofForm e τ) p.1 p.2) ⊆ Φ '' K :=
      closure_minimal (fun p hp => by_contra fun h1 => hp (by simp [PathForm.wedge, h0 p h1]))
        hKc.isClosed
    refine ContinuousOn.continuous_of_tsupport_subset ?_ (hΦ.chart hW).open_source
      (c4.trans (image_mono hKW))
    refine (c3.comp (hΦ.chart hW).continuousOn fun x hx => (hΦ.chart hW).map_source hx).congr ?_
    rintro _ ⟨p, hp, rfl⟩
    have h5 : hΦ.chart hW (Φ p) = p := (hΦ.chart hW).right_inv hp
    rw [Function.comp_apply, h5, ← hw, mul_div_cancel_left₀ _ (hdet p hp)]
  refine ⟨hwc.integrable_of_hasCompactSupport (.intro hKc fun p hp => by
    simp [PathForm.wedge, h0 p hp]), ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Φ '' W) fun p hp => by
      simp [PathForm.wedge, h0 p fun h => hp (image_mono hKW h)],
    setIntegral_image_eq he hW hΦ.contMDiffOn hW.measurableSet subset_rfl hΦ.injOn
      hΦ.injective_boxDeriv hwc.aestronglyMeasurable.restrict]
  have h1 : ∫ p in W, (boxMatrix he Φ p).det * θ.wedge (.ofForm e τ) (Φ p).1 (Φ p).2 = 0 := by
    simp_rw [hw]
    rw [hθ]
    exact setIntegral_wedgePairing he hW hΦ.contMDiffOn hΦ.injOn hτ hd hf hα hχ hK hKW hχK
  have h2 : (∀ p ∈ W, 0 < (boxMatrix he Φ p).det) ∨ ∀ p ∈ W, (boxMatrix he Φ p).det < 0 := by
    by_contra! h3
    obtain ⟨⟨p, hp, h3⟩, q, hq, h4⟩ := h3
    obtain ⟨x, hx, h5⟩ := hWc.intermediate_value hp hq hdc ⟨h3, h4⟩
    exact hdet x hx h5
  rcases h2 with h2 | h2
  · exact (setIntegral_congr_fun hW.measurableSet fun p hp => by
      simp only [abs_of_pos (h2 p hp), smul_eq_mul]).trans h1
  · refine (setIntegral_congr_fun (g := fun p => -((boxMatrix he Φ p).det *
      θ.wedge (.ofForm e τ) (Φ p).1 (Φ p).2)) hW.measurableSet fun p hp => ?_).trans ?_
    · simp only [abs_of_neg (h2 p hp), smul_eq_mul, neg_mul]
    · rw [integral_neg, h1, neg_zero]

end SeibergWitten.MovingPath
