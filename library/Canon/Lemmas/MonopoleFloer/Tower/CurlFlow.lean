/-
Paths of one-forms on a closed three-manifold that move by minus their curl.
-/
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.MonopoleFloer.Reducible.FiniteZeros
import Canon.Lemmas.MonopoleFloer.Tower.Basic

/-!
# The flow of the curl

A path of one-forms that moves by minus its curl and tends to exact forms at both ends does not
move: the scalar product of the form and its curl falls along the path, from zero to zero.

## Main result

* `MonopoleFloer.HasOneZero.exists_eq_frameDeriv_of_flow`
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {b : ℝ → Y → Fin 3 → ℝ}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The components of a smooth path of one-forms are smooth. -/
private theorem isSmoothFunctionFamily_component (hb : IsSmoothFunctionFamily b) (k : Fin 3) :
    IsSmoothFunctionFamily fun t y => b t y k :=
  hb.clm_comp (ContinuousLinearMap.proj k : (Fin 3 → ℝ) →L[ℝ] ℝ)

/-- The curls of a smooth path of one-forms are smooth. -/
theorem isSmoothFunctionFamily_frameCurl (hb : IsSmoothFunctionFamily b) (k : Fin 3) :
    IsSmoothFunctionFamily fun t => frameCurl he (fun i z => b t z i) k := by
  have hc := isSmoothFunctionFamily_component hb
  exact (((hc _).frameDeriv he _).sub ((hc _).frameDeriv he _)).sub
    (IsSmoothFunctionFamily.sum fun l => IsSmoothFunctionFamily.smul
      (f := fun _ => structureFunction he (k + 1) (k + 2) l)
        ((contMDiff_structureFunction he _ _ l).comp contMDiff_snd) (hc l))

/-- The curl commutes with the derivative in time. -/
theorem deriv_frameCurl (hb : IsSmoothFunctionFamily b) (k : Fin 3) (t : ℝ) (y : Y) :
    deriv (fun s => frameCurl he (fun i z => b s z i) k y) t =
      frameCurl he (fun i z => deriv (fun s => b s z i) t) k y := by
  have hc := isSmoothFunctionFamily_component hb
  have hd (i j : Fin 3) := (((hc j).frameDeriv he i).differentiableAt y t).hasDerivAt
  have h1 := (((hd (k + 1) (k + 2)).sub (hd (k + 2) (k + 1))).sub (HasDerivAt.fun_sum
    (u := Finset.univ) fun l _ => ((hc l).differentiableAt y t).hasDerivAt.const_mul
      (structureFunction he (k + 1) (k + 2) l y))).deriv
  refine h1.trans ?_
  rw [deriv_frameDeriv (hc _), deriv_frameDeriv (hc _)]
  rfl

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The scalar product of the form and its curl falls. -/
private theorem hasDerivAt_integral_curl (hb : IsSmoothFunctionFamily b)
    (hb' : ∀ t y k, deriv (fun s => b s y k) t = -frameCurl he (fun i z => b t z i) k y) (t : ℝ) :
    HasDerivAt (fun t => ∫ y, ∑ k, b t y k * frameCurl he (fun i z => b t z i) k y ∂frameVolume e)
      (-2 * ∫ y, ∑ k, frameCurl he (fun i z => b t z i) k y ^ 2 ∂frameVolume e) t := by
  have hc := isSmoothFunctionFamily_component hb
  have hC := isSmoothFunctionFamily_frameCurl he hb
  have hs : IsSmoothFunctionFamily fun t y =>
      ∑ k, b t y k * frameCurl he (fun i z => b t z i) k y :=
    IsSmoothFunctionFamily.sum fun k => (hc k).smul (hC k)
  refine (hasDerivAt_integral he hs t).congr_deriv ?_
  set β : Y → Fin 3 → ℝ := fun y k => deriv (fun s => b s y k) t
  have hβ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ β :=
    contMDiff_pi_space.2 fun k => (hc k).deriv.contMDiff t
  have hbt : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (b t) := hb.contMDiff t
  have h1 (y : Y) : deriv (fun s => ∑ k, b s y k * frameCurl he (fun i z => b s z i) k y) t =
      ∑ k, β y k * frameCurl he (fun i z => b t z i) k y +
        ∑ k, b t y k * frameCurl he (fun i z => β z i) k y := by
    refine (HasDerivAt.fun_sum fun k _ => ((hc k).differentiableAt y t).hasDerivAt.mul
      ((hC k).differentiableAt y t).hasDerivAt).deriv.trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [deriv_frameCurl he hb]
  have hi {x y : Y → Fin 3 → ℝ} (hx : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ x)
      (hy : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ y) :
      Integrable (fun z => ∑ k, x z k * frameCurl he (fun i z => y z i) k z) (frameVolume e) :=
    integrable_frameVolume he (continuous_finsetSum _ fun k _ =>
      (contMDiff_pi_space.1 hx k).continuous.mul
        (contMDiff_pi_space.1 (FrameHodge.contMDiff_frameCurl_pi he hy) k).continuous)
  refine (integral_congr_ae (ae_of_all _ h1)).trans
    ((integral_add (hi hβ hbt) (hi hbt hβ)).trans ?_)
  rw [FrameHodge.integral_sum_mul_frameCurl_comm he hbt hβ, ← two_mul, neg_mul, ← mul_neg,
    ← integral_neg]
  refine congrArg (2 * ·) (integral_congr_ae (ae_of_all _ fun y => ?_))
  simp only [β, hb', neg_mul, Finset.sum_neg_distrib, sq]

omit [T2Space Y] in
/-- The scalar product of the form and its curl along a path that tends to a closed form. -/
private theorem tendsto_integral_curl {l : Filter ℝ} [l.IsCountablyGenerated] {β : Y → Fin 3 → ℝ}
    (hb : IsSmoothFunctionFamily b) (hβ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ β)
    (hβ0 : ∀ y k, frameCurl he (fun i z => β z i) k y = 0) (h : TendsSmoothly e l b β) :
    Tendsto (fun t => ∫ y, ∑ k, b t y k * frameCurl he (fun i z => b t z i) k y ∂frameVolume e) l
      (𝓝 0) := by
  let P (f : ℝ → Y → ℝ) (g : Y → ℝ) : Prop := (∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f t)) ∧
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ TendsSmoothly e l f g
  have hadd {f f' : ℝ → Y → ℝ} {g g' : Y → ℝ} (h : P f g) (h' : P f' g') :
      P (fun t => f t + f' t) (g + g') :=
    ⟨fun t => (h.1 t).add (h'.1 t), h.2.1.add h'.2.1,
      tendsSmoothly_add he h.1 h'.1 h.2.1 h'.2.1 h.2.2 h'.2.2⟩
  have hmul {f : ℝ → Y → ℝ} {g s : Y → ℝ} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (h : P f g) :
      P (fun t y => s y * f t y) fun y => s y * g y :=
    ⟨fun t => hs.mul (h.1 t), hs.mul h.2.1, tendsSmoothly_clm_apply he h.1 h.2.1
      (A := fun y => s y • ContinuousLinearMap.id ℝ ℝ) (hs.smul contMDiff_const) h.2.2⟩
  have hk (k : Fin 3) : P (fun t y => b t y k) fun y => β y k :=
    ⟨(isSmoothFunctionFamily_component hb k).contMDiff, contMDiff_pi_space.1 hβ k,
      tendsSmoothly_clm_apply he hb.contMDiff hβ (A := fun _ =>
        (ContinuousLinearMap.proj k : (Fin 3 → ℝ) →L[ℝ] ℝ)) contMDiff_const h⟩
  have hd (i k : Fin 3) : P (fun t => frameDeriv e i fun y => b t y k)
      (frameDeriv e i fun y => β y k) :=
    ⟨fun t => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) ((hk k).1 t),
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hk k).2.1,
      fun w ε hε => by simpa [iteratedFrameDeriv] using (hk k).2.2 (w ++ [i]) ε hε⟩
  have hT (k : Fin 3) : P (fun t => frameCurl he (fun i z => b t z i) k)
      (frameCurl he (fun i z => β z i) k) := by
    have hS (i : Fin 3) := hmul (contMDiff_structureFunction he (k + 1) (k + 2) i).neg (hk i)
    convert hadd (hadd (hd (k + 1) (k + 2)) (hmul (s := fun _ => -1) contMDiff_const
      (hd (k + 2) (k + 1)))) (hadd (hadd (hS 0) (hS 1)) (hS 2)) using 1
    · funext t y
      simp [frameCurl, Fin.sum_univ_three]
      ring
    · funext y
      simp [frameCurl, Fin.sum_univ_three]
      ring
  have h1 := tendsto_finsetSum Finset.univ fun k (_ : k ∈ Finset.univ) =>
    tendsto_integral_inner he (fun t => ((hk k).1 t).continuous) (fun t => ((hT k).1 t).continuous)
      (hk k).2.1.continuous (hT k).2.1.continuous (hk k).2.2 (hT k).2.2
  simp only [hβ0, inner_zero_right, integral_zero, Finset.sum_const_zero] at h1
  refine h1.congr fun t => Eq.trans ?_ (integral_finsetSum (f := fun k y =>
    b t y k * frameCurl he (fun i z => b t z i) k y) _ fun k _ => integrable_frameVolume he
      (((hk k).1 t).continuous.mul ((hT k).1 t).continuous)).symm
  exact Finset.sum_congr rfl fun k _ => integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)

/-- **A path of one-forms that moves by minus its curl** and tends to closed forms at both ends is
constant and closed. -/
theorem frameCurl_eq_zero_of_flow (hb : IsSmoothFunctionFamily b)
    (hb' : ∀ t y k, deriv (fun s => b s y k) t = -frameCurl he (fun i z => b t z i) k y)
    {β₀ β₁ : Y → Fin 3 → ℝ} (h₀ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ β₀)
    (h₁ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ β₁)
    (hβ₀ : ∀ y k, frameCurl he (fun i z => β₀ z i) k y = 0)
    (hβ₁ : ∀ y k, frameCurl he (fun i z => β₁ z i) k y = 0) (h₀' : TendsSmoothly e atBot b β₀)
    (h₁' : TendsSmoothly e atTop b β₁) (t : ℝ) (y : Y) (k : Fin 3) :
    frameCurl he (fun i z => b t z i) k y = 0 := by
  have hd := hasDerivAt_integral_curl he hb hb'
  have hC := isSmoothFunctionFamily_frameCurl he hb
  have hanti := antitone_of_hasDerivAt_nonpos hd fun t => mul_nonpos_of_nonpos_of_nonneg (by simp)
    (integral_nonneg fun y => Finset.sum_nonneg fun k _ => sq_nonneg _)
  have h0 := fun t => le_antisymm (hanti.ge_of_tendsto (tendsto_integral_curl he hb h₀ hβ₀ h₀') t)
    (hanti.le_of_tendsto (tendsto_integral_curl he hb h₁ hβ₁ h₁') t)
  have h1 := (hd t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (.of_forall h0))
  have h2 := (mul_eq_zero.1 h1).resolve_left (by simp)
  have h3 := eq_zero_of_integral_le_zero he
    (continuous_finsetSum _ fun k _ => ((hC k).contMDiff t).continuous.pow 2)
      (fun y => Finset.sum_nonneg fun k _ => sq_nonneg _) h2.le y
  exact pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1 h3 k (Finset.mem_univ k))

variable {he} {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}

/-- The flat connections are a gauge orbit, so a closed form is exact. -/
theorem HasOneZero.exists_eq_frameDeriv (h : HasOneZero he u q a) {b : Y → Fin 3 → ℝ}
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hb0 : ∀ y k, frameCurl he (fun i z => b z i) k y = 0) :
    ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ b = fun y k => -2 * frameDeriv e k f y := by
  obtain ⟨f, hf, h1⟩ := h.exists_eq_sub (a + b) (h.contMDiff.add hb) (funext fun y => funext
    fun k => by
      have h2 := starCurvature_add_smul (he := he) (u := u) h.contMDiff hb 1 y k
      rwa [one_smul, hb0, h.starCurvature_eq_zero, mul_zero, add_zero] at h2)
  refine ⟨f, hf, funext fun y => funext fun k => ?_⟩
  have h2 : a y k + b y k = a y k - 2 * frameDeriv e k f y := congrFun (congrFun h1 y) k
  linarith

/-- **A path of one-forms that moves by minus its curl** and tends to exact forms at both ends is
constant and exact. -/
theorem HasOneZero.exists_eq_frameDeriv_of_flow (h : HasOneZero he u q a)
    (hb : IsSmoothFunctionFamily b)
    (hb' : ∀ t y k, deriv (fun s => b s y k) t = -frameCurl he (fun i z => b t z i) k y)
    {f₀ f₁ : Y → ℝ} (h₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₀) (h₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₁)
    (h₀' : TendsSmoothly e atBot b fun y k => -2 * frameDeriv e k f₀ y)
    (h₁' : TendsSmoothly e atTop b fun y k => -2 * frameDeriv e k f₁ y) :
    ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ t, b t = fun y k => -2 * frameDeriv e k f y := by
  have hs {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ((-2 : ℝ) • f) :=
    ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hf
  have he' {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (k : Fin 3) (y : Y) :
      -2 * frameDeriv e k f y = frameDeriv e k ((-2 : ℝ) • f) y :=
    (frameDeriv_const_smul k (-2) (hf.mdifferentiableAt (by simp))).symm
  simp only [he' h₀, he' h₁] at h₀' h₁'
  have h0 := frameCurl_eq_zero_of_flow he hb hb' (FrameHodge.contMDiff_frameDeriv_pi he (hs h₀))
    (FrameHodge.contMDiff_frameDeriv_pi he (hs h₁)) (fun y k => frameCurl_frameDeriv he (hs h₀) k y)
      (fun y k => frameCurl_frameDeriv he (hs h₁) k y) h₀' h₁'
  obtain ⟨f, hf, hf'⟩ := h.exists_eq_frameDeriv (hb.contMDiff 0) (h0 0)
  refine ⟨f, hf, fun t => hf' ▸ funext fun y => funext fun k => ?_⟩
  exact is_const_of_deriv_eq_zero ((isSmoothFunctionFamily_component hb k).differentiableAt y)
    (fun t => by rw [hb', h0, neg_zero]) t 0

end MonopoleFloer
