/-
Handles in which the lines leave a part of the ray fast.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameCoordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleExists

/-!
# A barrier on the ray of a handle

The lines of a handle leave its ray at a certain rate. We change the one-form in a thin tube about a
part of the ray, such that the lines leave it there as fast as one likes, while nothing changes on
the ray itself and off the tube.

## Main result

* `SeibergWitten.HeegaardPlug.Handle.exists_barrier`: the changed handle.
-/

open EmbeddedContact.Flat Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ}

/-- Functions with small supports which are the identity near zero. They decrease slowly. -/
private theorem exists_identityBump {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) : ∃ φ : ℝ → ℝ,
    ContDiff ℝ ∞ φ ∧ (∃ τ' ∈ Ioc 0 τ, ∀ s, |s| < τ' → φ s = s ∧ deriv φ s = 1) ∧
      (∀ s, τ ≤ |s| → φ s = 0) ∧
      ∀ s, (∃ c ∈ Icc (0 : ℝ) 1, φ s = c * s) ∧ deriv φ s ∈ Icc (-ε) 1 := by
  have hS : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C, hC0, hC⟩ : ∃ C > 0, ∀ t, deriv Real.smoothTransition t ∈ Icc 0 C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hS.continuous_deriv (by simp)).continuousOn
    refine ⟨max C 1, lt_max_of_lt_right one_pos, fun t =>
      ⟨Real.smoothTransition.monotone.deriv_nonneg, ?_⟩⟩
    by_cases ht : t ∈ Icc 0 1
    · exact (le_abs_self _).trans ((hC t ht).trans (le_max_left _ _))
    have h1 : deriv Real.smoothTransition t = 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      obtain ht | ht := ht
      · exact (Filter.EventuallyEq.deriv_eq (by
          filter_upwards [gt_mem_nhds ht] with s hs using
            Real.smoothTransition.zero_of_nonpos hs.le)).trans (deriv_const t 0)
      · exact (Filter.EventuallyEq.deriv_eq (by
          filter_upwards [lt_mem_nhds ht] with s hs using
            Real.smoothTransition.one_of_one_le hs.le)).trans (deriv_const t 1)
    rw [h1]
    positivity
  set ε₁ := ε / (2 * C) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  set β := τ ^ 2 * Real.exp (-ε₁⁻¹) / 2 with hβ
  have hβ0 : 0 < β := by positivity
  let u (s : ℝ) : ℝ := ε₁ * Real.log (τ ^ 2 / (s ^ 2 + β))
  have hu (s : ℝ) : HasDerivAt u (ε₁ * -(2 * s / (s ^ 2 + β))) s := by
    have h1 : s ^ 2 + β ≠ 0 := by positivity
    have h2 : u = fun s => ε₁ * (Real.log (τ ^ 2) - Real.log (s ^ 2 + β)) := by
      funext s
      simp only [u]
      rw [Real.log_div (by positivity) (by positivity)]
    rw [h2]
    have h3 := (((hasDerivAt_pow 2 s).add_const β).log h1).const_sub (Real.log (τ ^ 2))
    simpa using h3.const_mul ε₁
  have hus : ContDiff ℝ ∞ u := by
    refine contDiff_const.mul (ContDiff.log ?_ fun s => by positivity)
    exact contDiff_const.div (by fun_prop) fun s => by positivity
  have hφ : ContDiff ℝ ∞ fun s => s * Real.smoothTransition (u s) := contDiff_id.mul (hS.comp hus)
  have h1 (s : ℝ) (hs : |s| < √β) : s * Real.smoothTransition (u s) = s := by
    rw [Real.smoothTransition.one_of_one_le, mul_one]
    have h1 : s ^ 2 < β := by
      rw [← sq_abs]
      exact (Real.lt_sqrt (abs_nonneg s)).1 hs
    have h2 : Real.exp ε₁⁻¹ ≤ τ ^ 2 / (s ^ 2 + β) := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.exp ε₁⁻¹ * (s ^ 2 + β) ≤ Real.exp ε₁⁻¹ * (β + β) := by gcongr
        _ = τ ^ 2 := by
          rw [hβ, Real.exp_neg]
          field_simp
          ring
    have h3 := (Real.le_log_iff_exp_le (by positivity)).2 h2
    simp only [u]
    calc (1 : ℝ) = ε₁ * ε₁⁻¹ := (mul_inv_cancel₀ hε₁0.ne').symm
      _ ≤ _ := by gcongr
  refine ⟨fun s => s * Real.smoothTransition (u s), hφ, ⟨√β, ⟨Real.sqrt_pos.2 hβ0, ?_⟩, fun s hs =>
    ⟨h1 s hs, ?_⟩⟩, fun s hs => ?_, fun s => ⟨⟨Real.smoothTransition (u s),
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, mul_comm _ _⟩, ?_⟩⟩
  · refine Real.sqrt_le_iff.2 ⟨hτ.le, ?_⟩
    have h2 : Real.exp (-ε₁⁻¹) ≤ 1 := Real.exp_le_one_iff.2 (by simp [hε₁0.le])
    rw [hβ]
    nlinarith [sq_nonneg τ]
  · have h2 : (fun s => s * Real.smoothTransition (u s)) =ᶠ[𝓝 s] id := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hs] with t ht
        using h1 t ht
    rw [h2.deriv_eq, deriv_id]
  · beta_reduce
    rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
    refine mul_nonpos_of_nonneg_of_nonpos hε₁0.le (Real.log_nonpos (by positivity) ?_)
    rw [div_le_one (by positivity)]
    nlinarith [sq_abs s, pow_le_pow_left₀ hτ.le hs 2]
  · have h2 := (hasDerivAt_id s).mul
      ((hS.differentiable (by simp) (u s)).hasDerivAt.comp s (hu s))
    have h3 : deriv (fun s => s * Real.smoothTransition (u s)) s = Real.smoothTransition (u s) -
        2 * ε₁ * deriv Real.smoothTransition (u s) * (s ^ 2 / (s ^ 2 + β)) := by
      refine h2.deriv.trans ?_
      simp
      ring
    have h4 : s ^ 2 / (s ^ 2 + β) ∈ Icc 0 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
    have h5 : 2 * ε₁ * C = ε := by
      rw [hε₁]
      field_simp
    have h6 : deriv Real.smoothTransition (u s) * (s ^ 2 / (s ^ 2 + β)) ≤ C * 1 :=
      mul_le_mul (hC _).2 h4.2 h4.1 hC0.le
    have h7 := mul_nonneg (hC (u s)).1 h4.1
    rw [h3, mul_assoc]
    constructor
    · nlinarith [Real.smoothTransition.nonneg (u s)]
    · nlinarith [Real.smoothTransition.le_one (u s)]

/-- A function with a large integral over an interval. -/
private theorem exists_largeBump {m : ℝ → ℝ} (hm : Continuous m) {a b : ℝ} (hab : a < b) (A : ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 ≤ g t) ∧
      (∀ t, t ≤ (2 * a + b) / 3 ∨ (a + 2 * b) / 3 ≤ t → g t = 0) ∧ A ≤ ∫ t in a..b, m t + g t := by
  let g (t : ℝ) : ℝ := Real.smoothTransition (t - (2 * a + b) / 3) *
    Real.smoothTransition ((a + 2 * b) / 3 - t)
  have hg : ContDiff ℝ ∞ g := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hg0 (t : ℝ) : 0 ≤ g t :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have h1 : 0 < ∫ t in a..b, g t := intervalIntegral.integral_pos hab hg.continuous.continuousOn
    (fun t _ => hg0 t) ⟨(a + b) / 2, ⟨by linarith, by linarith⟩,
      mul_pos (Real.smoothTransition.pos_of_pos (by linarith))
        (Real.smoothTransition.pos_of_pos (by linarith))⟩
  set G := (|A| + |∫ t in a..b, m t|) / ∫ t in a..b, g t with hG
  have hG0 : 0 ≤ G := by positivity
  refine ⟨fun t => G * g t, contDiff_const.mul hg, fun t => mul_nonneg hG0 (hg0 t), fun t ht => ?_,
    ?_⟩
  · rcases ht with ht | ht
    · simp [g, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht)]
    · simp [g, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht)]
  · beta_reduce
    rw [intervalIntegral.integral_add (hm.intervalIntegrable _ _)
      ((hg.continuous.const_mul G).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hG, div_mul_cancel₀ _ h1.ne']
    linarith [le_abs_self A, neg_abs_le (∫ t in a..b, m t)]

/-- The one-form `g (x) φ (y) φ (z) dx`. -/
private theorem exists_axisForm {g φ : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hφ : ContDiff ℝ ∞ φ) :
    ∃ β : (p : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 3) β ∧ (∀ p, g (p 0) * φ (p 1) * φ (p 2) = 0 → β p = 0) ∧
      ∀ p, ∀ k : Fin 3, extDeriv (𝓡 3) β p ![EuclideanSpace.single (k + 1) (1 : ℝ),
        EuclideanSpace.single (k + 2) (1 : ℝ)] = ![0, g (p 0) * φ (p 1) * deriv φ (p 2),
          -(g (p 0) * deriv φ (p 1) * φ (p 2))] k := by
  let f (p : EuclideanSpace ℝ (Fin 3)) : ℝ := g (p 0) * φ (p 1) * φ (p 2)
  have hf : ContDiff ℝ ∞ f :=
    have h {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 3) :=
      hu.comp (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
    ((h hg 0).mul (h hφ 1)).mul (h hφ 2)
  have hfd (p v : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ f p v =
      deriv g (p 0) * φ (p 1) * φ (p 2) * v 0 + g (p 0) * deriv φ (p 1) * φ (p 2) * v 1 +
        g (p 0) * φ (p 1) * deriv φ (p 2) * v 2 := by
    have h {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 3) :=
      (hu.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    refine (congrArg (· v) (((h hg 0).mul (h hφ 1)).mul (h hφ 2)).fderiv).trans ?_
    simp
    ring
  let β (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)
      (f p • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
  have h1 (p v : EuclideanSpace ℝ (Fin 3)) : β p ![v] = f p * v 0 := by
    simp [β]
  have h2 : ContDiff ℝ ∞ β :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ)
      (0 : Fin 1)).contDiff.comp (hf.smul contDiff_const)
  refine ⟨β, (isSmoothForm_self_iff β).2 h2, fun p hp => ?_, fun p k => ?_⟩
  · refine ContinuousAlternatingMap.ext fun v => ?_
    change β p v = 0
    simp [β, show f p = 0 from hp]
  · refine (extDeriv_oneForm_apply (h2.differentiable (by simp) p) _ _).trans ?_
    simp only [h1]
    have hd := hf.differentiable (by simp) p
    rw [fderiv_mul_const hd, fderiv_mul_const hd]
    fin_cases k <;> simp [hfd]

/-- Coordinates along a field depend only on the field at the point. -/
private theorem ExactField.IsLineMap.congr {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {F H : ExactField o} {τ : ℝ} {ν : ℂ} {n : ℂ × ℝ → M}
    {p : ℂ × ℝ} (h : H.IsLineMap τ ν n p) (he : F.frame = H.frame)
    (hF : extDeriv (𝓡 3) F.form (n p) = extDeriv (𝓡 3) H.form (n p)) : F.IsLineMap τ ν n p := by
  have h1 : F.field (n p) = H.field (n p) := by
    funext k
    rw [F.field_apply, H.field_apply, hF, he]
  refine ⟨h.contMDiffAt, h1 ▸ h.dotProduct_self, ?_, ?_, hF ▸ h.extDeriv_apply⟩
  · rw [h.mfderiv_apply, ExactField.vector, ExactField.vector, h1, he]
  · exact (DFunLike.congr_fun (leftMul_congr (fun k => congrFun (congrFun he k) _) h1) _).trans
      h.leftMul_apply

/-- The frame is the standard one near the ray. -/
theorem Handle.vector_eq (H : Handle w d) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 0 ∈ Ioo 0 H.tubeLength ∧ |p 1| < H.tubeWidth ∧ |p 2| < H.tubeWidth) (a : Fin 3 → ℝ) :
    H.vector a p = WithLp.toLp 2 a := by
  have h1 : spacePoint (⟨p 0, p 1⟩, p 2) = p := by
    ext k
    fin_cases k <;> rfl
  have h2 := H.isFlatRay.mfderiv_apply (⟨p 0, p 1⟩, p 2) (.inr hp) (⟨a 0, a 1⟩, a 2)
  have h3 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) spacePoint (⟨p 0, p 1⟩, p 2) (⟨a 0, a 1⟩, a 2) =
      spacePoint (⟨a 0, a 1⟩, a 2) := by
    rw [mfderiv_eq_fderiv, isBoundedLinearMap_spacePoint.fderiv]
    rfl
  have h4 : ![1 * a 0, 1 * a 1, 1 * a 2] = a := by
    funext k
    fin_cases k <;> simp
  have h5 := h2.symm.trans h3
  rw [h1] at h5
  simp only [h4] at h5
  exact h5.trans (show spacePoint (⟨a 0, a 1⟩, a 2) = WithLp.toLp 2 a by
    ext k
    fin_cases k <;> rfl)

/-- The frame is the standard one near the ray. -/
theorem Handle.frame_apply (H : Handle w d) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 0 ∈ Ioo 0 H.tubeLength ∧ |p 1| < H.tubeWidth ∧ |p 2| < H.tubeWidth) (k : Fin 3) :
    H.frame k p = EuclideanSpace.single k (1 : ℝ) := by
  refine Eq.trans ?_ (H.vector_eq hp (Pi.single k 1))
  simp [ExactField.vector, Pi.single_apply]

/-- The part of the ray on which the field has a constant length lies in the core. -/
theorem Handle.le_core (H : Handle w d) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hb : b ≤ H.tubeLength) (h1 : ∀ t ∈ Icc a b, H.speed t = 1) : b ≤ H.core := by
  by_contra hc
  rw [not_le] at hc
  have key (x : ℝ) (hx : x ∈ Ioo (max a H.core) b) : x = 2 := by
    obtain ⟨hxa, hxc⟩ := max_lt_iff.1 hx.1
    set p : EuclideanSpace ℝ (Fin 3) := spacePoint (x, 0) with hp
    have h0 : p 0 = x := by simp [hp, spacePoint]
    have h2 : p 1 = 0 := by simp [hp, spacePoint]
    have h3 : p 2 = 0 := by simp [hp, spacePoint]
    have h4 : p 0 ∈ Ioo 0 H.tubeLength ∧ |p 1| < H.tubeWidth ∧ |p 2| < H.tubeWidth := by
      rw [h0, h2, h3, abs_zero]
      exact ⟨⟨by linarith, by linarith [hx.2]⟩, H.tubeWidth_pos, H.tubeWidth_pos⟩
    have h5 : H.field p 0 = 1 := by
      have h5 := congrFun (H.isFlatRay.field_apply (x, 0) (.inr (by simpa [h0, h2, h3] using h4))) 0
      simpa [h1 x ⟨hxa.le, hx.2.le⟩] using h5
    have h6 : ∀ᶠ q in 𝓝 p, H.core ≤ ‖q‖ := by
      have h6 : p 0 ≤ ‖p‖ := (le_abs_self _).trans (PiLp.norm_apply_le p 0)
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show H.core < ‖p‖ by linarith)] with q hq using (show H.core < ‖q‖ from hq).le
    have h7 (v : EuclideanSpace ℝ (Fin 3)) : (fun q => H.form q ![v]) =ᶠ[𝓝 p]
        fun q => -(q 2 * (q 0 * v 1 - q 1 * v 0)) / 2 := by
      filter_upwards [h6] with q hq
      refine (congrArg (H.form q) ?_).trans (H.form_apply q hq v)
      funext k
      fin_cases k
      rfl
    have h8 := H.field_apply p 0
    rw [zero_add, zero_add, H.frame_apply h4, H.frame_apply h4] at h8
    have h9 := (isSmoothForm_self_iff H.form).1 H.isSmoothForm
    have h10 := extDeriv_oneForm_apply (h9.differentiable (by simp) p) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 2 1)
    have h11 (i : Fin 3) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)
    have h12 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => -1 / 2 * (q 2 * q 0)) _ p :=
      ((h11 2).mul (h11 0)).const_mul (-1 / 2)
    have h13 := (h7 (EuclideanSpace.single 2 1)).trans
      (.of_eq (funext fun q => by simp) : _ =ᶠ[𝓝 p] fun _ => (0 : ℝ))
    have h14 := (h7 (EuclideanSpace.single 1 1)).trans
      (.of_eq (funext fun q => by simp; ring) : _ =ᶠ[𝓝 p] fun q => -1 / 2 * (q 2 * q 0))
    have h15 := h8.trans (h10.trans (congrArg₂ (fun A B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
      A (EuclideanSpace.single 1 1) - B (EuclideanSpace.single 2 1)) h13.fderiv_eq
        (h14.fderiv_eq.trans h12.fderiv)))
    rw [h5] at h15
    simp [h0, h3] at h15
    linarith
  have h2 := key ((max a H.core + b) / 2) ⟨by linarith [max_lt hab hc], by linarith [max_lt hab hc]⟩
  have h3 := key ((max a H.core + 3 * b) / 4)
    ⟨by linarith [max_lt hab hc], by linarith [max_lt hab hc]⟩
  linarith [max_lt hab hc]

/-- The tube about the ray ends in the core. -/
theorem Handle.tubeLength_le_core (H : Handle w d) : H.tubeLength ≤ H.core :=
  H.le_core (le_max_left 1 (H.tubeLength - 1)) (max_lt H.one_lt_tubeLength (by linarith)) le_rfl
    fun t ht => (H.isRayProfile.eq_of_le t ((le_max_right _ _).trans ht.1)).1

/-- The function which increases along the field does so for fields near it, if these differ from it
only in a part of the tube. -/
private theorem Handle.exists_stableRise (H : Handle w d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < H.tubeLength) : ∃ h : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ h ∧
      (∀ p, p ≠ 0 → 0 < fderiv ℝ h p (H.vector (H.field p) p) ∧
        0 < fderiv ℝ h p !₂[p 0, p 1, -2 * p 2]) ∧ ∃ η > 0, ∀ p, p 0 ∈ Icc a b →
        |p 1| ≤ H.tubeWidth / 2 → |p 2| ≤ H.tubeWidth / 2 → ∀ x y, |x| < η → |y| < η →
          0 < fderiv ℝ h p (WithLp.toLp 2 (H.field p + ![0, x, y])) := by
  obtain ⟨h, hh, h0⟩ := H.exists_rise
  set W := H.tubeWidth / 2
  have hW0 : 0 < W := half_pos H.tubeWidth_pos
  have hW : W < H.tubeWidth := half_lt_self H.tubeWidth_pos
  have hi (i : Fin 3) : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  let K : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 0 ∈ Icc a b ∧ |p 1| ≤ W ∧ |p 2| ≤ W}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ((isClosed_Icc.preimage (hi 0)).inter
      ((isClosed_le (hi 1).abs continuous_const).inter (isClosed_le (hi 2).abs continuous_const)))
      ((Metric.isBounded_closedBall (x := 0) (r := √(b ^ 2 + W ^ 2 + W ^ 2))).subset fun p hp => ?_)
    have h1 : |p 0| ≤ b := by rw [abs_of_nonneg (ha.le.trans hp.1.1)]; exact hp.1.2
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    exact Real.sqrt_le_sqrt (add_le_add_three (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (pow_le_pow_left₀ (norm_nonneg _) hp.2.1 2) (pow_le_pow_left₀ (norm_nonneg _) hp.2.2 2))
  have hd : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by simp)
  obtain ⟨q, hq, hqK⟩ := hK.exists_isMinOn
    ⟨spacePoint (a, 0), by simp [K, spacePoint, hab, hW0.le]⟩
    (hd.clm_apply ((PiLp.continuous_toLp 2 _).comp H.contMDiff.continuous)).continuousOn
  have hc := (h0 q fun h1 => by
    have h2 := hq.1.1
    rw [h1] at h2
    exact absurd (ha.trans_le h2) (by simp)).1
  rw [H.vector_eq ⟨⟨ha.trans_le hq.1.1, hq.1.2.trans_lt hb⟩, by linarith [hq.2.1],
    by linarith [hq.2.2]⟩] at hc
  set c := fderiv ℝ h q (WithLp.toLp 2 (H.field q))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB q hq)
  refine ⟨h, hh, h0, c / (2 * (B + 1)), by positivity, fun p hp0 hp1 hp2 x y hx hy => ?_⟩
  have hp : p ∈ K := ⟨hp0, hp1, hp2⟩
  have h1 : ‖WithLp.toLp 2 ![0, x, y]‖ ≤ |x| + |y| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs,
      abs_zero]
    nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  have h2 := ((fderiv ℝ h p).le_opNorm (WithLp.toLp 2 ![0, x, y])).trans
    (mul_le_mul (hB p hp) h1 (norm_nonneg _) hB0)
  have h3 : B * (|x| + |y|) < c := by
    rw [lt_div_iff₀ (by positivity)] at hx hy
    nlinarith [abs_nonneg x, abs_nonneg y]
  have h4 : c ≤ fderiv ℝ h p (WithLp.toLp 2 (H.field p)) := hqK hp
  rw [WithLp.toLp_add, map_add]
  linarith [(abs_le.1 h2).1]

/-- **A barrier on the ray**: in a thin tube about a part of the ray where the field has length one
the lines can be made to leave the ray as fast as one likes. -/
theorem Handle.exists_barrier (H : Handle w d) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hb : b + 1 ≤ H.tubeLength) (hab1 : ∀ t ∈ Icc a b, H.speed t = 1)
    (hab2 : ∀ t ∈ Icc a b, 1 ≤ H.rate t) (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H' : Handle w d, H'.frame = H.frame ∧ H'.core = H.core ∧ H'.radius = H.radius ∧
      H'.stretch = H.stretch ∧ H'.tubeLength = H.tubeLength ∧ H'.speed = H.speed ∧
      (∀ t, H.rate t ≤ H'.rate t) ∧ (∀ t, t ∉ Icc a b → H'.rate t = H.rate t) ∧
      A ≤ ∫ t in a..b, H'.rate t ∧ (∀ p : EuclideanSpace ℝ (Fin 3),
        (p 0 ∈ Icc a b → δ ≤ |p 1| ∨ δ ≤ |p 2|) → H'.form p = H.form p) ∧
      ∀ p : EuclideanSpace ℝ (Fin 3), p 0 ∈ Icc a b → |p 1| < H.tubeWidth → |p 2| < H.tubeWidth →
        H'.field p 1 = 0 → H'.field p 2 = 0 → p 1 = 0 ∧ p 2 = 0 := by
  have hcore := H.le_core ha hab (by linarith) hab1
  obtain ⟨g, hg, hg0, hgab, hgA⟩ :=
    exists_largeBump H.isRayProfile.contDiff_rate.continuous hab A
  have hgI (t : ℝ) (ht : t ∉ Icc a b) : g t = 0 := by
    by_contra h1
    refine ht ⟨?_, ?_⟩ <;> by_contra h2 <;> refine h1 ?_
    exacts [hgab t (.inl (by linarith)), hgab t (.inr (by linarith))]
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG a ⟨le_rfl, hab.le⟩)
  obtain ⟨h, hh, hh0, η, hη, hhη⟩ := H.exists_stableRise (by linarith) hab.le (by linarith)
  obtain ⟨τ, hτ, hτW, hτδ, hτb, hτη⟩ : ∃ τ > 0, τ < H.tubeWidth / 2 ∧ τ < δ ∧
      ((a + 2 * b) / 3) ^ 2 + τ ^ 2 + τ ^ 2 < b ^ 2 ∧ G * τ < η := by
    have h1 {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ} (hx : f 0 < x) : ∀ᶠ τ in 𝓝[>] 0, f τ < x :=
      ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const hx
    exact (eventually_mem_nhdsWithin.and ((h1 continuous_id (half_pos H.tubeWidth_pos)).and
      ((h1 continuous_id hδ).and ((h1 (f := fun τ => ((a + 2 * b) / 3) ^ 2 + τ ^ 2 + τ ^ 2)
        (by fun_prop) (x := b ^ 2) (by nlinarith)).and (h1 (f := fun τ => G * τ) (by fun_prop)
          (by simpa using hη)))))).exists
  obtain ⟨φ, hφs, ⟨τ', hτ', hφ1⟩, hφ2, hφ3⟩ :=
    exists_identityBump (ε := (2 * (G + 1))⁻¹) (by positivity) hτ
  have hφ0 : φ 0 = 0 := (hφ1 0 (by simpa using hτ'.1)).1
  have hφC (s : ℝ) : |φ s| ≤ τ ∧ |deriv φ s| ≤ 1 := by
    obtain ⟨⟨c, hc, h1⟩, h2⟩ := hφ3 s
    refine ⟨?_, abs_le.2 ⟨le_trans (neg_le_neg ?_) h2.1, h2.2⟩⟩
    · obtain h3 | h3 := le_or_gt τ |s|
      · rw [hφ2 s h3, abs_zero]
        exact hτ.le
      · rw [h1, abs_mul, abs_of_nonneg hc.1]
        exact (mul_le_of_le_one_left (abs_nonneg s) hc.2).trans h3.le
    · exact inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨β, hβ, hβ0, hβd⟩ := exists_axisForm hg hφs
  obtain ⟨F, hF, hFα⟩ := exists_exactField H.isPositiveFrame (H.isSmoothForm.add hβ)
  have hv (a : Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : F.vector a p = H.vector a p := by
    rw [ExactField.vector, ExactField.vector, hF]
  have hform (p : EuclideanSpace ℝ (Fin 3)) (hp : g (p 0) * φ (p 1) * φ (p 2) = 0) :
      F.form p = H.form p := by
    rw [hFα]
    exact (congrArg (H.form p + ·) (hβ0 p hp)).trans (add_zero _)
  -- nothing changes off a small part of the tube
  let Z : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | p 0 ∈ Icc ((2 * a + b) / 3) ((a + 2 * b) / 3) ∧ |p 1| ≤ τ ∧ |p 2| ≤ τ}
  have hZ : IsClosed Z :=
    have hi (i : Fin 3) : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    (isClosed_Icc.preimage (hi 0)).inter ((isClosed_le (hi 1).abs continuous_const).inter
      (isClosed_le (hi 2).abs continuous_const))
  have hZ0 (p) (hp : p ∉ Z) : g (p 0) * φ (p 1) * φ (p 2) = 0 := by
    by_contra h1
    refine hp ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> by_contra h2 <;> refine h1 ?_ <;> rw [not_le] at h2
    · rw [hgab _ (.inl h2.le), zero_mul, zero_mul]
    · rw [hgab _ (.inr h2.le), zero_mul, zero_mul]
    · rw [hφ2 _ h2.le, mul_zero, zero_mul]
    · rw [hφ2 _ h2.le, mul_zero]
  have hZn (p) (hp : p ∈ Z) : ‖p‖ < H.core := by
    have h1 : |p 0| ≤ (a + 2 * b) / 3 := by
      rw [abs_of_nonneg (by linarith [hp.1.1])]
      exact hp.1.2
    refine lt_of_lt_of_le ?_ hcore
    rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by linarith), Fin.sum_univ_three]
    exact (add_le_add_three (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (pow_le_pow_left₀ (norm_nonneg _) hp.2.1 2)
      (pow_le_pow_left₀ (norm_nonneg _) hp.2.2 2)).trans_lt hτb
  have hZt (p) (hp : p ∈ Z) : p 0 ∈ Ioo 0 H.tubeLength ∧ |p 1| < H.tubeWidth ∧
      |p 2| < H.tubeWidth :=
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2.1, H.tubeWidth_pos],
      by linarith [hp.2.2, H.tubeWidth_pos]⟩
  have hoff (p) (hp : p ∉ Z) : extDeriv (𝓡 3) F.form p = extDeriv (𝓡 3) H.form p :=
    extDeriv_congr_of_eventuallyEq (by
      filter_upwards [hZ.isOpen_compl.mem_nhds hp] with q hq using hform q (hZ0 q hq))
  have hoff' (p) (hp : p ∉ Z) : F.field p = H.field p := by
    funext k
    rw [F.field_apply, H.field_apply, hoff p hp, hF]
  have hin (p : EuclideanSpace ℝ (Fin 3))
      (hp : p 0 ∈ Ioo 0 H.tubeLength ∧ |p 1| < H.tubeWidth ∧ |p 2| < H.tubeWidth) :
      F.field p = H.field p + ![0, g (p 0) * φ (p 1) * deriv φ (p 2),
        -(g (p 0) * deriv φ (p 1) * φ (p 2))] := by
    funext k
    rw [F.field_apply, hF, hFα, extDeriv_add H.isSmoothForm hβ]
    refine congrArg₂ (· + ·) (H.field_apply p k).symm ?_
    rw [H.frame_apply hp, H.frame_apply hp]
    exact hβd p k
  refine ⟨{ F with
    tubeLength := H.tubeLength
    tubeWidth := τ'
    core := H.core
    speed := H.speed
    rate := fun t => H.rate t + g t
    radius := H.radius
    stretch := H.stretch
    one_lt_tubeLength := H.one_lt_tubeLength
    tubeWidth_pos := hτ'.1
    isRayProfile := ?_
    isFlatRay := ?_
    exists_rise := ⟨h, hh, fun p hp => ⟨?_, (hh0 p hp).2⟩⟩
    vector_apply_two := fun p hp => ?_
    axis := fun s hs => ?_
    eventually_dotProduct_self := fun s hs => ?_
    dotProduct_self := fun p hp => ?_
    form_apply := fun p hp v => ?_
    contDiff_radius := H.contDiff_radius
    deriv_radius_pos := H.deriv_radius_pos
    le_radius := H.le_radius
    tendsto_radius := H.tendsto_radius
    contDiff_stretch := H.contDiff_stretch
    stretch_pos := H.stretch_pos
    stretch_eq_one := H.stretch_eq_one
    deriv_stretch := H.deriv_stretch
    isLineMap := fun z t ht hz => ?_ }, hF, rfl, rfl, rfl, rfl, rfl,
    fun t => le_add_of_nonneg_right (hg0 t), fun t ht => ?_, hgA, fun p hp => hform p ?_,
    fun p hp hp1 hp2 h1 h2 => ?_⟩
  · have hr := H.isRayProfile
    exact { hr with
      contDiff_rate := hr.contDiff_rate.add hg
      eq_of_le := fun t ht => by
        refine ⟨(hr.eq_of_le t ht).1, ?_⟩
        rw [(hr.eq_of_le t ht).2, hgab t (.inr (by linarith)), add_zero]
      deriv_mem_Icc := fun t => ⟨(hr.deriv_mem_Icc t).1,
        (hr.deriv_mem_Icc t).2.trans (by linarith [hg0 t])⟩
      rate_eq_one := fun t ht => by
        rw [hr.rate_eq_one t ht, hgI t fun h1 => ht.ne (hab1 t h1), add_zero] }
  · have hsub : rayDomain H.tubeLength τ' ⊆ rayDomain H.tubeLength H.tubeWidth := fun q hq =>
      hq.imp id fun h => ⟨h.1, by linarith [h.2.1, hτ'.2], by linarith [h.2.2, hτ'.2]⟩
    refine ⟨H.isFlatRay.contMDiffOn.mono hsub, fun q hq v => ?_, fun q hq => ?_⟩
    · rw [H.isFlatRay.mfderiv_apply q (hsub hq) v]
      exact (hv _ _).symm
    · have h1 := H.isFlatRay.field_apply q (hsub hq)
      rcases hq with hq | hq
      · have h2 : q.1.re < 1 := by
          have h2 := Complex.re_le_norm q.1
          nlinarith [sq_nonneg q.2, show ‖q.1‖ ^ 2 + q.2 ^ 2 < 1 from hq, norm_nonneg q.1]
        rw [hoff' _ fun h3 => absurd (show (2 * a + b) / 3 ≤ q.1.re from h3.1.1) (by linarith), h1,
          hgab _ (.inl (by linarith)), add_zero]
      · rw [hin _ ⟨hq.1, show |q.1.im| < _ by linarith [hq.2.1, hτ'.2],
          show |q.2| < _ by linarith [hq.2.2, hτ'.2]⟩, h1]
        have h2 (i : Fin 3) : spacePoint q i = ![q.1.re, q.1.im, q.2] i := by
          fin_cases i <;> rfl
        rw [h2, h2, h2]
        funext k
        fin_cases k <;> simp [hφ1 _ hq.2.1, hφ1 _ hq.2.2] <;> ring
  · by_cases hpZ : p ∈ Z
    · rw [hv, H.vector_eq (hZt p hpZ), hin p (hZt p hpZ)]
      have hg1 : |g (p 0)| ≤ G := hG _ ⟨by linarith [hpZ.1.1], by linarith [hpZ.1.2]⟩
      rw [← mul_one (G * τ)] at hτη
      refine hhη p ⟨by linarith [hpZ.1.1], by linarith [hpZ.1.2]⟩ (hpZ.2.1.trans hτW.le)
        (hpZ.2.2.trans hτW.le) _ _ (lt_of_le_of_lt ?_ hτη) (lt_of_le_of_lt ?_ hτη)
      · rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul hg1 (hφC _).1 (abs_nonneg _) hG0) (hφC _).2 (abs_nonneg _)
          (by positivity)
      · rw [abs_neg, abs_mul, abs_mul, mul_right_comm]
        exact mul_le_mul (mul_le_mul hg1 (hφC _).1 (abs_nonneg _) hG0) (hφC _).2 (abs_nonneg _)
          (by positivity)
    · rw [hv, hoff' p hpZ]
      exact (hh0 p hp).1
  · by_cases hpZ : p ∈ Z
    · have h1 := H.vector_apply_two p hp
      rw [H.vector_eq (hZt p hpZ)] at h1
      rw [hv, H.vector_eq (hZt p hpZ), hin p (hZt p hpZ), hp, hφ0]
      simpa using h1
    · rw [hv, hoff' p hpZ]
      exact H.vector_apply_two p hp
  · have h1 : F.field (spacePoint (s, 0)) = H.field (spacePoint (s, 0)) := by
      by_cases hpZ : spacePoint (s, 0) ∈ Z
      · rw [hin _ (hZt _ hpZ), add_eq_left]
        have h1 : spacePoint (s, 0) 1 = 0 := rfl
        have h2 : spacePoint (s, 0) 2 = 0 := rfl
        rw [h1, h2, hφ0]
        simp
      · exact hoff' _ hpZ
    rw [hv, h1]
    exact H.axis s hs
  · filter_upwards [H.eventually_dotProduct_self s hs, hZ.isOpen_compl.mem_nhds fun h1 =>
      absurd (show s ≤ (a + 2 * b) / 3 from h1.1.2) (by linarith)] with p hp hpZ
    rwa [hoff' p hpZ]
  · rw [hoff' p fun h => (hZn p h).not_ge hp]
    exact H.dotProduct_self p hp
  · rw [hform p (hZ0 p fun h => (hZn p h).not_ge hp)]
    exact H.form_apply p hp v
  · refine (H.isLineMap z t ht hz).congr hF (hoff _ fun h1 => (hZn _ h1).not_ge ?_)
    have h2 := neckPoint_sq_add_sq w H.radius (z, t)
    have h3 := H.le_radius t ht.le
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [sq_nonneg (neckPoint w H.radius (z, t) 2)]
  · exact add_eq_left.2 (hgI t ht)
  · by_cases h1 : p 0 ∈ Icc a b
    · rcases hp h1 with h2 | h2 <;> simp [hφ2 _ (hτδ.le.trans h2)]
    · rw [hgI _ h1, zero_mul, zero_mul]
  · have h3 : p 0 ∈ Ioo 0 H.tubeLength := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have h4 : F.field p = _ := hin p ⟨h3, hp1, hp2⟩
    have h5 : spacePoint (⟨p 0, p 1⟩, p 2) = p := by
      ext k
      fin_cases k <;> rfl
    have h6 := H.isFlatRay.field_apply (⟨p 0, p 1⟩, p 2) (.inr ⟨h3, hp1, hp2⟩)
    rw [h5] at h6
    rw [h6] at h4
    have h7 (c e : ℝ) (hc : c ∈ Icc 0 1) (he : -(2 * (G + 1))⁻¹ ≤ e) :
        -(1 / 2) ≤ g (p 0) * c * e := by
      have h7 : g (p 0) * c ≤ G * 1 := mul_le_mul ((le_abs_self _).trans (hG _ hp)) hc.2 hc.1 hG0
      have h8 : (G + 1) * (2 * (G + 1))⁻¹ = 1 / 2 := by field_simp
      have h9 : 0 < (2 * (G + 1))⁻¹ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left he (mul_nonneg (hg0 (p 0)) hc.1)]
    have h8 := (H.isRayProfile.deriv_mem_Icc (p 0)).2
    have h9 := hab2 _ hp
    obtain ⟨⟨c, hc, h10⟩, h11⟩ := hφ3 (p 1)
    obtain ⟨⟨c', hc', h12⟩, h13⟩ := hφ3 (p 2)
    have h14 := h7 c _ hc h13.1
    have h15 := h7 c' _ hc' h11.1
    replace h1 : F.field p 1 = 0 := h1
    replace h2 : F.field p 2 = 0 := h2
    rw [h4] at h1 h2
    simp only [h10, h12] at h1 h2
    have h16 : p 1 * (H.rate (p 0) - deriv H.speed (p 0) + g (p 0) * c * deriv φ (p 2)) = 0 := by
      refine Eq.trans ?_ h1
      simp
      ring
    have h17 : p 2 * (H.rate (p 0) + g (p 0) * c' * deriv φ (p 1)) = 0 := by
      refine Eq.trans ?_ (neg_eq_zero.2 h2)
      simp
      ring
    exact ⟨(mul_eq_zero.1 h16).resolve_right (by linarith),
      (mul_eq_zero.1 h17).resolve_right (by linarith)⟩

end SeibergWitten.HeegaardPlug
