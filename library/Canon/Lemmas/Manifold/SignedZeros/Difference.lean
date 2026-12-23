/-
The signed number of zeros of a difference in other coordinates.
-/
import Canon.Lemmas.Manifold.SignedZeros.Parts

/-!
# Zeros and changes of the values

## Main results

* `SignedZeros.IsOrientedAtlas.hasZeroNumber_clm_apply`: the number of zeros after a linear change
  of the values, which depends on the point.
* `SignedZeros.IsOrientedAtlas.hasZeroNumber_sub`: the number of points where two maps are equal, in
  other coordinates of their values.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace SignedZeros

variable {X E E' : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {κ : X → OpenPartialHomeomorph X E} {V : Set X} {f : X → E} {n : ℤ} {s : SignType}
  (hκ : IsOrientedAtlas κ)
include hκ

/-- A linear change of the values, which depends on the point, multiplies the number of zeros by the
sign of its determinant. -/
theorem IsOrientedAtlas.hasZeroNumber_clm_apply (h : HasZeroNumber κ V f n) {B : X → E →L[ℝ] E}
    (hB : ∀ x ∈ V, SmoothAt κ B x) (hs : ∀ x ∈ V, SignType.sign (B x).det = s) (hs0 : s ≠ 0) :
    HasZeroNumber κ V (fun x => B x (f x)) (s * n) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨K, ε, hK, hKV, hz, hε, hn⟩ := h
  have hdet : ∀ x ∈ V, (B x).det ≠ 0 := fun x hx h0 => hs0 (by rw [← hs x hx, h0, sign_zero])
  let C : X → E →L[ℝ] E := fun x => (B x).inverse
  have hBC : ∀ x ∈ V, ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = B x ∧ (e.symm : E →L[ℝ] E) = C x :=
    fun x hx => ⟨(B x).toContinuousLinearEquivOfDetNeZero (hdet x hx), by simp, by
      rw [← ContinuousLinearMap.inverse_equiv]
      simp [C]⟩
  have hC : ∀ x ∈ V, SmoothAt κ C x := fun x hx => by
    obtain ⟨e, he, -⟩ := hBC x hx
    refine ContDiffAt.comp (κ x x) (g := ContinuousLinearMap.inverse) ?_ (hB x hx)
    rw [(κ x).left_inv (hκ.mem_source x), ← he]
    exact contDiffAt_map_inverse e
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := C) fun x hx =>
    (hκ.continuousAt (hC x (hKV hx))).continuousWithinAt
  have hs2 : (s : ℤ) * s = 1 := (by decide : ∀ s : SignType, s ≠ 0 → (s : ℤ) * s = 1) s hs0
  refine ⟨K, ε / (|M| + 1), hK, hKV, fun x hx h0 => hz x hx ?_, by positivity,
    fun G hG hGr hGf => ?_⟩
  · obtain ⟨e, he, -⟩ := hBC x hx
    exact e.map_eq_zero_iff.1 ((DFunLike.congr_fun he _).trans h0)
  have hGs : ∀ x ∈ K, SmoothAt κ (fun x => C x (G x)) x := fun x hx => (hC x (hKV hx)).clm_apply
    (hG x hx)
  have hG0 : ∀ x ∈ K, C x (G x) = 0 ↔ G x = 0 := fun x hx => by
    obtain ⟨e, -, he⟩ := hBC x (hKV hx)
    rw [← he]
    exact e.symm.map_eq_zero_iff
  have hjac : ∀ x ∈ K, G x = 0 →
      (s : ℤ) * jacobianSign κ (fun x => C x (G x)) x = jacobianSign κ G x := fun x hx h0 => by
    obtain ⟨e, he, he'⟩ := hBC x (hKV hx)
    have h1 := (((hC x (hKV hx)).differentiableAt (by simp)).hasFDerivAt.clm_apply
      ((hG x hx).differentiableAt (by simp)).hasFDerivAt).fderiv
    have h2 : (κ x).symm (κ x x) = x := (κ x).left_inv (hκ.mem_source x)
    simp only [Function.comp_apply, h2, h0, map_zero, add_zero] at h1
    have h3 : (fderiv ℝ ((fun x => C x (G x)) ∘ (κ x).symm) (κ x x)) =
        (C x).comp (fderiv ℝ (G ∘ (κ x).symm) (κ x x)) := by
      refine h1.trans ?_
      ext v
      simp
    have h4 : (C x).det * (B x).det = 1 := by
      rw [← he, ← he']
      exact e.toLinearEquiv.det_symm_mul_det
    have h5 : SignType.sign (C x).det = s := by
      have h6 := congrArg SignType.sign h4
      rw [sign_mul, hs x (hKV hx), sign_one] at h6
      exact (by decide : ∀ a b : SignType, a * b = 1 → a = b) _ _ h6
    rw [jacobianSign, h3, jacobianSign, show ((C x).comp (fderiv ℝ (G ∘ (κ x).symm) (κ x x))).det =
      (C x).det * (fderiv ℝ (G ∘ (κ x).symm) (κ x x)).det from map_mul LinearMap.det _ _, sign_mul,
      h5, SignType.coe_mul, ← mul_assoc, hs2, one_mul]
  have h1 := hn _ hGs (fun x hx h0 h1 => hGr x hx ((hG0 x hx).1 h0) ?_) fun x hx => ?_
  · have h2 : K ∩ (fun x => C x (G x)) ⁻¹' {0} = K ∩ G ⁻¹' {0} :=
      Set.ext fun x => and_congr_right fun hx => hG0 x hx
    rw [← h1, count, count, h2, mul_finsum_mem]
    exact finsum_mem_congr rfl fun x hx => (hjac x hx.1 hx.2).symm
  · rw [← hjac x hx ((hG0 x hx).1 h0), h1, mul_zero]
  · obtain ⟨e, he, he'⟩ := hBC x (hKV hx)
    have h2 : C x (G x) - f x = C x (G x - B x (f x)) := by
      rw [map_sub, ← he, ← he']
      simp
    rw [h2]
    refine ((C x).le_opNorm _).trans_lt ?_
    have h3 := (lt_div_iff₀ (by positivity)).1 (hGf x hx)
    have h4 := norm_nonneg (G x - B x (f x))
    have h5 := (hM x hx).trans (le_abs_self M)
    nlinarith

/-- **The number of points where two maps are equal**, in coordinates `Θ` of their values. -/
theorem IsOrientedAtlas.hasZeroNumber_sub [T2Space X] (hV : IsOpen V) {F₁ F₂ : X → E} {Θ : E → E'}
    {A : X → E' →L[ℝ] E} {O : Set E} (hO : IsOpen O) (hΘ : ContDiffOn ℝ ∞ Θ O)
    (hF₁ : ∀ x ∈ V, SmoothAt κ F₁ x) (hF₂ : ContinuousOn F₂ V) (h₁ : MapsTo F₁ V O)
    (h₂ : MapsTo F₂ V O) (hA : ∀ x ∈ V, SmoothAt κ A x)
    (hs : ∀ x ∈ V, SignType.sign ((A x).comp (fderiv ℝ Θ (F₁ x))).det = s) (hs0 : s ≠ 0)
    (h0 : ∀ x ∈ V, A x (Θ (F₁ x) - Θ (F₂ x)) = 0 → F₁ x = F₂ x)
    (h : HasZeroNumber κ V (fun x => F₁ x - F₂ x) n) :
    HasZeroNumber κ V (fun x => A x (Θ (F₁ x) - Θ (F₂ x))) (s * n) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hΘO : ∀ y ∈ O, ContDiffAt ℝ ∞ Θ y := fun y hy => hΘ.contDiffAt (hO.mem_nhds hy)
  have hF₁c : ContinuousOn F₁ V := fun x hx => (hκ.continuousAt (hF₁ x hx)).continuousWithinAt
  let B : X → E →L[ℝ] E := fun x => (A x).comp (fderiv ℝ Θ (F₁ x))
  have hB : ∀ x ∈ V, SmoothAt κ B x := fun x hx => by
    refine (hA x hx).clm_comp (ContDiffAt.comp (κ x x) (g := fderiv ℝ Θ) ?_ (hF₁ x hx))
    rw [(κ x).left_inv (hκ.mem_source x)]
    exact (hΘO _ (h₁ hx)).fderiv_right (by simp)
  have hBc : ContinuousOn (fun x => B x (F₁ x - F₂ x)) V :=
    ContinuousOn.clm_apply (fun x hx => (hκ.continuousAt (hB x hx)).continuousWithinAt)
      (hF₁c.sub hF₂)
  have hDc : ContinuousOn (fun x => A x (Θ (F₁ x) - Θ (F₂ x))) V :=
    ContinuousOn.clm_apply (fun x hx => (hκ.continuousAt (hA x hx)).continuousWithinAt)
      ((hΘ.continuousOn.comp hF₁c h₁).sub (hΘ.continuousOn.comp hF₂ h₂))
  -- near the points where the maps are equal, the linear part of `Θ` is enough
  let P : X → Prop := fun x => x ∈ V ∧ ‖A x (Θ (F₁ x) - Θ (F₂ x)) - B x (F₁ x - F₂ x)‖ ≤
    2⁻¹ * ‖B x (F₁ x - F₂ x)‖
  have hBi : ∀ x ∈ V, (B x).det ≠ 0 := fun x hx h1 => hs0 (by rw [← hs x hx, h1, sign_zero])
  have hP : ∀ x₀ ∈ V, F₁ x₀ = F₂ x₀ → ∀ᶠ x in 𝓝 x₀, P x := fun x₀ hx₀ he => by
    have hc₁ : ContinuousAt F₁ x₀ := hF₁c.continuousAt (hV.mem_nhds hx₀)
    have hc₂ : ContinuousAt F₂ x₀ := hF₂.continuousAt (hV.mem_nhds hx₀)
    have hΘ₀ := hΘO _ (h₁ hx₀)
    let C : X → E →L[ℝ] E := fun x => (B x).inverse
    have hC : ContinuousAt C x₀ := by
      have h1 := (contDiffAt_map_inverse (n := 0)
        ((B x₀).toContinuousLinearEquivOfDetNeZero (hBi x₀ hx₀))).continuousAt
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] at h1
      exact h1.comp (hκ.continuousAt (hB x₀ hx₀))
    obtain ⟨a, ha⟩ : ∃ a, ∀ᶠ x in 𝓝 x₀, ‖A x‖ < a :=
      ⟨_, (hκ.continuousAt (hA x₀ hx₀)).norm.eventually (gt_mem_nhds (lt_add_one _))⟩
    obtain ⟨b, hb⟩ : ∃ b, ∀ᶠ x in 𝓝 x₀, ‖C x‖ < b :=
      ⟨_, hC.norm.eventually (gt_mem_nhds (lt_add_one _))⟩
    have ha0 : 0 < a := (norm_nonneg _).trans_lt ha.self_of_nhds
    have hb0 : 0 < b := (norm_nonneg _).trans_lt hb.self_of_nhds
    set c := (4 * a * b)⁻¹ with hc
    have hc0 : 0 < c := by positivity
    have h1 : Tendsto (fun x => (F₁ x, F₂ x)) (𝓝 x₀) (𝓝 (F₁ x₀, F₁ x₀)) :=
      hc₁.prodMk_nhds (he ▸ hc₂)
    have h2 : ContinuousAt (fun x => fderiv ℝ Θ (F₁ x)) x₀ :=
      ContinuousAt.comp (g := fderiv ℝ Θ) (hΘ₀.fderiv_right (m := 0) (by simp)).continuousAt hc₁
    filter_upwards [hV.mem_nhds hx₀, ha, hb, h1.eventually ((hΘ₀.hasStrictFDerivAt
      (by simp)).isLittleO.def hc0), h2.eventually (Metric.closedBall_mem_nhds _ hc0)] with
      x hxV hxa hxb h3 h4
    refine ⟨hxV, ?_⟩
    rw [dist_comm, dist_eq_norm] at h4
    set u := F₁ x - F₂ x
    have h5 : ‖u‖ ≤ b * ‖B x u‖ := by
      have h6 : u = C x (B x u) := by
        have h7 := (B x).coe_toContinuousLinearEquivOfDetNeZero (hBi x hxV)
        set e := (B x).toContinuousLinearEquivOfDetNeZero (hBi x hxV)
        simp [C, ← h7]
      conv_lhs => rw [h6]
      exact ((C x).le_opNorm _).trans (by gcongr)
    have h6 : A x (Θ (F₁ x) - Θ (F₂ x)) - B x u = A x ((Θ (F₁ x) - Θ (F₂ x) -
        fderiv ℝ Θ (F₁ x₀) u) + (fderiv ℝ Θ (F₁ x₀) - fderiv ℝ Θ (F₁ x)) u) := by
      simp [B]
    have h7 := ((fderiv ℝ Θ (F₁ x₀) - fderiv ℝ Θ (F₁ x)).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right h4 (norm_nonneg u))
    rw [h6]
    calc _ ≤ a * (c * ‖u‖ + c * ‖u‖) := ((A x).le_opNorm _).trans (mul_le_mul hxa.le
          ((norm_add_le _ _).trans (add_le_add h3 h7)) (norm_nonneg _) ha0.le)
      _ ≤ a * (c * (b * ‖B x u‖) + c * (b * ‖B x u‖)) := by gcongr
      _ = 2⁻¹ * ‖B x u‖ := by
        rw [hc]
        field_simp
        ring
  have hW : IsOpen {x | ∀ᶠ y in 𝓝 x, P y} := isOpen_setOfPred_eventually_nhds
  have hWV : {x | ∀ᶠ y in 𝓝 x, P y} ⊆ V := fun x hx => hx.self_of_nhds.1
  have hB0 : ∀ x ∈ V, B x (F₁ x - F₂ x) = 0 → F₁ x = F₂ x := fun x hx h1 =>
    sub_eq_zero.1 (((B x).toContinuousLinearEquivOfDetNeZero (hBi x hx)).map_eq_zero_iff.1 h1)
  have h1 := hκ.hasZeroNumber_of_subset hV hW hBc (hBc.mono hWV)
    (hκ.hasZeroNumber_clm_apply h hB hs hs0) (fun x hx h1 => hP x hx (hB0 x hx h1))
    (fun x hx _ => hWV hx) fun x _ => rfl
  refine (hκ.hasZeroNumber_of_segment hW (hBc.mono hWV) (hDc.mono hWV) h1
    fun x hx t ht => ?_).mono hWV fun x hx h1 => hP x hx (h0 x hx h1)
  have h2 := hx.self_of_nhds.2
  set f := B x (F₁ x - F₂ x)
  set g := A x (Θ (F₁ x) - Θ (F₂ x))
  have h3 : (1 - t) • f + t • g = f + t • (g - f) := by module
  rw [h3]
  constructor
  · intro h4
    have h5 := congrArg norm (eq_neg_of_add_eq_zero_left h4)
    rw [norm_neg, norm_smul, Real.norm_of_nonneg ht.1] at h5
    have h6 : ‖f‖ ≤ 0 := by nlinarith [norm_nonneg (g - f), norm_nonneg f, ht.1, ht.2]
    exact norm_le_zero_iff.1 h6
  · intro h4
    rw [h4, norm_zero, mul_zero, norm_le_zero_iff] at h2
    rw [h4, h2, smul_zero, add_zero]

end SignedZeros
