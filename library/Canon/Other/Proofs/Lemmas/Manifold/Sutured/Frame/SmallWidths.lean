import Canon.Other.Proofs.Lemmas.Analysis.RegularParameter
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Cuts of small width are transversal to what is transversal to the piece and the sheet

Let the sheet be `φ = 1` and let `F` be a further map that is transversal to the edge off the
sheet, to the sheet off the edge and to both along their meeting. Then at all small widths the edge
of the cut, read by `|φ - 1|² · height`, is transversal to `F` on a compact part of the piece: the
derivative of that product is a combination of those of the height and of `Im φ` in which, near the
edge or the sheet, one coefficient outweighs the other.

## Main results

* `Canon.Sutured.eventually_surjective_cutGauge_mul`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

section Euclidean

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- Two functionals combined, and a map beside them. -/
private def combine (a b : ℝ) : ℝ × ℝ × V →L[ℝ] ℝ × V :=
  a • (ContinuousLinearMap.inl ℝ ℝ V).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × V)) +
    b • (ContinuousLinearMap.inl ℝ ℝ V).comp
      ((ContinuousLinearMap.fst ℝ ℝ V).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × V))) +
    (ContinuousLinearMap.inr ℝ ℝ V).comp
      ((ContinuousLinearMap.snd ℝ ℝ V).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × V)))

private theorem combine_apply (a b : ℝ) (v : ℝ × ℝ × V) :
    combine a b v = (a * v.1 + b * v.2.1, v.2.2) := by
  simp [combine]

private theorem surjective_combine_smul {A : E →L[ℝ] ℝ × ℝ × V} {a b r : ℝ} (hr : r ≠ 0)
    (h : Surjective ((combine a b).comp A)) : Surjective ((combine (r * a) (r * b)).comp A) := by
  intro w
  obtain ⟨v, hv⟩ := h (r⁻¹ * w.1, w.2)
  rw [ContinuousLinearMap.comp_apply, combine_apply, Prod.ext_iff] at hv
  refine ⟨v, ?_⟩
  rw [ContinuousLinearMap.comp_apply, combine_apply]
  refine Prod.ext ?_ hv.2
  linear_combination r * hv.1 + mul_inv_cancel_left₀ hr w.1

/-- On the open piece the derivative of the product is a combination. -/
private theorem fderiv_gauge_mul {η : E → ℝ} {f : E → ℂ} {G : E → V} {p : E}
    (hη : DifferentiableAt ℝ η p) (hf : DifferentiableAt ℝ f p) (hG : DifferentiableAt ℝ G p)
    (hn : ∀ᶠ y in 𝓝 p, ‖f y‖ = 1) (hre : (f p).re ≠ 0) :
    fderiv ℝ (fun y => (Complex.normSq (f y - 1) * η y, G y)) p =
      (combine (2 - 2 * (f p).re) (2 * η p * (f p).im / (f p).re)).comp
        (fderiv ℝ (fun y => (η y, (f y).im, G y)) p) := by
  have hR : HasFDerivAt (fun y => (f y).re) (Complex.reCLM.comp (fderiv ℝ f p)) p :=
    Complex.reCLM.hasFDerivAt.comp p hf.hasFDerivAt
  have hI : HasFDerivAt (fun y => (f y).im) (Complex.imCLM.comp (fderiv ℝ f p)) p :=
    Complex.imCLM.hasFDerivAt.comp p hf.hasFDerivAt
  have hsq : ∀ᶠ y in 𝓝 p, (f y).re * (f y).re + (f y).im * (f y).im = 1 := hn.mono fun y hy => by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hy, one_pow]
  have hzero := ((hR.mul hR).add (hI.mul hI)).unique
    ((hasFDerivAt_const (1 : ℝ) p).congr_of_eventuallyEq (hsq.mono fun y hy => by
      simpa only [Pi.add_apply, Pi.mul_apply] using hy))
  have hu : (fun y => (Complex.normSq (f y - 1) * η y, G y)) =ᶠ[𝓝 p]
      fun y => ((2 - 2 * (f y).re) * η y, G y) := hsq.mono fun y hy => by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Prod.mk.injEq, and_true]
    linear_combination η y * hy
  have h2 : HasFDerivAt (fun y => ((2 - 2 * (f y).re) * η y, G y)) _ p :=
    (((hR.const_mul 2).const_sub 2).mul hη.hasFDerivAt).prodMk hG.hasFDerivAt
  rw [hu.fderiv_eq, h2.fderiv, (hη.hasFDerivAt.prodMk (hI.prodMk hG.hasFDerivAt)).fderiv]
  refine ContinuousLinearMap.ext fun v => Prod.ext ?_ (by simp [combine_apply])
  have hv := DFunLike.congr_fun hzero v
  simp only [add_apply, smul_apply,
    zero_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul] at hv
  simp only [ContinuousLinearMap.prod_apply, add_apply,
    neg_apply, smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, combine_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  field_simp
  linear_combination -(η p / 2) * hv

variable [FiniteDimensional ℝ V]

/-- Near a point of the edge or of the sheet the product is transversal to the further map. -/
private theorem eventually_surjective_combine {η : E → ℝ} {f : E → ℂ} {G : E → V} {p : E}
    (hη : ContDiffAt ℝ ∞ η p) (hf : ContDiffAt ℝ ∞ f p) (hG : ContDiffAt ℝ ∞ G p)
    (hnn : ∀ᶠ y in 𝓝 p, 0 < η y → ∀ᶠ z in 𝓝 y, ‖f z‖ = 1)
    (hedge : η p = 0 → f p ≠ 1 → Surjective (fderiv ℝ (fun y => (η y, G y)) p))
    (hsheet : η p ≠ 0 → f p = 1 → Surjective (fderiv ℝ (fun y => ((f y).im, G y)) p))
    (hcorner : η p = 0 → f p = 1 → Surjective (fderiv ℝ (fun y => (η y, (f y).im, G y)) p))
    (h0 : η p = 0 ∨ f p = 1) :
    ∀ᶠ y in 𝓝 p, 0 < η y → 0 < Complex.normSq (f y - 1) →
      Surjective (fderiv ℝ (fun z => (Complex.normSq (f z - 1) * η z, G z)) y) := by
  have hI : ContDiffAt ℝ ∞ (fun y => (f y).im) p := Complex.imCLM.contDiff.contDiffAt.comp p hf
  set A : E → E →L[ℝ] ℝ × ℝ × V := fun y => fderiv ℝ (fun z => (η z, (f z).im, G z)) y
  have hA : ContinuousAt A p := (hη.prodMk (hI.prodMk hG)).continuousAt_fderiv (by simp)
  have hd := (((hη.of_le (m := 1) (by simp)).eventually (by simp)).and
    (((hf.of_le (m := 1) (by simp)).eventually (by simp)).and
      ((hG.of_le (m := 1) (by simp)).eventually (by simp)))).and hnn
  have hopen : IsOpen {L : E →L[ℝ] ℝ × V | Surjective L} := isOpen_setOf_surjective
  have hform : ∀ y, (ContDiffAt ℝ 1 η y ∧ ContDiffAt ℝ 1 f y ∧ ContDiffAt ℝ 1 G y) →
      (∀ᶠ z in 𝓝 y, ‖f z‖ = 1) → (f y).re ≠ 0 →
      fderiv ℝ (fun z => (Complex.normSq (f z - 1) * η z, G z)) y =
        (combine (2 - 2 * (f y).re) (2 * η y * (f y).im / (f y).re)).comp (A y) :=
    fun y h hy => fderiv_gauge_mul (h.1.differentiableAt (by simp))
      (h.2.1.differentiableAt (by simp)) (h.2.2.differentiableAt (by simp)) hy
  by_cases hp1 : f p = 1
  · have hre : ∀ᶠ y in 𝓝 p, 0 < (f y).re :=
      ((Complex.continuous_re.continuousAt.comp hf.continuousAt).eventually
        (isOpen_Ioi.mem_nhds (by simp [hp1])))
    by_cases hp0 : η p = 0
    · have hs : ∀ᶠ y in 𝓝 p, Surjective (A y) :=
        hA.preimage_mem_nhds (isOpen_setOf_surjective.mem_nhds (hcorner hp0 hp1))
      filter_upwards [hd, hre, hs] with y ⟨hy, hyn⟩ hy1 hys hpos hgauge
      rw [hform y hy (hyn hpos) hy1.ne']
      rw [ContinuousLinearMap.coe_comp]
      refine Surjective.comp (fun w => ?_) hys
      have hne : 2 - 2 * (f y).re ≠ 0 := by
        have h1 := (hyn hpos).self_of_nhds
        intro h2
        have h3 : (f y).re = 1 := by linarith
        have h4 : (f y).re * (f y).re + (f y).im * (f y).im = 1 := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h1, one_pow]
        have h5 : (f y).im = 0 := by
          rw [h3] at h4
          exact mul_self_eq_zero.1 (by linarith)
        exact hgauge.ne' (by simp [Complex.normSq_apply, h3, h5])
      exact ⟨(w.1 / (2 - 2 * (f y).re), 0, w.2), by
        simp [combine_apply, mul_div_cancel₀ w.1 hne]⟩
    · -- near the sheet the part of `Im φ` outweighs
      let s : E → ℝ := fun y => (f y).re * (f y).im / (η y * (1 + (f y).re))
      have hs : ContinuousAt s p := by
        have hηc := hη.continuousAt
        have hfc := hf.continuousAt
        refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
        simp [hp1, hp0]
      have key : ∀ᶠ y in 𝓝 p, Surjective ((combine (s y) 1).comp (A y)) := by
        have hc : ContinuousAt (fun y => (combine (V := V) (s y) 1).comp (A y)) p := by
          unfold combine
          fun_prop
        refine hc.preimage_mem_nhds (hopen.mem_nhds fun w => ?_)
        obtain ⟨v, hv⟩ := hsheet hp0 hp1 w
        refine ⟨v, ?_⟩
        have h1 : HasFDerivAt (fun y => (f y).im) _ p :=
          Complex.imCLM.hasFDerivAt.comp p (hf.differentiableAt (by simp)).hasFDerivAt
        have hG' := (hG.differentiableAt (by simp)).hasFDerivAt
        rw [(h1.prodMk hG').fderiv] at hv
        simp only [A, s, ((hη.differentiableAt (by simp)).hasFDerivAt.prodMk
          (h1.prodMk hG')).fderiv, ContinuousLinearMap.comp_apply, combine_apply, hp1,
          Complex.one_im, mul_zero, zero_div, zero_mul, zero_add, one_mul]
        simpa using hv
      filter_upwards [hd, hre, key] with y ⟨hy, hyn⟩ hy1 hys hpos hgauge
      rw [hform y hy (hyn hpos) hy1.ne']
      have h4 : (f y).re * (f y).re + (f y).im * (f y).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, (hyn hpos).self_of_nhds, one_pow]
      have him : (f y).im ≠ 0 := fun h5 => by
        rw [h5, mul_zero, add_zero] at h4
        have h3 : (f y).re = 1 := by nlinarith
        exact hgauge.ne' (by simp [Complex.normSq_apply, h3, h5])
      set r := 2 * η y * (f y).im / (f y).re with hr
      have hr0 : r ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpos.ne') him) hy1.ne'
      have hrs : r * s y = 2 - 2 * (f y).re := by
        simp only [hr, s]
        have h1 : (1 + (f y).re) ≠ 0 := by linarith
        field_simp
        linear_combination h4
      simpa only [hrs, mul_one] using surjective_combine_smul hr0 hys
  · -- on the edge off the sheet the product is the height times a positive function
    have hp0 : η p = 0 := h0.resolve_right hp1
    have hq : ContDiffAt ℝ ∞ (fun y => Complex.normSq (f y - 1)) p := by
      simp only [Complex.normSq_eq_norm_sq]
      exact (hf.sub contDiffAt_const).norm_sq ℝ
    have hc := ((hq.mul hη).prodMk hG).continuousAt_fderiv (by simp)
    refine Filter.Eventually.mono (hc.eventually (hopen.mem_nhds fun w => ?_)) fun y hy _ _ => hy
    have hq0 : Complex.normSq (f p - 1) ≠ 0 := by simp [sub_eq_zero, hp1]
    have hη' := (hη.differentiableAt (by simp)).hasFDerivAt
    have hG' := (hG.differentiableAt (by simp)).hasFDerivAt
    obtain ⟨v, hv⟩ := hedge hp0 hp1 (w.1 / Complex.normSq (f p - 1), w.2)
    rw [(hη'.prodMk hG').fderiv, ContinuousLinearMap.prod_apply, Prod.ext_iff] at hv
    refine ⟨v, ?_⟩
    have h2 : HasFDerivAt (fun y => (Complex.normSq (f y - 1) * η y, G y)) _ p :=
      ((hq.differentiableAt (by simp)).hasFDerivAt.mul hη').prodMk hG'
    rw [h2.fderiv]
    simp only [ContinuousLinearMap.prod_apply,
      smul_apply, hp0, zero_smul, add_zero, smul_eq_mul]
    obtain ⟨hv₁, hv₂⟩ := hv
    dsimp only at hv₁ hv₂
    rw [hv₁, hv₂, mul_div_cancel₀ _ hq0]

end Euclidean

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {P : Piece N} {φ : N → ℂ} {F : N → V}

/-- Surjectivity of a derivative read in a fixed chart. -/
private theorem surjective_mfderiv_iff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : N → W} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ G) {x₀ x : N}
    (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, W) G x) ↔
      Surjective (fderiv ℝ (G ∘ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).symm)
        (chartAt (EuclideanSpace ℝ (Fin 3)) x₀ x)) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x₀
  have he := mdifferentiable_chart (I := 𝓡 3) x₀
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, W) (G ∘ e.symm) (e x) :=
    ((hG (e.symm (e x))).mdifferentiableAt (by simp)).comp (e x)
      (he.mdifferentiableAt_symm (e.map_source hx))
  have heq : G =ᶠ[𝓝 x] (G ∘ e.symm) ∘ e :=
    (e.open_source.eventually_mem hx).mono fun y hy => by
      rw [Function.comp_apply, Function.comp_apply, e.left_inv hy]
  rw [heq.mfderiv_eq, mfderiv_comp x hd (he.mdifferentiableAt hx), mfderiv_eq_fderiv]
  refine ⟨fun h w => ?_, fun h => h.comp (he.mfderiv_surjective hx)⟩
  obtain ⟨v, hv⟩ := h w
  exact ⟨_, hv⟩

omit [FiniteDimensional ℝ V] in
private theorem contDiffAt_chart {G : N → V} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G) {x₀ x : N}
    (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source) :
    ContDiffAt ℝ ∞ (G ∘ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).symm)
      (chartAt (EuclideanSpace ℝ (Fin 3)) x₀ x) :=
  (contMDiffOn_iff_contDiffOn.1 (hG.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas x₀)))).contDiffAt
      ((chartAt (EuclideanSpace ℝ (Fin 3)) x₀).open_target.mem_nhds
        ((chartAt (EuclideanSpace ℝ (Fin 3)) x₀).map_source hx))

variable (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (hn : ∀ x, 0 ≤ P.height x → ‖φ x‖ = 1)
  (hF : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ F)
include hφ hn hF

/-- If `F` is transversal to the edge off the sheet, to the sheet off the edge and to both where
they meet, then on a compact part of the piece it is transversal to the edges of all cuts of small
width. -/
theorem eventually_surjective_cutGauge_mul {K : Set N} (hK : IsCompact K)
    (hKP : K ⊆ {x | 0 ≤ P.height x})
    (hedge : ∀ x ∈ K, P.height x = 0 → φ x ≠ 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (P.height y, F y)) x))
    (hsheet : ∀ x ∈ K, 0 < P.height x → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => ((φ y).im, F y)) x))
    (hcorner : ∀ x ∈ K, P.height x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × V) (fun y => (P.height y, (φ y).im, F y)) x)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ K, Piece.cutGauge φ x * P.height x = δ →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V)
        (fun y => (Piece.cutGauge φ y * P.height y, F y)) x) := by
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height := P.isCompactSide.contMDiff
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contMDiff.comp hφ
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Piece.cutGauge φ) := by
    have : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq (z - 1) := by
      simp only [Complex.normSq_eq_norm_sq]
      exact (contDiff_id.sub contDiff_const).norm_sq ℝ
    exact this.contMDiff.comp hφ
  set u : N → ℝ := fun y => Piece.cutGauge φ y * P.height y
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := hg.mul hh
  have hs2 := (hu.prodMk_space hF)
  -- near each point of the edge or of the sheet
  have hloc : ∀ x₀ ∈ K, u x₀ = 0 → ∀ᶠ x in 𝓝 x₀, x ∈ K → 0 < u x →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (u y, F y)) x) := by
    intro x₀ hx₀ hu₀
    set e := chartAt (EuclideanSpace ℝ (Fin 3)) x₀
    have hxe : x₀ ∈ e.source := mem_chart_source _ x₀
    have h := eventually_surjective_combine (η := P.height ∘ e.symm) (f := φ ∘ e.symm)
      (G := F ∘ e.symm) (p := e x₀) (contDiffAt_chart hh hxe)
      (contDiffAt_chart hφ hxe) (contDiffAt_chart hF hxe) ?_ (fun h1 h2 => ?_) (fun h1 h2 => ?_)
      (fun h1 h2 => ?_) ?_
    · filter_upwards [(e.continuousAt hxe).eventually h, e.open_source.eventually_mem hxe]
        with x hx hxs hxK hpos
      have hh0 : 0 < P.height x ∧ 0 < Piece.cutGauge φ x := by
        have h1 := hKP hxK
        have h2 : 0 ≤ Piece.cutGauge φ x := Complex.normSq_nonneg _
        exact ⟨pos_of_mul_pos_right hpos h2, pos_of_mul_pos_left hpos h1⟩
      rw [surjective_mfderiv_iff hs2 hxs]
      exact hx (by simpa [e.left_inv hxs] using hh0.1) (by
        simpa [e.left_inv hxs, Piece.cutGauge] using hh0.2)
    · filter_upwards [e.open_target.eventually_mem (e.map_source hxe)] with z hz hpos
      have h1 : ∀ᶠ w in 𝓝 z, 0 < P.height (e.symm w) :=
        ((hh.continuous.continuousAt.comp (e.continuousAt_symm hz)).eventually
          (isOpen_Ioi.mem_nhds hpos))
      exact h1.mono fun w hw => hn _ hw.le
    · simp only [Function.comp_apply, e.left_inv hxe] at h1 h2
      exact (surjective_mfderiv_iff (hh.prodMk_space hF) hxe).1 (hedge x₀ hx₀ h1 h2)
    · simp only [Function.comp_apply, e.left_inv hxe] at h1 h2
      exact (surjective_mfderiv_iff (him.prodMk_space hF) hxe).1
        (hsheet x₀ hx₀ (lt_of_le_of_ne (hKP hx₀) (Ne.symm h1)) h2)
    · simp only [Function.comp_apply, e.left_inv hxe] at h1 h2
      exact (surjective_mfderiv_iff (hh.prodMk_space (him.prodMk_space hF)) hxe).1
        (hcorner x₀ hx₀ h1 h2)
    · simp only [Function.comp_apply, e.left_inv hxe]
      rcases mul_eq_zero.1 hu₀ with h1 | h1
      · exact Or.inr (sub_eq_zero.1 (Complex.normSq_eq_zero.1 h1))
      · exact Or.inl h1
  -- the rest is compact and has a positive least value
  let G : Set N := interior {x | x ∈ K → 0 < u x →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (u y, F y)) x)}
  have hzero : ∀ x ∈ K, u x = 0 → x ∈ G := fun x hx h0 =>
    mem_interior_iff_mem_nhds.2 (hloc x hx h0)
  rcases (K \ G).eq_empty_or_nonempty with he | hne
  · filter_upwards [self_mem_nhdsWithin] with δ hδ x hx hux
    exact interior_subset (sdiff_eq_empty.1 he hx) hx (lt_of_lt_of_eq hδ hux.symm)
  · obtain ⟨m, hm, hmin⟩ := (hK.diff isOpen_interior).exists_isMinOn hne hu.continuous.continuousOn
    have hpos : 0 < u m := by
      refine lt_of_le_of_ne (mul_nonneg (Complex.normSq_nonneg _) (hKP hm.1)) fun h => hm.2 ?_
      exact hzero m hm.1 h.symm
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hpos)] with δ hδ hδm x hx hux
    by_cases hxG : x ∈ G
    · exact interior_subset hxG hx (lt_of_lt_of_eq hδ hux.symm)
    · exact absurd (hmin ⟨hx, hxG⟩ : u m ≤ u x) (not_le.2 (lt_of_eq_of_lt hux hδm))

end Canon.Sutured
