/-
A chart around a point of a regular arc in which the arc is straight.
-/
import Canon.Lemmas.Skein.RogerYang.Independence.RegularArc
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Straight charts

Near an interior point a regular arc is, in a smooth chart, a segment of the real axis.

## Main statements

* `Skein.RogerYang.IsRegularArc.exists_boxChart`: the chart.
* `Skein.RogerYang.injective_mfderiv_of_leftInverse`: a map with a differentiable left inverse
  has an injective differential.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RogerYang

/-- A map with a differentiable left inverse near a point has an injective differential there. -/
theorem injective_mfderiv_of_leftInverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M] [ChartedSpace F M]
    {f : E → M} {g : M → E} {x : E} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) g (f x)) (hgf : g ∘ f =ᶠ[𝓝 x] id) :
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x) := by
  have h := mfderiv_comp x hg hf
  rw [hgf.mfderiv_eq, mfderiv_id] at h
  exact Function.LeftInverse.injective (g := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) g (f x)) fun v =>
    (DFunLike.congr_fun h v).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- **A straight chart.**  A regular arc on `[-1, 1]` is, near the parameter `0`, the real axis in
a smooth chart whose parameters fill a square. -/
theorem IsRegularArc.exists_boxChart {γ : ℝ → M} (h : IsRegularArc γ (-1) 1) :
    ∃ (r : ℝ) (X : OpenPartialHomeomorph ℂ M), 0 < r ∧ r ≤ 1 ∧
      X.source = {z : ℂ | |z.re| < r ∧ |z.im| < r} ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ X X.source ∧ ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ X.symm X.target ∧
      ∀ s : ℝ, |s| < r → X (s : ℂ) = γ s := by
  set e₀ := chartAt (EuclideanSpace ℝ (Fin 2)) (γ 0)
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  obtain ⟨δ, hδ, hδ1, hsrc⟩ : ∃ δ > 0, δ ≤ 1 ∧ ∀ t ∈ Ioo (-δ) δ, γ t ∈ e₀.source := by
    have hc := (h.contMDiffOn.continuousOn.continuousAt
      (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)).preimage_mem_nhds
        (e₀.open_source.mem_nhds (mem_chart_source _ _))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hc
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun t ht => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1, min_le_left δ 1], by linarith [ht.2, min_le_left δ 1]⟩
  set g : ℝ → ℂ := fun t => L (e₀ (γ t))
  have hsub : Ioo (-δ) δ ⊆ Icc (-1 : ℝ) 1 :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc (by linarith) hδ1)
  have hg : ContDiffOn ℝ ∞ g (Ioo (-δ) δ) :=
    L.contDiff.comp_contDiffOn
      ((contMDiffOn_chart (x := γ 0)).comp (h.contMDiffOn.mono hsub) hsrc).contDiffOn
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  have hg0 : ContDiffAt ℝ ∞ g 0 := hg.contDiffAt (isOpen_Ioo.mem_nhds h0δ)
  have hw : deriv g 0 ≠ 0 := by
    intro h0
    have htarget : L.symm (g 0) ∈ e₀.target := by
      simp only [g, L.symm_apply_apply]
      exact e₀.map_source (mem_chart_source _ _)
    have hsm : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) (fun z => e₀.symm (L.symm z)) (g 0) :=
      ((contMDiffOn_chart_symm.contMDiffAt (e₀.open_target.mem_nhds htarget)).comp (g 0)
        L.symm.contDiff.contMDiff.contMDiffAt).mdifferentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    refine h.mfderivWithin_ne_zero 0 (hsub h0δ) ?_
    have hnhds : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) zero_lt_one
    rw [mfderivWithin_of_mem_nhds hnhds]
    have heq : γ =ᶠ[𝓝 0] (fun z => e₀.symm (L.symm z)) ∘ g := by
      filter_upwards [isOpen_Ioo.mem_nhds h0δ] with t ht
      simp only [Function.comp_apply, g, L.symm_apply_apply, e₀.left_inv (hsrc t ht)]
    rw [heq.mfderiv_eq, mfderiv_comp 0 hsm (hg0.differentiableAt (by simp)).mdifferentiableAt,
      mfderiv_eq_fderiv]
    show mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z => e₀.symm (L.symm z)) (g 0) (fderiv ℝ g 0 1) = 0
    rw [show fderiv ℝ g 0 1 = 0 from h0]
    exact map_zero _
  set w := deriv g 0
  set F : ℂ → ℂ := fun z => g z.re + (z.im : ℂ) * (Complex.I * w)
  have hF : ContDiffOn ℝ ∞ F (Complex.re ⁻¹' Ioo (-δ) δ) :=
    (hg.comp Complex.reCLM.contDiff.contDiffOn fun z hz => hz).add
      (((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const).contDiffOn)
  have hV : IsOpen (Complex.re ⁻¹' Ioo (-δ) δ) := isOpen_Ioo.preimage Complex.continuous_re
  have h0V : (0 : ℂ) ∈ Complex.re ⁻¹' Ioo (-δ) δ := h0δ
  let D : ℂ ≃L[ℝ] ℂ :=
    (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 w hw)).restrictScalars ℝ
  have hD : HasFDerivAt F (D : ℂ →L[ℝ] ℂ) 0 := by
    have h1 : HasFDerivAt (fun z : ℂ => g z.re)
        ((ContinuousLinearMap.toSpanSingleton ℝ w).comp Complex.reCLM) 0 :=
      HasFDerivAt.comp (g := g) 0 (by simpa using (hg0.differentiableAt (by simp)).hasDerivAt.hasFDerivAt)
        Complex.reCLM.hasFDerivAt
    have h2 : HasFDerivAt (fun z : ℂ => (z.im : ℂ) * (Complex.I * w))
        ((Complex.I * w) • (Complex.ofRealCLM.comp Complex.imCLM)) 0 :=
      (Complex.ofRealCLM.hasFDerivAt.comp 0 Complex.imCLM.hasFDerivAt).mul_const (Complex.I * w)
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    simp [D, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im z]
    ring
  have hF0 : ContDiffAt ℝ ∞ F 0 := hF.contDiffAt (hV.mem_nhds h0V)
  let f : OpenPartialHomeomorph ℂ ℂ := hF0.toOpenPartialHomeomorph F hD (by simp)
  have hinv : ∀ᶠ z in 𝓝 (0 : ℂ), fderiv ℝ F z ∈ range ((↑) : (ℂ ≃L[ℝ] ℂ) → ℂ →L[ℝ] ℂ) := by
    have hc : ContinuousAt (fderiv ℝ F) 0 :=
      (hF.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt (hV.mem_nhds h0V)
    refine hc.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds ?_)
    rw [hD.fderiv]
    exact ⟨D, rfl⟩
  have hT : (fun z => e₀.symm (L.symm (F z))) 0 = γ 0 ∧ L.symm (F 0) ∈ e₀.target := by
    simp [F, g, e₀.left_inv (mem_chart_source _ _), e₀.map_source (mem_chart_source _ _)]
  have hnhds : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ f.source ∧ |z.re| < δ ∧ L.symm (F z) ∈ e₀.target ∧
      fderiv ℝ F z ∈ range ((↑) : (ℂ ≃L[ℝ] ℂ) → ℂ →L[ℝ] ℂ) := by
    filter_upwards [f.open_source.mem_nhds (hF0.mem_toOpenPartialHomeomorph_source hD (by simp)),
      hV.mem_nhds h0V, (L.symm.continuous.continuousAt.comp hF0.continuousAt).preimage_mem_nhds
        (e₀.open_target.mem_nhds hT.2), hinv] with z h1 h2 h3 h4
    exact ⟨h1, abs_lt.2 ⟨h2.1, h2.2⟩, h3, h4⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  set r := min (ε / 2) 1
  have hr : 0 < r := lt_min (half_pos hε) one_pos
  set B : Set ℂ := {z | |z.re| < r ∧ |z.im| < r}
  have hB : IsOpen B := (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hBball : ∀ z ∈ B, z ∈ f.source ∧ |z.re| < δ ∧ L.symm (F z) ∈ e₀.target ∧
      fderiv ℝ F z ∈ range ((↑) : (ℂ ≃L[ℝ] ℂ) → ℂ →L[ℝ] ℂ) := fun z hz => hball (by
    rw [mem_ball_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans_lt ?_
    linarith [hz.1, hz.2, min_le_left (ε / 2) 1])
  let X₀ : OpenPartialHomeomorph ℂ M :=
    (f.trans L.symm.toHomeomorph.toOpenPartialHomeomorph).trans e₀.symm
  have hX₀ : ∀ z, X₀ z = e₀.symm (L.symm (F z)) := fun z => rfl
  have hBs : B ⊆ X₀.source := fun z hz => by
    have := hBball z hz
    simp only [X₀, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨⟨this.1, trivial⟩, this.2.2.1⟩
  let X := X₀.restrOpen B hB
  have hXsrc : X.source = B := by
    simp only [X, OpenPartialHomeomorph.restrOpen_source, inter_eq_right.2 hBs]
  refine ⟨r, X, hr, min_le_right _ _, hXsrc, ?_, ?_, fun s hs => ?_⟩
  · intro z hz
    rw [hXsrc] at hz
    obtain ⟨-, hzre, hzt, -⟩ := hBball z hz
    refine (ContMDiffAt.comp (g := e₀.symm) (f := fun z => L.symm (F z)) z
      (contMDiffOn_chart_symm.contMDiffAt (e₀.open_target.mem_nhds hzt)) ?_).contMDiffWithinAt
    exact (L.symm.contDiff.contDiffAt.comp z
      (hF.contDiffAt (hV.mem_nhds (abs_lt.1 hzre)))).contMDiffAt
  · intro y hy
    have hxB : X.symm y ∈ B := hXsrc ▸ X.map_target hy
    have hy0 : y = X₀ (X.symm y) := (X.right_inv hy).symm
    obtain ⟨hfs, hzre, hzt, D', hD'⟩ := hBball _ hxB
    have hsrc' : y ∈ e₀.source := by rw [hy0, hX₀]; exact e₀.map_target hzt
    have hval : L (e₀ y) = F (X.symm y) := by
      conv_lhs => rw [hy0, hX₀, e₀.right_inv hzt, L.apply_symm_apply]
    have hfy : f.symm (L (e₀ y)) = X.symm y := rfl
    have hmem : L (e₀ y) ∈ f.target := by
      rw [hval]
      exact f.map_source hfs
    have hFz : ContDiffAt ℝ ∞ F (X.symm y) := hF.contDiffAt (hV.mem_nhds (abs_lt.1 hzre))
    have hsym : ContDiffAt ℝ ∞ f.symm (L (e₀ y)) := f.contDiffAt_symm (f₀' := D') hmem
      (by
        rw [hfy, hD']
        exact (hFz.differentiableAt (by simp)).hasFDerivAt)
      (by rw [hfy]; exact hFz)
    exact ((hsym.comp (e₀ y) L.contDiff.contDiffAt).contMDiffAt.comp y
      (contMDiffOn_chart.contMDiffAt (e₀.open_source.mem_nhds hsrc'))).contMDiffWithinAt
  · have hsB : (s : ℂ) ∈ B := ⟨by simpa using hs, by simpa using hr⟩
    obtain ⟨-, hsre, -, -⟩ := hBball _ hsB
    rw [Complex.ofReal_re, abs_lt] at hsre
    show X₀ (s : ℂ) = γ s
    simp [hX₀, F, g, e₀.left_inv (hsrc s hsre)]

end Skein.RogerYang

end
