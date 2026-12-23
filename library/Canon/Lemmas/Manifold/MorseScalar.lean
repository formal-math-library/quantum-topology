/-
The Hessian of a function of a real function on a manifold.
-/
import Canon.Lemmas.Manifold.Morse

/-!
# The Hessian of a function of a function

For a real function `h` on a manifold and a function `g` of one real variable whose derivative
vanishes at the value `h x`, the Hessian of `g ∘ h` at `x` is `g'' (h x) · dh ⊗ dh`.  The
statement covers boundary points.

* `Manifold.chartHessian_comp_apply`: the formula.
* `Manifold.chartHessian_comp_eq_zero`: the Hessian vanishes if the second derivative of `g`
  vanishes too.
* `Manifold.not_isNondegenerateCriticalPoint_comp`: then the point is a degenerate critical
  point (or not a critical point at all).
-/

open scoped Manifold
open Filter Topology Set

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Second-order chain rule at a critical value.**  Let `h : M → ℝ` be of class `C²` at `x`
and let `g : ℝ → ℝ` be of class `C²` at `h x` with `g' (h x) = 0`.  Then the Hessian of `g ∘ h`
at `x`, read in the preferred chart, is `(u, v) ↦ g'' (h x) · a (u) · a (v)`, where `a` is the
differential of `h` at `x`. -/
theorem chartHessian_comp_apply {h : M → ℝ} {g : ℝ → ℝ} {x : M}
    (hh : ContMDiffAt I 𝓘(ℝ, ℝ) 2 h x) (hg : ContDiffAt ℝ 2 g (h x)) (hg' : deriv g (h x) = 0)
    {a : E →L[ℝ] ℝ} (ha : mfderiv I 𝓘(ℝ, ℝ) h x = a) (u v : E) :
    chartHessianB I (g ∘ h) x u v = deriv (deriv g) (h x) * (a u * a v) := by
  have hp : extChartAt I x x ∈ range I := mem_range_self _
  have hinv : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv (I := I) x
  obtain ⟨φ, hφdef⟩ : ∃ φ : E → ℝ, φ = h ∘ (extChartAt I x).symm := ⟨_, rfl⟩
  have hφx : φ (extChartAt I x x) = h x := by rw [hφdef, Function.comp_apply, hinv]
  have hφ : ContDiffWithinAt ℝ 2 φ (range I) (extChartAt I x x) := by
    have h1 := (contMDiffAt_iff.1 hh).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h1
    rw [hφdef]
    exact h1
  have hmf : a = fderivWithin ℝ φ (range I) (extChartAt I x x) := by
    rw [← ha, (hh.mdifferentiableAt (by norm_num)).mfderiv, writtenInExtChartAt_real, hφdef]
  -- `φ` is differentiable within the range of the model near the image of `x`
  obtain ⟨o, ho, hxo, hφo⟩ := hφ.contDiffOn' (m := 2) le_rfl (by simp)
  rw [insert_eq_of_mem hp] at hφo
  have hdiff : ∀ y ∈ range I ∩ o, DifferentiableWithinAt ℝ φ (range I) y := fun y hy =>
    ((hφo y hy).differentiableWithinAt (by norm_num)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (ho.mem_nhds hy.2))
  -- `g` is differentiable near `h x`, and `g'` is differentiable at `h x`
  have hg1 : ∀ᶠ z in 𝓝 (h x), DifferentiableAt ℝ g z := by
    filter_upwards [hg.eventually (by simp)] with z hz
    exact hz.differentiableAt (by norm_num)
  have hg1' : ∀ᶠ y in 𝓝[range I] (extChartAt I x x), DifferentiableAt ℝ g (φ y) := by
    have ht : Tendsto φ (𝓝[range I] (extChartAt I x x)) (𝓝 (h x)) := by
      have := hφ.continuousWithinAt.tendsto
      rwa [hφx] at this
    exact ht.eventually hg1
  have hg2 : HasDerivAt (deriv g) (deriv (deriv g) (h x)) (h x) := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ g) (h x) :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h2 : DifferentiableAt ℝ (fun z => fderiv ℝ g z 1) (h x) :=
      h1.clm_apply (differentiableAt_const 1)
    exact DifferentiableAt.hasDerivAt h2
  -- the first derivative of the composite near the image of `x`
  have heq : fderivWithin ℝ (g ∘ φ) (range I) =ᶠ[𝓝[range I] (extChartAt I x x)]
      fun y => deriv g (φ y) • fderivWithin ℝ φ (range I) y := by
    filter_upwards [hg1', inter_mem_nhdsWithin _ (ho.mem_nhds hxo)] with y hy hy'
    exact (hy.hasDerivAt.comp_hasFDerivWithinAt y (hdiff y hy').hasFDerivWithinAt).fderivWithin
      (I.uniqueDiffOn y hy'.1)
  have hc : HasFDerivWithinAt (fun y => deriv g (φ y))
      (deriv (deriv g) (h x) • fderivWithin ℝ φ (range I) (extChartAt I x x)) (range I)
      (extChartAt I x x) := by
    have hg2' : HasDerivAt (deriv g) (deriv (deriv g) (h x)) (φ (extChartAt I x x)) := by
      rw [hφx]
      exact hg2
    exact hg2'.comp_hasFDerivWithinAt _
      (hφ.differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have hL : HasFDerivWithinAt (fderivWithin ℝ φ (range I))
      (fderivWithin ℝ (fderivWithin ℝ φ (range I)) (range I) (extChartAt I x x)) (range I)
      (extChartAt I x x) :=
    ((hφ.fderivWithin_right I.uniqueDiffOn (m := 1) (by norm_num) hp).differentiableWithinAt
      (by norm_num)).hasFDerivWithinAt
  have hprod : fderivWithin ℝ (fun y => deriv g (φ y) • fderivWithin ℝ φ (range I) y) (range I)
      (extChartAt I x x) = deriv g (φ (extChartAt I x x)) •
        fderivWithin ℝ (fderivWithin ℝ φ (range I)) (range I) (extChartAt I x x) +
      (deriv (deriv g) (h x) • fderivWithin ℝ φ (range I) (extChartAt I x x)).smulRight
        (fderivWithin ℝ φ (range I) (extChartAt I x x)) :=
    (hc.smul hL).fderivWithin (I.uniqueDiffOn _ hp)
  have hcomp : (g ∘ h) ∘ (extChartAt I x).symm = g ∘ φ := by rw [hφdef]; rfl
  rw [chartHessianB, hcomp, heq.fderivWithin_eq (heq.self_of_nhdsWithin hp), hprod, hφx, hg',
    hmf]
  simp [mul_assoc]

/-- If the first two derivatives of `g` vanish at `h x`, the Hessian of `g ∘ h` at `x` is zero. -/
theorem chartHessian_comp_eq_zero {h : M → ℝ} {g : ℝ → ℝ} {x : M}
    (hh : ContMDiffAt I 𝓘(ℝ, ℝ) 2 h x) (hg : ContDiffAt ℝ 2 g (h x)) (hg' : deriv g (h x) = 0)
    (hg'' : deriv (deriv g) (h x) = 0) : chartHessianB I (g ∘ h) x = 0 := by
  ext u v
  rw [chartHessian_comp_apply hh hg hg' rfl u v, hg'']
  simp

/-- If the first two derivatives of `g` vanish at `h x` and the model vector space is not
reduced to zero, then `x` is not a non-degenerate critical point of `g ∘ h`. -/
theorem not_isNondegenerateCriticalPoint_comp [FiniteDimensional ℝ E] [IsManifold I 2 M] [Nontrivial E] {h : M → ℝ} {g : ℝ → ℝ} {x : M}
    (hh : ContMDiffAt I 𝓘(ℝ, ℝ) 2 h x) (hg : ContDiffAt ℝ 2 g (h x)) (hg' : deriv g (h x) = 0)
    (hg'' : deriv (deriv g) (h x) = 0) : ¬ IsNondegenerateCriticalPointB I (g ∘ h) x := by
  intro hnd
  have hgd : DifferentiableAt ℝ g (h x) := hg.differentiableAt (by norm_num)
  have hg0 : fderiv ℝ g (h x) = 0 := by
    ext
    simp [fderiv_eq_smul_deriv, hg']
  have hcrit : IsCriticalPoint I (g ∘ h) x := by
    refine ⟨hgd.mdifferentiableAt.comp x (hh.mdifferentiableAt (by norm_num)), ?_⟩
    rw [mfderiv_comp x hgd.mdifferentiableAt (hh.mdifferentiableAt (by norm_num)),
      mfderiv_eq_fderiv, hg0]
    exact ContinuousLinearMap.zero_comp _
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  obtain ⟨v, hv⟩ := hnd.exists_chartHessian_ne_zero (hnd.isInteriorPoint hcrit) hu
  rw [chartHessian_comp_eq_zero hh hg hg' hg''] at hv
  exact hv rfl

end Manifold
