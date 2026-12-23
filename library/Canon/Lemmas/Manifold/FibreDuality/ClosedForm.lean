/-
The integral of the product of an angular form and a closed form is an integral over a fibre.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.FibreDuality.Slant
import Canon.Lemmas.Manifold.FibreDuality.Transfer
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold.NullHomotopy
import Canon.Lemmas.Manifold.WedgeAlgebra.ProductIntegral

/-!
# The angular form of a map to the circle is dual to a fibre

Let `θ` be a map from a closed oriented manifold `M` to the circle, and let `F` be its oriented
fibre over the regular value `1`.

## Main result

* `Manifold.integral_angularForm_wedge_eq_integral_fibre`: the integral over `M` of the product of
  `dθ / 2π` and a closed form `w` is the integral of `w` over `F`.
-/

open CircleLattice Module Set Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {k : ℕ}

/-- The integral over a closed manifold of the product of two closed one- and `k`-forms vanishes if
the first is exact. -/
theorem integral_differential_wedge_eq_zero (o : Orientation I M) (hE : k + 1 = finrank ℝ E)
    {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    {w : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hw : IsSmoothForm I w)
    (hd : extDeriv I w = 0) :
    integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (differential I g) w) = 0 := by
  have h0 : (fun p : M => g p • (0 : (p : M) → TangentSpace I p [⋀^Fin (k + 1)]→L[ℝ] ℝ) p) = 0 :=
    funext fun p => smul_zero _
  have h1 := integral_extDeriv_eq_zero o hE (IsSmoothForm.fun_smul hg hw)
  rwa [extDeriv_fun_smul hg hw, hd, h0, add_zero] at h1

/-- The integral over a closed manifold of the product of a closed one-form and an exact form
vanishes. -/
theorem integral_wedge_extDeriv_eq_zero (o : Orientation I M) (hE : k + 2 = finrank ℝ E)
    {α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsSmoothForm I α)
    (hd : extDeriv I α = 0) {a : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (ha : IsSmoothForm I a) :
    integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) α (extDeriv I a)) = 0 := by
  have h1 := integral_extDeriv_eq_zero o hE (hα.wedgeOne (ContinuousLinearMap.mul ℝ ℝ) ha)
  rw [extDeriv_wedgeOne_of_closed hα hd ha, ← neg_one_smul ℝ (wedgeOne I _ α _),
    integral_smul_top o hE, neg_one_smul, neg_eq_zero] at h1
  exact h1

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) F]
  [IsManifold (𝓡 (k + 1)) ∞ F] [T2Space F] [CompactSpace F] {ι : F → M} {θ : M → ℂ}

/-- **The angular form is dual to the fibre.**  For a closed form `w` on `M`, the integral over `M`
of the product of the angular form of `θ` and `w` is the integral of `w` over the fibre of `θ` over
its regular value `1`. -/
theorem integral_angularForm_wedge_eq_integral_fibre {o : Orientation I M}
    {oF : Orientation (𝓡 (k + 1)) F} (hE : finrank ℝ E = k + 1 + 1)
    (hι : ContMDiff (𝓡 (k + 1)) I ∞ ι) (hi : Injective ι)
    (hd : ∀ p, Injective (mfderiv (𝓡 (k + 1)) I ι p)) (hrange : range ι = {x | θ x = 1})
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ x, ‖θ x‖ = 1) (hr : ∀ p, angularForm I θ (ι p) ≠ 0)
    (ho : ∀ (p : F) (u : TangentSpace I (ι p)) (v : Fin (k + 1) → TangentSpace (𝓡 (k + 1)) p),
      0 < angularForm I θ (ι p) (fun _ => u) →
        frameSign (o.toFun (ι p))
          (fun i => (Fin.cons u fun l => mfderiv (𝓡 (k + 1)) I ι p (v l) :
            Fin (k + 1 + 1) → TangentSpace I (ι p)) (Fin.cast hE i)) =
              frameSign (oF.toFun p) fun i => v (Fin.cast finrank_euclideanSpace_fin i))
    {w : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hw : IsSmoothForm I w)
    (hdw : extDeriv I w = 0) :
    integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ) w) =
      integral (𝓡 (k + 1)) oF (pullback (𝓡 (k + 1)) I ι w) := by
  obtain ⟨H, γ, B, hH, hH0, hγ, hγ1, hB, hB1, htr⟩ :=
    exists_fibreTransfer hE hι hi hd hrange hθ h1 hr ho
  obtain ⟨g, hg, hgd⟩ := exists_differential_eq_sub_smul_angularForm hθ h1 hB hB1
  let J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (k + 1))) _ :=
    (𝓡 1).prod (𝓡 (k + 1))
  let f : Circle × F → M := fun q => H (q, 1)
  let f₀ : Circle × F → M := fun q => ι q.2
  have hf : ContMDiff J I ∞ f := hH.comp (contMDiff_id.prodMk contMDiff_const)
  have hf₀ : ContMDiff J I ∞ f₀ := hι.comp contMDiff_snd
  obtain ⟨L, hL⟩ := pullback_sub_mem_exactForms_of_homotopy (I := J) (J := I) (f := f) (g := f₀)
    (a := 0) (b := 1) hH (fun p => rfl) hH0 hw hdw
  let γ' : (q : Circle × F) → TangentSpace J q [⋀^Fin 1]→L[ℝ] ℝ := pullback J (𝓡 1) Prod.fst γ
  have hγ' : IsSmoothForm J γ' := hγ.pullback contMDiff_fst
  have hγd : extDeriv J γ' = 0 := by
    rw [extDeriv_pullback hγ contMDiff_fst, eq_zero_of_finrank_lt (by simp) (extDeriv (𝓡 1) γ),
      pullback_zero]
  have hJ : k + 1 + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (k + 1))) := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, Nat.add_comm]
  have hang := smooth_closed_angularForm hθ h1
  have e1 : integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ) w) =
      integral I o (fun x => B (θ x) •
        wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ) w x) := by
    have hBθ : ContMDiff I 𝓘(ℝ) ∞ fun x => B (θ x) := hB.comp_contMDiff hθ
    refine Eq.trans ?_ ((integral_add_of_continuousInCharts I o
      (IsSmoothForm.fun_smul hBθ (hang.1.wedgeOne _ hw)).continuousInCharts
      ((isSmoothForm_differential hg).wedgeOne _ hw).continuousInCharts hE.symm).trans
        ((congrArg _ (integral_differential_wedge_eq_zero o hE.symm hg hw hdw)).trans
          (add_zero _)))
    rw [hgd]
    refine congrArg (integral I o) (funext fun x => ContinuousAlternatingMap.ext fun u => ?_)
    rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, wedgeOne_apply,
      wedgeOne_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ContinuousLinearMap.mul_apply', zsmul_eq_mul, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    ring
  have e3 : integral J (Surface.circleOrientation.prod oF)
      (wedgeOne J (ContinuousLinearMap.mul ℝ ℝ) γ' (pullback J I f w)) =
      integral J (Surface.circleOrientation.prod oF)
        (wedgeOne J (ContinuousLinearMap.mul ℝ ℝ) γ' (pullback J I f₀ w)) := by
    rw [eq_add_of_sub_eq hL.symm, wedgeOne_add_right]
    refine (integral_add_of_continuousInCharts J _
      (hγ'.wedgeOne _ L.2.extDeriv).continuousInCharts
      (hγ'.wedgeOne _ (hw.pullback hf₀)).continuousInCharts hJ).trans
        ((congrArg (· + _) (integral_wedge_extDeriv_eq_zero _ hJ hγ' hγd L.2)).trans (zero_add _))
  have e4 : integral J (Surface.circleOrientation.prod oF)
      (wedgeOne J (ContinuousLinearMap.mul ℝ ℝ) γ' (pullback J I f₀ w)) =
        integral (𝓡 (k + 1)) oF (pullback (𝓡 (k + 1)) I ι w) := by
    have h2 := WedgeAlgebra.integral_wedgeForms_fst_snd Surface.circleOrientation oF
      finrank_euclideanSpace_fin.symm finrank_euclideanSpace_fin.symm hγ.continuousInCharts
        (hw.pullback hι).continuousInCharts
    rw [hγ1, one_mul] at h2
    rw [← h2]
    have h3 : pullback J I f₀ w = pullback J (𝓡 (k + 1)) (Prod.snd : Circle × F → F)
        (pullback (𝓡 (k + 1)) I ι w) :=
      pullback_comp (hι.mdifferentiable (by simp)) (fun _ => mdifferentiableAt_snd) w
    rw [h3]
    exact (integral_eq_of_finCongr _ (Nat.add_comm 1 (k + 1))
      (Supplements.WedgeOne.wedgeForms_eq_wedgeOne _ _)).symm
  exact e1.trans ((htr w hw).trans (e3.trans e4))

end Manifold
