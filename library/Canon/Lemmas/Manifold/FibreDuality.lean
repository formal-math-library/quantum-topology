/-
The one-form dual to a fibre of a map to the circle.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.FibreDuality.Slant
import Canon.Lemmas.Manifold.FibreDuality.Transfer
import Canon.Lemmas.Manifold.NullHomotopy
import Canon.Lemmas.Manifold.WedgeAlgebra.ProductIntegral

/-!
# Duality of a fibre and the angular form

Let `θ` be a map from a closed oriented manifold `M` to the circle and `F` its oriented fibre over
the regular value `1`.  The closed one-form `dθ / 2π` is dual to `F`, also with parameters: for a
closed form `K` on `X × M`, the forms on `X` which the integrals over `M` of `dθ / 2π ∧ K` and over
`F` of `K` define differ by an exact form.

## Main result

* `Manifold.exists_integral_angularForm_wedge_slice_eq`
-/

open CircleLattice Module Set Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H₀ X] [IsManifold I₀ ∞ X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {k : ℕ}
  {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin k)) F]
  [IsManifold (𝓡 k) ∞ F] [T2Space F] [CompactSpace F] {ι : F → M} {θ : M → ℂ} {j m : ℕ}

/-- **The angular form is dual to the fibre.**  For a closed form `K` on `X × M`, the integrals over
`M` of the angular form of `θ` against the slices of `K` are those of the slices over the fibre of
`θ` over its regular value `1`, up to an exact form on `X`. -/
theorem exists_integral_angularForm_wedge_slice_eq {o : Orientation I M}
    {oF : Orientation (𝓡 k) F} (hE : finrank ℝ E = k + 1) (hι : ContMDiff (𝓡 k) I ∞ ι)
    (hi : Injective ι) (hd : ∀ p, Injective (mfderiv (𝓡 k) I ι p))
    (hrange : range ι = {x | θ x = 1}) (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ x, ‖θ x‖ = 1)
    (hr : ∀ p, angularForm I θ (ι p) ≠ 0)
    (ho : ∀ (p : F) (u : TangentSpace I (ι p)) (v : Fin k → TangentSpace (𝓡 k) p),
      0 < angularForm I θ (ι p) (fun _ => u) →
        frameSign (o.toFun (ι p)) (fun i => (Fin.cons u fun l => mfderiv (𝓡 k) I ι p (v l) :
          Fin (k + 1) → TangentSpace I (ι p)) (Fin.cast hE i)) =
            frameSign (oF.toFun p) fun i => v (Fin.cast finrank_euclideanSpace_fin i))
    {K : (p : X × M) → TangentSpace (I₀.prod I) p [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hK : IsSmoothForm (I₀.prod I) K) (hdK : extDeriv (I₀.prod I) K = 0) (h : j + 1 + k = m + 1) :
    ∃ β ∈ exactForms I₀ X (j + 1), ∀ t v,
      integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ)
          (sliceRight K h t v)) =
        integral (𝓡 k) oF (pullback (𝓡 k) I ι (sliceRight K h t v)) + β t v := by
  obtain ⟨H, γ, B, hH, hH0, hγ, hγ1, hB, hB1, htr⟩ :=
    exists_fibreTransfer hE hι hi hd hrange hθ h1 hr ho
  obtain ⟨g, hg, hgd⟩ := exists_differential_eq_sub_smul_angularForm hθ h1 hB hB1
  obtain ⟨β₁, hβ₁, hβ₁v⟩ := exists_integral_differential_wedge_slice_eq o hE.symm hg hK hdK h
  let J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin k)) _ :=
    (𝓡 1).prod (𝓡 k)
  let f : Circle × F → M := fun q => H (q, 1)
  let f₀ : Circle × F → M := fun q => ι q.2
  have hf : ContMDiff J I ∞ f := hH.comp (contMDiff_id.prodMk contMDiff_const)
  have hf₀ : ContMDiff J I ∞ f₀ := hι.comp contMDiff_snd
  -- the pull-backs by the two maps differ by an exact form
  have hL := pullback_sub_mem_exactForms_of_homotopy (I := I₀.prod J) (J := I₀.prod I)
    (f := Prod.map (id : X → X) f) (g := Prod.map (id : X → X) f₀) (a := 0) (b := 1)
    (h := fun p : (X × (Circle × F)) × ℝ => (p.1.1, H (p.1.2, p.2)))
    ((contMDiff_fst.comp contMDiff_fst).prodMk
      (hH.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)))
    (fun p => rfl) (fun p => Prod.ext rfl (hH0 p.2)) hK hdK
  obtain ⟨L, hL⟩ := hL
  let γ' : (q : Circle × F) → TangentSpace J q [⋀^Fin 1]→L[ℝ] ℝ := pullback J (𝓡 1) Prod.fst γ
  have hγ' : IsSmoothForm J γ' := hγ.pullback contMDiff_fst
  have hγd : extDeriv J γ' = 0 := by
    rw [extDeriv_pullback hγ contMDiff_fst, eq_zero_of_finrank_lt (by simp) (extDeriv (𝓡 1) γ),
      pullback_zero]
  obtain ⟨β₂, hβ₂, hβ₂v⟩ := exists_integral_wedgeOne_slice_extDeriv_eq
    (Surface.circleOrientation.prod oF) (k := k) (by simp [add_comm]) hγ' hγd L.2 h
  refine ⟨β₁ + β₂, add_mem hβ₁ hβ₂, fun t v => ?_⟩
  have hw : IsSmoothForm I (sliceRight K h t v) := isSmoothForm_sliceRight hK h t v
  have hang := (smooth_closed_angularForm hθ h1).1
  set w := sliceRight K h t v
  have e1 : integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ) w) =
      integral I o (fun x => B (θ x) •
        wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ) w x) + β₁ t v := by
    have hBθ : ContMDiff I 𝓘(ℝ) ∞ fun x => B (θ x) := hB.comp_contMDiff hθ
    rw [← hβ₁v]
    refine Eq.trans ?_ (integral_add_of_continuousInCharts I o
      (IsSmoothForm.fun_smul hBθ (hang.wedgeOne _ hw)).continuousInCharts
      ((isSmoothForm_differential hg).wedgeOne _ hw).continuousInCharts hE.symm)
    rw [hgd]
    refine congrArg (integral I o) (funext fun x => ContinuousAlternatingMap.ext fun u => ?_)
    rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, wedgeOne_apply,
      wedgeOne_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ContinuousLinearMap.mul_apply', zsmul_eq_mul, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    ring
  have e2 : pullback J I f w = pullback J I f₀ w + sliceRight (extDeriv (I₀.prod J) L.1) h t v := by
    rw [← sliceRight_pullback_prodMap (hf.mdifferentiable (by simp)) K h t v,
      ← sliceRight_pullback_prodMap (hf₀.mdifferentiable (by simp)) K h t v]
    funext q
    refine ContinuousAlternatingMap.ext fun u => ?_
    have h2 : extDeriv (I₀.prod J) L.1 (t, q) (elimVectors h v u) =
        pullback (I₀.prod J) (I₀.prod I) (Prod.map id f) K (t, q) (elimVectors h v u) -
          pullback (I₀.prod J) (I₀.prod I) (Prod.map id f₀) K (t, q) (elimVectors h v u) :=
      congrArg (fun Θ => Θ (t, q) (elimVectors h v u)) hL
    rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, sliceRight_apply, sliceRight_apply,
      sliceRight_apply, h2]
    ring
  have e3 : integral J (Surface.circleOrientation.prod oF)
      (wedgeOne J (ContinuousLinearMap.mul ℝ ℝ) γ' (pullback J I f w)) =
      integral J (Surface.circleOrientation.prod oF)
        (wedgeOne J (ContinuousLinearMap.mul ℝ ℝ) γ' (pullback J I f₀ w)) + β₂ t v := by
    rw [e2, wedgeOne_add_right, ← hβ₂v]
    exact integral_add_of_continuousInCharts J _
      (hγ'.wedgeOne _ (hw.pullback hf₀)).continuousInCharts
      (hγ'.wedgeOne _ (isSmoothForm_sliceRight L.2.extDeriv h t v)).continuousInCharts
        (by simp [add_comm])
  have e4 : integral J (Surface.circleOrientation.prod oF)
      (wedgeOne J (ContinuousLinearMap.mul ℝ ℝ) γ' (pullback J I f₀ w)) =
        integral (𝓡 k) oF (pullback (𝓡 k) I ι w) := by
    have h2 := WedgeAlgebra.integral_wedgeForms_fst_snd Surface.circleOrientation oF
      finrank_euclideanSpace_fin.symm finrank_euclideanSpace_fin.symm hγ.continuousInCharts
        (hw.pullback hι).continuousInCharts
    rw [hγ1, one_mul] at h2
    rw [← h2]
    have h3 : pullback J I f₀ w =
        pullback J (𝓡 k) (Prod.snd : Circle × F → F) (pullback (𝓡 k) I ι w) :=
      pullback_comp (hι.mdifferentiable (by simp)) (fun _ => mdifferentiableAt_snd) w
    rw [h3]
    exact (integral_eq_of_finCongr _ (Nat.add_comm 1 k)
      (Supplements.WedgeOne.wedgeForms_eq_wedgeOne _ _)).symm
  rw [e1, htr w hw]
  refine (congrArg (· + β₁ t v) (e3.trans (congrArg (· + β₂ t v) e4))).trans ?_
  change _ = _ + (β₁ t v + β₂ t v)
  ring

end Manifold
