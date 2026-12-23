/-
The periods of the differential of a normalised kernel on a closed manifold.
-/
import Canon.Lemmas.Manifold.BoundaryKernel.DiagonalSubstitution
import Canon.Lemmas.Manifold.BoundaryKernel.Puncture
import Canon.Lemmas.Manifold.WedgeAlgebra.SecondFactor

/-!
# Normalised kernels on a closed manifold

Let `η` be a form of degree `dim M - 1` on the pairs of distinct points of a closed oriented
manifold `M` whose integrals over small spheres of first points tend to `1`, and `D` a closed smooth
form with `dη = D` off the diagonal.

## Main results

* `Manifold.BoundaryKernel.integral_slice_eq_neg_one`: the integral of `D` over first points is
  `-1`.
* `Manifold.BoundaryKernel.pairing_differential_eq_neg`: for closed forms `θ` and `φ` the integral
  of `D ∧ π₁*θ ∧ π₂*φ` is `-∫ θ ∧ φ`.
-/

open Set Filter Module Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.BoundaryKernel

open LocalCohomology WedgeAlgebra

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] [IsEmpty N]
  {j : N → M} {oM : Orientation (𝓡∂ (n + 1)) M} {oN : Orientation (𝓡 n) N}
  {η : (z : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin n]→L[ℝ] ℝ}
  {D : (z : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin (n + 1)]→L[ℝ] ℝ}

/-- Integrals over the empty manifold vanish. -/
theorem integral_eq_zero_of_isEmpty (α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ) :
    integral (𝓡 n) oN α = 0 := by
  rw [show α = (0 : ℝ) • α from funext fun y => isEmptyElim y,
    integral_smul_form _ _ _ finrank_euclideanSpace_fin.symm, zero_mul]

/-- **The differential of a normalised kernel integrated over first points.** -/
theorem integral_slice_eq_neg_one (hb : oN.IsBoundary j oM)
    (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j)
    (hη : ∀ z : M × M, z.1 ≠ z.2 → ContDiffWithinAt ℝ ∞
      (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z η)
      (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z z))
    (hD : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D)
    (hdη : ∀ z : M × M, z.1 ≠ z.2 → extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z = D z)
    {y : M} (hone : Tendsto (fun r : ℝ => frameSign (oM.toFun y) (fun i =>
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
          EuclideanSpace ℝ (Fin (n + 1)))) *
      integral (𝓡 n) (sphereOrientation n)
        (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
            ((extChartAt (𝓡∂ (n + 1)) y).symm (extChartAt (𝓡∂ (n + 1)) y y +
              r • (u : EuclideanSpace ℝ (Fin (n + 1)))), y)) η)) (𝓝[>] 0) (𝓝 1)) :
    integral (𝓡∂ (n + 1)) oM
      (pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun x => (x, y)) D) = -1 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hy : (𝓡∂ (n + 1)).IsInteriorPoint y :=
    ((𝓡∂ (n + 1)).isInteriorPoint_or_isBoundaryPoint y).resolve_right fun h => by
      obtain ⟨z, -⟩ := (hb.2.2.1.symm.le h : y ∈ range j)
      exact isEmptyElim z
  set ι : M → M × M := fun x => (x, y)
  have hι : ContMDiff (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ ι :=
    contMDiff_id.prodMk contMDiff_const
  set θ := pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ι η
  have hdθ : ∀ x, x ≠ y → extDeriv (𝓡∂ (n + 1)) θ x = pullback (𝓡∂ (n + 1))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ι D x := fun x hx => by
    rw [extDeriv_pullback_apply (Eventually.of_forall fun x' => hι x')
      ((hη (ι x) hx).differentiableWithinAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp))]
    ext v
    rw [pullback_apply, pullback_apply, hdη _ hx]
  set e := extChartAt (𝓡∂ (n + 1)) y
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (isOpen_interior.mem_nhds ((𝓡∂ (n + 1)).isInteriorPoint_iff.1 hy) :
      interior e.target ∈ 𝓝 (e y))
  have hL := hone.congr' (f₂ := fun r : ℝ => frameSign (oM.toFun y) (fun i =>
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
          EuclideanSpace ℝ (Fin (n + 1)))) *
      integral (𝓡 n) (sphereOrientation n)
        (pullback (𝓡 n) (𝓡∂ (n + 1)) (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          e.symm (e y + r • (u : EuclideanSpace ℝ (Fin (n + 1))))) θ)) (by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hg : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞
        fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          e.symm (e y + r • (u : EuclideanSpace ℝ (Fin (n + 1)))) :=
      (contMDiffOn_extChartAt_symm y).comp_contMDiff (contMDiff_const.add
        ((contMDiff_const : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
          fun _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => r).smul contMDiff_coe_sphere))
        fun u => interior_subset (hball (by simp [e, norm_smul, abs_of_pos hr.1, hr.2.le]))
    rw [← pullback_comp (hι.mdifferentiable (by simp)) (hg.mdifferentiable (by simp))]
    rfl)
  have h := integral_boundary_eq_add hb hj hy (fun x hx =>
    contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun x' => hι x') (hη (ι x) hx))
    (hD.pullback hι) hdθ hL
  rw [integral_eq_zero_of_isEmpty] at h
  linarith

/-- **The periods of the differential of a normalised kernel.** -/
theorem pairing_differential_eq_neg (hb : oN.IsBoundary j oM)
    (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j)
    (hη : ∀ z : M × M, z.1 ≠ z.2 → ContDiffWithinAt ℝ ∞
      (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z η)
      (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z z))
    (hD : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D)
    (hDd : extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D = 0)
    (hdη : ∀ z : M × M, z.1 ≠ z.2 → extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z = D z)
    (hone : ∀ y : M, Tendsto (fun r : ℝ => frameSign (oM.toFun y) (fun i =>
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
          EuclideanSpace ℝ (Fin (n + 1)))) *
      integral (𝓡 n) (sphereOrientation n)
        (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
            ((extChartAt (𝓡∂ (n + 1)) y).symm (extChartAt (𝓡∂ (n + 1)) y y +
              r • (u : EuclideanSpace ℝ (Fin (n + 1)))), y)) η)) (𝓝[>] 0) (𝓝 1))
    {i k : ℕ} (hik : i + k = n + 1)
    {θ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ}
    (hθ : IsSmoothForm (𝓡∂ (n + 1)) θ) (hθd : extDeriv (𝓡∂ (n + 1)) θ = 0)
    {φ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin k]→L[ℝ] ℝ}
    (hφ : IsSmoothForm (𝓡∂ (n + 1)) φ) (hφd : extDeriv (𝓡∂ (n + 1)) φ = 0) :
    pairing (oM.prod oM) D (externalWedge θ φ) = -pairing oM θ φ := by
  have hbd : ∀ x, x ∉ (𝓡∂ (n + 1)).boundary M := fun x hx => by
    obtain ⟨z, -⟩ := (hb.2.2.1.symm.le hx : x ∈ range j)
    exact isEmptyElim z
  obtain ⟨O, hO, hdiag, hsubst⟩ := exists_open_pairing_substitution hb hj hθ hθd hφ hφd
    fun x hx => absurd hx (hbd x)
  obtain ⟨η', hη', hout, -⟩ := exists_isSmoothForm_eq_outside
    (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) isClosed_diagonal hO (K := diagonal M)
    (fun q (hq : q.1 = q.2) => by
      rw [show q = (q.1, q.1) from Prod.ext rfl hq.symm]
      exact hdiag _) hη
  set Ω := externalWedge θ φ
  have hΩ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) Ω := isSmoothForm_externalWedge hθ hφ
  have hΩd : ∀ z, extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) Ω z = 0 := fun z => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [extDeriv_externalWedge hθ hφ, hθd, hφd, externalWedge_zero_left,
      ← zero_smul ℝ (0 : (y : M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin (k + 1)]→L[ℝ] ℝ),
      externalWedge_smul_right, zero_smul, smul_zero, add_zero, castForm_apply]
    rfl
  have hst : pairing (oM.prod oM) (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η') Ω = 0 := by
    refine Eq.trans ?_ (integral_extDeriv_eq_zero_of_boundary hb hj
      (show n + (i + k) + 1 = n + 1 + (n + 1) by omega) (isSmoothForm_wedgeForms hη' hΩ)
      fun z hz => (hz.elim (hbd _) (hbd _)).elim)
    refine (integral_congr_finCongr _ (show n + (i + k) + 1 = n + 1 + (i + k) by omega)
      fun z v => ?_).symm
    rw [extDeriv_wedgeForms_apply hη' hΩ, wedgeForms_eq_zero_right (hΩd z)]
    simp
  have hZ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (D - extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η') :=
    (smoothForms ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (M × M) (n + 1)).sub_mem hD hη'.extDeriv
  have hZd : extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (D - extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η') = 0 := funext fun z => by
    rw [extDeriv_sub_apply (P := unrestricted)
      (IsSmoothForm.mem_smoothFormsOn_unrestricted hD univ)
      (IsSmoothForm.mem_smoothFormsOn_unrestricted hη'.extDeriv univ) (mem_univ z), hDd,
      extDeriv_extDeriv hη', sub_self, Pi.zero_apply]
  have hsplit : pairing (oM.prod oM)
      (D - extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η') Ω = pairing (oM.prod oM) D Ω := by
    rw [pairing_sub_left (P₁ := unrestricted) (P₂ := unrestricted) _ (by
      rw [finrank_prod, finrank_euclideanSpace_fin, hik]) isOpen_univ
      (IsSmoothForm.mem_smoothFormsOn_unrestricted hD univ)
      (IsSmoothForm.mem_smoothFormsOn_unrestricted hη'.extDeriv univ)
      ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted hΩ univ, univ, isCompact_univ, subset_rfl,
        fun z hz => absurd (mem_univ z) hz⟩, hst, sub_zero]
  rw [← hsplit, hsubst (show n + 1 + (i + k) = n + 1 + (n + 1) by omega) _ hZ hZd fun z hz => ?_,
    pairing, ← pullback_wedgeForms, integral_wedgeForms_pullback_snd oM oM
      finrank_euclideanSpace_fin.symm (hik.trans finrank_euclideanSpace_fin.symm) hZ
      (isSmoothForm_wedgeForms hθ hφ) (c := -1) fun y => Or.inr ?_]
  · exact neg_one_mul _
  · set ι : M → M × M := fun x => (x, y)
    have hι : ContMDiff (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ ι :=
      contMDiff_id.prodMk contMDiff_const
    have hS := Orientation.IsBoundary.integral_extDeriv_eq hb hj (hη'.pullback hι)
    rw [extDeriv_pullback hη' hι, integral_eq_zero_of_isEmpty] at hS
    have hadd := integral_add_of_continuousInCharts (𝓡∂ (n + 1)) oM (hZ.pullback hι).continuousInCharts
      (hη'.extDeriv.pullback hι).continuousInCharts finrank_euclideanSpace_fin.symm
    rw [hS, add_zero, ← integral_slice_eq_neg_one hb hj hη hD hdη (hone y)] at *
    refine hadd.symm.trans (congrArg _ (funext fun x => ContinuousAlternatingMap.ext fun v => ?_))
    simp only [ContinuousAlternatingMap.add_apply, pullback_apply, Pi.sub_apply,
      ContinuousAlternatingMap.sub_apply, sub_add_cancel]
    rfl
  · have hne : z.1 ≠ z.2 := fun h => hz (by
      rw [show z = (z.1, z.1) from Prod.ext rfl h.symm]
      exact hdiag _)
    show D z - extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η' z = 0
    rw [(hout z hz).2, hdη z hne, sub_self]

end Manifold.BoundaryKernel

end
