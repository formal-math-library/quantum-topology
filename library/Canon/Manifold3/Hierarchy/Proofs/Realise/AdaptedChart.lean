/-
Cubical charts in which given functions with independent differentials are linear.
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.Existence.Smooth.Covering
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction

/-!
# Charts adapted to several functions

About an interior point at which finitely many smooth functions have independent differentials
there is a cubical chart in which these functions are, up to constants, linear forms.

## Main results

* `NormalSurfaces.Haken.exists_linearChart`.
-/

open Set Function Metric Canon
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.Haken

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- About an interior point where functions have independent differentials there is a cubical
chart in which they differ from linear forms by their values at the point. -/
theorem exists_linearChart {ι : Type*} [Fintype ι] {f : ι → M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) U) {p : M} (hpU : p ∈ U)
    (hp : I.IsInteriorPoint p)
    (hd : ∀ w : ι → ℝ, ∃ v : E', ∀ i, (mfderiv I 𝓘(ℝ, ℝ) (f i) p v : ℝ) = w i) :
    ∃ (φ : OpenPartialHomeomorph M (Fin (Module.finrank ℝ E') → ℝ))
      (ℓ : (Fin (Module.finrank ℝ E') → ℝ) →L[ℝ] ι → ℝ),
      ContMDiffOn I 𝓘(ℝ, Fin (Module.finrank ℝ E') → ℝ) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, Fin (Module.finrank ℝ E') → ℝ) I ∞ φ.symm φ.target ∧
      closedBall 0 3 ⊆ φ.target ∧ p ∈ φ.source ∧ φ p = 0 ∧ φ.source ⊆ U ∧ Surjective ℓ ∧
      ∀ q ∈ φ.source, ∀ i, ℓ (φ q) i = f i q - f i p := by
  obtain ⟨c, hc, hc', -, hpc, hc0⟩ := exists_interiorCubicalChart I p hp
  generalize Module.finrank ℝ E' = n at *
  set V := c.target ∩ c.symm ⁻¹' U
  have hV : IsOpen V := c.isOpen_inter_preimage_symm hU
  have h0 : (0 : Fin n → ℝ) ∈ c.target := by rw [← hc0]; exact c.map_source hpc
  have hsymm0 : c.symm 0 = p := by rw [← hc0, c.left_inv hpc]
  have h0V : (0 : Fin n → ℝ) ∈ V := ⟨h0, by rw [mem_preimage, hsymm0]; exact hpU⟩
  set G : (Fin n → ℝ) → ι → ℝ := fun y i => f i (c.symm y) - f i p
  have hfc : ∀ i, ContDiffOn ℝ ∞ (fun y => f i (c.symm y)) V := fun i =>
    ((hf i).comp (hc'.mono inter_subset_left) fun y hy => hy.2).contDiffOn
  have hG : ContDiffOn ℝ ∞ G V := contDiffOn_pi.2 fun i => (hfc i).sub contDiffOn_const
  have hGd : DifferentiableAt ℝ G 0 :=
    (hG.contDiffAt (hV.mem_nhds h0V)).differentiableAt (by simp)
  set A := fderiv ℝ G 0
  have hA : Surjective A := by
    intro w
    obtain ⟨v, hv⟩ := hd w
    have hcd : c.MDifferentiable I 𝓘(ℝ, Fin n → ℝ) :=
      ⟨hc.mdifferentiableOn (by simp), hc'.mdifferentiableOn (by simp)⟩
    subst p
    obtain ⟨u, hu⟩ := hcd.symm.mfderiv_surjective h0 v
    refine ⟨u, funext fun i => ?_⟩
    have hfi : MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) (c.symm 0) :=
      ((hf i).contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp_apply 0 hfi (hcd.symm.mdifferentiableAt h0) u
    rw [hu, hv i, mfderiv_eq_fderiv] at h1
    rw [show A u i = fderiv ℝ (fun y => G y i) 0 u from
      (DFunLike.congr_fun (fderiv_apply hGd i) u).symm]
    show fderiv ℝ (fun y => f i (c.symm y) - f i (c.symm 0)) 0 u = w i
    rw [fderiv_sub_const]
    exact h1
  obtain ⟨B, hB⟩ := A.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hA)
  have hB' : ∀ w, A (B w) = w := fun w => LinearMap.congr_fun hB w
  set B' := LinearMap.toContinuousLinearMap B
  set F : (Fin n → ℝ) → Fin n → ℝ := fun y => y + B' (G y - A y)
  have hF : ContDiffOn ℝ ∞ F V :=
    contDiffOn_id.add (B'.contDiff.comp_contDiffOn (hG.sub A.contDiff.contDiffOn))
  have hFd : HasFDerivAt F (ContinuousLinearMap.id ℝ (Fin n → ℝ)) 0 :=
    ((hasFDerivAt_id 0).add (B'.hasFDerivAt.comp 0 (hGd.hasFDerivAt.sub A.hasFDerivAt)))
      |>.congr_fderiv (by simp [A])
  have hbij : Bijective (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) F 0) := by
    rw [mfderiv_eq_fderiv, hFd.fderiv]
    exact bijective_id
  obtain ⟨Φ, h0Φ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv hV hF.contMDiffOn h0V hbij
  set ψ := (c.trans Φ.toOpenPartialHomeomorph).restrOpen U hU
  have hψs : ∀ q ∈ ψ.source, q ∈ c.source ∧ c q ∈ Φ.source ∧ q ∈ U := fun q hq =>
    ⟨hq.1.1, hq.1.2, hq.2⟩
  have hval : ∀ q ∈ ψ.source, ψ q = F (c q) := fun q hq => (hΦ (hψs q hq).2.1).symm
  have hpψ : p ∈ ψ.source := ⟨⟨hpc, by simpa [hc0] using h0Φ⟩, hpU⟩
  have hF0 : F 0 = 0 := by simp [F, G, hsymm0, show (fun _ : ι => (0 : ℝ)) = 0 from rfl]
  have hψp : ψ p = 0 := by rw [hval p hpψ, hc0, hF0]
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
    (ψ.open_target.mem_nhds (hψp ▸ ψ.map_source hpψ))
  let T : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
    Homeomorph.smulOfNeZero (3 / r) (div_ne_zero three_ne_zero hr.ne')
  refine ⟨ψ.transHomeomorph T, (r / 3) • A, ?_, ?_, fun y hy => ?_, hpψ, ?_,
    fun q hq => hq.2, fun w => ?_, fun q hq i => ?_⟩
  · have hT : ContDiff ℝ ∞ T :=
      show ContDiff ℝ ∞ fun y : Fin n → ℝ => (3 / r) • y from contDiff_id.const_smul _
    exact hT.contMDiff.comp_contMDiffOn
      ((Φ.contMDiffOn_toFun.comp (hc.mono fun q hq => hq.1.1) fun q hq => hq.1.2))
  · have hT : ContDiff ℝ ∞ T.symm :=
      show ContDiff ℝ ∞ fun y : Fin n → ℝ => (3 / r)⁻¹ • y from contDiff_id.const_smul _
    exact (hc'.comp (Φ.contMDiffOn_invFun.mono fun y hy => hy.1.1) fun y hy => hy.1.2).comp
      hT.contMDiff.contMDiffOn fun y hy => hy
  · refine hsub ?_
    have hy' : ‖y‖ ≤ 3 := mem_closedBall_zero_iff.1 hy
    show (3 / r)⁻¹ • y ∈ closedBall (0 : Fin n → ℝ) r
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_div,
      div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left hy' hr.le
  · show (3 / r) • ψ p = 0
    rw [hψp, smul_zero]
  · refine ⟨(3 / r) • B w, ?_⟩
    simp only [smul_apply, map_smul, hB', smul_smul]
    rw [show 3 / r * (r / 3) = 1 by field_simp, one_smul]
  · show ((r / 3) • A) ((3 / r) • ψ q) i = f i q - f i p
    rw [smul_apply, map_smul, smul_smul,
      show r / 3 * (3 / r) = 1 by field_simp, one_smul, hval q hq]
    show A (c q + B (G (c q) - A (c q))) i = _
    rw [map_add, hB', add_sub_cancel]
    show f i (c.symm (c q)) - f i p = _
    rw [c.left_inv (hψs q hq).1]

end NormalSurfaces.Haken
