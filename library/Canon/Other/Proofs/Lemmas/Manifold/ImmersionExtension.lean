import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Immersions into vector spaces of manifolds with boundary

A map into a finite-dimensional vector space which in a chart is the restriction of a smooth map
of an open subset of the model vector space is an immersion where its differential is injective.
The condition on the chart is automatic at interior points; at boundary points it asks for a
smooth continuation across the boundary.
-/

open Set Filter Function Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A map which in a chart is the restriction of a smooth map of an open set of the model vector
space is an immersion at a point of injective differential. -/
theorem isImmersionAtOfComplement_of_extension [IsManifold I ∞ M] {f : M → V} {x : M}
    (hd : Injective (mfderiv I 𝓘(ℝ, V) f x)) {c : OpenPartialHomeomorph M H}
    (hc : c ∈ IsManifold.maximalAtlas I ∞ M) (hx : x ∈ c.source) {U : Set E} (hU : IsOpen U)
    (hxU : c.extend I x ∈ U) {G : E → V} (hG : ContDiffOn ℝ ∞ G U)
    (heq : f =ᶠ[𝓝 x] G ∘ c.extend I) :
    _root_.Manifold.IsImmersionAtOfComplement (Fin (finrank ℝ V - finrank ℝ E) → ℝ) I 𝓘(ℝ, V) ∞
      f x := by
  set z : E := c.extend I x
  set T : E →L[ℝ] V := fderiv ℝ G z
  have hGz : DifferentiableAt ℝ G z :=
    (hG.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hxU)
  have hb : Bijective (mfderiv I I c x) :=
    OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
      (e := c) ⟨(contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)⟩ hx
  have hcx : MDifferentiableAt I I c x :=
    (contMDiffAt_of_mem_maximalAtlas hc hx).mdifferentiableAt (by simp)
  have hfd : HasMFDerivAt I 𝓘(ℝ, V) f x (T.comp (mfderiv I I c x)) :=
    (hGz.hasFDerivAt.hasMFDerivAt.comp x
      ((I.hasMFDerivAt (x := c x)).comp x hcx.hasMFDerivAt)).congr_of_eventuallyEq heq
  have hT : Injective T := by
    rw [hfd.mfderiv] at hd
    exact fun a b h ↦ by
      obtain ⟨a', rfl⟩ := hb.2 a
      obtain ⟨b', rfl⟩ := hb.2 b
      exact congrArg _ (hd h)
  obtain ⟨p, hp⟩ := (LinearMap.range (T : E →ₗ[ℝ] V)).exists_isCompl
  have hp' : finrank ℝ p = finrank ℝ V - finrank ℝ E := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hp
    have h2 := LinearMap.finrank_range_of_inj (f := (T : E →ₗ[ℝ] V)) hT
    omega
  let L : (E × (Fin (finrank ℝ V - finrank ℝ E) → ℝ)) ≃L[ℝ] V :=
    ((LinearEquiv.prodCongr (LinearEquiv.ofInjective (T : E →ₗ[ℝ] V) hT)
      (LinearEquiv.ofFinrankEq _ p (by simp [hp']))).trans
        (Submodule.prodEquivOfIsCompl _ _ hp)).toContinuousLinearEquiv
  have hL : ∀ u w, L (u, w) = T u + L (0, w) := fun u w ↦ by
    simp [L, Submodule.coe_prodEquivOfIsCompl']
  let P : E × (Fin (finrank ℝ V - finrank ℝ E) → ℝ) → V := fun q ↦ G q.1 + L (0, q.2)
  have hP : HasFDerivAt P (L : _ →L[ℝ] V) (z, 0) := by
    refine ((hGz.hasFDerivAt.comp (z, (0 : Fin (finrank ℝ V - finrank ℝ E) → ℝ))
      hasFDerivAt_fst).add
      ((L.hasFDerivAt).comp _ ((hasFDerivAt_const (0 : E) _).prodMk hasFDerivAt_snd))).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ ?_)
    exact (hL q.1 q.2).symm
  have hPs : ContMDiffOn 𝓘(ℝ, E × (Fin (finrank ℝ V - finrank ℝ E) → ℝ)) 𝓘(ℝ, V) ∞ P
      (U ×ˢ univ) :=
    ((hG.comp contDiff_fst.contDiffOn fun q hq ↦ hq.1).add
      (L.contDiff.comp (contDiff_const.prodMk contDiff_snd)).contDiffOn).contMDiffOn
  obtain ⟨Φ, hΦ, hPΦ⟩ := Canon.isLocalDiffeomorphAt_of_bijective_mfderiv
    (x := (z, (0 : Fin (finrank ℝ V - finrank ℝ E) → ℝ))) (hU.prod isOpen_univ) hPs
    ⟨hxU, mem_univ _⟩ (by rw [mfderiv_eq_fderiv, hP.fderiv]; exact L.bijective)
  let Ψ := Φ.symm.trans L.toDiffeomorph.toPartialDiffeomorph
  let d : OpenPartialHomeomorph V V := Ψ.toOpenPartialHomeomorph
  have hd' : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ V :=
    d.mem_maximalAtlas_of_contMDiffOn Ψ.contMDiffOn_toFun Ψ.contMDiffOn_invFun
  have hce : ContinuousAt (c.extend I) x := c.continuousAt_extend hx
  have hf : ContinuousAt f x :=
    (ContinuousAt.comp (g := G) (f := c.extend I)
      (hG.continuousOn.continuousAt (hU.mem_nhds hxU)) hce).congr heq.symm
  obtain ⟨W, hWsub, hW, hxW⟩ := eventually_nhds_iff.1
    (heq.and ((hce.prodMk continuousAt_const).preimage_mem_nhds (Φ.open_source.mem_nhds hΦ)))
  let c' := c.restrOpen W hW
  have hc' : c' ∈ IsManifold.maximalAtlas I ∞ M :=
    c'.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hc).mono inter_subset_left)
      ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono inter_subset_left)
  have hfx : f x ∈ Φ.target := by
    have := Φ.map_source hΦ
    rwa [← hPΦ hΦ, show P (z, 0) = f x by
      simp [P, heq.eq_of_nhds, z, show L (0, 0) = 0 from map_zero L]] at this
  refine _root_.Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hf L c' d ⟨hx, hxW⟩
    ⟨hfx, mem_univ _⟩ hc' hd' fun u hu ↦ ?_
  obtain ⟨hu₂, hu₁⟩ : u ∈ range I ∧ I.symm u ∈ c.target ∧ c.symm (I.symm u) ∈ W := by
    simpa [c', OpenPartialHomeomorph.extend_target, and_assoc] using hu
  obtain ⟨h1, h2⟩ := hWsub _ hu₁.2
  have hu' : c.extend I (c.symm (I.symm u)) = u := by
    simp [c.right_inv hu₁.1, I.right_inv hu₂]
  have h3 : (u, (0 : Fin (finrank ℝ V - finrank ℝ E) → ℝ)) ∈ Φ.source := by
    simp only [hu'] at h2
    exact h2
  show L (Φ.symm (f (c.symm (I.symm u)))) = L (u, 0)
  rw [h1, comp_apply, hu', ← Φ.left_inv h3, ← hPΦ h3]
  simp [P, show L (0, 0) = 0 from map_zero L]

/-- At an interior point a smooth map into a vector space with injective differential is an
immersion. -/
theorem isImmersionAtOfComplement_of_isInteriorPoint [IsManifold I ∞ M] {f : M → V} {x : M}
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (hd : Injective (mfderiv I 𝓘(ℝ, V) f x))
    (hx : I.IsInteriorPoint x) :
    _root_.Manifold.IsImmersionAtOfComplement (Fin (finrank ℝ V - finrank ℝ E) → ℝ) I 𝓘(ℝ, V) ∞
      f x := by
  refine isImmersionAtOfComplement_of_extension hd (IsManifold.chart_mem_maximalAtlas x)
    (mem_chart_source H x) isOpen_interior (ModelWithCorners.isInteriorPoint_iff.1 hx)
    (G := f ∘ (extChartAt I x).symm) ?_ ?_
  · exact ((hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn).mono interior_subset
  · filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
    exact (congrArg f ((extChartAt I x).left_inv hy)).symm

end Canon.Manifold
