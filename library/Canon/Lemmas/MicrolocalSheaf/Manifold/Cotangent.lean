import Canon.Geometry.Manifold.Symplectic.ExactLagrangian
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Transport of covectors

Covectors are carried along a map `g` by the differential of a map `r` that undoes it. For a
`C¹` open embedding this is the map of cotangent bundles that it induces.

## Main results

* `MicrolocalSheaf.continuousAt_covectorTransport`.
* `MicrolocalSheaf.covectorTransport_covectorTransport`.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace MicrolocalSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- Covectors with the same base point and the same value are equal. -/
theorem cotangent_ext {p q : Manifold.CotangentBundle I M} (h : p.proj = q.proj)
    (h' : (p.2 : E →L[ℝ] ℝ) = q.2) : p = q := by
  obtain ⟨x, a⟩ := p
  obtain ⟨y, b⟩ := q
  obtain rfl : x = y := h
  exact congrArg (TotalSpace.mk x) h'

variable (I I') in
/-- The covector over `g x` obtained from the covector `ξ` at `x` by composing with the differential
of `r` at `g x`. -/
def covectorTransport (g : M → N) (r : N → M) (p : Manifold.CotangentBundle I M) :
    Manifold.CotangentBundle I' N :=
  ⟨g p.proj, (p.2 : E →L[ℝ] ℝ).comp (mfderiv I' I r (g p.proj) : E' →L[ℝ] E)⟩

variable [IsManifold I 1 M] [IsManifold I' 1 N]

/-- Transport of covectors is continuous on the covectors over the points `x` with
`r (g x) = x`, at those where `g` is continuous and `r` continuously differentiable. -/
theorem continuousWithinAt_covectorTransport {g : M → N} {r : N → M}
    {p : Manifold.CotangentBundle I M} (hg : ContinuousAt g p.proj)
    (hr : ContMDiffAt I' I 1 r (g p.proj)) (hp : r (g p.proj) = p.proj) :
    ContinuousWithinAt (covectorTransport I I' g r)
      (TotalSpace.proj ⁻¹' {x | r (g x) = x}) p := by
  rw [continuousWithinAt_hom_bundle]
  have hproj : ContinuousAt (TotalSpace.proj : Manifold.CotangentBundle I M → M) p :=
    (FiberBundle.continuous_proj _ _).continuousAt
  refine ⟨(hg.comp hproj).continuousWithinAt, ?_⟩
  have hd : ContinuousAt (fun q : Manifold.CotangentBundle I M =>
      inTangentCoordinates I' I id r (mfderiv I' I r) (g p.proj) (g q.proj)) p :=
    ContinuousAt.comp (f := fun q : Manifold.CotangentBundle I M => g q.proj)
      (hr.mfderiv_const (m := 0) (by norm_num)).continuousAt (hg.comp hproj)
  have hc := ((continuousAt_hom_bundle (RingHom.id ℝ)
    (fun q : Manifold.CotangentBundle I M => q) (x₀ := p)).1 continuousAt_id).2
  have hbase := (trivializationAt E (TangentSpace I : M → Type _) p.proj).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' p.proj)
  refine (hc.clm_comp hd).continuousWithinAt.congr_of_eventuallyEq_of_mem (EventuallyEq.symm ?_) hp
  filter_upwards [nhdsWithin_le_nhds (hproj.preimage_mem_nhds hbase), self_mem_nhdsWithin]
    with q hq hq'
  have hq'' : r (g q.proj) = q.proj := hq'
  ext v
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, id_eq, covectorTransport,
    ContinuousLinearMap.coe_comp, Function.comp_apply, hp]
  erw [Trivial.continuousLinearMapAt_trivialization]
  have key : ∀ (y : M) (w : E), y = q.proj →
      (trivializationAt E (TangentSpace I : M → Type _) p.proj).symmL ℝ q.proj
          ((trivializationAt E (TangentSpace I : M → Type _) p.proj).continuousLinearMapAt ℝ y
            w) = w := by
    rintro _ w rfl
    exact Trivialization.symmL_continuousLinearMapAt _ hq _
  exact congrArg (q.2 : E →L[ℝ] ℝ) (key _ _ hq'')

/-- Transport of covectors is continuous where the two maps are inverse to each other and the
second is continuously differentiable. -/
theorem continuousAt_covectorTransport {g : M → N} {r : N → M}
    {p : Manifold.CotangentBundle I M} (hg : ContinuousAt g p.proj)
    (hr : ContMDiffAt I' I 1 r (g p.proj)) (hrg : ∀ᶠ x in 𝓝 p.proj, r (g x) = x) :
    ContinuousAt (covectorTransport I I' g r) p :=
  (continuousWithinAt_covectorTransport hg hr hrg.self_of_nhds).continuousAt
    ((FiberBundle.continuous_proj _ _).continuousAt.preimage_mem_nhds hrg)

omit [IsManifold I 1 M] [IsManifold I' 1 N] in
/-- Transporting back gives the covector back. -/
theorem covectorTransport_covectorTransport {g : M → N} {r : N → M}
    {p : Manifold.CotangentBundle I M} (hg : MDifferentiableAt I I' g p.proj)
    (hr : MDifferentiableAt I' I r (g p.proj)) (hrg : ∀ᶠ x in 𝓝 p.proj, r (g x) = x) :
    covectorTransport I' I r g (covectorTransport I I' g r p) = p := by
  have hp : r (g p.proj) = p.proj := hrg.self_of_nhds
  refine cotangent_ext hp ?_
  have h : (mfderiv I' I r (g p.proj) : E' →L[ℝ] E).comp
      (mfderiv I I' g p.proj : E →L[ℝ] E') = ContinuousLinearMap.id ℝ E :=
    (mfderiv_comp p.proj hr hg).symm.trans
      (((show r ∘ g =ᶠ[𝓝 p.proj] id from hrg).mfderiv_eq).trans mfderiv_id)
  show ((p.2 : E →L[ℝ] ℝ).comp (mfderiv I' I r (g p.proj) : E' →L[ℝ] E)).comp
    (mfderiv I I' g (r (g p.proj)) : E →L[ℝ] E') = p.2
  rw [hp]
  exact (ContinuousLinearMap.comp_assoc _ _ _).trans
    ((congrArg ((p.2 : E →L[ℝ] ℝ).comp) h).trans (ContinuousLinearMap.comp_id _))

end MicrolocalSheaf
