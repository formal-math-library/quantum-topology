import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth lifts of tangent vectors

A family of tangent vectors over a smooth path is smooth if its image under a smooth map with
bijective differentials is.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Tangent vectors over a smooth path are smooth if their images under a smooth map with
bijective differentials on an open set are. -/
theorem contMDiffOn_tangent_of_tangentMap_on {Ω : Set M} (hΩ : IsOpen Ω) {f : M → N}
    (hf : ContMDiffOn I J ∞ f Ω) (hbij : ∀ x ∈ Ω, Bijective (mfderiv I J f x)) {D : Set P}
    {G : P → TangentBundle I M} (hGΩ : ∀ t ∈ D, (G t).proj ∈ Ω)
    (hG : ContMDiffOn 𝓘(ℝ, P) I ∞ (fun t => (G t).proj) D)
    (hfG : ContMDiffOn 𝓘(ℝ, P) J.tangent ∞ (fun t => tangentMap I J f (G t)) D) :
    ContMDiffOn 𝓘(ℝ, P) I.tangent ∞ G D := by
  intro t₀ ht₀
  set x₀ := (G t₀).proj
  set L := inTangentCoordinates I J id f (mfderiv I J f) x₀
  refine contMDiffWithinAt_totalSpace.2 ⟨hG t₀ ht₀, ?_⟩
  have hL : ContMDiffWithinAt 𝓘(ℝ, P) 𝓘(ℝ, E →L[ℝ] F) ∞ (fun t => L (G t).proj) D t₀ :=
    ((hf.contMDiffAt (hΩ.mem_nhds (hGΩ t₀ ht₀))).mfderiv_const (m := ∞)
      (by simp)).comp_contMDiffWithinAt t₀ (hG t₀ ht₀)
  have hw := (contMDiffWithinAt_totalSpace.1 (hfG t₀ ht₀)).2
  have hLe : ∀ x ∈ (chartAt H x₀).source, f x ∈ (chartAt H' (f x₀)).source → ∀ v,
      L x (tangentCoordChange I x x₀ x v) =
        tangentCoordChange J (f x) (f x₀) (f x) (mfderiv I J f x v) := fun x hx hy v => by
    show inTangentCoordinates I J id f (mfderiv I J f) x₀ x _ = _
    refine (DFunLike.congr_fun (inTangentCoordinates_eq (I := I) (I' := J) id f
      (mfderiv I J f) (x₀ := x₀) hx hy) _).trans ?_
    show tangentCoordChange J (f x) (f x₀) (f x) (mfderiv I J f x
      (tangentCoordChange I x₀ x x (tangentCoordChange I x x₀ x v))) = _
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, by simpa using hx⟩,
      mem_extChartAt_source x⟩, tangentCoordChange_self (mem_extChartAt_source x)]
  have hx₀ : (chartAt H x₀).source ∈ 𝓝 x₀ :=
    (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)
  obtain ⟨e, he⟩ : ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = L x₀ := by
    refine ⟨(LinearEquiv.ofBijective (L x₀).toLinearMap ?_).toContinuousLinearEquiv,
      by ext; rfl⟩
    have h : ∀ v, L x₀ v = mfderiv I J f x₀ v := fun v => by
      have := hLe x₀ (mem_chart_source H x₀) (mem_chart_source H' _) v
      rw [tangentCoordChange_self (mem_extChartAt_source x₀)] at this
      exact this.trans (tangentCoordChange_self (I := J) (mem_extChartAt_source (f x₀)))
    show Bijective fun v => L x₀ v
    simp only [h]
    exact hbij x₀ (hGΩ t₀ ht₀)
  have hinv : ContMDiffWithinAt 𝓘(ℝ, P) 𝓘(ℝ, F →L[ℝ] E) ∞
      (fun t => (L (G t).proj).inverse) D t₀ :=
    ((he ▸ contDiffAt_map_inverse (n := ∞) e :
      ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (L x₀)).contMDiffAt).comp_contMDiffWithinAt
      t₀ hL
  refine (hinv.clm_apply hw).congr_of_eventuallyEq_of_mem ?_ ht₀
  have hev : ∀ᶠ t in 𝓝[D] t₀, (G t).proj ∈ (chartAt H x₀).source ∧
      f (G t).proj ∈ (chartAt H' (f x₀)).source ∧ (L (G t).proj).IsInvertible := by
    filter_upwards [(hG t₀ ht₀).continuousWithinAt hx₀,
      ((hf.continuousOn.continuousAt (hΩ.mem_nhds (hGΩ t₀ ht₀))).comp_continuousWithinAt
        (f := fun t => (G t).proj) (hG t₀ ht₀).continuousWithinAt)
        ((chartAt H' (f x₀)).open_source.mem_nhds (mem_chart_source H' (f x₀))),
      hL.continuousWithinAt (ContinuousLinearEquiv.isOpen.mem_nhds
        (show L x₀ ∈ range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) from ⟨e, he⟩))] with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  filter_upwards [hev] with t ⟨h1, h2, h3⟩
  obtain ⟨e', he'⟩ := h3
  show tangentCoordChange I (G t).proj x₀ (G t).proj (G t).2 =
    (L (G t).proj).inverse (tangentCoordChange J (f (G t).proj) (f x₀) (f (G t).proj)
      (mfderiv I J f (G t).proj (G t).2))
  refine Eq.trans ?_ (congrArg (L (G t).proj).inverse (hLe _ h1 h2 (G t).2))
  rw [← he', ContinuousLinearMap.inverse_equiv]
  exact (e'.symm_apply_apply _).symm

/-- Tangent vectors over a smooth path are smooth if their images under a smooth map with
bijective differentials are. -/
theorem contMDiffOn_tangent_of_tangentMap {f : M → N} (hf : ContMDiff I J ∞ f)
    (hbij : ∀ x, Bijective (mfderiv I J f x)) {D : Set P} {G : P → TangentBundle I M}
    (hG : ContMDiffOn 𝓘(ℝ, P) I ∞ (fun t => (G t).proj) D)
    (hfG : ContMDiffOn 𝓘(ℝ, P) J.tangent ∞ (fun t => tangentMap I J f (G t)) D) :
    ContMDiffOn 𝓘(ℝ, P) I.tangent ∞ G D :=
  contMDiffOn_tangent_of_tangentMap_on isOpen_univ hf.contMDiffOn (fun x _ => hbij x)
    (fun _ _ => trivial) hG hfG

end Canon

end
