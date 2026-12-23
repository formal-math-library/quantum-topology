import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Separation.Hausdorff

/-!
# Maps that embed a compact set embed a neighbourhood of it

A smooth map with bijective differential at a point is injective near it. So a smooth map that is
injective on a compact set and preserves orientations at its points is injective, with
orientation preserved, on an open neighbourhood of that set.
-/

noncomputable section

open Filter Function Set
open scoped Manifold Topology ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N} {x : M}

omit [FiniteDimensional ℝ E] in
/-- A continuously differentiable map of a boundaryless manifold with bijective differential at a
point is injective near that point. -/
theorem exists_injOn_nhds_of_bijective_mfderiv [CompleteSpace E] [IsManifold I 1 M]
    [IsManifold J 1 N] [FiniteDimensional ℝ F] (hf : ContMDiffAt I J 1 f x)
    (hbij : Bijective (mfderiv I J f x)) : ∃ U ∈ 𝓝 x, InjOn f U := by
  set e := extChartAt I x with he
  set e' := extChartAt J (f x) with he'
  set h := e' ∘ f ∘ e.symm with hh_def
  have hh : ContDiffAt ℝ 1 h (e x) := by
    have := (contMDiffAt_iff.1 hf).2
    rwa [I.range_eq_univ, contDiffWithinAt_univ] at this
  have hd : mfderiv I J f x = fderiv ℝ h (e x) := by
    rw [(hf.mdifferentiableAt one_ne_zero).mfderiv]
    simp only [writtenInExtChartAt, I.range_eq_univ, fderivWithin_univ]
    rfl
  let L : E ≃L[ℝ] F := ((LinearEquiv.ofBijective (fderiv ℝ h (e x)).toLinearMap
      (by have h := hbij; rw [hd] at h; exact h)).symm.toContinuousLinearEquiv).symm
  have hL : HasFDerivAt h (L : E →L[ℝ] F) (e x) :=
    (hh.differentiableAt one_ne_zero).hasFDerivAt
  have hs := (hh.hasStrictFDerivAt' hL one_ne_zero).eventually_left_inverse
  refine ⟨_, inter_mem ((continuousAt_extChartAt x).preimage_mem_nhds hs)
    (inter_mem (extChartAt_source_mem_nhds (I := I) x) (hf.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := J) (f x)))), fun a ha b hb hab => ?_⟩
  refine e.injOn ha.2.1 hb.2.1 (ha.1.out.symm.trans (Eq.trans ?_ hb.1.out))
  simp only [hh_def, comp_apply, he, (extChartAt I x).left_inv ha.2.1,
    (extChartAt I x).left_inv hb.2.1, hab]

/-- A map smooth near a compact set, injective on it and preserving orientations at its points is,
on some open neighbourhood of it, injective and orientation preserving. -/
theorem exists_isOpen_injOn_preservesOrientationAt [T2Space N] [IsManifold I 1 M]
    [IsManifold J 1 N] [FiniteDimensional ℝ F] {o : ManifoldOrientation I M}
    {o' : ManifoldOrientation J N} {K O : Set M} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hf : ContMDiffOn I J 1 f O) (hinj : InjOn f K)
    (ho : ∀ x ∈ K, PreservesOrientationAt o o' f x) :
    ∃ W : Set M, IsOpen W ∧ K ⊆ W ∧ W ⊆ O ∧ InjOn f W ∧
      ∀ x ∈ W, PreservesOrientationAt o o' f x := by
  have hat : ∀ x ∈ K, ContMDiffAt I J 1 f x := fun x hx => hf.contMDiffAt (hO.mem_nhds (hKO hx))
  obtain ⟨W, hW, hKW, hWinj⟩ := hinj.exists_isOpen_superset hK
    (fun x hx => (hat x hx).continuousAt) fun x hx =>
      exists_injOn_nhds_of_bijective_mfderiv (hat x hx) (ho x hx).bijective
  refine ⟨W ∩ O ∩ interior {x | PreservesOrientationAt o o' f x},
    (hW.inter hO).inter isOpen_interior, fun x hx => ⟨⟨hKW hx, hKO hx⟩,
      mem_interior_iff_mem_nhds.2 ((ho x hx).eventually (hat x hx))⟩,
    fun x hx => hx.1.2, hWinj.mono fun x hx => hx.1.1, ?_⟩
  exact fun x hx => (interior_subset hx.2 : x ∈ {x | PreservesOrientationAt o o' f x})

end Canon

end
