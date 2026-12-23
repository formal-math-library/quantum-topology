import Canon.Lemmas.TopManifold.SubtypeChart
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Regular level sets are manifolds

The level set of a differentiable map between real vector spaces of finite dimension is locally
Euclidean near each point at which the derivative is surjective, by the implicit function theorem.

## Main results

* `TopManifold.exists_chart_levelSet`: a chart of the level set around a regular point.
-/

open Set Module

namespace TopManifold

/-- **Regular level sets are locally Euclidean**: near a point at which the derivative is
surjective, the level set of a map has a chart in the Euclidean space whose dimension is the
difference of those of source and target. -/
theorem exists_chart_levelSet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {d : ℕ} (hd : finrank ℝ F + d = finrank ℝ E) {f : E → F} {f' : E →L[ℝ] F} {c : F}
    (x : {x // f x = c}) (hf : HasStrictFDerivAt f f' x.1) (hs : Function.Surjective f') :
    ∃ e : OpenPartialHomeomorph {x // f x = c} (EuclideanSpace ℝ (Fin d)), x ∈ e.source := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hr : f'.range = ⊤ := LinearMap.range_eq_top.2 hs
  have hker : finrank ℝ f'.ker = finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    have h1 := f'.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hs, finrank_top] at h1
    have h2 : finrank ℝ f'.ker = finrank ℝ f'.toLinearMap.ker := rfl
    rw [finrank_euclideanSpace, Fintype.card_fin]
    omega
  let φ := hf.implicitToOpenPartialHomeomorph f f' hr
  have hφ : ∀ y, (φ y).1 = f y := hf.implicitToOpenPartialHomeomorph_fst hr
  have hc : ∀ y, f y = c → (c, (φ y).2) = φ y := fun y hy => Prod.ext ((hφ y).trans hy).symm rfl
  refine ⟨(subtypeChartTo (fun y => (φ y).2) (fun w => φ.symm (c, w)) φ.source
    {w | (c, w) ∈ φ.target} x φ.open_source (φ.open_target.preimage (by fun_prop))
    (fun y hy hyU => ?_) (fun w hw => ⟨?_, φ.map_target hw⟩) (fun y hy hyU => ?_)
    (fun w hw => ?_) ?_ ?_).transHomeomorph
      (ContinuousLinearEquiv.ofFinrankEq hker).toHomeomorph,
    hf.mem_implicitToOpenPartialHomeomorph_source hr⟩
  · exact (hc y hy).symm ▸ φ.map_source hyU
  · rw [← hφ, φ.right_inv hw]
  · exact (congrArg φ.symm (hc y hy)).trans (φ.left_inv hyU)
  · exact congrArg Prod.snd (φ.right_inv hw)
  · exact continuous_snd.comp_continuousOn (φ.continuousOn.mono inter_subset_right)
  · exact φ.continuousOn_symm.comp (Continuous.continuousOn (by fun_prop)) fun w hw => hw

end TopManifold
