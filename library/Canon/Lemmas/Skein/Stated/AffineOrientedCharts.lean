import Canon.Skein.Surface.ThickenedOrientation

/-!
# Cube charts of a manifold with affine charts

A manifold all of whose extended charts are affine in one coordinate map `ψ` carries the
orientation `ManifoldOrientation.ofAffineCharts`. A map of the cube that is affine in the
coordinate `ψ` near the cube, with linear part `e₀`, is then an oriented cube chart for the
orientation which `e₀` carries over from the standard one.
-/

noncomputable section

open Set Topology unitInterval
open scoped Manifold ContDiff

namespace ThickHalfPlane

/-- Reindexing an orientation commutes with carrying it along a linear equivalence. -/
theorem orientation_reindex_map {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℝ M]
    [Module ℝ N] {ι ι' : Type*} (f : ι ≃ ι') (e : M ≃ₗ[ℝ] N) (o : Orientation ℝ M ι) :
    Orientation.reindex ℝ N f (Orientation.map ι e o) =
      Orientation.map ι' e (Orientation.reindex ℝ M f o) := by
  induction o using Module.Ray.ind with | h v hv =>
  rfl

/-- Reindexing an orientation back and forth gives it back. -/
theorem orientation_reindex_reindex_symm {M : Type*} [AddCommGroup M] [Module ℝ M]
    {ι ι' : Type*} (f : ι ≃ ι') (o : Orientation ℝ M ι') :
    Orientation.reindex ℝ M f (Orientation.reindex ℝ M f.symm o) = o :=
  (Orientation.reindex ℝ M f).apply_symm_apply o

/-- On a manifold whose extended charts are `z ↦ c + L x (ψ z)`, a continuous map `T` with
`ψ (T p) = a + e₀ p` on an open neighbourhood of the cube restricts to an oriented cube chart
for the orientation that `e₀` carries over from the standard orientation of the ball. -/
theorem mem_orientedCharts_ofAffineCharts_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
    [IsManifold J ∞ M] [SecondCountableTopology M] [T2Space M] [Fact (Module.finrank ℝ E = 3)]
    (ψ : M → E) (c : E) (L : M → (E ≃L[ℝ] E))
    (h : ∀ x z, extChartAt J x z = c + L x (ψ z))
    (T : ℝ × ℝ × ℝ → M) (hT : Continuous T) (U : Set (ℝ × ℝ × ℝ)) (hU : IsOpen U)
    (hcube : Icc (-1 : ℝ × ℝ × ℝ) 1 ⊆ U) (a : E)
    (e₀ : (ℝ × ℝ × ℝ) ≃L[ℝ] E) (he₀ : ∀ p ∈ U, ψ (T p) = a + e₀ p) :
    (⟨fun q => T q.1, hT.comp continuous_subtype_val⟩ : C(SkeinCube, M)) ∈
      SkeinCube.orientedCharts (ManifoldOrientation.ofAffineCharts ψ c L h
        (Orientation.reindex ℝ E (finCongr (Fact.out : Module.finrank ℝ E = 3)).symm
          (Orientation.map (Fin 3) e₀.toLinearEquiv Canon.Skein.StandardBall.orientation))) := by
  refine ⟨inferInstance, U, T, hU, fun q => hcube (SkeinCube.ofStandardBall q).2, ?_, ?_, ?_,
    fun q => rfl⟩
  · intro p hp
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [contMDiffAt_iff_target]
    refine ⟨hT.continuousAt, ?_⟩
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞
        (fun q : ℝ × ℝ × ℝ => c + L (T p) (a + e₀ q)) p := by
      rw [contMDiffAt_iff_contDiffAt]
      exact (contDiff_const.add ((L (T p)).contDiff.comp
        (contDiff_const.add e₀.contDiff))).contDiffAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hp] with q hq
    simp only [Function.comp_apply, h, he₀ q hq]
  · intro p hp q hq hpq
    apply e₀.injective
    have := congrArg ψ hpq
    rw [he₀ p hp, he₀ q hq] at this
    exact add_left_cancel this
  · intro p hp
    refine ⟨e₀.trans (L (T p)), ?_, ?_⟩
    · have h1 : (fun y => extChartAt J (T p) (T y)) =ᶠ[𝓝 p]
          fun y => (c + L (T p) a) + (e₀.trans (L (T p))) y := by
        filter_upwards [hU.mem_nhds hp] with q hq
        simp only [h, he₀ q hq, ContinuousLinearEquiv.trans_apply, map_add, add_assoc]
      rw [h1.fderiv_eq, fderiv_const_add]
      exact ((e₀.trans (L (T p))).fderiv).symm
    · show _ = Orientation.reindex ℝ E (finCongr _)
        (Orientation.map _ (L (T p)).toLinearEquiv (Orientation.reindex ℝ E (finCongr _).symm
          (Orientation.map (Fin 3) e₀.toLinearEquiv _)))
      rw [ThickHalfPlane.orientation_reindex_map,
        ThickHalfPlane.orientation_reindex_reindex_symm,
        ManifoldOrientation.orientation_map_map]
      rfl

end ThickHalfPlane
