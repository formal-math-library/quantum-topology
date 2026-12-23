/-
The linearised monopole operator on a manifold with a cylindrical end is Fredholm of index zero.
-/
import Canon.Lemmas.Analysis.LongNeck.EndFredholm
import Canon.Lemmas.SeibergWitten.Cylinder.EndRegularity

/-!
# The index on a manifold with a cylindrical end

The operator of a configuration tending to a constant spinor `s ≠ 0` with zero gauge field has
finite dimensional kernel and closed range, is symmetric, and its square integrable weak solutions
are solutions.  So the orthogonal complement of its range is the kernel: it is Fredholm of index
zero.

## Main results

* `SeibergWitten.Cylinder.orthogonal_range_boundedLinearization`: the complement of the range.
* `SeibergWitten.Cylinder.isFredholm_boundedLinearization`: Fredholm of index zero.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal
open Set Quaternion Manifold MeasureTheory Module Filter
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ} {c : M → C₇} {s : ℝ}

/-- The orthogonal complement of the range is the kernel. -/
theorem orthogonal_range_boundedLinearization (h : IsCylindricalEnd he u τ) (hs : s ≠ 0)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0))) :
    ((boundedLinearization he u c hc).range :
        Submodule ℝ (Lp TripleSpace 2 (frameVolume e)))ᗮ =
      (boundedLinearization he u c hc).ker.map
        (tripleIncl he : ↥(frameSobolevJets V₈ he) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e)) := by
  ext v
  rw [Submodule.mem_orthogonal, Submodule.mem_map]
  constructor
  · intro hv
    obtain ⟨a, ha, hTa⟩ := exists_jet_of_weakSolution h hs hu hc hlim v 0 fun b => by
      rw [inner_zero_left, real_inner_comm]
      exact hv _ ⟨b, rfl⟩
    exact ⟨a, hTa, ha⟩
  · rintro ⟨a, ha, rfl⟩ _ ⟨b, rfl⟩
    show ⟪boundedLinearization he u c hc b, tripleIncl he a⟫ = 0
    rw [inner_boundedLinearization h hu hc, show boundedLinearization he u c hc a = 0 from ha,
      inner_zero_right]

/-- **The operator on a manifold with a cylindrical end is Fredholm of index zero.** -/
theorem isFredholm_boundedLinearization (h : IsCylindricalEnd he u τ) (hs : s ≠ 0)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0))) :
    IsFredholm (boundedLinearization he u c hc) ∧
      (boundedLinearization he u c hc).toLinearMap.index = 0 := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨hker, hclosed⟩ := semiFredholm_boundedLinearization h hs hc hlim
  obtain ⟨hF, hi⟩ := LongNeck.isFredholm_of_orthogonal_range (boundedLinearization he u c hc)
    (boundedLinearization he u c hc) (tripleIncl he) (injective_tripleIncl he) hker hclosed hker
    (orthogonal_range_boundedLinearization h hs hu hc hlim)
  exact ⟨hF, hi.trans (sub_self _)⟩

end SeibergWitten.Cylinder
