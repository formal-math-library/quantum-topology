/-
First lemmas: spheres presented by a homeomorphism that is smooth off one point.
-/
import Canon.Lemmas.Schoenflies.Smooth.Glue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Spheres presented by a homeomorphism that is smooth off one point: first lemmas

## Main results

* `Schoenflies.exists_openPartialHomeomorph_of_contDiffOn`: a smooth injective map with
  invertible derivative on an open set is an open partial homeomorphism, smooth both ways.
-/

open Set Metric Topology Filter
open scoped ContDiff

namespace Schoenflies

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map that is smooth and injective on an open set, with invertible derivative there, is an
open partial homeomorphism that is smooth both ways. -/
theorem exists_openPartialHomeomorph_of_contDiffOn {V : E → E} {s : Set E} (hs : IsOpen s)
    (hV : ContDiffOn ℝ ∞ V s) (hinj : InjOn V s) (hdet : ∀ z ∈ s, (fderiv ℝ V z).det ≠ 0) :
    ∃ Ψ : OpenPartialHomeomorph E E, Ψ.source = s ∧ ⇑Ψ = V ∧ IsSmoothPartial Ψ := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hat : ∀ z ∈ s, ContDiffAt ℝ ∞ V z := fun z hz => hV.contDiffAt (hs.mem_nhds hz)
  have hd : ∀ z (hz : z ∈ s), HasFDerivAt V
      (((fderiv ℝ V z).toContinuousLinearEquivOfDetNeZero (hdet z hz) : E ≃L[ℝ] E) :
        E →L[ℝ] E) z := by
    intro z hz
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact ((hat z hz).differentiableAt (by simp)).hasFDerivAt
  have hstrict : ∀ z (hz : z ∈ s), HasStrictFDerivAt V
      (((fderiv ℝ V z).toContinuousLinearEquivOfDetNeZero (hdet z hz) : E ≃L[ℝ] E) :
        E →L[ℝ] E) z := fun z hz => (hat z hz).hasStrictFDerivAt' (hd z hz) (by simp)
  let e : PartialEquiv E E := hinj.toPartialEquiv V s
  have ho : IsOpenMap (e.source.domRestrict e) := by
    rw [isOpenMap_iff_nhds_le]
    rintro ⟨z, hz⟩
    have hz' : z ∈ s := hz
    have h1 : map (e.source.domRestrict e) (𝓝 ⟨z, hz⟩) = map V (𝓝 z) := by
      have h2 : e.source.domRestrict e = V ∘ Subtype.val := rfl
      rw [h2, ← Filter.map_map, map_nhds_subtype_coe_eq_nhds hz (hs.mem_nhds hz')]
    rw [h1]
    exact (hstrict z hz').map_nhds_eq_of_equiv.ge
  set Ψ := OpenPartialHomeomorph.ofContinuousOpenRestrict e hV.continuousOn ho hs with hΨ
  refine ⟨Ψ, rfl, rfl, fun z hz => hat z hz, fun y hy => ?_⟩
  have hmem : Ψ.symm y ∈ s := Ψ.map_target hy
  exact Ψ.contDiffAt_symm hy (hd _ hmem) (hat _ hmem)

end Chart

end Schoenflies
