/-
Disjoint discs about finitely many interior points of a surface.
-/
import Canon.Lemmas.Manifold.InteriorChart
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Disjoint discs about interior points

## Main results

* `Surface.exists_discs_interior`: finitely many interior points of a surface are the centres
  of disjoint discs in a given neighbourhood.
-/

open Set Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {P : Set S}

/-- Finitely many interior points of a surface are the centres of disjoint discs in a given
neighbourhood. -/
theorem exists_discs_interior (hP : P.Finite) (hPi : P ⊆ I.interior S) {U : Set S}
    (hU : ∀ p ∈ P, U ∈ 𝓝 p) :
    ∃ e : P → ℂ → S, (∀ p, IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ (e p)) ∧
      (∀ p, Injective (e p)) ∧ (∀ p, e p 0 = p) ∧ (∀ p z, e p z ∈ U) ∧
      Pairwise fun p q => Disjoint (range (e p)) (range (e q)) := by
  obtain ⟨V, hV, hd⟩ := hP.t2_separation
  choose e hpe he0 heV het he hes hei using fun p : P =>
    exists_openPartialHomeomorph_of_isInteriorPoint
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv (hPi p.2)
      (Filter.inter_mem ((hV p).2.mem_nhds (hV p).1) (hU p p.2))
  let Φ (p : P) : PartialDiffeomorph 𝓘(ℝ, ℂ) I ℂ S ∞ :=
    { toPartialEquiv := (e p).symm.toPartialEquiv
      open_source := (e p).open_target
      open_target := (e p).open_source
      contMDiffOn_toFun := (hes p).contMDiffOn
      contMDiffOn_invFun := he p }
  have hmem : ∀ (p : P) z, (e p).symm z ∈ V p ∩ U := fun p z =>
    heV p ((e p).map_target ((het p).symm.subset (mem_univ z)))
  refine ⟨fun p => (e p).symm, fun p z =>
    ⟨Φ p, (het p).symm.subset (mem_univ z), fun _ _ => rfl⟩, fun p z w h => ?_, fun p => ?_,
    fun p z => (hmem p z).2, fun p q hpq => ?_⟩
  · exact (e p).symm.injOn ((het p).symm.subset (mem_univ z)) ((het p).symm.subset (mem_univ w)) h
  · show (e p).symm 0 = p
    rw [← he0 p]
    exact (e p).left_inv (hpe p)
  · exact (hd p.2 q.2 fun h => hpq (Subtype.ext h)).mono (range_subset_iff.2 fun z => (hmem p z).1)
      (range_subset_iff.2 fun z => (hmem q z).1)

end Surface
