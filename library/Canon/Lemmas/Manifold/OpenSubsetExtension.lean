/-
Gluing local extensions of a map over an open subset of a manifold.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Extensions over an open subset

A map that near each point of a set `C` agrees on it with a smooth map agrees on `C` with a map
smooth on an open set `V`, as soon as `C` is closed in `V`: there the local maps are glued by a
partition of unity of `V`.

## Main result

* `Manifold.exists_contMDiffOn_eqOn_of_local`: the glued map.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Local extensions on an open set give one on all of it.** -/
theorem exists_contMDiffOn_eqOn_of_local {V C : Set M} (hV : IsOpen V) (hCV : C ⊆ V)
    (hC : ∀ x ∈ V, x ∈ closure C → x ∈ C) {f : M → F}
    (hloc : ∀ x ∈ C, ∃ U ∈ 𝓝 x, ∃ g : M → F, ContMDiffOn I 𝓘(ℝ, F) ∞ g U ∧ EqOn g f (U ∩ C)) :
    ∃ G : M → F, ContMDiffOn I 𝓘(ℝ, F) ∞ G V ∧ EqOn G f C := by
  classical
  set O : Opens M := ⟨V, hV⟩
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyCompactSpace O := hV.locallyCompactSpace
  have : SigmaCompactSpace O := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hC' : IsClosed ((↑) ⁻¹' C : Set O) := by
    refine closure_subset_iff_isClosed.1 fun x hx => ?_
    exact hC x x.2 (closure_mono (image_preimage_subset _ _)
      (mem_closure_image continuous_subtype_val.continuousAt hx))
  obtain ⟨G, hG, hGf⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local (I := I) hC'
    (f := fun x : O => f x) fun x hx => by
      obtain ⟨U, hU, g, hg, hgf⟩ := hloc x hx
      refine ⟨((↑) : O → M) ⁻¹' interior U, (isOpen_interior.preimage continuous_subtype_val).mem_nhds
        (mem_interior_iff_mem_nhds.2 hU), fun y => g y, fun y hy => ?_,
        fun y hy => hgf ⟨interior_subset (s := U) hy.1, hy.2⟩⟩
      exact (contMDiffAt_subtype_iff.2
        (hg.contMDiffAt (mem_interior_iff_mem_nhds.1 hy))).contMDiffWithinAt
  refine ⟨fun x => if h : x ∈ V then G ⟨x, h⟩ else 0, fun x hx => ?_, fun x hx => ?_⟩
  · have h : ContMDiffAt I 𝓘(ℝ, F) ∞
        (fun y : O => if h : (y : M) ∈ V then G ⟨y, h⟩ else 0) ⟨x, hx⟩ := by
      refine (hG ⟨x, hx⟩).congr_of_eventuallyEq (.of_forall fun y => ?_)
      simp only [dif_pos (show (y : M) ∈ V from y.2)]
    exact ((contMDiffAt_subtype_iff (U := O)
      (f := fun y : M => if h : y ∈ V then G ⟨y, h⟩ else 0)).1 h).contMDiffWithinAt
  · simp only [dif_pos (hCV hx)]
    exact hGf (x := ⟨x, hCV hx⟩) hx

end Manifold
