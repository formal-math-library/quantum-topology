/-
Smoothness in parameter and point, read in the charts of a complex structure.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.FamilyChange

/-!
# Smoothness with parameters in a chart

A function of parameter and point of a surface is smooth exactly where it is smooth in parameter
and coordinate for a chart of a complex structure.

## Main results

* `FarTopology.ConformalBlocks.ComplexStructure.contMDiffAt_prod_iff`: smoothness with parameters.
-/

noncomputable section

open Set Filter StableMappingClass.Moduli
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks.ComplexStructure

variable {S : BordismB.ClosedOrientedManifold 2} (C : ComplexStructure S)

/-- A chart is smooth at the points of its domain. -/
theorem contMDiffAt_chart (e : atlas ℂ C.Curve) {y : S.carrier} (hy : y ∈ e.1.source) :
    ContMDiffAt (M := S.carrier) (𝓡 2) 𝓘(ℝ, ℂ) ∞ e.1 y :=
  (C.contMDiffOn_chart e.1 e.2).contMDiffAt (e.1.open_source.mem_nhds hy)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Smoothness with parameters is smoothness in a chart.** -/
theorem contMDiffAt_prod_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : P → S.carrier → F} {p : P} (e : atlas ℂ C.Curve) {y : S.carrier} (hy : y ∈ e.1.source) :
    ContMDiffAt (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, F) ∞ (fun q : P × S.carrier => G q.1 q.2) (p, y) ↔
      ContDiffAt ℝ ∞ (fun q : P × ℂ => G q.1 (e.1.symm q.2)) (p, e.1 y) := by
  constructor
  · intro h
    refine contMDiffAt_iff_contDiffAt.1 ?_
    have h' : ContMDiffAt (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, F) ∞ (fun q : P × S.carrier => G q.1 q.2)
        (p, (e.1.symm (e.1 y) : S.carrier)) := by
      rwa [show (e.1.symm (e.1 y) : S.carrier) = y from e.1.left_inv hy]
    exact h'.comp (p, e.1 y) (f := fun q : P × ℂ => ((q.1, e.1.symm q.2) : P × S.carrier))
      (contDiff_fst.contMDiff.contMDiffAt.prodMk
        (((C.contMDiffOn_symm e).contMDiffAt
          (e.1.open_target.mem_nhds (e.1.map_source hy))).comp (p, e.1 y)
            contDiff_snd.contMDiff.contMDiffAt))
  · intro h
    have h' : ContMDiffAt (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, F) ∞
        ((fun q : P × ℂ => G q.1 (e.1.symm q.2)) ∘
          fun q : P × S.carrier => (q.1, (e.1 : S.carrier → ℂ) q.2)) (p, y) :=
      h.contMDiffAt.comp (p, y) (contMDiffAt_fst.prodMk_space
        ((C.contMDiffAt_chart e hy).comp (p, y) contMDiffAt_snd))
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (e.1.open_source.mem_nhds hy)] with q hq
    show G q.1 q.2 = G q.1 (e.1.symm (e.1 q.2))
    rw [show (e.1.symm (e.1 q.2) : S.carrier) = q.2 from e.1.left_inv hq]

end FarTopology.ConformalBlocks.ComplexStructure

end
