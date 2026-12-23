/-
Lemmas only: links of the solid torus in the parts of its completed skein.
-/
import Canon.Lemmas.FurtherNotions.SkeinCountTests.LinkSeries
import Canon.Lemmas.Port.Manifold.Unknot.Tube
import Canon.Lemmas.QuantumRep.Plane
import Canon.Lemmas.SkeinCount.WindingParts

/-!
# Links of the solid torus

* `SkeinsOnBranes.mk_mem_windingPart_iff`: a link lies in the part of its winding number only.
-/

open Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable (o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ))
  {c : OrientedLinkClass ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} {m : ℤ}
  {f : SeriesSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}

/-- No link of the solid torus is zero in the completed skein, in any degree. -/
theorem mk_ne_zero_of_coeff_eq
    (hf : ∀ n, f.coeff n = if n = m then Finsupp.single c 1 else 0) :
    CompletedSkein.mk o f ≠ 0 := by
  obtain ⟨j, hj, hi, ho⟩ := QuantumRep.exists_preserves_euclidean o Port.UnknotTube.contMDiff_tube
    (Function.LeftInverse.injective Port.UnknotTube.tubeInv_tube)
    fun x => (Port.UnknotTube.isLocalDiffeomorph_tube x).mfderivToContinuousLinearEquiv
      (by simp) |>.bijective
  exact FurtherNotions.SkeinCountTests.mk_link_ne_zero hj hi ho c m 0 hf

/-- A link of the solid torus, in any degree, lies in the part of its winding number and in no
other. -/
theorem mk_mem_windingPart_iff {j : ℤ} (hc : (SeriesSpace.link c).HasWinding j)
    (hf : ∀ n, f.coeff n = if n = m then Finsupp.single c 1 else 0) (k : ℤ) :
    CompletedSkein.mk o f ∈ CompletedSkein.windingPart o k ↔ k = j := by
  have hj : CompletedSkein.mk o f ∈ CompletedSkein.windingPart o j :=
    ⟨f, rfl, hasWinding_iff.2 fun n c' hc' => by
      rw [hf] at hc'
      split_ifs at hc'
      · rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hc')]
      · exact absurd hc' (Finset.notMem_empty _)⟩
  refine ⟨fun h => ?_, fun h => h ▸ hj⟩
  by_contra hk
  exact mk_ne_zero_of_coeff_eq o hf (AddSubgroup.disjoint_def.1
    ((iSupIndep_windingPart o).pairwiseDisjoint hk) h hj)

end SkeinsOnBranes
