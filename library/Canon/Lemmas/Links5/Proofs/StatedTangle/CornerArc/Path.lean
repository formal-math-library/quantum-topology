/-
Trivial arcs and homotopies of paths.
-/
import Canon.Other.Proofs.Skein.Stated.Simple
import Mathlib.Topology.Homotopy.Path

/-!
# Trivial arcs and homotopies of paths

## Main results

* `Links5.arcPath T k`: an arc of a tangle of framed curves as a path in the surface.
* `Links5.isTrivialArc_iff`: an arc without other components is trivial if and only if its path is
  homotopic to a path in the boundary.
-/

noncomputable section

open Set
open scoped Manifold ContDiff unitInterval

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] (T : Canon.Skein.Tangle F) (k : Fin T.numArcs)

/-- An arc of a tangle as a path in the surface. -/
def arcPath : Path (T.arc k 0).proj.1 (T.arc k 1).proj.1 where
  toFun t := (T.arc k t).proj.1
  continuous_toFun := (((contMDiff_fst.comp (Bundle.contMDiff_proj _)).comp_contMDiffOn
    (T.isTangleBand.smooth k)).continuousOn).domRestrict
  source' := by simp
  target' := by simp

variable {T k}

/-- **Trivial arcs.**  The arc of a tangle without other components is trivial if and only if it
is homotopic, the ends staying fixed, to a path in the boundary. -/
theorem isTrivialArc_iff (hl : T.numLoops = 0) (ha : T.numArcs = 1) : T.IsTrivialArc k ↔
    ∃ ρ : Path (T.arc k 0).proj.1 (T.arc k 1).proj.1,
      (∀ t, ρ t ∈ (𝓡∂ 2).boundary F) ∧ (arcPath T k).Homotopic ρ := by
  constructor
  · rintro ⟨H, hH, h0, h1, he, -⟩
    have hc : Continuous fun q : I × I => H (q.1, q.2) := hH.comp_continuous
      (by fun_prop) fun q => ⟨q.1.2, q.2.2⟩
    let ρ : Path (T.arc k 0).proj.1 (T.arc k 1).proj.1 :=
      { toFun := fun t => H (1, t)
        continuous_toFun := hc.comp (continuous_const.prodMk continuous_id : Continuous
          fun t : I => ((1 : I), t))
        source' := (he 1 (right_mem_Icc.2 zero_le_one)).1
        target' := (he 1 (right_mem_Icc.2 zero_le_one)).2 }
    refine ⟨ρ, fun t => h1 t t.2, ⟨{
      toFun := fun q => H (q.1, q.2)
      continuous_toFun := hc
      map_zero_left := fun t => h0 t t.2
      map_one_left := fun t => rfl
      prop' := fun s t ht => ?_ }⟩⟩
    rcases ht with rfl | rfl
    · exact (he s s.2).1
    · exact (he s s.2).2
  · rintro ⟨ρ, hρ, ⟨H⟩⟩
    refine ⟨fun q => H (projIcc 0 1 zero_le_one q.1, projIcc 0 1 zero_le_one q.2),
      (H.continuous.comp (by fun_prop)).continuousOn, fun t ht => ?_, fun t ht => ?_,
      fun s hs => ⟨?_, ?_⟩, fun q _ => ⟨fun j => absurd j.isLt (by omega),
        fun j hj => absurd (Fin.ext (by omega)) hj⟩⟩
    · show H (projIcc 0 1 zero_le_one 0, projIcc 0 1 zero_le_one t) = _
      rw [projIcc_left, projIcc_of_mem _ ht]
      exact H.apply_zero _
    · show H (projIcc 0 1 zero_le_one 1, projIcc 0 1 zero_le_one t) ∈ (𝓡∂ 2).boundary F
      rw [projIcc_right]
      exact (H.apply_one _).symm ▸ hρ _
    · simp
    · simp

end Links5
