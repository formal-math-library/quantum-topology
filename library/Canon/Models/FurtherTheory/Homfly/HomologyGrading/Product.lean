/-
The stacking product adds classes in first homology.
-/
import Canon.Homfly.FramedSkeinAlgebra
import Canon.Models.FurtherTheory.Homfly.HomologyGrading

/-!
# The stacking product adds classes in first homology

The framed HOMFLYPT skein algebra of a surface is graded by the first homology of the surface: the
empty link has class zero, and classes add under stacking.

## Main results

* `FurtherTheory.SkeinHomology.mk_elim0_mem_homologyPiece`: the empty link has class zero.
* `FurtherTheory.SkeinHomology.mul_mem_homologyPiece`: classes add under stacking.
-/

namespace FurtherTheory.SkeinHomology

open scoped Manifold ContDiff
open FirstHomology Skein Homfly

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {R : Type*} [CommRing R] {a z δ : R}
  {X : Type} [TopologicalSpace X] (g : C(M, X))

/-- The empty link has class zero. -/
theorem mk_elim0_mem_homologyPiece :
    FramedSkein.mk o a z δ Fin.elim0 (IsBandFamily.of_fin_zero _) ∈ homologyPiece o a z δ g 0 :=
  Submodule.subset_span ⟨0, _, IsBandFamily.of_fin_zero _, by simp, rfl⟩

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] {o : Manifold.Orientation I F}
  {R : Type*} [CommRing R] {a z δ : R}

/-- Classes in the first homology of the surface add under stacking. -/
theorem mul_mem_homologyPiece {h h' : H1 ℤ F} {x y : FramedSkein (thickenedOrientation o) a z δ}
    (hx : x ∈ homologyPiece _ a z δ ContinuousMap.fst h)
    (hy : y ∈ homologyPiece _ a z δ ContinuousMap.fst h') :
    FramedSkeinAlgebra.mul o a z δ x y ∈ homologyPiece _ a z δ ContinuousMap.fst (h + h') := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, b, hb, rfl, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n', b', hb', rfl, rfl⟩ := hy
      rw [FramedSkeinAlgebra.mul_mk]
      refine Submodule.subset_span ⟨_, _, hb.stack hb', ?_, rfl⟩
      rw [Fin.sum_univ_add]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
        (Finset.sum_congr rfl fun i _ => congrArg _ ?_) <;>
      · refine ContinuousMap.ext fun w => ?_
        obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul w
        simp [IsBandFamily.coreLoop_exp]
    | zero => rw [map_zero]; exact zero_mem _
    | add y y' _ _ hy hy' => rw [map_add]; exact add_mem hy hy'
    | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [map_add, LinearMap.add_apply]; exact add_mem hx hx'
  | smul c x _ hx => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c hx

end FurtherTheory.SkeinHomology
