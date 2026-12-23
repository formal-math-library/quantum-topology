/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Moves
import Canon.Lemmas.Skein.Projections
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Wall charts: local structure

Let `ψ` be an oriented chart of a surface in which a curve `c` is the line `x₀ = 0`
(`Skein.IsOrientedWallDisc`) and `f` a change of heights.  This file collects what the wall
moves need of the chart `ψ × f` of the thickened surface.

## Main results

* `Skein.IsOrientedWallDisc.isLocalDiffeomorphAt`,
  `Skein.IsOrientedWallDisc.isLocalDiffeomorphAt_prodMap`: `ψ` and `ψ × f` are local
  diffeomorphisms at every point.
* `Skein.IsOrientedWallDisc.injOn_prodMap`: `ψ × f` is injective on the standard box.
* `Skein.IsOrientedWallDisc.mem_connectedComponentIn`: the points of the wall in the chart lie
  in one connected component of the wall.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

section WallChart

variable {o : Manifold.Orientation I S} {c : Set S} {ψ : EuclideanSpace ℝ (Fin 2) → S}
  {f : ℝ → ℝ}

/-- A wall chart is a local diffeomorphism at every point of the plane. -/
theorem IsOrientedWallDisc.isLocalDiffeomorphAt (hψ : IsOrientedWallDisc o c ψ)
    (x : EuclideanSpace ℝ (Fin 2)) : IsLocalDiffeomorphAt (𝓡 2) I ∞ ψ x :=
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hψ.1 y)
    ⟨injective_mfderiv_of_preservesAt (hψ.2.1 x), surjective_mfderiv_of_preservesAt (hψ.2.1 x)⟩

/-- The product of a wall chart and a change of heights is a local diffeomorphism at every point
of the thickened plane. -/
theorem IsOrientedWallDisc.isLocalDiffeomorphAt_prodMap (hψ : IsOrientedWallDisc o c ψ)
    (hf : IsHeightChange f) (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map ψ f) z := by
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f z.2 := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y => hf.1.contMDiff.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv]
    have hd : deriv f z.2 ≠ 0 := (hf.2 z.2).ne'
    have hfd : ∀ v : ℝ, fderiv ℝ f z.2 v = v * deriv f z.2 := fun v => by
      rw [fderiv_eq_smul_deriv, smul_eq_mul]
    have hbij : Function.Bijective (fderiv ℝ f z.2 : ℝ → ℝ) := by
      refine ⟨fun v w hvw => ?_, fun w => ⟨w / deriv f z.2, ?_⟩⟩
      · rw [hfd, hfd] at hvw
        exact mul_right_cancel₀ hd hvw
      · rw [hfd]
        field_simp
    exact hbij
  have h3 := (hψ.isLocalDiffeomorphAt z.1).prodMap h2
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact h3

omit [FiniteDimensional ℝ E] in
/-- The product of a wall chart and a change of heights is injective on the standard box. -/
theorem IsOrientedWallDisc.injOn_prodMap (hψ : IsOrientedWallDisc o c ψ)
    (hf : IsHeightChange f) : InjOn (Prod.map ψ f) wallBall := fun _ hz _ hw h =>
  Prod.ext (hψ.2.2.1 hz.1 hw.1 (congrArg Prod.fst h))
    ((strictMono_of_deriv_pos hf.2).injective (congrArg Prod.snd h))

omit [FiniteDimensional ℝ E] in
/-- The points of the wall in a wall chart lie in the connected component of the wall through
the centre of the chart. -/
theorem IsOrientedWallDisc.mem_connectedComponentIn (hψ : IsOrientedWallDisc o c ψ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = 0) : ψ x ∈ connectedComponentIn c (ψ 0) := by
  have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin 2) | y 0 = 0} := by
    intro y hy z hz s t _ _ _
    simp only [mem_ofPred_eq] at hy hz ⊢
    simp [hy, hz]
  have hpre : IsPreconnected (ψ '' {y : EuclideanSpace ℝ (Fin 2) | y 0 = 0}) :=
    hconv.isPreconnected.image _ hψ.1.continuous.continuousOn
  have hsub : ψ '' {y : EuclideanSpace ℝ (Fin 2) | y 0 = 0} ⊆ c := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hψ.2.2.2 y).2 hy
  exact hpre.subset_connectedComponentIn ⟨0, by simp, rfl⟩ hsub ⟨x, hx, rfl⟩

end WallChart

end Skein
