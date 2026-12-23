/-
Points of the boundary of a solid torus beside a knot pushed in and projected to a level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.Side
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.KnotFlow

/-!
# Pushed projections

A point of the boundary of a solid torus glued beside a band, moved radially into the solid torus,
is off the band and the knot, and for a small move its height is as near as we like to that of the
boundary point. Projected along a flow it goes to a level. The push commutes with the translations
of the cover, so the pushed projections of consecutive arcs fit.

## Main definitions

* `Manifold3.SeifertIsotopy.shrinkCover`
* `Manifold3.SeifertIsotopy.pushPoint`
* `Manifold3.SeifertIsotopy.pushProj`

## Main results

* `Manifold3.SeifertIsotopy.eventually_height_pushPoint`
-/

open Set Function Filter Topology Port
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- The radial move by the part `η` of the radius in the cover of the solid torus. -/
def shrinkCover (η : I) : C(Cover, Cover) where
  toFun x := (x.1, ⟨(1 - (η : ℝ)) • (x.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [η.2.2])]
    exact mul_le_one₀ (by linarith [η.2.1]) (norm_nonneg _)
      (mem_closedBall_zero_iff.1 x.2.2)⟩)
  continuous_toFun := by fun_prop

theorem shrinkCover_zero (x : Cover) : shrinkCover 0 x = x := by
  simp [shrinkCover]

theorem shrinkCover_shift (η : I) (k : ℤ) (x : Cover) :
    shrinkCover η (shift k x) = shift k (shrinkCover η x) :=
  rfl

theorem coverMap_shrinkCover_mem {η : I} (hη : 0 < η) (x : Cover) :
    coverMap (shrinkCover η x) ∈ openSolidTorus := by
  have hη' : (0 : ℝ) < η := hη
  show ‖(1 - (η : ℝ)) • (x.2 : ℂ)‖ < 1
  rw [norm_smul, Real.norm_of_nonneg (by linarith [η.2.2])]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by linarith [η.2.2])
    (mem_closedBall_zero_iff.1 x.2.2)) (by linarith)

variable {M : Type} [TopologicalSpace M]

/-- A point over the boundary of the solid torus pushed into it. -/
def pushPoint (Φ : C(SolidTorus, M)) (η : I) : C(Cover, M) :=
  Φ.comp (coverMap.comp (shrinkCover η))

/-- A pushed point projected to the level `t`. -/
def pushProj (h : M → ℝ) (Θ : ℝ → M → M) (t : ℝ) (Φ : C(SolidTorus, M)) (η : I) (x : Cover) : M :=
  levelProj h Θ t (pushPoint Φ η x)

theorem pushPoint_shift (Φ : C(SolidTorus, M)) (η : I) (k : ℤ) (x : Cover) :
    pushPoint Φ η (shift k x) = pushPoint Φ η x :=
  congrArg Φ (coverMap_shift k (shrinkCover η x))

/-- **Small pushes move the height little.** -/
theorem eventually_height_pushPoint {h : M → ℝ} (hh : Continuous h) (Φ : C(SolidTorus, M))
    {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ η in 𝓝 (0 : I), ∀ x, |h (pushPoint Φ η x) - h (Φ (coverMap x))| < κ := by
  let pull : C(I × SolidTorus, SolidTorus) :=
    ⟨fun p => (p.2.1, ⟨(1 - (p.1 : ℝ)) • (p.2.2 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [p.1.2.2])]
      exact mul_le_one₀ (by linarith [p.1.2.1]) (norm_nonneg _)
        (mem_closedBall_zero_iff.1 p.2.2.2)⟩), by fun_prop⟩
  have hcont : Continuous fun p : I × SolidTorus => |h (Φ (pull p)) - h (Φ p.2)| := by fun_prop
  have key : ∀ᶠ η in 𝓝 (0 : I), ∀ x ∈ (univ : Set SolidTorus),
      |h (Φ (pull (η, x))) - h (Φ x)| < κ :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
      hcont.continuousAt.eventually_lt_const (by simp [pull, hκ])
  exact key.mono fun η hη x => hη (coverMap x) (mem_univ _)

end Manifold3.SeifertIsotopy

end
