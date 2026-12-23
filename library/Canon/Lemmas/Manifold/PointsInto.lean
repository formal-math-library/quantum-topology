/-
Vectors pointing into and out of a manifold with boundary, in a chart of the closed half-space.
-/
import Canon.Manifold.PointsInward
import Canon.Lemmas.Manifold.ChartPath
import Canon.Lemmas.Manifold.OutwardHalfSpace

/-!
# Pointing into and out of a manifold, in half-space coordinates

Let `W` be a smooth manifold modelled on the closed half-space `{y | 0 ≤ y 0}` of `ℝᵐ`, and let
`x` be a boundary point of `W`.  Tangent vectors at `x` are vectors of `ℝᵐ`, the coordinates
being those of the preferred chart at `x`.

* `Manifold.mem_boundaryTangentSpace_iff`: a vector is tangent to the boundary exactly when its
  coordinate `v 0` vanishes.
* `Manifold.pointsInto_halfSpace_iff`: a vector points into `W` exactly when `0 < v 0`.
* `Manifold.pointsOutOf_iff_pointsInto_neg`: over any model, `v` points out of the manifold
  exactly when `-v` points into it.
* `Manifold.pointsOutOf_halfSpace_iff`: a vector points out of `W` exactly when `v 0 < 0`.

The paths are the straight paths of a chart, from `Canon.Lemmas.Manifold.ChartPath`.
-/

open Set
open scoped Manifold ContDiff

namespace Manifold

section HalfSpace

variable {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W] [IsManifold (𝓡∂ m) ∞ W]

/-- At a boundary point of a smooth manifold modelled on the closed half-space `{y | 0 ≤ y 0}`,
the vectors tangent to the boundary are those whose coordinate `0` vanishes. -/
theorem mem_boundaryTangentSpace_iff {x : W} (hx : (𝓡∂ m).IsBoundaryPoint x)
    (v : EuclideanSpace ℝ (Fin m)) : v ∈ boundaryTangentSpace (𝓡∂ m) x ↔ v 0 = 0 := by
  constructor
  · intro hv
    let ℓ : TangentSpace (𝓡∂ m) x →ₗ[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).toLinearMap
    have hle : boundaryTangentSpace (𝓡∂ m) x ≤ LinearMap.ker ℓ := by
      refine Submodule.span_le.2 ?_
      rintro w ⟨ε, hε, p, hp, -, hp0, rfl⟩
      have hmd : MDifferentiableAt 𝓘(ℝ) (𝓡∂ m) p 0 :=
        ((hp 0 ⟨by linarith, hε⟩).contMDiffAt (Ioo_mem_nhds (by linarith) hε)).mdifferentiableAt
          (by simp)
      exact mfderiv_apply_zero_eq_zero hmd BoundarylessManifold.isInteriorPoint (hp0 ▸ hx)
        (1 : ℝ)
    exact hle hv
  · intro hv
    exact Submodule.subset_span (exists_boundary_path hx hv)

/-- On a smooth manifold modelled on the closed half-space `{y | 0 ≤ y 0}`, a tangent vector at
`x` points into the manifold exactly when `x` is a boundary point and the coordinate `0` of the
vector is positive. -/
theorem pointsInto_halfSpace_iff (x : W) (v : EuclideanSpace ℝ (Fin m)) :
    PointsInto (𝓡∂ m) x v ↔ (𝓡∂ m).IsBoundaryPoint x ∧ 0 < v 0 := by
  constructor
  · rintro ⟨hx, hv, ε, hε, p, hp, hp0, hpv⟩
    refine ⟨hx, lt_of_le_of_ne ?_ fun h => hv ((mem_boundaryTangentSpace_iff hx v).2 h.symm)⟩
    have hmd : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ m) p (Ico 0 ε) 0 :=
      (hp 0 ⟨le_rfl, hε⟩).mdifferentiableWithinAt (by simp)
    have h := zero_le_mfderivWithin_apply_zero hε hmd (hp0 ▸ hx)
    rwa [hpv] at h
  · rintro ⟨hx, hv⟩
    exact ⟨hx, fun h => hv.ne' ((mem_boundaryTangentSpace_iff hx v).1 h), exists_path_Ico x hv.le⟩

end HalfSpace

section Reverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A vector points out of a manifold exactly when its opposite points into it: a path
`(-ε, 0] → M` that arrives at `x` with velocity `v`, run backwards, is a path `[0, ε) → M` that
leaves `x` with velocity `-v`. -/
theorem pointsOutOf_iff_pointsInto_neg {x : M} {v : TangentSpace I x} :
    PointsOutOf I x v ↔ PointsInto I x (-v) := by
  have hset : ∀ ε : ℝ, -Ioc (-ε) 0 = Ico 0 ε := fun ε => by simp
  have hset' : ∀ ε : ℝ, -Ico 0 ε = Ioc (-ε) 0 := fun ε => by simp
  constructor
  · rintro ⟨hx, hv, ε, hε, p, hp, hp0, hpv⟩
    refine ⟨hx, fun h => hv (by simpa using (boundaryTangentSpace I x).neg_mem h), ε, hε, ?_⟩
    obtain ⟨q, hq, hq0, hqv⟩ := exists_reversed_path (E := E) (v := v) (J := Ioc (-ε) 0)
      ⟨by linarith, le_rfl⟩ ⟨p, hp, hp0, hpv⟩
    rw [hset] at hq hqv
    exact ⟨q, hq, hq0, hqv⟩
  · rintro ⟨hx, hv, ε, hε, p, hp, hp0, hpv⟩
    refine ⟨hx, fun h => hv ((boundaryTangentSpace I x).neg_mem h), ε, hε, ?_⟩
    obtain ⟨q, hq, hq0, hqv⟩ := exists_reversed_path (E := E) (v := -v) (J := Ico 0 ε)
      ⟨le_rfl, hε⟩ ⟨p, hp, hp0, hpv⟩
    rw [hset'] at hq hqv
    exact ⟨q, hq, hq0, hqv.trans (neg_neg (v : E))⟩

end Reverse

section HalfSpaceOut

variable {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W] [IsManifold (𝓡∂ m) ∞ W]

/-- On a smooth manifold modelled on the closed half-space `{y | 0 ≤ y 0}`, a tangent vector at
`x` points out of the manifold exactly when `x` is a boundary point and the coordinate `0` of
the vector is negative. -/
theorem pointsOutOf_halfSpace_iff (x : W) (v : EuclideanSpace ℝ (Fin m)) :
    PointsOutOf (𝓡∂ m) x v ↔ (𝓡∂ m).IsBoundaryPoint x ∧ v 0 < 0 := by
  refine (pointsOutOf_iff_pointsInto_neg (I := 𝓡∂ m) (x := x) (v := v)).trans ?_
  have h := pointsInto_halfSpace_iff x (-v)
  rw [PiLp.neg_apply, neg_pos] at h
  exact h

end HalfSpaceOut

end Manifold
