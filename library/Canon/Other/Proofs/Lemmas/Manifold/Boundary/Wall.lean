import Canon.Other.Proofs.Lemmas.Manifold.LocalExtremum
import Canon.Other.Proofs.TQFT.Bordism
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# A function that sees a vector across the boundary

At a point of an immersed boundary hypersurface the height in a chart is least, and it changes
along every vector that does not lie in the hypersurface.

## Main results

* `Canon.exists_isLocalMin_differential_ne_zero`.
-/

noncomputable section

open Set Function Filter Topology Module
open scoped Manifold ContDiff

namespace Canon

variable {d : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  [IsManifold (collarModel d) ∞ M]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]

/-- A vector across a hypersurface in the boundary is seen by a function with a local minimum at
its foot. -/
theorem exists_isLocalMin_differential_ne_zero {face : Y → M} {p : Y}
    (hs : MDifferentiableAt (𝓡 d) (collarModel d) face p)
    (hd : Injective (differential (𝓡 d) (collarModel d) face p))
    (hb : (collarModel d).IsBoundaryPoint (face p))
    {v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)}
    (hv : v ∉ range (differential (𝓡 d) (collarModel d) face p)) :
    ∃ h : M → ℝ, MDifferentiableAt (collarModel d) 𝓘(ℝ) h (face p) ∧ IsLocalMin h (face p) ∧
      differential (collarModel d) 𝓘(ℝ) h (face p) v ≠ (0 : ℝ) := by
  set x := face p
  let ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin 1)))
  set h : M → ℝ := fun y => ℓ (extChartAt (collarModel d) x y)
  have hpos : ∀ y, 0 ≤ h y := fun y =>
    (chartAt (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) x y).2.2
  have hx : h x = 0 := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (hpos x)
    refine (hb : extChartAt (collarModel d) x x ∈ frontier (range (collarModel d))).2 ?_
    refine mem_interior.2 ⟨{q | 0 < ℓ q}, fun q (hq : 0 < ℓ q) => ⟨(q.1, ⟨q.2, hq.le⟩), rfl⟩,
      isOpen_lt continuous_const ℓ.continuous, hlt⟩
  have hmin : IsLocalMin h x := Eventually.of_forall fun y => hx.le.trans (hpos y)
  have hm : HasMFDerivAt (collarModel d) 𝓘(ℝ) h x ℓ := by
    have h1 := ℓ.hasMFDerivAt.comp x
      ((mdifferentiableAt_extChartAt (I := collarModel d) (mem_chart_source _ x)).hasMFDerivAt)
    rw [mfderiv_extChartAt_self] at h1
    exact h1.congr_mfderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hdh : differential (collarModel d) 𝓘(ℝ) h x = ℓ := hm.mfderiv
  refine ⟨h, hm.mdifferentiableAt, hmin, fun h0 => hv ?_⟩
  rw [hdh] at h0
  -- the kernel of the height is the tangent space of the hypersurface
  let D : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) :=
    (differential (𝓡 d) (collarModel d) face p).toLinearMap
  have hcomp : ∀ u, ℓ (D u) = 0 := fun u => by
    have h1 : mfderiv (𝓡 d) 𝓘(ℝ) (h ∘ face) p = 0 :=
      IsLocalMin.mfderiv_eq_zero (hs.continuousAt.tendsto.eventually hmin)
    rw [(hm.comp p hs.hasMFDerivAt).mfderiv] at h1
    exact DFunLike.congr_fun h1 u
  have hle : LinearMap.range D ≤ LinearMap.ker ℓ.toLinearMap := by
    rintro _ ⟨u, rfl⟩
    exact hcomp u
  have hsurj : Surjective ℓ.toLinearMap := fun t =>
    ⟨(0, EuclideanSpace.single 0 t), by simp [ℓ]⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker ℓ.toLinearMap
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h1
  have h2 : finrank ℝ (LinearMap.range D) = d := by
    rw [LinearMap.finrank_range_of_inj hd, finrank_euclideanSpace_fin]
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    simp only [finrank_prod, finrank_euclideanSpace_fin, finrank_self] at h1
    omega)
  obtain ⟨u, hu⟩ := heq.ge (show v ∈ LinearMap.ker ℓ.toLinearMap from h0)
  exact ⟨u, hu⟩

end Canon

end
