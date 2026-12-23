/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallChartChange
import Canon.Lemmas.Skein.Wall.Moves
import Canon.Lemmas.Skein.Fibred.ZeroSection
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear

/-!
# Wall charts give oriented wall discs

The moves of the wall presentation (`Skein.StatedTangle.IsWallCupMove`,
`Skein.StatedTangle.IsWallHeightExchange`) are pictures in an oriented chart `ψ : ℝ² → S` of the
surface in which the wall is the line `x₀ = 0` (`Skein.IsOrientedWallDisc`).  The local analysis
of a family of germs is done in a wall chart (`Skein.KRel.IsWallChart`): a chart `e` of the
surface onto the plane with a fibre chart of the thickened surface over it.  The inverse of the
base chart of a wall chart is an oriented wall disc, and so is its composite with an orientation
preserving diffeomorphism of the plane which keeps the line `x₀ = 0`.

## Main results

* `Skein.KRel.IsWallChart.contMDiff_symm`, `Skein.KRel.IsWallChart.preserves_symm`: the inverse
  of the base chart is smooth and preserves orientation.
* `Skein.KRel.IsWallChart.isOrientedWallDisc`: the inverse of the base chart of a wall chart is
  an oriented wall disc.
* `Skein.KRel.IsWallChart.isOrientedWallDisc_comp`: its composites with changes of coordinates
  of the plane which keep the wall.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- The inverse of the base chart of a wall chart is smooth. -/
theorem IsWallChart.contMDiff_symm (hψ : IsWallChart o W e ψ) : ContMDiff (𝓡 2) I ∞ e.symm :=
  hψ.isFibreChart.contMDiff_symm contMDiff_fst

/-- The inverse of the base chart of a wall chart maps the plane into the domain of the
chart. -/
theorem IsWallChart.symm_mem_source (hψ : IsWallChart o W e ψ) (x : EuclideanSpace ℝ (Fin 2)) :
    e.symm x ∈ e.source :=
  e.map_target (hψ.isFibreChart.target_eq ▸ mem_univ x)

/-- The base chart of a wall chart inverts its inverse on the whole plane. -/
theorem IsWallChart.apply_symm (hψ : IsWallChart o W e ψ) (x : EuclideanSpace ℝ (Fin 2)) :
    e (e.symm x) = x :=
  e.right_inv (hψ.isFibreChart.target_eq ▸ mem_univ x)

/-- The inverse of the base chart of a wall chart is injective. -/
theorem IsWallChart.injective_symm (hψ : IsWallChart o W e ψ) : Injective e.symm := fun x y h => by
  rw [← hψ.apply_symm x, ← hψ.apply_symm y, h]

/-- In a wall chart, a point of the plane goes to the wall exactly when its first coordinate
vanishes. -/
theorem IsWallChart.symm_mem_wall_iff (hψ : IsWallChart o W e ψ) (x : EuclideanSpace ℝ (Fin 2)) :
    e.symm x ∈ W ↔ x 0 = 0 := by
  rw [hψ.mem_wall_iff _ (hψ.symm_mem_source x), hψ.apply_symm]

/-- The inverse of the base chart of a wall chart preserves orientation, from the plane with its
standard orientation to the surface. -/
theorem IsWallChart.preserves_symm (hψ : IsWallChart o W e ψ) :
    (Manifold.Orientation.euclidean 2).Preserves o e.symm := by
  intro x
  have hsd : MDifferentiable (𝓡 2) I e.symm := hψ.contMDiff_symm.mdifferentiable (by simp)
  set w : EuclideanSpace ℝ (Fin 3) := !₂[x 0, x 1, 0] with hw
  have hsplit : ((!₂[w 0, w 1] : EuclideanSpace ℝ (Fin 2)), w 2) = (x, (0 : ℝ)) := by
    refine Prod.ext ?_ (by simp [hw])
    ext i
    fin_cases i <;> simp [hw]
  have hcomp : Prod.map e.symm (id : ℝ → ℝ) ∘
      (fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) =
        ψ := by
    funext p
    exact (hψ.apply_eq p).symm
  have h3 : (Manifold.Orientation.euclidean 3).PreservesAt (o.prod Manifold3.realLine)
      (Prod.map e.symm (id : ℝ → ℝ) ∘
        fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2))
      w := by
    rw [hcomp]
    exact hψ.isFibreChart.preserves w
  have hprod : ((Manifold.Orientation.euclidean 2).prod Manifold3.realLine).PreservesAt
      (o.prod Manifold3.realLine) (Prod.map e.symm (id : ℝ → ℝ))
      ((!₂[w 0, w 1] : EuclideanSpace ℝ (Fin 2)), w 2) :=
    Manifold.Orientation.PreservesAt.of_comp_right (ψ := Prod.map e.symm (id : ℝ → ℝ))
      (j := fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2))
      (preserves_splitEuclidean w) h3
      ((hsd _).prodMap' mdifferentiableAt_id) (hasMFDerivAt_splitEuclidean w).mdifferentiableAt
  rw [hsplit] at hprod
  have hmf : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map e.symm (id : ℝ → ℝ))
      (x, (0 : ℝ)) = (mfderiv (𝓡 2) I e.symm x).prodMap (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id (0 : ℝ)) :=
    mfderiv_prodMap (hsd x) mdifferentiableAt_id
  have hbij : Bijective (mfderiv (𝓡 2) I e.symm x) := by
    obtain ⟨A, hA, -⟩ := hprod
    have hAp : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ,
        A p = (mfderiv (𝓡 2) I e.symm x p.1, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) (0 : ℝ) p.2) :=
      fun p => (hA p).trans (DFunLike.congr_fun hmf p)
    constructor
    · intro v v' hvv'
      have h2 : (mfderiv (𝓡 2) I e.symm x v,
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) (0 : ℝ) (0 : ℝ)) =
          (mfderiv (𝓡 2) I e.symm x v', mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) (0 : ℝ) (0 : ℝ)) :=
        Prod.ext hvv' rfl
      have h1 : A ((v, (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) =
          A ((v', (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) :=
        (hAp (v, 0)).trans (h2.trans (hAp (v', 0)).symm)
      exact congrArg Prod.fst (A.injective h1)
    · intro y
      obtain ⟨vt, hvt⟩ := A.surjective ((y, (0 : ℝ)) : E × ℝ)
      exact ⟨vt.1, congrArg Prod.fst ((hAp vt).symm.trans hvt)⟩
  exact Manifold.Orientation.PreservesAt.fst_of_prodMap (p := (x, (0 : ℝ))) hprod
    (Manifold.Orientation.preservesAt_id Manifold3.realLine 0) hbij (hsd x) mdifferentiableAt_id

/-- **A wall chart gives an oriented wall disc.**  The inverse of the base chart of a wall chart
is an oriented chart of the surface in which the wall is the line `x₀ = 0`. -/
theorem IsWallChart.isOrientedWallDisc (hψ : IsWallChart o W e ψ) :
    IsOrientedWallDisc o W e.symm :=
  ⟨hψ.contMDiff_symm, hψ.preserves_symm, hψ.injective_symm.injOn,
    fun x => hψ.symm_mem_wall_iff x⟩

/-- **Changes of coordinates in a wall chart.**  The inverse of the base chart of a wall chart,
composed with a smooth orientation preserving map of the plane which is injective on the standard
square and keeps the line `x₀ = 0`, is an oriented wall disc. -/
theorem IsWallChart.isOrientedWallDisc_comp (hψ : IsWallChart o W e ψ)
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hg : ContDiff ℝ ∞ g)
    (hgo : (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2) g)
    (hginj : InjOn g wallDisc) (hgline : ∀ x, (g x 0 = 0 ↔ x 0 = 0)) :
    IsOrientedWallDisc o W (e.symm ∘ g) := by
  have hgs : ContMDiff (𝓡 2) (𝓡 2) ∞ g := hg.contMDiff
  refine ⟨hψ.contMDiff_symm.comp hgs, fun x => ?_, fun x hx y hy hxy => ?_, fun x => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hψ.preserves_symm (g x)) (hgo x)
      (hψ.contMDiff_symm.mdifferentiable (by simp) _) (hgs.mdifferentiable (by simp) _)
  · exact hginj hx hy (hψ.injective_symm hxy)
  · rw [comp_apply, hψ.symm_mem_wall_iff, hgline x]

end Skein.KRel
