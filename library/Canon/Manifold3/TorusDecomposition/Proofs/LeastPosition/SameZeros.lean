/-
Functions with the same regular zero set have the same kernels there.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelChart
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Retraction
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CrossingChart

/-!
# The kernel of the differential at a regular zero

At an interior zero at which a function is regular, a second function that vanishes on the zeros
of the first nearby has its differential vanishing on the kernel of that of the first: in a chart
in which the first is a coordinate, the second is constant along the lines of that kernel.

## Main results

* `NormalSurfaces.TorusUniqueness.mfderiv_eq_zero_of_same_zeros`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.TorusUniqueness

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A function vanishing on the regular zeros of another has its differential vanishing where
that of the other does. -/
theorem mfderiv_eq_zero_of_same_zeros {U : Set M} {G G' : M → ℝ} (hU : IsOpen U)
    (hG : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G U) (hG' : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G') {x : M}
    (hxU : x ∈ U) (hxi : (𝓡∂ 3).IsInteriorPoint x) (hx0 : G x = 0)
    (hreg : ∃ w : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x w ≠ (0 : ℝ))
    (hsame : ∀ᶠ y in 𝓝 x, G y = 0 → G' y = 0) {v : E3}
    (hv : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v = (0 : ℝ)) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G' x v = (0 : ℝ) := by
  have hxb : x ∉ (𝓡∂ 3).boundary M :=
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).1 hxi
  obtain ⟨e, he, hxe, hsub, heq⟩ := Canon.exists_levelChart hU hG hxU
    (hreg.imp fun w hw => ⟨fun h => absurd h hxb, hw⟩)
  set p : E3 := (e x).val
  set ρ : E3 → M := e.symm ∘ (𝓡∂ 3).symm
  set ε : M → E3 := fun y => (e y).val
  have hp0 : 0 < p 0 := (Canon.mem_manifoldInterior_iff_chart_pos e hxe).1 (by
    by_contra h
    exact hxb (Canon.manifoldBoundary_eq_boundary.subset h))
  have hN : (𝓡∂ 3).symm ⁻¹' e.target ∩ Canon.upperHalf ∈ 𝓝 p :=
    mem_of_superset ((e.open_target.preimage (𝓡∂ 3).continuous_symm).inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)) |>.mem_nhds
        ⟨show (𝓡∂ 3).symm p ∈ e.target by
          rw [show (𝓡∂ 3).symm p = e x from (𝓡∂ 3).left_inv _]; exact e.map_source hxe, hp0⟩)
      fun q hq => ⟨hq.1, le_of_lt (α := ℝ) hq.2⟩
  have hρp : ρ p = x := by
    show e.symm ((𝓡∂ 3).symm p) = x
    rw [show (𝓡∂ 3).symm p = e x from (𝓡∂ 3).left_inv _, e.left_inv hxe]
  have hρ := ((Canon.contMDiffOn_chart_symm_model he).contMDiffAt hN).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (G' ∘ ρ) p :=
    (hG'.contMDiffAt.mdifferentiableAt (by simp)).comp p hρ
  have hε : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, E3) ε x :=
    (𝓡∂ 3).hasMFDerivAt.mdifferentiableAt.comp x
      (mdifferentiableAt_of_mem_maximalAtlas
        (IsManifold.maximalAtlas_subset_of_le (by simp) he) hxe)
  -- both functions in the chart
  have h1 : G =ᶠ[𝓝 x] (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) ∘ ε := by
    filter_upwards [e.open_source.mem_nhds hxe] with y hy using (heq y hy).symm
  have h2 : G' =ᶠ[𝓝 x] (G' ∘ ρ) ∘ ε := by
    filter_upwards [e.open_source.mem_nhds hxe] with y hy
    show G' y = G' (e.symm ((𝓡∂ 3).symm (e y).val))
    rw [show (𝓡∂ 3).symm (e y).val = e y from (𝓡∂ 3).left_inv _, e.left_inv hy]
  set De : E3 →L[ℝ] E3 := mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) ε x
  set Dg : E3 →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (G' ∘ ρ) p
  have hw : De v 2 = 0 := by
    have h : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) G x ((EuclideanSpace.proj (2 : Fin 3)).comp De) :=
      ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt.comp x
        hε.hasMFDerivAt).congr_of_eventuallyEq h1
    exact (DFunLike.congr_fun h.mfderiv v).symm.trans hv
  have hd : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) G' x (Dg.comp De) :=
    (hg.hasMFDerivAt.comp x hε.hasMFDerivAt).congr_of_eventuallyEq h2
  rw [hd.mfderiv]
  show Dg (De v) = 0
  -- along the line in the coordinate plane the second function vanishes
  have hline : Tendsto (fun t : ℝ => p + t • De v) (𝓝 0) (𝓝 p) :=
    (Continuous.tendsto' (by fun_prop) 0 p (by simp))
  have hz : (fun t : ℝ => (G' ∘ ρ) (p + t • De v)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hline.eventually hN, hline.eventually
      (hρ.continuousAt.tendsto.eventually (hρp.symm ▸ hsame))] with t ht hts
    refine hts ?_
    show G (e.symm ((𝓡∂ 3).symm (p + t • De v))) = 0
    rw [← heq _ (e.map_target ht.1)]
    show (e (e.symm ((𝓡∂ 3).symm (p + t • De v)))).val 2 = 0
    rw [Canon.chart_symm_model_symm ht.2 ht.1]
    simp [hw, p, heq x hxe, hx0]
  exact (hg.hasMFDerivAt.hasFDerivAt.hasLineDerivAt (De v)).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hz)

end NormalSurfaces.TorusUniqueness
