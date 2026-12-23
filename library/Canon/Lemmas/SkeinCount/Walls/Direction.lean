/-
Lemmas only: the direction of the boundary of a curve in coordinates.
-/
import Canon.Lemmas.SkeinCount.Bands.Loops
import Canon.Lemmas.SkeinCount.Walls.BoundaryArc

/-!
# The direction of the boundary in coordinates

* `SkeinsOnBranes.NodalMap.exists_pos_smul_partialDeriv`: the tangent vector of the boundary is a
  positive multiple of the velocity of a curve that runs along the boundary.
* `SkeinsOnBranes.NodalMap.IsModelParam.exists_pos_smul_partialDeriv_branch`: its direction on the
  branches of a hyperbolic crossing.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {u : NodalMap E X} {Φ : X → Fin 3 → ℂ}

/-- **The direction of the boundary in coordinates.**  If `δ` runs along the boundary with the
surface on the left, the coordinates carry the tangent vector of the boundary to a positive multiple
of the velocity of `δ`. -/
theorem NodalMap.exists_pos_smul_partialDeriv {δ : ℝ → u.carrier} {x : ℝ} {v : Fin 3 → ℂ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (u.toFun (δ x)))
    (hδ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ δ) (hb : ∀ y, δ y ∈ (𝓡∂ 2).boundary u.carrier)
    (hs : 0 < BorderedRiemannSurface.boundarySpeed δ univ x)
    (hv : HasDerivAt (fun y => Φ (u.toFun (δ y))) v x) :
    ∃ l : ℝ, 0 < l ∧
      (show E →L[ℝ] Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (u.toFun (δ x)))
        (u.partialDeriv (δ x) 1) = l • v := by
  set l := BorderedRiemannSurface.boundarySpeed δ univ x
  let DΦ : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (u.toFun (δ x))
  let Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (δ x)
  let Dδ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) δ x
  have h1 : HasFDerivAt (fun y => Φ (u.toFun (δ y))) (DΦ.comp (Du.comp Dδ)) x :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hΦ.hasMFDerivAt.comp x
      ((u.contMDiff_toFun.mdifferentiableAt (by simp) (x := δ x)).hasMFDerivAt.comp x
        (hδ.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt))
  have h2 : l • DΦ (u.partialDeriv (δ x) 1) = v := by
    rw [← h1.hasDerivAt.unique hv, ← map_smul]
    refine congrArg DΦ ((map_smul Du l _).symm.trans (congrArg Du ?_))
    exact (mfderiv_boundary_curve hδ hb x).symm
  exact ⟨l⁻¹, inv_pos.2 hs, h2 ▸ (inv_smul_smul₀ hs.ne' _).symm⟩

/-- **The direction of a branch.**  The boundary of the one branch of a hyperbolic crossing runs
along the first axis, and that of the other one against the second axis. -/
theorem NodalMap.IsModelParam.exists_pos_smul_partialDeriv_branch {U : Set X} {r : ℝ}
    {ψ : Bool → ℂ → u.carrier}
    (h : u.IsModelParam U Φ upperPlane (hyperbolicBranches r) ψ) (hU : IsOpen U)
    (hΦ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ Φ U) (i : Bool) (x : ℝ) :
    ∃ l : ℝ, 0 < l ∧
      (show E →L[ℝ] Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (u.toFun (ψ i x)))
        (u.partialDeriv (ψ i x) 1) = l • cond i ![0, -1, 0] ![1, 0, 0] := by
  have hD := isModelDomain_hyperbolicBranches r
  have hb := ofReal_mem_upperPlane
  refine NodalMap.exists_pos_smul_partialDeriv (δ := fun y : ℝ => ψ i y)
    ((hΦ.contMDiffAt (hU.mem_nhds (h.toFun_mem (hb x).1))).mdifferentiableAt (by simp))
    ((h.contMDiffOn i).comp_contMDiff Complex.ofRealCLM.contMDiff fun y => (hb y).1)
    (fun y => (h.mem_boundary_iff hD hU hΦ.continuousOn (hb y).1).2 (hb y).2) ?_ ?_
  · refine h.boundarySpeed_pos hD hU hΦ (i := i) (Complex.ofRealCLM.hasDerivAt (x := x))
      (by simp) (.of_forall hb) ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    simp [upperPlane, ha.le]
  · rw [funext fun y : ℝ => h.eq_model i y (hb y).1]
    have hx := Complex.ofRealCLM.hasDerivAt (x := x)
    cases i
    · exact ((hasDerivAt_vec (hasDerivAt_id _) (hasDerivAt_const _ 0)
        (hasDerivAt_const _ 0)).scomp x hx).congr_deriv (by simp)
    · exact ((hasDerivAt_vec (hasDerivAt_const _ 0) (hasDerivAt_id _).neg
        (hasDerivAt_const _ (-(r : ℂ)))).scomp x hx).congr_deriv (by simp)

end SkeinsOnBranes

end
