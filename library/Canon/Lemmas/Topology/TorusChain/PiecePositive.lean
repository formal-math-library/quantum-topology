/-
The differential of the angle coordinates on the tori of a chain, at a point away from the necks.
-/
import Canon.Lemmas.Topology.TorusChain.TorusOne

/-!
# The angles on each torus of a chain

At the point at angles `(π, π)` of any torus of `Σ_g`, which lies on no neck, the angles have the
identity as differential, so they read the orientation of the chain as the standard one.
-/

open Set Function Topology Filter LagrangianTorusModel StandardSurface StandardSurface.TorusChain.Atlas StandardSurface.TorusChain.Smooth
open scoped Manifold ContDiff
attribute [local instance] LagrangianTorusModel.fact_period_pos
  LagrangianTorusModel.translationCharts LagrangianTorusModel.isManifold_translationCharts
noncomputable section
namespace StandardSurface.TorusChain.One

/-- On the region of a piece `TorusChain.mk` is the piece map. -/
theorem mk_eq_pieceMap {g : ℕ} (k : Fin (chainLength g)) {p : Circle × Circle}
    (h : p ∈ chainRegion g k) : TorusChain.mk k p = pieceMap g k ⟨p, h⟩ :=
  dif_pos h

/-- At the point at angles `(π, π)` of torus `k`, the differential of the angles is the identity. -/
theorem hasMFDerivAt_mk_pi_pi (g : ℕ) (k : Fin (g + 1)) :
    HasMFDerivAt (𝓡 2) (𝓡 2) (fun y => (TorusChain.mk k (toY2.symm y) : ChainSpace (g + 1)))
      (toY2 (Circle.exp Real.pi, Circle.exp Real.pi))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
  set p : Circle × Circle := (Circle.exp Real.pi, Circle.exp Real.pi) with hp
  have h1 : 1 < distSqOne p := by
    simp only [hp, distSqOne, Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl]
    nlinarith [Real.two_le_pi]
  have h2 : 1 < distSqNegOne p := by
    simp only [hp, distSqNegOne, Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl]
    nlinarith [sq_nonneg (Complex.arg (-(Circle.exp Real.pi : ℂ))), Real.two_le_pi]
  have hm : p ∈ chainRegion (g + 1) k := ⟨fun _ => by linarith, fun _ => by linarith⟩
  set i : Idx (g + 1) := ⟨k, ⟨p, hm⟩⟩ with hi
  set P := piece pieceEmb' i with hP
  set F : Y2 → ChainSpace (g + 1) := fun y => TorusChain.mk k (toY2.symm y) with hF
  set y₀ := toY2 p with hy₀
  have hx : F y₀ = pieceMap (g + 1) k ⟨p, hm⟩ := by
    simp only [hF, hy₀, Homeomorph.symm_apply_apply]
    exact mk_eq_pieceMap (g := g + 1) k hm
  have hPx : P (F y₀) = y₀ := by rw [hx]; exact piece_apply pieceEmb' i ⟨p, hm⟩
  have hyT : y₀ ∈ P.target := hPx ▸ P.map_source (by rw [hP, piece_source, hx]; exact ⟨_, rfl⟩)
  have hsy : ∀ y ∈ P.target, P.symm y = F y := fun y hy => by
    obtain ⟨h, e⟩ := piece_symm pieceEmb' i hy
    exact e.trans (mk_eq_pieceMap i.1 h).symm
  have hix : pieceIdx (F y₀) = i := by
    have h := Quot.out_eq (F y₀)
    rcases Topo.mk_eq_mk_iff.1 (h.trans hx) with e | e | e
    · exact Subtype.ext (congrArg (fun a : ChainPiece (g + 1) => a.1.1) e)
    · obtain ⟨-, e1, e2, e3⟩ := e
      have := (Topo.annNeg_neckMap ⟨e1, e2⟩).2
      rw [← e3] at this
      exact absurd this (not_lt.2 h2.le)
    · exact absurd e.2.2.1 (not_lt.2 h1.le)
  have hcont : ContinuousAt F y₀ := (P.symm.continuousAt hyT).congr
    (by filter_upwards [P.open_target.mem_nhds hyT] with y hy using hsy y hy)
  refine ⟨hcont, ?_⟩
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) y₀
  have hev : writtenInExtChartAt (𝓡 2) (𝓡 2) y₀ F =ᶠ[𝓝 (c y₀)] id := by
    filter_upwards [(c.isOpen_inter_preimage_symm P.open_target).mem_nhds
      (x := c y₀) ⟨c.map_source (mem_chart_source _ _),
        by rw [mem_preimage, c.left_inv (mem_chart_source _ _)]; exact hyT⟩] with w hw
    change chartAt (EuclideanSpace ℝ (Fin 2)) (piece pieceEmb' (pieceIdx (F y₀)) (F y₀))
      (piece pieceEmb' (pieceIdx (F y₀)) (F (c.symm w))) = w
    rw [hix, ← hP, hPx, ← hsy _ hw.2, P.right_inv hw.2]
    exact c.right_inv hw.1
  exact ((hasFDerivAt_id _).congr_of_eventuallyEq hev).hasFDerivWithinAt

end StandardSurface.TorusChain.One
