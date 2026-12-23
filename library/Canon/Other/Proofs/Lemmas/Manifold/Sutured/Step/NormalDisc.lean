import Canon.Other.Proofs.Lemmas.Manifold.Regular.PairArcs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Incompressible
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage

/-!
# Disc components of a sheet with normal rim

In a taut piece with sutures a disc component of a sheet with normal rim meets the sutures: a rim
circle of it off them would bound a disc in the edge.

## Main results

* `Canon.Sutured.Piece.HasNormalRim.sheet_disc_meets_sutures`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}
  {x : N}

/-- A disc component of a sheet with normal rim in a taut piece with sutures meets them. -/
theorem HasNormalRim.sheet_disc_meets_sutures (hN : IsOrientableManifold 3 N)
    (hn : P.HasNormalRim φ) (hP : P.IsTaut) (hne : P.sutures.Nonempty) (hφ : P.IsSheet φ)
    (hm : P.MeetsEdge φ) (hx : x ∈ P.sheet φ)
    (hd : Nonempty (connectedComponentIn (P.sheet φ) x ≃ₜ closedBall (0 : ℂ) 1)) :
    (connectedComponentIn (P.sheet φ) x ∩ P.sutures).Nonempty := by
  by_contra hdis
  rw [not_nonempty_iff_eq_empty] at hdis
  obtain ⟨d⟩ := hd
  set K := connectedComponentIn (P.sheet φ) x
  obtain ⟨a, haK, hae⟩ := hm x hx
  have har : a ∈ P.rim φ := ⟨hae, (connectedComponentIn_subset _ _ haK).2⟩
  obtain ⟨γ, hγi, hγr⟩ :=
    exists_circle_range_eq (P.isCompact_edge.of_isClosed_subset
      (Piece.isCurve_rim (P := P) hφ).1.isClosed fun y hy => hy.1) hφ.hasArcs_rim har
  -- the rim circle lies in the disc, so it is null-homotopic there
  have hγK : ∀ θ, γ θ ∈ K := fun θ => by
    rw [show K = connectedComponentIn (P.sheet φ) a from connectedComponentIn_eq haK]
    exact connectedComponentIn_mono a (fun y (hy : y ∈ P.rim φ) =>
      (⟨hy.1.ge, hy.2⟩ : y ∈ P.sheet φ)) (hγr.subset (mem_range_self θ))
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace K := d.toHomotopyEquiv.contractibleSpace
  let g : C(Circle, K) := ⟨fun θ => ⟨γ θ, hγK θ⟩, γ.continuous.subtype_mk _⟩
  obtain ⟨f, hf, hfK, hfe⟩ := Chartwise.exists_disc_of_nullhomotopic g
    (by simpa using (id_nullhomotopic K).comp_left g)
  have hfS : ∀ w ∈ sphere (0 : ℂ) 1, ∃ θ, f w = γ θ := fun w hw =>
    ⟨⟨w, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hw)⟩, hfe ⟨w, _⟩⟩
  obtain ⟨D, hD, hDE, hDS⟩ := hP.exists_disc_edge hN hne hf
    (fun w hw => (connectedComponentIn_subset _ _ (hfK hw)).1)
    (fun v hv w hw h => by
      have hv' := hfe ⟨v, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hv)⟩
      have hw' := hfe ⟨w, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hw)⟩
      exact congrArg Subtype.val (hγi (hv'.symm.trans (h.trans hw'))))
    fun w hw => by
      obtain ⟨θ, hθ⟩ := hfS w hw
      rw [hθ]
      exact ⟨(connectedComponentIn_subset _ _ (hγr.subset (mem_range_self θ))).1,
        fun hs => (hdis ▸ notMem_empty (γ θ) : γ θ ∉ K ∩ P.sutures) ⟨hγK θ, hs⟩⟩
  refine hn.1 D hD (hDE.mono_right (sdiff_subset_sdiff_right P.filled_subset)) fun v hv => ?_
  obtain ⟨w, hw, hwe⟩ := hDS.subset (mem_image_of_mem D hv)
  obtain ⟨θ, hθ⟩ := hfS w hw
  rw [← hwe, hθ]
  exact connectedComponentIn_subset _ _ (hγr.subset (mem_range_self θ))

end Canon.Sutured.Piece

end
