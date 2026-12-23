/-
The order of the heights of two ends on a wall is seen by every oriented chart at the wall.
-/
import Canon.Skein.SLn.Pictures
import Canon.Lemmas.Skein.BoundaryDirection

/-!
# An arc at a wall is none for the opposite orientation

A chart at a boundary point oriented against the half-plane runs backwards along the boundary,
and a change of heights keeps their order.  So it moves one of any two end points `wallPoint a`,
`wallPoint b`.

## Main results

* `Skein.WebPicture.not_wallPoint_fixed`: no such chart fixes two end points.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.WebPicture

open BoundaryDirection HalfPlaneBoundary

/-- A chart at the wall oriented against the half-plane and a change of heights do not fix two
end points. -/
theorem not_wallPoint_fixed {ψ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2} {f : ℝ → ℝ}
    (hψ : IsOrientedHalfDisc (-halfPlaneOrientation) ψ) {a b : ℝ} (hab : a < b)
    (ha : Prod.map ψ f (wallPoint a) = wallPoint a)
    (hb : Prod.map ψ f (wallPoint b) = wallPoint b) : False := by
  have hpt : ∀ u, halfPoint 0 u = bpt u := fun u => by
    refine Subtype.ext ?_
    show ((𝓡∂ 2) ((𝓡∂ 2).symm (!₂[0, u] : EuclideanSpace ℝ (Fin 2))) : _) = !₂[0, u]
    exact (𝓡∂ 2).right_inv (by
      rw [range_modelWithCornersEuclideanHalfSpace]
      simp)
  set g : ℝ → ℝ := fun s => (ψ (bpt s)).1 1 with hg
  have hder : ∀ u, ∃ c < 0, HasDerivAt g c u := fun u => by
    obtain ⟨D, hD, hc, h10, h00⟩ := exists_mfderiv_boundary hψ u
    refine ⟨D (EuclideanSpace.single 1 1) 1, ?_,
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
        |>.comp_hasDerivAt u hc⟩
    obtain ⟨A, hA, hAo⟩ := hψ.2.1 (bpt u)
    let B : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
    let σ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
      halfPlaneOrientation.toFun (bpt u)
    have hB : (B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      LinearMap.ext fun v => (hA v).trans (congrArg
        (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v) hD)
    have e : _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) (finCongr B.finrank_eq)
        (_root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) B σ) =
          -σ := hAo
    simp only [finCongr_refl, _root_.Orientation.reindex_refl] at e
    have hdet := (_root_.Orientation.map_eq_neg_iff_det_neg σ B (Fintype.card_fin _)).1 e
    rw [hB, det_eq, h10] at hdet
    by_contra hn
    nlinarith [mul_nonneg h00 (not_lt.1 hn)]
  have hanti : StrictAnti g := strictAnti_of_deriv_neg fun u => by
    obtain ⟨c, hc, h⟩ := hder u
    rwa [h.deriv]
  have h : ∀ u, Prod.map ψ f (wallPoint u) = wallPoint u → g u = u := fun u hu => by
    have h1 := congrArg (fun p : EuclideanHalfSpace 2 × ℝ => p.1.1 1) hu
    simp only [wallPoint, Prod.map_fst, hpt] at h1
    exact h1.trans (bpt_val_one u)
  exact not_le.2 (hanti hab) (by rw [h a ha, h b hb]; exact hab.le)

end Skein.WebPicture

end
