import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SurfaceTypes
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BorderedEuler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimplyConnectedClassification

/-!
# The disc by its Euler characteristic

A compact connected orientable surface with boundary and positive Euler characteristic is a disc:
it is of type `(0, 1)`, so its fundamental group is trivial. When the boundary falls into two parts
the Euler characteristic is not positive, and if it is zero each part is one circle.

## Main results

* `Canon.IsOrientableManifold.nonempty_homeomorph_closedBall_of_eulerChar_pos`
* `Canon.IsOrientableManifold.eulerChar_le_zero_of_isClopen`
-/

noncomputable section

open Set Metric

namespace Canon

/-- A compact connected orientable surface with boundary of positive Euler characteristic is a
closed disc. -/
theorem IsOrientableManifold.nonempty_homeomorph_closedBall_of_eulerChar_pos {S : Type}
    [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S] (h : IsOrientableManifold 2 S)
    (hb : (manifoldBoundary 2 S).Nonempty) {χ : ℤ} (hχ : HasEulerChar S χ) (hpos : 0 < χ) :
    Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨y, hy⟩ := hb
  obtain ⟨g, b, hT, -, hfree⟩ := h.exists_isSurfaceOfType y
  obtain ⟨q⟩ := hT.boundaryComponents
  have hb0 : 0 < b := Fin.pos (q (ConnectedComponents.mk ⟨y, hy⟩))
  obtain rfl := hχ.unique (hT.hasEulerChar hb0)
  simp only [surfaceEulerChar] at hpos
  obtain ⟨d⟩ := hfree hb0
  have : IsEmpty (Fin (2 * g + b - 1)) := by
    rw [show 2 * g + b - 1 = 0 by omega]; infer_instance
  exact hT.nonempty_homeomorph_closedBall hb0 d.toEquiv.subsingleton

/-- A compact connected orientable surface whose boundary has a proper non-empty clopen part has
non-positive Euler characteristic, and when it is zero that part is preconnected. -/
theorem IsOrientableManifold.eulerChar_le_zero_of_isClopen {S : Type} [TopologicalSpace S]
    [CompactSpace S] [ConnectedSpace S] (h : IsOrientableManifold 2 S)
    {U : Set (manifoldBoundary 2 S)} (hU : IsClopen U) (hne : U.Nonempty) (hne' : Uᶜ.Nonempty)
    {χ : ℤ} (hχ : HasEulerChar S χ) : χ ≤ 0 ∧ (χ = 0 → IsPreconnected U) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨z, hz⟩ := hne'
  obtain ⟨g, b, hT, -, -⟩ := h.exists_isSurfaceOfType x.1
  obtain ⟨q⟩ := hT.boundaryComponents
  have hout : ∀ y ∈ U, q (ConnectedComponents.mk y) ≠ q (ConnectedComponents.mk z) :=
    fun y hy he => hz (hU.connectedComponent_subset hy
      ((ConnectedComponents.coe_eq_coe.1 (q.injective he)).symm ▸ mem_connectedComponent))
  have hb : 2 ≤ b := by
    have h1 := Fin.val_ne_of_ne (hout x hx)
    have := (q (ConnectedComponents.mk x)).isLt
    have := (q (ConnectedComponents.mk z)).isLt
    omega
  obtain rfl := hχ.unique (hT.hasEulerChar (by omega))
  refine ⟨by simp only [surfaceEulerChar]; omega, fun h0 => ?_⟩
  simp only [surfaceEulerChar] at h0
  have hcomp : U = connectedComponent x := by
    refine Subset.antisymm (fun y hy => ConnectedComponents.coe_eq_coe'.1 (q.injective ?_))
      (hU.connectedComponent_subset hx)
    have h1 := Fin.val_ne_of_ne (hout x hx)
    have h2 := Fin.val_ne_of_ne (hout y hy)
    have := (q (ConnectedComponents.mk x)).isLt
    have := (q (ConnectedComponents.mk y)).isLt
    have := (q (ConnectedComponents.mk z)).isLt
    exact Fin.ext (by omega)
  exact hcomp ▸ isPreconnected_connectedComponent

end Canon

end
