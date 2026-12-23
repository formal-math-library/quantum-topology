/-
The curves of the triangular cone of a pants pattern are smooth multicurves of the closed
surface.
-/
import Canon.Lemmas.Skein.ClosedDomain.ConeInstance
import Canon.Lemmas.Surface.IdealRealization.PantsMixedCone

/-!
# The triangular cone of a pants pattern consists of multicurves

Let `T` be a triangulation of an oriented surface `S` by a pants pattern `Q` and `lam` its
restriction to the complement `U` of the vertices, a smooth ideal triangulation.  A subset of
`U` in normal position whose edge numbers lie in the triangular cone of `Q`
(`Surface.PantsPattern.triangularConeVectors`) is a smooth multicurve of `S`: its corner numbers
lie in the mixed cone, they are positive on the loops and satisfy the triangle inequalities,
and such curves are essential
(`Surface.IdealTriangulation.IsNormalCurve.isSmoothMulticurve_image_val_of_mixedCone`).  This
is the hypothesis `htaut` of `Skein.SkeinAlgebra.nonempty_leadingLift_of_pantsPattern`.

## Main statements

* `Surface.IdealTriangulation.IsNormalCurve.isSmoothMulticurve_image_val_of_triangularCone`:
  a subset in normal position with edge numbers in the triangular cone is a smooth multicurve
  of the closed surface.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set Sum

namespace Surface

namespace IdealTriangulation

variable {P Γ : Type*} [DecidableEq Γ] [Finite Γ] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {U : Opens S}
  {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)} {Q : PantsPattern P Γ}
  {V : Set S}

/-- **The curves of the triangular cone are smooth multicurves of the closed surface.**  Let
`T` be a triangulation of the oriented surface `S` by a pants pattern `Q` and `lam` its
restriction to the complement `U` of the vertices, a smooth ideal triangulation.  A subset of
`U` in normal position whose edge numbers lie in the triangular cone of `Q` is a smooth
multicurve of `S`: none of its components bounds a disc of `S`. -/
theorem IsNormalCurve.isSmoothMulticurve_image_val_of_triangularCone
    {o : Manifold.Orientation (𝓡∂ 2) S}
    {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (hST : IsSmoothClosedTriangulation o T lam) (hQ : T.side = Q.side) {C : Set U}
    {k : Γ ⊕ P × Fin 3 × Bool → ℤ} (hC : lam.IsNormalCurve C k)
    (hk : k ∈ Q.triangularConeVectors) : IsSmoothMulticurve (Subtype.val '' C : Set S) := by
  obtain ⟨⟨x, hx, hcone⟩, hpos, htri⟩ := hk
  have hside : lam.side = Q.side := hST.side_eq.trans hQ
  have hn : ∀ p j, k (inl (Q.curve p j)) = (x (p, inr j) 2 : ℤ) := fun p j => by
    have h := hx (p, inr j) 1
    rw [hcone p j, Nat.cast_zero, zero_add] at h
    exact h
  refine hC.isSmoothMulticurve_image_val_of_mixedCone hST hQ (x := x)
    (fun g l => by rw [hside]; exact hx g l) hcone (fun p j => ?_) fun p j => ?_
  · have h := hpos (Q.curve p j)
    rw [hn] at h
    exact_mod_cast h
  · have h := htri p j
    rw [hn, hn, hn] at h
    exact_mod_cast h

end IdealTriangulation

end Surface
