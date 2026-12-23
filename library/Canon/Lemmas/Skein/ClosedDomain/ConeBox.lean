/-
Normal curves with edge numbers in the cone of a pants pattern and the same key have the same
class in the skein algebra of the closed surface.
-/
import Canon.Lemmas.Skein.ClosedDomain.ConeClass
import Canon.Lemmas.Skein.ClosedDomain.ConeInstance

/-!
# The key of the cone of a pants pattern determines the class

Let the closed surface `S` be triangulated by the closed triangles of a pants pattern `Q`, and
let `lam` be the smooth ideal triangulation of the complement of the vertices by the same
triangles.  The edge numbers of the cone (`Surface.PantsPattern.coneVectors`) are the sums of
corner numbers which vanish at the corner of every hole triangle at the start of its loop, and
their key (`Surface.PantsPattern.coneKey`) consists of the numbers of points on the pants curves
and of the sums of the twists at the curves.

## Main results

* `Skein.curveClass_image_val_eq_of_coneKey`: two subsets in normal position with edge numbers
  in the cone and the same key have the same class in the skein algebra of `S`.  This is the
  hypothesis `hbox` of `Skein.SkeinAlgebra.nonempty_leadingLift_of_pantsPattern`, for every ring
  and parameter.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace Sum

namespace Skein

open Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] {P Γ : Type*}

/-- **The key determines the class.**  Let `T` be a triangulation of the oriented surface `S`
without boundary by closed triangles with the side labelling of a pants pattern `Q`, and `lam`
its restriction to the complement `U` of the vertices, a smooth ideal triangulation.  Two
subsets of `U` in normal position whose edge numbers lie in the cone of `Q` and have the same
key have the same class in the skein algebra of `S`. -/
theorem curveClass_image_val_eq_of_coneKey (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*)
    [CommRing R] (A : Rˣ) {V : Set S}
    {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    {U : Opens S} {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (hST : IsSmoothClosedTriangulation o T lam) {Q : PantsPattern P Γ} (hQ : T.side = Q.side)
    {C C' : Set U} {k k' : Γ ⊕ P × Fin 3 × Bool → ℤ} (hC : lam.IsNormalCurve C k)
    (hk : k ∈ Q.coneVectors) (hC' : lam.IsNormalCurve C' k') (hk' : k' ∈ Q.coneVectors)
    (hkey : Q.coneKey k = Q.coneKey k') :
    curveClass o R A (Subtype.val '' C : Set S) = curveClass o R A (Subtype.val '' C') := by
  have hside : lam.side = Q.side := hST.side_eq.trans hQ
  obtain ⟨x, hx, hcone⟩ := hk
  obtain ⟨x', hx', hcone'⟩ := hk'
  refine curveClass_image_val_eq_of_cone o R A hST hQ hC hC' (x := x) (x' := x')
    (by rw [hside]; exact hx) (by rw [hside]; exact hx') hcone hcone'
    (fun c => congrFun hkey (inl c)) fun p p' j j' hp hp' hc => ?_
  have h := congrFun hkey (inr ((p, j), (p', j')))
  simp only [PantsPattern.coneKey] at h
  rw [if_pos ⟨hp, hp', hc⟩, if_pos ⟨hp, hp', hc⟩, Q.cornerTwice_eq hx, Q.cornerTwice_eq hx,
    Q.cornerTwice_eq hx', Q.cornerTwice_eq hx'] at h
  omega

end Skein
