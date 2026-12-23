/-
A circle fibre in an oriented 3-manifold diffeomorphic to the product of a circle and a sphere,
with its traces in the cyclotomic fields.
-/
import Canon.Lemmas.WRT.FibreGraphTrace
import Canon.Lemmas.WRT.CyclotomicField
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Manifold.Orientation.Sphere
import Canon.Surface.Torus

/-!
# A model of `S¹ × S²` with a circle fibre

There is an oriented 3-manifold charted over `ℝ³` with a diffeomorphism onto `S¹ × S²`: the
product itself, charted over the half-space and then over `ℝ³`.  Read as `S² × S¹` by exchanging
the coordinates, it contains a banded knot of the trivial element of the fundamental group of
the sphere whose traces in the fields `K_p = ℚ[A]/(φ_{2p}(A))`, at the class of the variable,
are `1` for the trivial colour and `0` for the usual colour.

## Main results

* `WRT.exists_circle_prod_sphere_tube_isGraphOf_isColouredLinkTrace`: the manifold, the banded
  knot and its traces.
-/

open scoped Manifold ContDiff
open Metric Polynomial

namespace WRT

/-- There are an oriented 3-manifold `(M, o)` charted over `ℝ³`, a diffeomorphism `φ` of `M`
onto `S¹ × S²` and a banded knot of `M` which, for the identification with `S² × S¹` that
exchanges the coordinates, is a banded knot of the trivial element of the fundamental group of
the sphere at every base point, and whose trace over `K_p = ℚ[A]/(φ_{2p}(A))`, `p = 2r`, at the
unit `A` whose value is the class of the variable, is `1` for the colour `1`, if `r ≥ 2`, and
`0` for the colour `2`, if `r ≥ 3`. -/
theorem exists_circle_prod_sphere_tube_isGraphOf_isColouredLinkTrace :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (K : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K),
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, TK.IsGraphOf (𝓡 2) (Prod.swap ∘ φ)
        (1 : FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x)) ∧
        ∀ (r : ℕ) (A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ),
          (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
          (2 ≤ r → IsColouredLinkTrace A r o TK (fun _ => 1) 1) ∧
            (3 ≤ r → IsColouredLinkTrace A r o TK (fun _ => 2) 0) := by
  let c : Fin 1 ⊕ Fin 2 ≃ Fin 3 := (Equiv.sumComm (Fin 1) (Fin 2)).trans finSumFinEquiv
  have hc : c (Sum.inr 0) = 0 := rfl
  let P : Type := Manifold.EuclideanProdOverHalfSpace c hc
    (Circle × Manifold.OverHalfSpace 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  let o : Manifold.Orientation (𝓡 3) (Manifold.OverEuclidean 3 P) :=
    Manifold.OverEuclidean.orientation 3
      (Manifold.EuclideanProdOverHalfSpace.orientation c hc
        (Surface.circleOrientation.prod
          (Manifold.OverHalfSpace.orientation 2 (Manifold.sphereOrientation 2))))
  let φ : Manifold.OverEuclidean 3 P ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯
      Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (((Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡 1) Circle ∞)
      (Manifold.OverHalfSpace.diffeomorph 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)).trans
      (Manifold.EuclideanProdOverHalfSpace.diffeomorph c hc
        (Circle × Manifold.OverHalfSpace 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∞)).trans
      (Manifold.OverEuclidean.diffeomorph 3 P ∞)).symm
  obtain ⟨K, TK, hK, h⟩ := exists_tube_isGraphOf_fibre_isColouredLinkTrace o φ
  refine ⟨Manifold.OverEuclidean 3 P, inferInstance, inferInstance, inferInstance, o, φ, K, TK,
    hK, fun r A hA => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · have : Fact (Irreducible (cyclotomic (2 * (2 * r)) ℚ)) :=
      ⟨cyclotomic.irreducible_rat (by omega)⟩
    exact (h _ A r (isPrimitiveRoot_of_eq_root (by omega) A hA)).1 hr
  · have : Fact (Irreducible (cyclotomic (2 * (2 * r)) ℚ)) :=
      ⟨cyclotomic.irreducible_rat (by omega)⟩
    exact (h _ A r (isPrimitiveRoot_of_eq_root (by omega) A hA)).2 hr

end WRT
