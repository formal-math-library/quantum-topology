/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.LabelModel
import Canon.Lemmas.SimplicialComplex.OrientedFaces

/-!
# Equivalent label models have equal state sums

For a labelling `ℓ` of the ordered edges of an oriented singular manifold `K`, the weights of the
tetrahedra of a label model `M` form a closed network on the ordered triangles of `K`: every
triangle gives a vector to exactly one tetrahedron and a covector to exactly one.  Hence the sum
over all states of the product of the weights can be computed in any dual pair of families at
every triangle (`StateSum.LabelModel.finsum_finprod_tetWeight_eq`); in the chosen dual pair of the
model it is the inner sum of `StateSum.combSum`.

The first application is `StateSum.LabelModel.combSum_eq_of_equivalence`: two equivalent label
models have the same state sum on every oriented singular manifold.  This covers the
independence of the state sum of a spherical category of the choice of the bases and of the
simple objects.

## Main definitions and results

* `StateSum.LabelModel.tetWeight`: the weight of an ordered tetrahedron of a labelled complex as
  a function of a vector and a covector at every ordered triangle.
* `StateSum.LabelModel.tetScalar_eq_tetWeight`: on the chosen dual pair it is the scalar weight.
* `StateSum.LabelModel.finsum_finprod_tetWeight_eq`: independence of the dual pairs.
* `StateSum.LabelModel.combSum_eq_of_equivalence`: equivalent label models have equal state sums.
-/

open PreAbstractSimplicialComplex TensorNetwork

universe u v w x

namespace StateSum

namespace LabelModel

variable {k : Type u} [Field k] {J : Type v} {I₀ : Type w} [Fintype I₀]
  (M : LabelModel.{u, v, w, x} k J I₀)
  {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
  {P : Set (Fin 4 → V)}

open Classical in
/-- The weight of an ordered tetrahedron `σ` of a complex whose ordered edges are labelled by
`ℓ`, as a function of a vector `x t` and a covector `y t` at every ordered triangle `t`: the
positive weight of the model on the vectors of the faces `∂₁ σ`, `∂₃ σ` and the covectors of
`∂₀ σ`, `∂₂ σ` if the ordering of `σ` belongs to `P`, and the negative weight on the vectors of
`∂₀ σ`, `∂₂ σ` and the covectors of `∂₁ σ`, `∂₃ σ` otherwise. -/
noncomputable def tetWeight (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → J) (σ : K.OrdTetrahedron)
    (x : ∀ t : K.OrdTriangle, M.X (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (y : ∀ t : K.OrdTriangle, M.Y (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) : k :=
  weight (X := fun t : K.OrdTriangle => M.X (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (Y := fun t : K.OrdTriangle => M.Y (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (fun σ : K.OrdTetrahedron => σ.toFun ∈ P)
    OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3
    (fun σ => M.Wp (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0) (ℓ σ.face0.edge0)
      (ℓ σ.face0.edge1) (ℓ σ.face1.edge1))
    (fun σ => M.Wn (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0) (ℓ σ.face0.edge0)
      (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)) σ x y

/-- The weight of a positively ordered tetrahedron. -/
theorem tetWeight_of_mem (ℓ : K.OrdEdge → J) {σ : K.OrdTetrahedron} (h : σ.toFun ∈ P)
    (x : ∀ t : K.OrdTriangle, M.X (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (y : ∀ t : K.OrdTriangle, M.Y (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) :
    M.tetWeight P ℓ σ x y =
      M.Wp (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0) (ℓ σ.face0.edge0)
        (ℓ σ.face0.edge1) (ℓ σ.face1.edge1) (x σ.face1) (x σ.face3) (y σ.face0) (y σ.face2) :=
  if_pos h

/-- The weight of a negatively ordered tetrahedron. -/
theorem tetWeight_of_not_mem (ℓ : K.OrdEdge → J) {σ : K.OrdTetrahedron} (h : σ.toFun ∉ P)
    (x : ∀ t : K.OrdTriangle, M.X (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (y : ∀ t : K.OrdTriangle, M.Y (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) :
    M.tetWeight P ℓ σ x y =
      M.Wn (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0) (ℓ σ.face0.edge0)
        (ℓ σ.face0.edge1) (ℓ σ.face1.edge1) (x σ.face0) (x σ.face2) (y σ.face1) (y σ.face3) :=
  if_neg h

/-- The scalar weight of a tetrahedron at a state is its weight on the vectors and covectors
that the state selects from the chosen dual pairs of the model. -/
theorem tetScalar_eq_tetWeight (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → J)
    (s : K.OrdTriangle → I₀) (σ : K.OrdTetrahedron) :
    tetScalar M.gp M.gn P ℓ s σ =
      M.tetWeight P ℓ σ (fun t => M.B (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) (s t))
        (fun t => M.B' (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) (s t)) := by
  by_cases h : σ.toFun ∈ P
  · rw [tetWeight_of_mem M ℓ h, tetScalar, if_pos h]
    rfl
  · rw [tetWeight_of_not_mem M ℓ h, tetScalar, if_neg h]
    rfl

/-- **Independence of the dual pairs.**  On an oriented singular manifold with labelled edges,
the sum over the states of the product of the weights of the tetrahedra, computed in any dual
pair of families of vectors and covectors at every ordered triangle, is the sum over the states
of the product of the scalar weights of the model. -/
theorem finsum_finprod_tetWeight_eq (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (ℓ : K.OrdEdge → J) {ι : K.OrdTriangle → Type*} [∀ t, Fintype (ι t)]
    (c : ∀ t : K.OrdTriangle, ι t → M.X (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (c' : ∀ t : K.OrdTriangle, ι t → M.Y (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (hc : ∀ t : K.OrdTriangle,
      IsDualPair (M.pairing (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) (c t) (c' t)) :
    ∑ᶠ m : ∀ t, ι t, ∏ᶠ σ : K.OrdTetrahedron,
        M.tetWeight P ℓ σ (fun t => c t (m t)) (fun t => c' t (m t)) =
      ∑ᶠ s : K.OrdTriangle → I₀, ∏ᶠ σ : K.OrdTetrahedron, tetScalar M.gp M.gn P ℓ s σ := by
  classical
  have : Finite K.OrdTriangle := finite_ordTriangle hK.1
  have : Finite K.OrdTetrahedron := finite_ordTetrahedron hK.1
  let : Fintype K.OrdTriangle := Fintype.ofFinite _
  let : Fintype K.OrdTetrahedron := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp only [finprod_eq_prod_of_fintype, tetScalar_eq_tetWeight]
  exact sum_prod_weight_eq (fun σ : K.OrdTetrahedron => σ.toFun ∈ P)
    OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3 _ _
    (fun σ => ⟨σ.face0_ne_face2, σ.face1_ne_face3⟩) (existsUnique_vectorSlot hK hP)
    (existsUnique_covectorSlot hK hP)
    (fun t => M.pairing (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) c c'
    (fun t => M.B (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (fun t => M.B' (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) hc
    (fun t => M.isDualPair (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))

/-- **Equivalent label models have equal state sums** on every oriented singular manifold. -/
theorem combSum_eq_of_equivalence {J' : Type*} {I₀' : Type*} [Fintype I₀']
    (M' : LabelModel.{u, _, _, x} k J' I₀') (E : M.Equivalence M')
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) :
    M'.combSum K P = M.combSum K P := by
  refine (finsum_eq_of_bijective (fun (ℓ : K.OrdEdge → J) (e : K.OrdEdge) => E.e (ℓ e))
    (Equiv.piCongrRight fun _ : K.OrdEdge => E.e).bijective fun ℓ => ?_).symm
  congr 1
  · rw [← M.finsum_finprod_tetWeight_eq hK hP ℓ
      (fun t i => E.Φ _ _ _ (M'.B (E.e (ℓ t.edge0)) (E.e (ℓ t.edge1)) (E.e (ℓ t.edge2)) i))
      (fun t i => E.Ψ _ _ _ (M'.B' (E.e (ℓ t.edge0)) (E.e (ℓ t.edge1)) (E.e (ℓ t.edge2)) i))
      (fun t => E.dual _ _ _ _ _ (M'.isDualPair _ _ _))]
    refine finsum_congr fun s => finprod_congr fun σ => ?_
    by_cases h : σ.toFun ∈ P
    · rw [tetWeight_of_mem M ℓ h, tetScalar, if_pos h]
      exact (E.wp _ _ _ _ _ _ _ _ _ _).symm
    · rw [tetWeight_of_not_mem M ℓ h, tetScalar, if_neg h]
      exact (E.wn _ _ _ _ _ _ _ _ _ _).symm
  · exact finprod_congr fun e => (E.d_eq (ℓ e)).symm

end LabelModel

end StateSum
