/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.Model
import Canon.Lemmas.StateSum.SimplicialInvariant
import Canon.Lemmas.StateSum.ModelBasis
import Canon.Lemmas.TensorNetwork.Trace

/-!
# The trace of the composite of the partition functions is the sum over states

On a complex with ordered simplices and labelled edges, let every ordered triangle carry
a finite-dimensional state space and every ordered tetrahedron a partition function of one of
two kinds, as in a state sum model, such that every triangle is an input of exactly one
tetrahedron and an output of exactly one.  The endomorphism of the tensor product of the state
spaces of all triangles whose matrix coefficients between pure tensors are the products of the
matrix coefficients of the partition functions has, as its trace, the sum over all states of
the product over the tetrahedra of matrix coefficients in bases:
`StateSum.trace_formEnd_prodWeight_coeffForm`.  For the partition functions of a state sum model
on an oriented singular manifold the trace is the simplicial invariant of the model:
`StateSum.trace_formEnd_prodWeight_eq_simplicialInvariant`.
-/

open scoped TensorProduct

namespace StateSum

open PreAbstractSimplicialComplex TensorNetwork

variable {k : Type*} [Field k] {I : Type*} {H : I → I → I → Type*}
  [∀ a b c, AddCommGroup (H a b c)] [∀ a b c, Module k (H a b c)]
  [∀ a b c, Module.Finite k (H a b c)]
  {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]

/-- **The trace is the sum over states.**  Let `sgn` divide the ordered tetrahedra of a complex
into two kinds, those of the first kind carrying the linear map `pos` of their labels from the
state spaces of the faces `∂₁`, `∂₃` to those of `∂₀`, `∂₂`, and the others the map `neg` in the
opposite direction, such that every triangle is an input of exactly one tetrahedron and an
output of exactly one.  Then the trace of the endomorphism of the tensor product of all state
spaces whose matrix coefficients are the products of those of the tetrahedra is the sum over
all states, in any family `b` of bases, of the product of the matrix coefficients of the
tetrahedra. -/
theorem trace_formEnd_prodWeight_coeffForm [Fintype K.OrdTriangle] [DecidableEq K.OrdTriangle]
    [Fintype K.OrdTetrahedron] [DecidableEq K.OrdTetrahedron]
    (sgn : K.OrdTetrahedron → Prop) [DecidablePred sgn]
    (pos : ∀ a b c d e f : I, H d f b ⊗[k] H c b a →ₗ[k] H d e c ⊗[k] H e f a)
    (neg : ∀ a b c d e f : I, H d e c ⊗[k] H e f a →ₗ[k] H d f b ⊗[k] H c b a)
    (ℓ : K.OrdEdge → I)
    (hv : ∀ t, ∃! σ, IsVectorSlot sgn OrdTetrahedron.face0 OrdTetrahedron.face1
      OrdTetrahedron.face2 OrdTetrahedron.face3 σ t)
    (hc : ∀ t, ∃! σ, IsCovectorSlot sgn OrdTetrahedron.face0 OrdTetrahedron.face1
      OrdTetrahedron.face2 OrdTetrahedron.face3 σ t)
    {ι : I → I → I → Type*} (b : ∀ x y z : I, Module.Basis (ι x y z) k (H x y z)) :
    LinearMap.trace k (⨂[k] t : K.OrdTriangle, H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
        (formEnd (prodWeight (k := k)
          (X := fun t : K.OrdTriangle => H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
          (Y := fun t : K.OrdTriangle => Module.Dual k (H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)))
          sgn OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3
          (fun σ => coeffForm (pos (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
            (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)))
          (fun σ => coeffForm (neg (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
            (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)))
          (fun σ => ⟨σ.face0_ne_face2, σ.face1_ne_face3⟩) hv hc)) =
      ∑ᶠ s : ∀ t : K.OrdTriangle, ι (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2),
        ∏ᶠ σ : K.OrdTetrahedron,
          (if sgn σ then
            ((b _ _ _).tensorProduct (b _ _ _)).repr
              (pos (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
                (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)
                (b _ _ _ (s σ.face1) ⊗ₜ[k] b _ _ _ (s σ.face3))) (s σ.face0, s σ.face2)
          else
            ((b _ _ _).tensorProduct (b _ _ _)).repr
              (neg (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
                (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)
                (b _ _ _ (s σ.face0) ⊗ₜ[k] b _ _ _ (s σ.face2))) (s σ.face1, s σ.face3)) := by
  have hι : ∀ x y z, Finite (ι x y z) := fun x y z => Module.Finite.finite_basis (b x y z)
  let _ : ∀ t : K.OrdTriangle, Fintype (ι (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) :=
    fun t => Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  simp only [finprod_eq_prod_of_fintype]
  rw [trace_formEnd (fun t : K.OrdTriangle => b (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))]
  refine Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun σ _ => ?_
  unfold weight
  by_cases h : sgn σ
  · rw [if_pos h, if_pos h]
    exact coeffForm_coord _ _ _ _ _ _ _
  · rw [if_neg h, if_neg h]
    exact coeffForm_coord _ _ _ _ _ _ _

open Classical in
/-- **The trace is the simplicial invariant.**  On an oriented singular manifold with labelled
edges, the trace of the endomorphism of the tensor product of the state spaces of all triangles
whose matrix coefficients are the products of those of the partition functions of a state sum
model is the simplicial invariant of the model. -/
theorem trace_formEnd_prodWeight_eq_simplicialInvariant {k : Type*} [Field k] {I : Type*}
    (M : Model k I) {P : Set (Fin 4 → V)} (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (ℓ : K.OrdEdge → I) [Fintype K.OrdTriangle] [Fintype K.OrdTetrahedron] :
    LinearMap.trace k (⨂[k] t : K.OrdTriangle, M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
        (formEnd (prodWeight (k := k)
          (X := fun t : K.OrdTriangle => M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
          (Y := fun t : K.OrdTriangle =>
            Module.Dual k (M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)))
          (fun σ : K.OrdTetrahedron => σ.toFun ∈ P)
          OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3
          (fun σ => coeffForm (M.pos (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
            (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)))
          (fun σ => coeffForm (M.neg (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
            (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)))
          (fun σ => ⟨σ.face0_ne_face2, σ.face1_ne_face3⟩)
          (existsUnique_vectorSlot hK hP) (existsUnique_covectorSlot hK hP))) =
      simplicialInvariant M K P ℓ := by
  rw [simplicialInvariant_eq_ite, if_pos ⟨hK, hP⟩]
  exact trace_formEnd_prodWeight_coeffForm _ M.pos M.neg ℓ _ _
    (fun x y z => Module.finBasis k (M.H x y z))

end StateSum
