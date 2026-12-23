/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.Model
import Canon.Lemmas.StateSum.SimplicialInvariant
import Canon.Lemmas.StateSum.ModelBasis

/-!
# The state sum model of rank one on the boundary of the 4-simplex

In the state sum model of rank one every state space is the ground field and the partition
functions of a labelled tetrahedron are two scalars `p` and `n` of its six labels.  On the
boundary of the 4-simplex its simplicial invariant is the product of the five scalars of the
tetrahedra, `p` for the positively ordered and `n` for the others.

* `StateSum.rankOneModel p n`: the model.
* `StateSum.simplicialInvariant_rankOneModel_sphere`: its simplicial invariant on the boundary
  of the 4-simplex with the standard orientation.
* `StateSum.simplicialInvariant_rankOneModel_sphere_opposite`: the same with the opposite
  orientation, where `p` and `n` exchange their roles.
-/

open scoped TensorProduct

namespace StateSum

open PreAbstractSimplicialComplex

universe u v

/-- The state sum model of rank one with labels `I`: every state space is the ground field, and
the partition functions of the tetrahedron with labels `a, b, c, d, e, f` are the multiplications
by `p a b c d e f` (positive orientation) and by `n a b c d e f` (negative orientation). -/
noncomputable def rankOneModel {k : Type u} [Field k] {I : Type v}
    (p n : I → I → I → I → I → I → k) : Model.{u, v, u} k I where
  H _ _ _ := k
  addCommGroup _ _ _ := inferInstance
  module _ _ _ := inferInstance
  finite _ _ _ := inferInstance
  pos a b c d e f := p a b c d e f • LinearMap.id
  neg a b c d e f := n a b c d e f • LinearMap.id

variable {k : Type u} [Field k] {I : Type v}

/-- The simplicial invariant of the model of rank one on the boundary of the 4-simplex, with the
label `g x y` on the edge `x < y`: the product over the five tetrahedra of the scalar of their
labels, which is `p` for the tetrahedra `(1234)`, `(0134)`, `(0123)` opposite to an even vertex
and `n` for `(0234)`, `(0124)`. -/
theorem simplicialInvariant_rankOneModel_sphere (p n : I → I → I → I → I → I → k)
    (g : Fin 5 → Fin 5 → I) :
    simplicialInvariant (rankOneModel p n) (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4)
        (fun e => g e.1.1 e.1.2) =
      p (g 1 2) (g 1 3) (g 2 3) (g 3 4) (g 2 4) (g 1 4) *
        n (g 0 2) (g 0 3) (g 2 3) (g 3 4) (g 2 4) (g 0 4) *
        p (g 0 1) (g 0 3) (g 1 3) (g 3 4) (g 1 4) (g 0 4) *
        n (g 0 1) (g 0 2) (g 1 2) (g 2 4) (g 1 4) (g 0 4) *
        p (g 0 1) (g 0 2) (g 1 2) (g 2 3) (g 1 3) (g 0 3) := by
  have hu : ∀ x y z : I, Unique (Fin (Module.finrank k ((rankOneModel p n).H x y z))) :=
    fun _ _ _ => (finCongr (Module.finrank_self k)).unique
  rw [simplicialInvariant_eq_ite, if_pos ⟨isSingularManifold_skeleton (by simp), isOrientation_skeleton⟩]
  unfold Model.contraction
  rw [finsum_unique, finprod_ordTetrahedron_sphere]
  have h0 : (sphereTetrahedron 0).toFun ∈ simplexBoundaryOrientation 4 :=
    (toFun_sphereTetrahedron_mem_iff 0).2 (by decide)
  have h1 : (sphereTetrahedron 1).toFun ∉ simplexBoundaryOrientation 4 :=
    fun h => absurd ((toFun_sphereTetrahedron_mem_iff 1).1 h) (by decide)
  have h2 : (sphereTetrahedron 2).toFun ∈ simplexBoundaryOrientation 4 :=
    (toFun_sphereTetrahedron_mem_iff 2).2 (by decide)
  have h3 : (sphereTetrahedron 3).toFun ∉ simplexBoundaryOrientation 4 :=
    fun h => absurd ((toFun_sphereTetrahedron_mem_iff 3).1 h) (by decide)
  have h4 : (sphereTetrahedron 4).toFun ∈ simplexBoundaryOrientation 4 :=
    (toFun_sphereTetrahedron_mem_iff 4).2 (by decide)
  unfold Model.tetrahedronWeight
  rw [if_pos h0, if_neg h1, if_pos h2, if_neg h3, if_pos h4]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
        · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
      · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
    · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
  · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _

/-- The opposite of the standard orientation of the boundary of the 4-simplex consists of the
injective orderings that are not positive. -/
theorem opposite_simplexBoundaryOrientation :
    {v : Fin 4 → Fin 5 | Function.Injective v ∧
      Finset.univ.image v ∈ (skeleton (Fin 5) 3).faces ∧ v ∉ simplexBoundaryOrientation 4} =
      {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} := by
  ext v
  exact ⟨fun hv => ⟨hv.1, hv.2.2⟩, fun hv => ⟨hv.1,
    ⟨Finset.image_nonempty.mpr Finset.univ_nonempty,
      (card_image_of_injective_ordering hv.1).le⟩, hv.2⟩⟩

/-- With the opposite orientation of the boundary of the 4-simplex the two partition functions
of the model of rank one exchange their roles: the tetrahedra opposite to an even vertex
contribute `n` and the others `p`, at the same labels. -/
theorem simplicialInvariant_rankOneModel_sphere_opposite (p n : I → I → I → I → I → I → k)
    (g : Fin 5 → Fin 5 → I) :
    simplicialInvariant (rankOneModel p n) (skeleton (Fin 5) 3)
        {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} (fun e => g e.1.1 e.1.2) =
      n (g 1 2) (g 1 3) (g 2 3) (g 3 4) (g 2 4) (g 1 4) *
        p (g 0 2) (g 0 3) (g 2 3) (g 3 4) (g 2 4) (g 0 4) *
        n (g 0 1) (g 0 3) (g 1 3) (g 3 4) (g 1 4) (g 0 4) *
        p (g 0 1) (g 0 2) (g 1 2) (g 2 4) (g 1 4) (g 0 4) *
        n (g 0 1) (g 0 2) (g 1 2) (g 2 3) (g 1 3) (g 0 3) := by
  have hu : ∀ x y z : I, Unique (Fin (Module.finrank k ((rankOneModel p n).H x y z))) :=
    fun _ _ _ => (finCongr (Module.finrank_self k)).unique
  have hO : (skeleton (Fin 5) 3).IsOrientation
      {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} := by
    have h := isOrientation_skeleton.opposite
    rwa [opposite_simplexBoundaryOrientation] at h
  rw [simplicialInvariant_eq_ite, if_pos ⟨isSingularManifold_skeleton (by simp), hO⟩]
  unfold Model.contraction
  rw [finsum_unique, finprod_ordTetrahedron_sphere]
  have h0 : (sphereTetrahedron 0).toFun ∉
      {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} :=
    fun h => h.2 ((toFun_sphereTetrahedron_mem_iff 0).2 (by decide))
  have h1 : (sphereTetrahedron 1).toFun ∈
      {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} :=
    ⟨OrdTetrahedron.toFun_injective _,
      fun h => absurd ((toFun_sphereTetrahedron_mem_iff 1).1 h) (by decide)⟩
  have h2 : (sphereTetrahedron 2).toFun ∉
      {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} :=
    fun h => h.2 ((toFun_sphereTetrahedron_mem_iff 2).2 (by decide))
  have h3 : (sphereTetrahedron 3).toFun ∈
      {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} :=
    ⟨OrdTetrahedron.toFun_injective _,
      fun h => absurd ((toFun_sphereTetrahedron_mem_iff 3).1 h) (by decide)⟩
  have h4 : (sphereTetrahedron 4).toFun ∉
      {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} :=
    fun h => h.2 ((toFun_sphereTetrahedron_mem_iff 4).2 (by decide))
  unfold Model.tetrahedronWeight
  rw [if_neg h0, if_pos h1, if_neg h2, if_pos h3, if_neg h4]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
        · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
      · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
    · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
  · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _

/-- The same value for the opposite orientation in the form of
`PreAbstractSimplicialComplex.IsOrientation.opposite`. -/
theorem simplicialInvariant_rankOneModel_sphere_opposite' (p n : I → I → I → I → I → I → k)
    (g : Fin 5 → Fin 5 → I) :
    simplicialInvariant (rankOneModel p n) (skeleton (Fin 5) 3)
        {v : Fin 4 → Fin 5 | Function.Injective v ∧
          Finset.univ.image v ∈ (skeleton (Fin 5) 3).faces ∧ v ∉ simplexBoundaryOrientation 4}
        (fun e => g e.1.1 e.1.2) =
      n (g 1 2) (g 1 3) (g 2 3) (g 3 4) (g 2 4) (g 1 4) *
        p (g 0 2) (g 0 3) (g 2 3) (g 3 4) (g 2 4) (g 0 4) *
        n (g 0 1) (g 0 3) (g 1 3) (g 3 4) (g 1 4) (g 0 4) *
        p (g 0 1) (g 0 2) (g 1 2) (g 2 4) (g 1 4) (g 0 4) *
        n (g 0 1) (g 0 2) (g 1 2) (g 2 3) (g 1 3) (g 0 3) := by
  rw [opposite_simplexBoundaryOrientation]
  exact simplicialInvariant_rankOneModel_sphere_opposite p n g

end StateSum
