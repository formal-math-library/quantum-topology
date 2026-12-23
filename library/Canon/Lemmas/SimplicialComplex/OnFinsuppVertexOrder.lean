/-
The vertices of the standard realisation of an abstract complex, ordered by their indices.
-/
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Order.Hom.Basic

/-!
# The order of the vertices of a standard realisation

Let `P` be an abstract simplicial complex on a type `ι`, and let `K` be its standard realisation
`Geometry.SimplicialComplex.onFinsupp` in `ι →₀ ℝ`.  The vertices of `K` are the basis vectors
`Finsupp.single i 1`, one for each index `i`.  When `ι` is totally ordered, so are the vertices
of `K`, by their indices.

* `Geometry.SimplicialComplex.onFinsuppVertexEquiv`: the indices correspond to the vertices.
* `Geometry.SimplicialComplex.onFinsuppVertexOrder`: the order of the vertices by their indices.
* `Geometry.SimplicialComplex.onFinsuppVertexOrderIso`: the correspondence, as an isomorphism of
  orders.

The file depends on Mathlib and on `Canon.Lemmas.SimplicialComplex.OnFinsupp` alone.
-/

universe u

namespace Geometry.SimplicialComplex

variable {ι : Type u} [DecidableEq ι] (P : AbstractSimplicialComplex ι)

/-- The vertex of the standard realisation of `P` with index `i`: the basis vector
`Finsupp.single i 1`. -/
noncomputable def onFinsuppVertex (i : ι) :
    (onFinsupp (𝕜 := ℝ) P.toPreAbstractSimplicialComplex).vertices :=
  ⟨Finsupp.single i 1, (single_mem_vertices_onFinsupp _ i).2 (P.singleton_mem i)⟩

/-- Every vertex of the standard realisation is the vertex of exactly one index. -/
theorem onFinsuppVertex_bijective : Function.Bijective (onFinsuppVertex P) :=
  ⟨fun _ _ h => single_one_injective (congrArg Subtype.val h), fun v => by
    obtain ⟨k, -, hk⟩ := exists_single_eq_of_mem_vertices_onFinsupp v.2
    exact ⟨k, Subtype.ext hk⟩⟩

/-- The indices correspond to the vertices of the standard realisation. -/
noncomputable def onFinsuppVertexEquiv :
    ι ≃ (onFinsupp (𝕜 := ℝ) P.toPreAbstractSimplicialComplex).vertices :=
  Equiv.ofBijective (onFinsuppVertex P) (onFinsuppVertex_bijective P)

/-- The vertices with indices in `s`, as points of `ι →₀ ℝ`, are the basis vectors indexed by
`s`. -/
theorem map_subtype_map_onFinsuppVertexEquiv (s : Finset ι) :
    (s.map (onFinsuppVertexEquiv P).toEmbedding).map (Function.Embedding.subtype _) =
      s.image fun i => Finsupp.single i (1 : ℝ) := by
  rw [Finset.map_map, Finset.map_eq_image]
  exact Finset.image_congr fun i _ => rfl

/-- The vertices with indices in `s` form a face of the standard realisation of a complex `Q`
exactly when `s` is a face of `Q`. -/
theorem map_subtype_map_onFinsuppVertexEquiv_mem_faces_iff (Q : PreAbstractSimplicialComplex ι)
    (s : Finset ι) :
    (s.map (onFinsuppVertexEquiv P).toEmbedding).map (Function.Embedding.subtype _) ∈
      (onFinsupp (𝕜 := ℝ) Q).faces ↔ s ∈ Q.faces := by
  rw [map_subtype_map_onFinsuppVertexEquiv]
  exact image_single_mem_faces_onFinsupp Q s

variable [LinearOrder ι]

/-- The order of the vertices of the standard realisation by their indices. -/
noncomputable abbrev onFinsuppVertexOrder :
    LinearOrder (onFinsupp (𝕜 := ℝ) P.toPreAbstractSimplicialComplex).vertices :=
  LinearOrder.lift' (onFinsuppVertexEquiv P).symm (onFinsuppVertexEquiv P).symm.injective

/-- The indices correspond to the vertices of the standard realisation, as ordered sets. -/
noncomputable def onFinsuppVertexOrderIso :
    @OrderIso ι (onFinsupp (𝕜 := ℝ) P.toPreAbstractSimplicialComplex).vertices _
      (onFinsuppVertexOrder P).toPartialOrder.toPreorder.toLE :=
  { onFinsuppVertexEquiv P with
    map_rel_iff' := fun {i j} => by
      change (onFinsuppVertexEquiv P).symm (onFinsuppVertexEquiv P i) ≤
        (onFinsuppVertexEquiv P).symm (onFinsuppVertexEquiv P j) ↔ i ≤ j
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] }

end Geometry.SimplicialComplex
