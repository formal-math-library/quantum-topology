/-
The boundary of the standard simplex as the image of the cycle of its triangulated boundary
sphere, and the triangulation of an empty space.
-/
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.Triangulation.OrientationCycle
import Canon.Lemmas.Triangulation.Realization
import Canon.Lemmas.Triangulation.SimplexBoundaryOrientation
import Canon.StateSum.ManifoldInvariant

/-!
# The boundary of the standard simplex as a singular chain

The identity map of the standard `(n + 1)`-simplex is a singular simplex of the ball.  Its
boundary is the image, under the inclusion of the boundary sphere, of the cycle of the oriented
triangulation of the sphere by the boundary of the simplex.  So this chain of the ball lies
between the empty space and the sphere.

## Main definitions and results

* `TriangulationB.simplexBoundaryB.inclusion n`: the inclusion of the boundary of the simplex with
  the vertices `0, …, n + 1` into the standard simplex.
* `TriangulationB.simplexBoundaryB.singularChainBoundary_single_id`: the boundary of the identity
  simplex is the image of the cycle of `TriangulationB.simplexBoundaryB.orientation n`.
* `TriangulationB.ofIsEmpty`, `TriangulationB.Orientation.ofIsEmpty`: the triangulation of an
  empty space and its orientation; `TriangulationB.Orientation.singularChain_eq_zero`: over an
  empty space the chain of an oriented triangulation is zero.
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicTopology

namespace TriangulationB

section Empty

variable {Y : Type u} [TopologicalSpace Y] [IsEmpty Y]

/-- A triangulation of an empty space has no vertices. -/
theorem isEmpty_fin_numVertices (T : TriangulationB Y) : IsEmpty (Fin T.numVertices) :=
  ⟨fun v => isEmptyElim (T.toHomeomorph (T.complex.vertex v))⟩

/-- A triangulation of an empty space has no simplices. -/
theorem isEmpty_simplex_of_isEmpty (T : TriangulationB Y) (d : ℕ) : IsEmpty (T.Simplex d) :=
  ⟨fun s => by
    have h : s.1.Nonempty := Finset.card_pos.1 (by rw [s.2.2]; exact Nat.succ_pos d)
    obtain ⟨v, -⟩ := h
    exact T.isEmpty_fin_numVertices.false v⟩

/-- Over an empty space the chain of an oriented triangulation is zero. -/
theorem Orientation.singularChain_eq_zero {T : TriangulationB Y} {d : ℕ} (o : T.Orientation d) :
    o.singularChain = 0 := by
  have := T.isEmpty_simplex_of_isEmpty d
  rw [Orientation.singularChain]
  exact Finset.sum_of_isEmpty _

variable (Y)

/-- The triangulation of an empty space: no vertices and no simplices. -/
noncomputable def ofIsEmpty : TriangulationB Y where
  numVertices := 0
  faces := ∅
  nonempty_of_mem := fun s hs => absurd hs (Set.notMem_empty s)
  down_closed := fun s hs => absurd hs (Set.notMem_empty s)
  singleton_mem := fun v => v.elim0
  toHomeomorph := @Homeomorph.empty _ _ _ _ ⟨fun x => by
    obtain ⟨x, hx⟩ := x
    simp at hx⟩ _

/-- The orientation of the triangulation of an empty space: there are no simplices to sign. -/
noncomputable def Orientation.ofIsEmpty (d : ℕ) : (TriangulationB.ofIsEmpty Y).Orientation d where
  sign := fun s => absurd s.2.1 (Set.notMem_empty _)
  boundary_eq_zero := fun _ ht => absurd ht (Set.notMem_empty _)

end Empty

namespace simplexBoundaryB

variable (n : ℕ)

/-- The inclusion of the boundary of the simplex with the vertices `0, …, n + 1` into the
standard simplex. -/
noncomputable def inclusion :
    C((AbstractSimplicialComplex.simplexBoundaryB n).stdRealization,
      stdSimplex ℝ (Fin (n + 2))) where
  toFun x := ⟨x.1, (AbstractSimplicialComplex.simplexBoundaryB n).realization_subset_stdSimplex x.2⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

/-- The inclusion of the boundary of the simplex does not move the points. -/
theorem coe_inclusion (x : (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization) :
    (inclusion n x : Fin (n + 2) → ℝ) = x :=
  rfl

/-- The inclusion of the boundary of the simplex is injective. -/
theorem inclusion_injective : Function.Injective (inclusion n) := fun _ _ h =>
  Subtype.ext (congrArg (fun w : stdSimplex ℝ (Fin (n + 2)) => (w : Fin (n + 2) → ℝ)) h)

/-- The image in the standard simplex of the simplex of the boundary that omits the vertex `a`
is the `a`-th face of the identity simplex. -/
theorem map_inclusion_toSSet_facet (a : Fin (n + 2)) :
    (TopCat.toSSet.map (TopCat.ofHom (inclusion n))).app (op ⦋n⦌) (facet a).toSSet =
      (TopCat.toSSet.obj (TopCat.of (stdSimplex ℝ (Fin (n + 2))))).δ a
        (SingularSimplex.ofMap (ContinuousMap.id _)) := by
  refine SingularSimplex.ext_toMap fun t => ?_
  rw [SingularSimplex.toMap_map, SingularSimplex.toMap_δ, SingularSimplex.toMap_ofMap]
  have hv : ((facet a).vertex : Fin (n + 1) → Fin (n + 2)) = a.succAbove :=
    funext (facet_vertex a)
  have h : SingularSimplex.toMap (facet a).toSSet = (facet a).toSingular :=
    SingularSimplex.toMap_ofMap _
  rw [h]
  apply Subtype.ext
  change (stdSimplex.map (facet a).vertex t : Fin (n + 2) → ℝ) = stdSimplex.map a.succAbove t
  rw [hv]
  rfl

/-- **The boundary of the identity simplex** of the standard `(n + 1)`-simplex is the image,
under the inclusion of the boundary, of the cycle of the oriented triangulation of the boundary
in which the simplex omitting the vertex `a` has the sign `(-1) ^ a`. -/
theorem singularChainBoundary_single_id :
    singularChainBoundary (stdSimplex ℝ (Fin (n + 2))) (n + 1)
        (Finsupp.single (SingularSimplex.ofMap (ContinuousMap.id _)) 1) =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom (inclusion n))).app (op ⦋n⦌))
        (orientation n).singularChain := by
  rw [singularChainBoundary_single_succ, Orientation.singularChain, Finsupp.mapDomain_finsetSum]
  refine (Fintype.sum_equiv (facetEquiv n) _ _ fun a => ?_)
  rw [facetEquiv_apply, Finsupp.mapDomain_single, map_inclusion_toSSet_facet,
    orientation_sign_facet, Finsupp.smul_single, smul_eq_mul, mul_one,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

end simplexBoundaryB

end TriangulationB
