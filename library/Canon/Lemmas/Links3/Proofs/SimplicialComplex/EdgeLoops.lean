import Canon.Lemmas.Links3.SimplicialComplex.CocycleTransport
import Canon.Lemmas.NormalSurfaces.EdgeGroup.Basic
import Canon.Published3.SimplicialComplex.EdgeLoops

/-!
# The edge group and the fundamental group

The proofs send the generators of the edge group of a finite simplicial complex to loops in its
standard realisation, made by chosen paths to the vertices and run backwards.  The official
homomorphism sends an edge to the loop made by the paths in a maximal tree.  The two loops of an
edge differ by the loops that run to its ends in the tree and back along the chosen paths.

## Main results

* `Published3.Links.EdgeLoops.homeomorph`: the standard realisation as the polyhedron of a complex
  in a vector space.
* `Published3.Links.EdgeLoops.toFundamentalGroup_eq`: the two homomorphisms on an edge.
-/

open Set FundamentalGroup NormalSurfaces SpineModels Published2.SimplicialPath
open Published3.SimplicialComplex (edgeLoop linePath mem_vertices_of_mem segment_subset_of_mem
  toFundamentalGroup treePath)

noncomputable section

namespace Published3.Links.EdgeLoops

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (K : AbstractSimplicialComplex ι)

/-- The complex with the basis vectors for its vertices. -/
abbrev onBasis : Geometry.SimplicialComplex ℝ (ι → ℝ) :=
  realise K.toPreAbstractSimplicialComplex

/-- The polyhedron of the complex on the basis vectors, as a space, is the standard realisation. -/
def homeomorph : (onBasis K).space ≃ₜ K.stdRealization :=
  .setCongr (Published3.SimplicialComplex.space_realise K)

omit [DecidableEq ι] in
/-- The loop of an edge in the proofs is the inverse of the one that runs along the edge. -/
theorem mk_basePath_trans (x₀ : K.stdRealization) {i j : ι} (hi : Joined x₀ (K.vertex i))
    (hj : Joined x₀ (K.vertex j)) (hseg) :
    Concat.mk ((EdgeGroup.basePath K x₀ (K.vertex i) hi).trans
        ((K.linePath (K.vertex i) (K.vertex j) hseg).trans
          (EdgeGroup.basePath K x₀ (K.vertex j) hj).symm)) =
      .op ((EdgeGroup.baseTransport K x₀).toFun (K.linePath (K.vertex i) (K.vertex j) hseg))⁻¹ := by
  refine congrArg MulOpposite.op ?_
  simp only [EdgeGroup.baseTransport, dif_pos hi, FundamentalGroup.inv_def]
  change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk _)
  rw [← Path.Homotopic.Quotient.mk_symm]
  simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]

/-- A loop that is moved to another base point, split at two points of it. -/
theorem mk_trans_eq {X : Type*} [TopologicalSpace X] {v x₀ y z y' z' : X} (a : Path v x₀)
    (p : Path v y) (l : Path y z) (q : Path v z) (hy : y = y') (hz : z = z') (b : Path x₀ y')
    (c : Path x₀ z') (l' : Path y' z') (hl : l = l'.cast hy hz) :
    Concat.mk (a.symm.trans ((p.trans (l.trans q.symm)).trans a)) =
      .mk (((a.symm.trans p).cast rfl hy.symm).trans b.symm) * .mk (b.trans (l'.trans c.symm)) *
        (.mk (((a.symm.trans q).cast rfl hz.symm).trans c.symm))⁻¹ := by
  subst hy hz
  obtain rfl : l = l' := hl
  rw [Concat.inv_mk, Concat.mk_mul_mk, Concat.mk_mul_mk]
  refine congrArg MulOpposite.op ?_
  change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk
    ((((a.symm.trans p).trans _).trans _).trans ((a.symm.trans q).trans _).symm)
  have h {x y z : X} (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
      p.symm.trans (p.trans q) = q := by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc, h]

/-- The vertex of the complex on the basis vectors for a label. -/
def vertex (i : ι) : (onBasis K).vertices :=
  ⟨corner i, mem_faces_realise_iff.2 ⟨{i}, K.singleton_mem i, Finset.image_singleton _ _⟩⟩

/-- The vertex of a label in the standard realisation. -/
theorem homeomorph_vertex (i : ι) :
    homeomorph K (inclusion (onBasis K).vertices_subset_space (vertex K i)) = K.vertex i :=
  Subtype.ext (K.coe_vertex i).symm

variable {K} {T : SimpleGraph (ι → ℝ)}
  (hT : ∀ v w : (onBasis K).vertices, T.Adj v w → ∃ s ∈ (onBasis K).faces, v.1 ∈ s ∧ w.1 ∈ s)
  (hT' : (T.induce (onBasis K).vertices).IsTree) (v₀ : (onBasis K).vertices)
  {x₀ : K.stdRealization}
  (a : Path (homeomorph K (inclusion (onBasis K).vertices_subset_space v₀)) x₀)

/-- The path from the base point to a vertex in the tree, after a path to the base vertex. -/
def joinPath (i : ι) : Path x₀ (K.vertex i) :=
  (a.symm.trans ((treePath hT hT' v₀ (vertex K i)).map (homeomorph K).continuous)).cast rfl
    (homeomorph_vertex K i).symm

/-- The loop that runs to a vertex in the tree and back along the path chosen in the proofs. -/
def joinLoop (i : ι) : Concat K.stdRealization x₀ :=
  .mk ((joinPath hT hT' v₀ a i).trans
    (EdgeGroup.basePath K x₀ (K.vertex i) ⟨joinPath hT hT' v₀ a i⟩).symm)

/-- **The edge group and the fundamental group.** The official class of an edge, moved to the base
point of the proofs along a path `a`, is the inverse of its class in the proofs, between the loops
that run to the two ends of the edge in the tree and back along the chosen paths. -/
theorem toFundamentalGroup_eq {i j : ι}
    (h : ∃ s ∈ (onBasis K).faces, corner i ∈ s ∧ corner j ∈ s) :
    Concat.basepointChange a (Concat.map (homeomorph K : C((onBasis K).space, K.stdRealization)) rfl
        (toFundamentalGroup hT hT' v₀ (.of ⟨corner i, corner j, h⟩))) =
      joinLoop hT hT' v₀ a i * .op (EdgeGroup.toFundamentalGroup K x₀ (.of (i, j)))⁻¹ *
        (joinLoop hT hT' v₀ a j)⁻¹ := by
  obtain ⟨t, ht, hv, hw⟩ := id h
  obtain ⟨s, hs, rfl⟩ := mem_faces_realise_iff.1 ht
  have hseg := K.lineMap_vertex_vertex_mem_realization hs (corner_injective.mem_finset_image.1 hv)
    (corner_injective.mem_finset_image.1 hw)
  have h1 : toFundamentalGroup hT hT' v₀ (.of ⟨corner i, corner j, h⟩) =
      edgeLoop (treePath hT hT' v₀) ⟨corner i, corner j, h⟩ := PresentedGroup.toGroup.of _
  have h2 : EdgeGroup.toFundamentalGroup K x₀ (.of (i, j)) = EdgeGroup.edgeLoop K x₀ (i, j) :=
    PresentedGroup.toGroup.of _
  rw [h1, h2, EdgeGroup.edgeLoop, dif_pos hseg, ← mk_basePath_trans K x₀
    ⟨joinPath hT hT' v₀ a i⟩ ⟨joinPath hT hT' v₀ a j⟩]
  refine Eq.trans ?_ (mk_trans_eq a
    ((treePath hT hT' v₀ (vertex K i)).map (homeomorph K).continuous)
    ((linePath (x := inclusion (onBasis K).vertices_subset_space (vertex K i))
      (y := inclusion (onBasis K).vertices_subset_space (vertex K j))
      (segment_subset_of_mem h)).map (homeomorph K).continuous)
    ((treePath hT hT' v₀ (vertex K j)).map (homeomorph K).continuous) (homeomorph_vertex K i)
    (homeomorph_vertex K j) _ _ _ ?_)
  · rw [Path.map_symm, ← Path.map_trans, ← Path.map_trans]
    have h3 := (FundamentalGroup.mapOfEq_apply (homeomorph K : C((onBasis K).space,
      K.stdRealization)) rfl (edgeLoop (treePath hT hT' v₀) ⟨corner i, corner j, h⟩).unop).trans
        (Path.Homotopic.Quotient.cast_rfl_rfl _)
    exact congrArg (Concat.basepointChange a ∘ MulOpposite.op) h3
  · refine Path.ext (funext fun t => Subtype.ext ?_)
    refine ((Path.segment_apply (corner i) (corner j) t).trans
      (AffineMap.lineMap_apply_module _ _ _)).trans ?_
    refine Eq.symm ((K.linePath_apply _ _ _ t).trans ?_)
    rw [K.coe_vertex, K.coe_vertex]
    rfl

end Published3.Links.EdgeLoops
