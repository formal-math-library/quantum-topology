/-
The combinatorial conditions on the gluing of an ideal triangulation.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.BipyramidLinks
import Canon.Lemmas.Topology.TetrahedralGluing.EndPair
import Canon.Lemmas.Topology.TetrahedralGluing.Joined
import Canon.Topology.ThreeManifold.CollapsedIdealTriangulation

/-!
# The gluing of an ideal triangulation

No edge of an ideal triangulation is reversed, as the projection is injective inside every edge of
every tetrahedron, and the gluing of an ideal triangulation of a connected manifold is in one
piece. A 2–3 move creates and removes no reversed edge.
-/

open scoped Manifold

namespace TetrahedralGluing

universe u

variable {σ : Type} (K : TetrahedralGluing σ)

/-- The weights of the point two thirds of the way from the first end to the second. -/
noncomputable def endWeights (x : Fin 4 × Fin 4) (c : Fin 4) : ℝ :=
  (if c = x.1 then 1 / 3 else 0) + if c = x.2 then 2 / 3 else 0

/-- The weights are those of a point of the simplex. -/
theorem endWeights_mem (x : Fin 4 × Fin 4) : endWeights x ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨fun c => ?_, ?_⟩
  · unfold endWeights
    split_ifs <;> norm_num
  · simp only [endWeights, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    norm_num

/-- The point of the glued space two thirds of the way along an end pair. -/
noncomputable def endPoint (x : σ × Fin 4 × Fin 4) : K.space :=
  Quot.mk _ ⟨x.1, endWeights x.2, endWeights_mem x.2⟩

/-- End pairs of one class have one point. -/
theorem endPoint_eq {x y : σ × Fin 4 × Fin 4} (h : K.endPair x = K.endPair y) :
    K.endPoint x = K.endPoint y := by
  refine congrArg (Quot.lift K.endPoint ?_) h
  rintro ⟨t, i, j⟩ _ ⟨a, hi, hj, rfl⟩
  refine Quot.sound ⟨a, ?_, rfl, fun c => ?_⟩
  · change endWeights (i, j) a = 0
    simp_all [endWeights]
  · change endWeights (K.vertexMap (t, a) i, K.vertexMap (t, a) j) (K.vertexMap (t, a) c) =
      endWeights (i, j) c
    simp [endWeights]

/-- A gluing that is injective inside the edges of the tetrahedra reverses no edge. -/
theorem InjectiveOnInteriors.hasNoReversedEdge {K : TetrahedralGluing σ}
    (h : K.InjectiveOnInteriors) : K.HasNoReversedEdge := by
  intro t i j hij he
  have h' := K.endPoint_eq he
  have hxy : (⟨endWeights (i, j), endWeights_mem (i, j)⟩ : stdSimplex ℝ (Fin 4)) =
      ⟨endWeights (j, i), endWeights_mem (j, i)⟩ := by
    refine h t _ _ (fun c => ?_) h'
    change endWeights (i, j) c = 0 ↔ endWeights (j, i) c = 0
    unfold endWeights
    split_ifs <;> simp_all
  have := congrFun (congrArg Subtype.val hxy) i
  simp [endWeights, hij] at this
  norm_num at this

/-- A gluing with connected glued space is in one piece. -/
theorem isJoined_of_connected [PreconnectedSpace K.space] : K.IsJoined := by
  classical
  intro s t
  let F : K.space → Bool := Quot.lift (fun p => decide (Relation.EqvGen K.Adjacent s p.1))
    fun p q h => by
      obtain ⟨a, -, hq, -⟩ := h
      have hst : Relation.EqvGen K.Adjacent p.1 q.1 := .rel _ _ ⟨a, hq⟩
      exact decide_eq_decide.2 ⟨fun h => .trans _ _ _ h hst,
        fun h => .trans _ _ _ h (.symm _ _ hst)⟩
  have hF : Continuous F :=
    continuous_quot_lift _ (continuous_sigma fun u =>
      show Continuous fun _ : stdSimplex ℝ (Fin 4) => decide (Relation.EqvGen K.Adjacent s u) from
        continuous_const)
  have := PreconnectedSpace.constant ‹_› hF
    (x := K.endPoint (t, 0, 0)) (y := K.endPoint (s, 0, 0))
  simpa [F, endPoint, Relation.EqvGen.refl] using this

/-- A 2–3 move creates and removes no reversed edge. -/
theorem IsTwoThreeMove.hasNoReversedEdge_iff {σ' : Type} {K : TetrahedralGluing σ}
    {L : TetrahedralGluing σ'} (h : K.IsTwoThreeMove L) :
    K.HasNoReversedEdge ↔ L.HasNoReversedEdge := by
  obtain ⟨τ, K₀, L₀, hm, hK, hL⟩ := h
  obtain ⟨C, rfl, rfl⟩ := hm.exists_eq_bipyramid
  exact ⟨fun hK' => hL.symm.hasNoReversedEdge
      ((Patch.bipyramid_hasNoReversedEdge_iff C).2 (hK.hasNoReversedEdge hK')),
    fun hL' => hK.symm.hasNoReversedEdge
      ((Patch.bipyramid_hasNoReversedEdge_iff C).1 (hL.hasNoReversedEdge hL'))⟩

end TetrahedralGluing

namespace CollapsedIdealTriangulation

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- An ideal triangulation reverses no edge. -/
theorem hasNoReversedEdge (T : CollapsedIdealTriangulation M) : T.gluing.HasNoReversedEdge :=
  T.injectiveOnInteriors.hasNoReversedEdge

/-- An ideal triangulation of a connected manifold is in one piece. -/
theorem isJoined [PreconnectedSpace M] (T : CollapsedIdealTriangulation M) :
    T.gluing.IsJoined := by
  have : PreconnectedSpace (BoundaryCollapse M) :=
    Quot.mk_surjective.denseRange.preconnectedSpace continuous_quot_mk
  have : PreconnectedSpace T.gluing.space :=
    T.homeo.symm.surjective.denseRange.preconnectedSpace T.homeo.symm.continuous
  exact T.gluing.isJoined_of_connected

end CollapsedIdealTriangulation
