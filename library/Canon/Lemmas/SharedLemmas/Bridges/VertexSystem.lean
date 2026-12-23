import Canon.Lemmas.PlanarAlgebra.Embedding.GraphVertices

/-!
# Systems of vertices and the vertices of the principal graph

The proof of the embedding theorem works with `PlanarEmbedding.VertexSystem`: representatives,
listed by some index types, of all classes of minimal projections outside the ideal of fewer
strings. The official vertices of depth `n` are the classes themselves,
`ShadedPlanar.Operations.Vertex`. For a subfactor planar algebra the first are the second together
with a choice: a system of vertices is the same as a family of minimal projections outside the
ideal which meets every official vertex exactly once.
-/

namespace SharedLemmas

open ShadedPlanar PlanarEmbedding

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ}

/-- The vertex of the principal graph given by a minimal projection outside the ideal. -/
def toVertex {n : ℕ} (p : {p : P (false, n) // O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n}) :
    O.Vertex n :=
  (O.vertexMk p.1 p.2).2

variable (h : IsSubfactor O δ) {Vtx : ℕ → Type*}

include h in
/-- Two minimal projections outside the ideal give the same vertex exactly when they are
equivalent. -/
theorem toVertex_eq_iff {n : ℕ}
    (p q : {p : P (false, n) // O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n}) :
    toVertex p = toVertex q ↔ O.MvNEquiv p.1 q.1 :=
  (equivalence_mvNEquiv h n).quot_mk_eq_iff p q

/-- **Systems of vertices.** In a subfactor planar algebra a system of vertices is a family of
minimal projections outside the ideal of the last Jones projection which meets every vertex of the
principal graph exactly once. -/
noncomputable def vertexSystemEquiv : VertexSystem (subfactorCalculus h) Vtx ≃
    {σ : ∀ n, Vtx n → {p : P (false, n) // O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n} //
      ∀ n, Function.Bijective (toVertex ∘ σ n)} where
  toFun S :=
    ⟨fun n a => ⟨(boxEquiv h n).symm (S.rep n a),
        (isMinimalProjection_iff h _).2 (by simpa using S.minimal n a),
        fun hmem => S.not_mem n a (by
          simpa [← val_boxEquiv h] using (mem_basicIdeal_iff h _).1 hmem)⟩, by
      refine fun n => ⟨fun a b hab => S.inj n a b ?_, fun v => ?_⟩
      · simpa using (mvNEquiv_iff h _ _).1 ((toVertex_eq_iff h _ _).1 hab)
      · obtain ⟨p, rfl⟩ : ∃ p, toVertex p = v := Quot.exists_rep v
        obtain ⟨a, ha⟩ := S.exhaust n (boxEquiv h n p.1) ((isMinimalProjection_iff h _).1 p.2.1)
          fun hmem => p.2.2 ((mem_basicIdeal_iff h _).2 hmem)
        refine ⟨a, Eq.symm ((toVertex_eq_iff h _ _).2 ((mvNEquiv_iff h _ _).2 ?_))⟩
        simpa using ha⟩
  invFun σ :=
    { rep := fun n a => boxEquiv h n (σ.1 n a).1
      minimal := fun n a => (isMinimalProjection_iff h _).1 (σ.1 n a).2.1
      not_mem := fun n a hmem => (σ.1 n a).2.2 ((mem_basicIdeal_iff h _).2 hmem)
      inj := fun n a b hab => (σ.2 n).1 ((toVertex_eq_iff h _ _).2 ((mvNEquiv_iff h _ _).2 hab))
      exhaust := fun n p hp hmem => by
        obtain ⟨q, rfl⟩ := (boxEquiv h n).surjective p
        obtain ⟨a, ha⟩ := (σ.2 n).2 (toVertex ⟨q, (isMinimalProjection_iff h q).2 hp,
          fun hq => hmem ((mem_basicIdeal_iff h q).1 hq)⟩)
        exact ⟨a, (mvNEquiv_iff h _ _).1 ((toVertex_eq_iff h _ _).1 ha.symm)⟩ }
  left_inv S := by simp
  right_inv σ := Subtype.ext (funext fun n => funext fun a => Subtype.ext (by simp))

/-- The indices of a system of vertices are the vertices of the principal graph: an index goes to
the class of its projection. -/
noncomputable def indexEquivVertex (S : VertexSystem (subfactorCalculus h) Vtx) (n : ℕ) :
    Vtx n ≃ O.Vertex n :=
  Equiv.ofBijective _ ((vertexSystemEquiv h S).2 n)

/-- On the official vertices with their chosen representatives this bijection is the identity. -/
theorem indexEquivVertex_graphVertexSystem (n : ℕ) (v : O.Vertex n) :
    indexEquivVertex h (graphVertexSystem h) n v = v :=
  (congrArg toVertex (Subtype.ext ((boxEquiv h n).symm_apply_apply _))).trans (Quot.out_eq v)

end SharedLemmas
