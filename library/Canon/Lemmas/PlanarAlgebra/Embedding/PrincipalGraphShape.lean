/-
The principal graph of a subfactor planar algebra of finite depth.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphAdjacency
import Canon.Lemmas.PlanarAlgebra.Embedding.PerronFrobenius
import Canon.Lemmas.PlanarAlgebra.Embedding.PrincipalGraphAlgebras
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The shape of the principal graph of a subfactor planar algebra

Read through a system of vertices whose representatives are those of the principal graph, the
numbers of edges and the weights of the principal graph are those of the system.  So the graph is
connected, finite in finite depth, its weights are a Perron–Frobenius eigenvector with the loop
value as eigenvalue, and this is the norm of the adjacency matrix.
-/

noncomputable section

namespace PlanarEmbedding

open ShadedPlanar SubfactorCalculus Module
open scoped Matrix

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ} {h : IsSubfactor O δ}

/-- The inclusion is one more string. -/
theorem boxEquiv_incl {n : ℕ} (x : P (false, n)) :
    boxEquiv h (n + 1) (O.incl x) = EndBox.addStrand (boxEquiv h n x) :=
  EndBox.ext (towerSingle_incl h x)

/-- The dimension counting edges, read in boxes. -/
theorem edgeDim_eq_finrank_corner {n : ℕ} (p : P (false, n)) (q : P (false, n + 1)) :
    O.edgeDim p q =
      finrank ℂ (corner (boxEquiv h (n + 1) q) (EndBox.addStrand (boxEquiv h n p))) := by
  rw [Operations.edgeDim, ← LinearEquiv.finrank_map_eq (boxEquiv h (n + 1)), Submodule.map_span]
  suffices e : (boxEquiv h (n + 1)) '' {z | ∃ x, O.mul (O.mul q x) (O.incl p) = z} =
      (corner (boxEquiv h (n + 1) q) (EndBox.addStrand (boxEquiv h n p)) : Set _) by
    rw [show (boxEquiv h (n + 1)).toLinearMap '' {z | ∃ x, O.mul (O.mul q x) (O.incl p) = z} = _
      from e, Submodule.span_eq]
  ext y
  rw [SetLike.mem_coe, mem_corner, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨boxEquiv h (n + 1) x, by rw [boxEquiv_mul, boxEquiv_mul, boxEquiv_incl]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := (boxEquiv h (n + 1)).surjective x
    exact ⟨_, ⟨x, rfl⟩, by rw [boxEquiv_mul, boxEquiv_mul, boxEquiv_incl]⟩

variable (S : VertexSystem (subfactorCalculus h) (fun n => O.Vertex n))
  (hrep : ∀ v : O.GraphVertex,
    S.rep v.1 v.2 = boxEquiv h v.1 (Operations.GraphVertex.rep v))
include hrep

/-- The numbers of edges of the principal graph are those of the system. -/
theorem upEdges_eq_upCount (v w : O.GraphVertex) : O.upEdges v w = S.upCount v w := by
  rcases v with ⟨n, a⟩
  rcases w with ⟨m, b⟩
  by_cases hm : m = n + 1
  · subst hm
    rw [S.upCount_up]
    refine (dif_pos rfl).trans ((edgeDim_eq_finrank_corner (h := h) _ _).trans ?_)
    show finrank ℂ (corner (boxEquiv h (n + 1) (Operations.GraphVertex.rep ⟨n + 1, b⟩)) _) = _
    rw [← hrep ⟨n + 1, b⟩, ← hrep ⟨n, a⟩, VertexSystem.count]
    exact finrank_corner_comm (S.minimal (n + 1) b).1
      (EndBox.isStarProjection_addStrand (S.minimal n a).1)
  · rw [S.upCount_eq_zero (v := ⟨n, a⟩) (w := ⟨m, b⟩) hm]
    exact dif_neg hm

/-- The adjacency matrix of the principal graph, read in the system. -/
theorem adj_eq_upCount (v w : O.GraphVertex) :
    (O.depthGraph).adj v w = S.upCount v w + S.upCount w v :=
  congrArg₂ (· + ·) (upEdges_eq_upCount S hrep v w) (upEdges_eq_upCount S hrep w v)

/-- The weights of the principal graph are those of the system. -/
theorem vertexDim_eq_lam (v : O.GraphVertex) : O.vertexDim v = S.lam v := by
  show (O.rightTrace _).re = (EndBox.closure _ v.1 (S.rep v.1 v.2)).re
  rw [trace_eq_closure h, ← hrep v]

/-- The number of edges does not depend on the representatives. -/
theorem adj_vertexMk {n : ℕ} (p : P (false, n))
    (hp : O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n) (q : P (false, n + 1))
    (hq : O.IsMinimalProjection q ∧ q ∉ O.basicIdeal (n + 1)) :
    (O.depthGraph).adj (O.vertexMk p hp) (O.vertexMk q hq) = O.edgeDim p q := by
  have hp' := (isMinimalProjection_iff h p).1 hp.1
  have hq' := (isMinimalProjection_iff h q).1 hq.1
  rw [adj_eq_upCount S hrep,
    S.upCount_eq_zero (v := O.vertexMk q hq) (w := O.vertexMk p hp)
      (show n ≠ n + 1 + 1 by omega), Nat.add_zero, edgeDim_eq_finrank_corner (h := h)]
  refine (S.upCount_up _ _).trans (S.count_eq _ _ hp'.1 hq'.1 ?_ ?_)
  · exact (hrep (O.vertexMk p hp)).symm ▸
      (mvNEquiv_iff h _ _).1 (mvNEquiv_rep h p hp)
  · exact (hrep (O.vertexMk q hq)).symm ▸
      (mvNEquiv_iff h _ _).1 (mvNEquiv_rep h q hq)

/-- The principal graph is connected. -/
theorem connected_principalGraph : (O.depthGraph).simpleGraph.Connected := by
  have : Nonempty O.GraphVertex := ⟨⟨0, S.existsUnique_root.exists.choose⟩⟩
  refine ⟨fun v w => ?_⟩
  induction S.reflTransGen v w with
  | refl => exact .rfl
  | @tail x y _ hxy ih =>
    refine ih.trans (SimpleGraph.Adj.reachable ?_)
    show (O.depthGraph).adj x y ≠ 0
    rwa [adj_eq_upCount S hrep]

variable [Fintype O.GraphVertex]

/-- The weights are a Perron–Frobenius eigenvector for the loop value. -/
theorem isPerronFrobenius_vertexDim :
    (O.depthGraph).IsPerronFrobenius δ (O.vertexDim) := by
  refine ⟨h.pos_delta, fun v => vertexDim_eq_lam S hrep v ▸ S.lam_pos v, fun v => ?_⟩
  simp only [adj_eq_upCount S hrep, vertexDim_eq_lam S hrep]
  exact @VertexSystem.sum_upCount_mul_lam _ _ _ _ _ S ‹_› v

/-- The loop value bounds the eigenvalues of the adjacency matrix. -/
theorem abs_eigenvalue_le (μ : ℝ) (f : O.GraphVertex → ℝ) (hf : f ≠ 0)
    (hμ : ∀ v, ∑ w, ((O.depthGraph).adj v w : ℝ) * f w = μ * f v) : |μ| ≤ δ := by
  have : Nonempty O.GraphVertex := ⟨⟨0, S.existsUnique_root.exists.choose⟩⟩
  obtain ⟨-, hpos, heig⟩ := isPerronFrobenius_vertexDim S hrep
  exact abs_eigenvalue_le_of_pos_eigenvector
    (A := Matrix.of fun v w => ((O.depthGraph).adj v w : ℝ))
    (fun _ _ => Nat.cast_nonneg _) hpos (funext heig) hf (funext hμ)

/-- The loop value is the norm of the adjacency matrix. -/
theorem norm_adjacency [DecidableEq O.GraphVertex] :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.of fun v w => ((O.depthGraph).adj v w : ℝ))‖ = δ := by
  have : Nonempty O.GraphVertex := ⟨⟨0, S.existsUnique_root.exists.choose⟩⟩
  obtain ⟨-, hpos, heig⟩ := isPerronFrobenius_vertexDim S hrep
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  exact l2_opNorm_eq_of_pos_eigenvector (fun _ _ => Nat.cast_nonneg _)
    (Matrix.IsSymm.ext fun v w => by simp [(O.depthGraph).adj_comm v w]) hpos (funext heig)

end PlanarEmbedding

end
