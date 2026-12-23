/-
The principal graph of a subfactor planar algebra of any depth.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphVertices
import Canon.Lemmas.PlanarAlgebra.Embedding.PrincipalGraphShape

/-!
# The principal graph without finite depth

Of the properties of the principal graph in
`ShadedPlanar.principalGraph_of_finiteDepth` only the finiteness of the graph rests on finite
depth.  The others are proved here for every subfactor planar algebra.
-/

universe u

namespace PlanarEmbedding

open ShadedPlanar

/-- `ShadedPlanar.principalGraph_of_finiteDepth` with finite depth assumed only where the source
assumes it: for **every** subfactor planar algebra the spaces `P (+, n)` are finite-dimensional
C*-algebras, the Jones projection ideals are two-sided, and Murray–von Neumann equivalence is an
equivalence relation on the minimal projections outside them.  The principal graph is connected and
bipartite by parity of depth, with the traces as weights and the dimensions as numbers of edges; in
finite depth it is finite, and whenever it is finite the weights are a Perron–Frobenius eigenvector
with eigenvalue `δ`, the norm of the adjacency matrix. -/
theorem principalGraph_of_isSubfactor {P : Colour → Type u} [∀ c, AddCommGroup (P c)]
    [∀ c, Module ℂ (P c)] (O : Operations P) (δ : ℝ) (h : IsSubfactor O δ) :
    (∀ n, ∃ (A : Type) (_ : CStarAlgebra A) (e : P (false, n) ≃ₗ[ℂ] A),
      Module.Finite ℂ A ∧ e (O.unit false n) = 1 ∧ (∀ x y, e (O.mul x y) = e x * e y) ∧
        ∀ x, e (O.star x) = star (e x)) ∧
    (∀ (n : ℕ) (x y : P (false, n)), x ∈ O.basicIdeal n →
      O.mul y x ∈ O.basicIdeal n ∧ O.mul x y ∈ O.basicIdeal n) ∧
    (∀ n, Equivalence fun p q : {p : P (false, n) //
      O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n} => O.MvNEquiv p.1 q.1) ∧
    (O.principalGraph h).1.simpleGraph.Connected ∧
    (∀ v w, (O.principalGraph h).1.adj v w ≠ 0 → (Even v.1 ↔ ¬ Even w.1)) ∧
    (∀ (n : ℕ) (p : P (false, n)) (hp : O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n),
      O.rightTrace p = (O.vertexDim (O.vertexMk p hp) : ℂ) ∧
      ∀ (q : P (false, n + 1))
        (hq : O.IsMinimalProjection q ∧ q ∉ O.basicIdeal (n + 1)),
        (O.principalGraph h).1.adj (O.vertexMk p hp) (O.vertexMk q hq) = O.edgeDim p q) ∧
    (O.HasFiniteDepth → Finite O.GraphVertex) ∧
    ∀ [Fintype O.GraphVertex] [DecidableEq O.GraphVertex],
      (O.principalGraph h).1.IsPerronFrobenius δ O.vertexDim ∧
      (∀ (μ : ℝ) (f : O.GraphVertex → ℝ), f ≠ 0 →
        (∀ v, ∑ w, ((O.principalGraph h).1.adj v w : ℝ) * f w = μ * f v) → |μ| ≤ δ) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.of fun v w => ((O.principalGraph h).1.adj v w : ℝ))‖ = δ := by
  refine ⟨exists_cstarAlgebra_equiv h, fun n x y hx => mul_mem_basicIdeal h hx,
    equivalence_mvNEquiv h, connected_principalGraph (graphVertexSystem h) fun _ => rfl,
    fun v w hvw => ?_,
    fun n p hp => ⟨rightTrace_eq_vertexDim h p hp,
      adj_vertexMk (graphVertexSystem h) (fun _ => rfl) p hp⟩,
    fun hfd => ?_,
    ⟨isPerronFrobenius_vertexDim (graphVertexSystem h) fun _ => rfl,
      abs_eigenvalue_le (graphVertexSystem h) fun _ => rfl,
      norm_adjacency (graphVertexSystem h) fun _ => rfl⟩⟩
  · have hside : v.1.bodd ≠ w.1.bodd := (O.principalGraph h).1.side_ne v w hvw
    simp only [Nat.even_iff, Nat.mod_two_of_bodd]
    cases hv : v.1.bodd <;> cases hw : w.1.bodd <;> simp_all
  · obtain ⟨k, hk⟩ := exists_through_eq_gr h hfd
    exact (graphVertexSystem h).finite_vertices hk

end PlanarEmbedding
