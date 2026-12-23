import Canon.Lemmas.SharedLemmas.Switch.PrincipalGraph.CStarAlgebra
import Canon.Lemmas.SharedLemmas.Switch.PrincipalGraph.Vertices
import Canon.Lemmas.PlanarAlgebra.Embedding.PerronFrobenius

/-!
# The principal graph of a finite-depth subfactor planar algebra

The theorem on the principal graph, proved on the spaces of the planar algebra themselves with
the equivalence of projections `ShadedPlanar.Operations.MvNEquiv`.

## Main results

* `ShadedPlanar.principalGraph_of_finiteDepth_switched`: the principal graph is finite, connected
  and bipartite, and the traces are a Perron–Frobenius eigenvector of it.
-/

noncomputable section

universe u

namespace SharedLemmas.Subfactor.Level

open ShadedPlanar Module

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ} {n : ℕ}

/-- Every vertex of positive depth is joined to a vertex one level lower. -/
theorem exists_upEdges_ne_zero (h : IsSubfactor O δ) (b : O.Vertex (n + 1)) :
    ∃ a : O.Vertex n, O.upEdges (vertex a) (vertex b) ≠ 0 := by
  have hbs := (isStarProjection_rep (h := h) b).isSelfAdjoint.star_eq
  have hb0 := (isMinimalProjection_iff.1 (isMinimalProjection_rep (h := h) b)).2.1
  obtain ⟨ι, _, e, he, -, hsum⟩ := exists_decomposition (IsStarProjection.one (Level h n))
  obtain ⟨i, hi⟩ : ∃ i, rep h b * incl (e i) ≠ 0 := by
    by_contra! H
    refine hb0 ?_
    rw [← mul_one (rep h b), ← map_one (incl : Level h n →⋆ₐ[ℂ] _), ← hsum, map_sum,
      Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => H i
  have hei := (isMinimalProjection_iff.1 (he i)).1
  have heI : e i ∉ ideal h n := fun heI => hi (by
    have h0 := congrArg star (mul_eq_zero_of_mem_ideal (isMinimalProjection_rep b)
      (rep_notMem_ideal b) (incl_mem_ideal heI))
    rwa [star_mul, hbs, ← map_star, hei.isSelfAdjoint.star_eq, star_zero] at h0)
  have H := mvNEquiv_rep_vertexMk ⟨he i, heI⟩
  refine ⟨(O.vertexMk (e i) ⟨he i, heI⟩).2, (upEdges_succ (h := h) _ b).trans_ne ?_⟩
  rw [← mult_congr (isStarProjection_rep b) (isStarProjection_rep b) (hei.map incl)
    ((isStarProjection_rep _).map incl) (mvNEquiv_refl (isMinimalProjection_rep (h := h) b).1)
    (mvNEquiv_incl H)]
  exact mult_ne_zero (x := 1) (by rwa [mul_one])

/-- There is only one vertex of depth zero. -/
theorem eq_of_depth_zero (h : IsSubfactor O δ) (a b : O.Vertex 0) : a = b := by
  have hone : ∀ c : O.Vertex 0, ∃ r : ℂ, r • (1 : Level h 0) = rep h c := fun c =>
    h.exists_smul_empty false (rep h c)
  have hne := fun c : O.Vertex 0 => (isMinimalProjection_iff.1
    (isMinimalProjection_rep (h := h) c)).2.1
  obtain ⟨r, ha⟩ := hone a
  obtain ⟨s, hb⟩ := hone b
  have hr : r ≠ 0 := fun h0 => hne a (by rw [← ha, h0, zero_smul])
  refine eq_of_mvNEquiv_rep (h := h) (mvNEquiv_of_mul_mul_ne_zero (isMinimalProjection_rep a)
    (isMinimalProjection_rep b) (y := 1) ?_)
  rw [mul_one, ← ha, mul_smul_comm, mul_one]
  exact smul_ne_zero hr (hne b)

/-- The principal graph is connected. -/
theorem connected_principalGraph (h : IsSubfactor O δ) :
    (O.principalGraph h).1.simpleGraph.Connected := by
  have root : ∀ (n : ℕ) (a : O.Vertex n),
      (O.principalGraph h).1.simpleGraph.Reachable (vertex a) (O.principalGraph h).2 := by
    intro n
    induction n with
    | zero => exact fun a => (eq_of_depth_zero h a (O.principalGraph h).2.2) ▸ .rfl
    | succ n ih =>
      intro a
      obtain ⟨b, hb⟩ := exists_upEdges_ne_zero h a
      refine (SimpleGraph.Adj.reachable ?_).trans (ih b)
      show O.upEdges (vertex a) (vertex b) + O.upEdges (vertex b) (vertex a) ≠ 0
      omega
  have : Nonempty O.GraphVertex := ⟨(O.principalGraph h).2⟩
  exact ⟨fun v w => (root v.1 v.2).trans (root w.1 w.2).symm⟩

/-- There are finitely many vertices of each depth. -/
theorem finite_vertex (h : IsSubfactor O δ) (n : ℕ) : Finite (O.Vertex n) := by
  obtain ⟨ι, _, e, he, -, hsum⟩ := exists_decomposition (IsStarProjection.one (Level h n))
  have key : ∀ a : O.Vertex n, ∃ i, O.MvNEquiv (rep h a) (e i) := by
    intro a
    by_contra! H
    refine (isMinimalProjection_iff.1 (isMinimalProjection_rep (h := h) a)).2.1 ?_
    rw [← one_mul (rep h a), ← hsum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => by_contra fun hi => H i ?_
    exact mvNEquiv_of_mul_mul_ne_zero (isMinimalProjection_rep a) (he i) (y := 1)
      (by rwa [mul_one])
  choose f hf using key
  refine Finite.of_injective f fun a b hab => eq_of_mvNEquiv_rep (h := h) ?_
  exact mvNEquiv_trans (isMinimalProjection_rep a).1 (isMinimalProjection_rep b).1 (hf a)
    (mvNEquiv_symm (hab ▸ hf b))

/-- In finite depth the principal graph is finite. -/
theorem finite_graphVertex (h : IsSubfactor O δ) (hfd : O.HasFiniteDepth) :
    Finite O.GraphVertex := by
  obtain ⟨k, hk⟩ := hfd
  have hone : ∀ n, k + 1 ≤ n → (1 : Level h n) ∈ ideal h n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact (show ideal h (k + 1) = ⊤ from hk) ▸ Submodule.mem_top
    | succ n _ ih => rw [← map_one incl]; exact incl_mem_ideal ih
  have hlt : ∀ (n : ℕ) (_ : O.Vertex n), n < k + 1 := fun n a => by
    by_contra! hn
    refine rep_notMem_ideal (h := h) a ?_
    rw [← mul_one (rep h a)]
    exact mul_mem_ideal_left (hone n hn)
  have := finite_vertex h
  exact Finite.of_surjective (fun v : Σ n : Fin (k + 1), O.Vertex n => (vertex v.2 : O.GraphVertex))
    fun v => ⟨⟨⟨v.1, hlt v.1 v.2⟩, v.2⟩, rfl⟩

/-- The weights are a Perron–Frobenius eigenvector with eigenvalue the loop value. -/
theorem isPerronFrobenius_vertexDim (h : IsSubfactor O δ) [Fintype O.GraphVertex] :
    (O.principalGraph h).1.IsPerronFrobenius δ O.vertexDim :=
  ⟨h.pos_delta, Operations.vertexDim_pos h, fun v => Complex.ofReal_injective (by
    push_cast
    exact sum_adj_vertex_mul_vertexDim h v.2)⟩

end SharedLemmas.Subfactor.Level

namespace ShadedPlanar

open SharedLemmas.Subfactor.Level PlanarEmbedding

/-- For a subfactor planar algebra of finite depth the principal graph is finite, connected and
bipartite, and the trace is a Perron–Frobenius eigenvector of it with eigenvalue the loop value,
which is the norm of its adjacency matrix. -/
theorem principalGraph_of_finiteDepth_switched {P : Colour → Type u} [∀ c, AddCommGroup (P c)]
    [∀ c, Module ℂ (P c)] (O : Operations P) (δ : ℝ) (h : IsSubfactor O δ)
    (hfd : O.HasFiniteDepth) :
    (∀ n, ∃ (A : Type) (_ : CStarAlgebra A) (e : P (false, n) ≃ₗ[ℂ] A),
      Module.Finite ℂ A ∧ e (O.unit false n) = 1 ∧ (∀ x y, e (O.mul x y) = e x * e y) ∧
        ∀ x, e (O.star x) = star (e x)) ∧
    (∀ (n : ℕ) (x y : P (false, n)), x ∈ O.basicIdeal n →
      O.mul y x ∈ O.basicIdeal n ∧ O.mul x y ∈ O.basicIdeal n) ∧
    (∀ n, Equivalence fun p q : {p : P (false, n) //
      O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n} => O.MvNEquiv p.1 q.1) ∧
    (Finite O.GraphVertex ∧ (O.principalGraph h).1.simpleGraph.Connected) ∧
    (∀ v w, (O.principalGraph h).1.adj v w ≠ 0 → (Even v.1 ↔ ¬ Even w.1)) ∧
    (∀ (n : ℕ) (p : P (false, n)) (hp : O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n),
      O.rightTrace p = (O.vertexDim (O.vertexMk p hp) : ℂ) ∧
      ∀ (q : P (false, n + 1))
        (hq : O.IsMinimalProjection q ∧ q ∉ O.basicIdeal (n + 1)),
        (O.principalGraph h).1.adj (O.vertexMk p hp) (O.vertexMk q hq) = O.edgeDim p q) ∧
    ∀ [Fintype O.GraphVertex] [DecidableEq O.GraphVertex],
      (O.principalGraph h).1.IsPerronFrobenius δ O.vertexDim ∧
      (∀ (μ : ℝ) (f : O.GraphVertex → ℝ), f ≠ 0 →
        (∀ v, ∑ w, ((O.principalGraph h).1.adj v w : ℝ) * f w = μ * f v) → |μ| ≤ δ) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.of fun v w => ((O.principalGraph h).1.adj v w : ℝ))‖ = δ := by
  refine ⟨exists_cstarAlgebra_equiv h,
    fun n x y hx => ⟨mul_mem_ideal_left (h := h) hx, mul_mem_ideal_right (h := h) hx⟩,
    equivalence_mvNEquiv h, ⟨finite_graphVertex h hfd, connected_principalGraph h⟩,
    fun v w hvw => ?_, fun n p hp => ⟨?_, adj_vertexMk h p hp⟩, ?_⟩
  · have hside : v.1.bodd ≠ w.1.bodd := (O.principalGraph h).1.side_ne v w hvw
    simp only [Nat.even_iff, Nat.mod_two_of_bodd]
    cases hv : v.1.bodd <;> cases hw : w.1.bodd <;> simp_all
  · exact (rightTrace_eq h p).trans ((tr_eq_of_mvNEquiv (mvNEquiv_rep_vertexMk hp)).trans
      (tr_rep _))
  · intro _ _
    have : Nonempty O.GraphVertex := ⟨(O.principalGraph h).2⟩
    have hPF := isPerronFrobenius_vertexDim h
    obtain ⟨-, hpos, heig⟩ := hPF
    refine ⟨isPerronFrobenius_vertexDim h, fun μ f hf hμ => ?_, ?_⟩
    · exact abs_eigenvalue_le_of_pos_eigenvector
        (A := Matrix.of fun v w => ((O.principalGraph h).1.adj v w : ℝ))
        (fun _ _ => Nat.cast_nonneg _) hpos (funext heig) hf (funext hμ)
    · rw [Matrix.l2_opNorm_toEuclideanCLM]
      exact l2_opNorm_eq_of_pos_eigenvector (fun _ _ => Nat.cast_nonneg _)
        (Matrix.IsSymm.ext fun v w => by simp [(O.principalGraph h).1.adj_comm v w]) hpos
        (funext heig)

end ShadedPlanar

end
