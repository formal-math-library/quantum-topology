import Canon.Analysis.VonNeumannAlgebra.Subfactor.Haagerup
import Canon.Lemmas.Matrix.FinsuppOpNorm
import Canon.Lemmas.Subfactor.AsaedaHaagerup.Graphs
import Canon.PrincipalGraph.AsaedaHaagerup
import Canon.PrincipalGraph.Norm

/-!
# The string graph of the Asaeda–Haagerup proof is the official first graph

The construction of the Asaeda–Haagerup subfactor works with a string graph
`Subfactor.AsaedaHaagerup.graph`: a graph given by the table `adjTable`, one of the two colours of
its vertices, and a positive weight with its eigenvalue. This file proves that table and graph are
the official ones, `SimpleGraph.asaedaHaagerupPrincipal` and `PointedGraph.asaedaHaagerup`, and
that the further data of the string graph are determined by the official graph: the colour is that
of the base vertex, the eigenvalue is the norm of the graph, and the weight is the only positive
eigenvector with the value `4` at the base vertex.

## Main results

* `Published3.Links.AsaedaHaagerup.adj_eq_adjTable`: the table is the adjacency matrix of the
  official graph, at all pairs of numbers below `15`.
* `Published3.Links.AsaedaHaagerup.adj_eq_graph`, `graph_start_base`, `graphNorm_eq`: the string
  graph has the official edges, starts at the official base vertex, and its eigenvalue is the
  norm.
* `Published3.Links.AsaedaHaagerup.eq_graph`: a string graph on the official graph that starts at
  the base vertex is the string graph of the proof, up to the scale of the weight.
-/

namespace Published3.Links.AsaedaHaagerup

open Subfactor Subfactor.AsaedaHaagerup

/-- **The table.** The entry of `adjTable` at two numbers below `15` says whether the official
first graph of the Asaeda–Haagerup pair has an edge between the two vertices. -/
theorem adj_eq_adjTable : ∀ v w : Fin 15,
    SimpleGraph.asaedaHaagerupPrincipal.adj v w = if adjTable v.1 w.1 = true then 1 else 0 := by
  decide

/-- The table has a meaning only at numbers below `15`: at the pair `(0, 15)` it has the entry of
the pair `(1, 0)`, although the graph has no vertex `15`. -/
theorem adjTable_zero_fifteen : adjTable 0 15 = true := by
  decide

/-- **The graph.** Two vertices are adjacent in the string graph exactly when one edge joins them
in the official first graph, and otherwise none does. -/
theorem adj_eq_graph : ∀ v w : Fin 15,
    PointedGraph.asaedaHaagerup.adj v w = if graph.adj v w then 1 else 0 := by
  decide

/-- The base vertex of the official graph is an initial vertex of the string graph. -/
theorem graph_start_base : graph.start PointedGraph.asaedaHaagerup.base := by
  decide

/-- The weight of the string graph is `4` at the base vertex of the official graph. -/
theorem graph_weight_base : graph.μ PointedGraph.asaedaHaagerup.base = 4 := by
  have h : startTable 0 = true := by decide
  have h4 : weightTable 0 = ⟨4, 0⟩ := by decide
  change weight (startTable 0 = true) (weightTable 0) = 4
  rw [weight, if_pos h, h4, toReal_apply]
  norm_num

/-- The eigenvalue of the string graph is the norm of the official graph. -/
theorem graphNorm_eq : PointedGraph.asaedaHaagerup.graphNorm = ENNReal.ofReal graph.β := by
  refine FinsuppOpNorm.eq_ofReal_of_pos_eigenvector
    (fun w v => (PointedGraph.asaedaHaagerup.adj w v : ℝ)) _ rfl (fun _ _ => Nat.cast_nonneg _)
    (fun v w => by rw [PointedGraph.asaedaHaagerup.adj_comm]) graph.μ graph.μ_pos fun v => ?_
  rw [← graph.sum_μ v]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [adj_eq_graph v w]
  split_ifs <;> simp

/-- **Uniqueness of the weight.** Two positive eigenvectors of a finite connected graph have the
same eigenvalue and are proportional. -/
theorem eigenvector_unique {V : Type*} [Fintype V] {adj : V → V → Prop} [DecidableRel adj]
    (hs : ∀ a b, adj a b → adj b a) (hc : ∀ a b, Relation.ReflTransGen adj a b) {μ ν : V → ℝ}
    {β γ : ℝ} (hμ : ∀ a, 0 < μ a) (hν : ∀ a, 0 < ν a)
    (h₁ : ∀ a, ∑ b, (if adj a b then μ b else 0) = β * μ a)
    (h₂ : ∀ a, ∑ b, (if adj a b then ν b else 0) = γ * ν a) (o : V) :
    β = γ ∧ ∀ a, μ o * ν a = ν o * μ a := by
  have hβ : β = γ := by
    have e₁ : ∑ a, ν a * ∑ b, (if adj a b then μ b else 0) = β * ∑ a, ν a * μ a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [h₁]; ring
    have e₂ : ∑ a, ν a * ∑ b, (if adj a b then μ b else 0) = γ * ∑ a, ν a * μ a := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      calc ∑ b, ν b * (if adj b a then μ a else 0)
          = (∑ b, (if adj a b then ν b else 0)) * μ a := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases h : adj a b
            · rw [if_pos h, if_pos (hs _ _ h)]
            · rw [if_neg h, if_neg fun h' => h (hs _ _ h'), mul_zero, zero_mul]
        _ = γ * (ν a * μ a) := by rw [h₂]; ring
    have hp : 0 < ∑ a, ν a * μ a :=
      Finset.sum_pos (fun a _ => mul_pos (hν a) (hμ a)) ⟨o, Finset.mem_univ o⟩
    exact mul_right_cancel₀ hp.ne' (e₁.symm.trans e₂)
  refine ⟨hβ, ?_⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ (fun a => ν a / μ a)
    ⟨o, Finset.mem_univ o⟩
  set t : ℝ := ν m / μ m with ht
  have hx : ∀ a, 0 ≤ ν a - t * μ a := fun a => by
    have := (le_div_iff₀ (hμ a)).1 (hm a (Finset.mem_univ a))
    linarith
  have hzero : ∀ a, ν a - t * μ a = 0 := fun a => by
    induction hc m a with
    | refl => rw [ht, div_mul_cancel₀ _ (hμ m).ne', sub_self]
    | @tail b c _ hbc ih =>
      have hsum : ∑ d, (if adj b d then ν d - t * μ d else 0) = 0 := by
        have e : ∀ d, (if adj b d then ν d - t * μ d else 0) =
            (if adj b d then ν d else 0) - t * (if adj b d then μ d else 0) := fun d => by
          split_ifs <;> ring
        rw [Finset.sum_congr rfl fun d _ => e d, Finset.sum_sub_distrib, ← Finset.mul_sum, h₁, h₂,
          hβ]
        linear_combination γ * ih
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun d _ => by
        split_ifs
        exacts [hx d, le_rfl]).1 hsum c (Finset.mem_univ c)
      rwa [if_pos hbc] at h0
  intro a
  linear_combination μ o * hzero a - μ a * hzero o

/-- **The string graph is determined by the official graph.** Let `K` be a string graph whose
vertices are, along a bijection `e`, those of the official first graph of the Asaeda–Haagerup
pair, with the same edges, and let the base vertex be initial in `K`. Then `K` has the initial
vertices and the eigenvalue of the string graph of the proof, and its weight is the one of the
proof times a constant. -/
theorem eq_graph (K : StringGraph) (e : K.V ≃ Fin 15)
    (hadj : ∀ a b, PointedGraph.asaedaHaagerup.adj (e a) (e b) = if K.adj a b then 1 else 0)
    (hbase : K.start (e.symm PointedGraph.asaedaHaagerup.base)) :
    (∀ a, K.start a ↔ graph.start (e a)) ∧ K.β = graph.β ∧
      ∀ a, 4 * K.μ a = K.μ (e.symm PointedGraph.asaedaHaagerup.base) * graph.μ (e a) := by
  have hiff : ∀ a b, K.adj a b ↔ graph.adj (e a) (e b) := fun a b => by
    have h := (hadj a b).symm.trans (adj_eq_graph (e a) (e b))
    by_cases h₁ : K.adj a b <;> by_cases h₂ : graph.adj (e a) (e b) <;> simp_all
  have hconn : ∀ a b, Relation.ReflTransGen K.adj a b := fun a b => by
    have h : Relation.ReflTransGen K.adj (e.symm (e a)) (e.symm (e b)) :=
      Relation.ReflTransGen.lift (r := graph.adj) (p := K.adj) e.symm (fun x y hxy => by
        change K.adj (e.symm x) (e.symm y)
        rw [hiff, e.apply_symm_apply, e.apply_symm_apply]
        exact hxy) _ _ (isConnected_graph (e a) (e b))
    rwa [e.symm_apply_apply, e.symm_apply_apply] at h
  obtain ⟨h₁, h₂⟩ := eigenvector_unique (μ := fun a => graph.μ (e a)) (ν := K.μ) (β := graph.β)
    (γ := K.β) (adj := K.adj) (fun _ _ => K.adj_symm) hconn (fun a => graph.μ_pos _) K.μ_pos
    (fun a => by
      rw [← graph.sum_μ, ← e.sum_comp]
      exact Finset.sum_congr rfl fun b _ => by simp only [hiff])
    K.sum_μ (e.symm PointedGraph.asaedaHaagerup.base)
  refine ⟨fun a => ?_, h₁.symm, fun a => ?_⟩
  · induction hconn (e.symm PointedGraph.asaedaHaagerup.base) a with
    | refl =>
      rw [e.apply_symm_apply]
      exact iff_of_true hbase graph_start_base
    | tail _ hbc ih =>
      have e₁ := K.start_iff_not hbc
      have e₂ := graph.start_iff_not ((hiff _ _).1 hbc)
      tauto
  · have h := h₂ a
    rwa [e.apply_symm_apply, graph_weight_base] at h

end Published3.Links.AsaedaHaagerup
