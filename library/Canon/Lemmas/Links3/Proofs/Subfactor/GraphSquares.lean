/-
Graded squares of four graphs as graph pairs with duality data.
-/
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquareSwap
import Canon.Published3.PrincipalGraph.OcneanuGraph
import Canon.Published3.PrincipalGraph.PerronFrobeniusWeight

/-!
# Squares of graphs and pairs of principal graphs

The uniqueness proofs for subfactors of small index store a pair of principal graphs as a square of
four tables of edges, with depths, weights and base vertices.  This file says when such a square is
the one of an official pair with duality data: the rows are the two principal graphs, the vertical
edges are those of Ocneanu's four-partite graph between the two, and the depths and weights are the
official ones.

## Main definitions

In the namespace `Published3.Links.GraphSquares`:

* `IsTableOf G E x₀ e`: the table `E` lists the edges of the pointed graph `G`.
* `IsSquareOf Γ S β e f`: the square `S` is the one of the pair `Γ`.

## Main results

* `IsSquareOf.exchange`: exchanging the rows gives the pair of the dual subfactor.
* `IsTableOf.isPerronFrobeniusWeight`: a criterion for the weights.
-/

open SmallIndexSubfactors SmallIndexSubfactors.GradedSquare

namespace Published3.Links.GraphSquares

variable {X Y Z U : Type}

/-- The table `E` lists the edges of the pointed graph `G`, whose vertices are numbered by `e` in
two classes, and `x₀` is the number of the base vertex. -/
structure IsTableOf {V : Type} (G : PointedGraph V) (E : X → Y → Bool) (x₀ : X)
    (e : X ⊕ Y ≃ V) : Prop where
  /-- The base vertex. -/
  base_eq : e (.inl x₀) = G.base
  /-- The edges, which join vertices of different classes. -/
  adj_eq : ∀ a b, G.adj (e a) (e b) = if crossRel E (fun y x => E x y) a b then 1 else 0

/-- Numbers whose sums over the neighbours in the table are their multiples are the official
weights. -/
theorem IsTableOf.isPerronFrobeniusWeight {V : Type} [Fintype X] [Fintype Y] [Fintype V]
    {G : PointedGraph V} {E : X → Y → Bool} {x₀ : X} {e : X ⊕ Y ≃ V} (h : IsTableOf G E x₀ e)
    {β : ℝ} {μ : X → ℝ} {ν : Y → ℝ} (h₀ : μ x₀ = 1) (hμ : ∀ x, 0 < μ x) (hν : ∀ y, 0 < ν y)
    (hX : ∀ x, (∑ y, if E x y then ν y else 0) = β * μ x)
    (hY : ∀ y, (∑ x, if E x y then μ x else 0) = β * ν y) :
    IsPerronFrobeniusWeight G β fun v => Sum.elim μ ν (e.symm v) := by
  have hw : ∀ a, Sum.elim μ ν (e.symm (e a)) = Sum.elim μ ν a := fun a => by
    rw [e.symm_apply_apply]
  have hc : ∀ (c : Bool) (r : ℝ), ((if c then 1 else 0 : ℕ) : ℝ) * r = if c then r else 0 := by
    rintro (_ | _) r <;> simp
  refine ⟨?_, fun v => ?_, fun v => ?_⟩
  · rw [← h.base_eq]
    exact (hw _).trans h₀
  · obtain ⟨x | y, rfl⟩ := e.surjective v
    exacts [(hμ x).trans_eq (hw (.inl x)).symm, (hν y).trans_eq (hw (.inr y)).symm]
  · obtain ⟨a, rfl⟩ := e.surjective v
    rw [← e.sum_comp, Fintype.sum_sum_type]
    simp only [h.adj_eq, hw, hc]
    rcases a with x | y
    · exact (congrArg₂ (· + ·) (Finset.sum_eq_zero fun _ _ => if_neg Bool.false_ne_true)
        (hX x)).trans (zero_add _)
    · exact (congrArg₂ (· + ·) (hY y) (Finset.sum_eq_zero fun _ _ =>
        if_neg Bool.false_ne_true)).trans (add_zero _)

/-- The graded square `S` is the one of the graph pair `Γ`, the vertices of the rows being those of
the two graphs by `e` and `f`. -/
structure IsSquareOf {V : Bool → Type} [∀ s, Fintype (V s)] (Γ : GraphPair V)
    (S : GradedSquare X Y Z U) (β : ℝ) (e : X ⊕ Y ≃ V true) (f : U ⊕ Z ≃ V false) : Prop where
  /-- The first row is the first graph. -/
  top_eq : IsTableOf (Γ.graph true) S.top S.x₀ e
  /-- The second row is the second graph. -/
  bottom_eq : IsTableOf (Γ.graph false) (fun u z => S.bottom z u) S.u₀ f
  /-- The vertical edges are those of the four-partite graph between the two graphs. -/
  side_eq : ∀ a b, Γ.ocneanuGraph.adj ⟨true, e a⟩ ⟨false, f b⟩ =
    if crossRel S.left S.right a b then 1 else 0
  /-- The depths in the first graph. -/
  depth_top : ∀ a, Γ.depth true (e a) = Sum.elim S.dX S.dY a
  /-- The depths in the second graph. -/
  depth_bottom : ∀ a, Γ.depth false (f a) = Sum.elim S.dU S.dZ a
  /-- The weights of the first graph, with eigenvalue `β`. -/
  weight_top : IsPerronFrobeniusWeight (Γ.graph true) β fun v => Sum.elim S.wX S.wY (e.symm v)
  /-- The weights of the second graph, with the same eigenvalue. -/
  weight_bottom : IsPerronFrobeniusWeight (Γ.graph false) β fun w => Sum.elim S.wU S.wZ (f.symm w)

/-- The edges of the four-partite graph of the dual subfactor between the two graphs. -/
theorem exchange_ocneanuGraph_adj {V : Bool → Type} (Γ : GraphPair V) (v : V true) (w : V false) :
    Γ.exchange.ocneanuGraph.adj ⟨true, w⟩ ⟨false, v⟩ = Γ.ocneanuGraph.adj ⟨true, v⟩ ⟨false, w⟩ := by
  have h : ∀ x y, Γ.exchange.edgesBetween (GraphPair.rename x) (GraphPair.rename y) =
      Γ.edgesBetween x y := by
    rintro ⟨_ | _, v⟩ ⟨_ | _, w⟩ <;> rfl
  rw [Γ.ocneanuGraph.adj_comm]
  exact congrArg₂ (· + ·) (h ⟨false, w⟩ ⟨true, v⟩) (h _ _)

/-- **The dual pair.**  The square with its rows exchanged is the one of the pair of the dual
subfactor. -/
theorem IsSquareOf.exchange {V : Bool → Type} [∀ s, Fintype (V s)] {Γ : GraphPair V}
    {S : GradedSquare X Y Z U} {β : ℝ} {e : X ⊕ Y ≃ V true} {f : U ⊕ Z ≃ V false}
    (h : IsSquareOf Γ S β e f) (hl : ∀ x z, S.left x z → S.dZ z ≤ S.dX x + 1)
    (hr : ∀ y u, S.right y u → S.dU u ≤ S.dY y + 1) :
    IsSquareOf Γ.exchange (S.swap hl hr) β f e where
  top_eq := h.bottom_eq
  bottom_eq := h.top_eq
  side_eq a b := by
    rw [exchange_ocneanuGraph_adj]
    refine (h.side_eq b a).trans ?_
    rcases a with a | a <;> rcases b with b | b <;> rfl
  depth_top := h.depth_bottom
  depth_bottom := h.depth_top
  weight_top := h.weight_bottom
  weight_bottom := h.weight_top

end Published3.Links.GraphSquares
