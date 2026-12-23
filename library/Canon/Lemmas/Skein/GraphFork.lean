/-
Small graphs in which one edge is attached to another vertex: a pair of parallel edges beside a
single edge, and the graphs obtained when the second parallel edge begins or ends at a vertex of
the single edge.  Constructions over `Canon.Skein.Graph.Basic` used in the examples for the
graph algebra.
-/
import Canon.Lemmas.Skein.GraphSum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Nat

universe u

namespace Skein

open SikoraGraph

/-- The numbers of the ends of the edges at every vertex are `1, …, k` as the structure of a
graph requires, if the corresponding statements about the finite sets `S v` of the ends at the
vertices `v` hold; for explicit finite graphs the latter are decided by computation. -/
theorem SikoraGraph.bijOn_of_finset {V E : Type} (src tgt : E → V) (idx : E × Bool → ℕ)
    (S : V → Finset (E × Bool))
    (hS : ∀ v x, x ∈ S v ↔ (bif x.2 then tgt x.1 else src x.1) = v)
    (h1 : ∀ v, ∀ x ∈ S v, idx x ∈ Finset.Icc 1 (S v).card)
    (h2 : ∀ v, ∀ x ∈ S v, ∀ y ∈ S v, idx x = idx y → x = y)
    (h3 : ∀ v, ∀ k ∈ Finset.Icc 1 (S v).card, ∃ x ∈ S v, idx x = k) (v : V) :
    Set.BijOn idx {x | (bif x.2 then tgt x.1 else src x.1) = v}
      (Set.Icc 1 (Set.ncard {x : E × Bool | (bif x.2 then tgt x.1 else src x.1) = v})) := by
  have hSv : {x : E × Bool | (bif x.2 then tgt x.1 else src x.1) = v} = ↑(S v) := by
    ext x
    exact (hS v x).symm
  rw [hSv, Set.ncard_coe_finset]
  refine ⟨fun x hx ↦ Finset.mem_Icc.1 (h1 v x hx), fun x hx y hy hxy ↦ h2 v x hx y hy hxy,
    fun k hk ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := h3 v k (Finset.mem_Icc.2 hk)
  exact ⟨x, hx, rfl⟩

/-- The beginning of the edges of the graph `fork bs bt`. -/
def SikoraGraph.forkSrc (bs : Bool) : Fin 2 ⊕ Unit → Bool ⊕ Bool :=
  Sum.elim (fun i ↦ if i = 1 ∧ bs then .inr false else .inl false) fun _ ↦ .inr false

/-- The end of the edges of the graph `fork bs bt`. -/
def SikoraGraph.forkTgt (bt : Bool) : Fin 2 ⊕ Unit → Bool ⊕ Bool :=
  Sum.elim (fun i ↦ if i = 1 ∧ bt then .inr true else .inl true) fun _ ↦ .inr true

/-- The numbers of the ends of the edges of the graph `fork bs bt`. -/
def SikoraGraph.forkIndex (x : (Fin 2 ⊕ Unit) × Bool) : ℕ :=
  Sum.elim (fun i : Fin 2 ↦ (i : ℕ) + 1) (fun _ ↦ 1) x.1

/-- A pair of parallel edges beside a single edge, with the second parallel edge attached
elsewhere: the vertices are two sources `s`, `s'` and two sinks `t`, `t'`, the first edge runs
from `s` to `t` and the single edge from `s'` to `t'`; the second edge begins at `s'` instead of
`s` if `bs` holds and ends at `t'` instead of `t` if `bt` holds.  The two first edges have the
numbers `1` and `2` at both ends and the single edge has the number `1`. -/
def SikoraGraph.fork (bs bt : Bool) : SikoraGraph where
  V := Bool ⊕ Bool
  E := Fin 2 ⊕ Unit
  L := Empty
  src := forkSrc bs
  tgt := forkTgt bt
  incidenceIndex := forkIndex
  incidenceIndex_bijOn :=
    SikoraGraph.bijOn_of_finset _ _ _
      (fun v ↦ Finset.univ.filter fun x : (Fin 2 ⊕ Unit) × Bool ↦
        (bif x.2 then forkTgt bt x.1 else forkSrc bs x.1) = v)
      (fun v x ↦ by simp) (by revert bs bt; decide) (by revert bs bt; decide)
      (by revert bs bt; decide)

/-- Parallel edges stay parallel under an isomorphism of graphs: the graph with a pair of
parallel edges beside a single edge is not isomorphic to the graph in which the second edge ends
at the sink of the single edge. -/
theorem SikoraGraph.isEmpty_iso_fork_tgt : IsEmpty (Iso (fork false false) (fork false true)) := by
  refine ⟨fun φ ↦ ?_⟩
  have h : ∀ e e' : Fin 2 ⊕ Unit, forkSrc false e = forkSrc false e' →
      forkTgt true e = forkTgt true e' → e = e' := by decide
  have hne : (Sum.inl 0 : Fin 2 ⊕ Unit) ≠ Sum.inl 1 := by decide
  let e0 : (fork false false).E := Sum.inl 0
  let e1 : (fork false false).E := Sum.inl 1
  have hs : (fork false true).src (φ.E e0) = (fork false true).src (φ.E e1) :=
    (φ.src_comm e0).trans (φ.src_comm e1).symm
  have ht : (fork false true).tgt (φ.E e0) = (fork false true).tgt (φ.E e1) :=
    (φ.tgt_comm e0).trans (φ.tgt_comm e1).symm
  exact hne (φ.E.injective (h (φ.E e0) (φ.E e1) hs ht))

/-- Nor is it isomorphic to the graph in which the second edge begins at the source of the single
edge. -/
theorem SikoraGraph.isEmpty_iso_fork_src : IsEmpty (Iso (fork false false) (fork true false)) := by
  refine ⟨fun φ ↦ ?_⟩
  have h : ∀ e e' : Fin 2 ⊕ Unit, forkSrc true e = forkSrc true e' →
      forkTgt false e = forkTgt false e' → e = e' := by decide
  have hne : (Sum.inl 0 : Fin 2 ⊕ Unit) ≠ Sum.inl 1 := by decide
  let e0 : (fork false false).E := Sum.inl 0
  let e1 : (fork false false).E := Sum.inl 1
  have hs : (fork true false).src (φ.E e0) = (fork true false).src (φ.E e1) :=
    (φ.src_comm e0).trans (φ.src_comm e1).symm
  have ht : (fork true false).tgt (φ.E e0) = (fork true false).tgt (φ.E e1) :=
    (φ.tgt_comm e0).trans (φ.tgt_comm e1).symm
  exact hne (φ.E.injective (h (φ.E e0) (φ.E e1) hs ht))

variable {X : Type u} [TopologicalSpace X]

/-- The map of the graph `fork bs bt` that sends all of it to the point `x₀`. -/
def SikoraGraph.forkMap (bs bt : Bool) (x₀ : X) : C((fork bs bt).Realization, X) :=
  liftCells (D := fork bs bt) ⟨fun _ ↦ x₀, continuous_const⟩ fun _ _ _ ↦ rfl

/-- The beginning of the edges of the graph `crossedThetas bs bt`. -/
def SikoraGraph.crossedSrc (bs : Bool) : Fin 2 ⊕ Fin 2 → Bool ⊕ Bool :=
  Sum.elim (fun i ↦ bif bs && decide (i = 1) then .inr false else .inl false)
    fun i ↦ bif bs && decide (i = 1) then .inl false else .inr false

/-- The end of the edges of the graph `crossedThetas bs bt`. -/
def SikoraGraph.crossedTgt (bt : Bool) : Fin 2 ⊕ Fin 2 → Bool ⊕ Bool :=
  Sum.elim (fun i ↦ bif bt && decide (i = 1) then .inr true else .inl true)
    fun i ↦ bif bt && decide (i = 1) then .inl true else .inr true

/-- The numbers of the ends of the edges of the graph `crossedThetas bs bt`. -/
def SikoraGraph.crossedIndex (x : (Fin 2 ⊕ Fin 2) × Bool) : ℕ :=
  Sum.elim (fun i : Fin 2 ↦ (i : ℕ) + 1) (fun i : Fin 2 ↦ (i : ℕ) + 1) x.1

/-- Two pairs of parallel edges with the second edges exchanged at one end: the vertices are two
sources and two sinks, and each pair has a first and a second edge, numbered `1` and `2` at both
ends.  The first edge of each pair runs from the source of the pair to its sink.  The second
edge does so too, except that it begins at the source of the other pair if `bs` holds and ends
at the sink of the other pair if `bt` holds.  With neither this is the disjoint sum of two
copies of `theta 2`; with exactly one of the two it is a cycle of four edges. -/
def SikoraGraph.crossedThetas (bs bt : Bool) : SikoraGraph where
  V := Bool ⊕ Bool
  E := Fin 2 ⊕ Fin 2
  L := Empty ⊕ Empty
  src := crossedSrc bs
  tgt := crossedTgt bt
  incidenceIndex := crossedIndex
  incidenceIndex_bijOn :=
    SikoraGraph.bijOn_of_finset _ _ _
      (fun v ↦ Finset.univ.filter fun x : (Fin 2 ⊕ Fin 2) × Bool ↦
        (bif x.2 then crossedTgt bt x.1 else crossedSrc bs x.1) = v)
      (fun v x ↦ by simp) (by revert bs bt; decide) (by revert bs bt; decide)
      (by revert bs bt; decide)

/-- Every vertex of `crossedThetas bs bt` is a source or a sink of valency two. -/
theorem SikoraGraph.isGn_crossedThetas (bs bt : Bool) : (crossedThetas bs bt).IsGn 2 := by
  intro (v : Bool ⊕ Bool)
  have key : ((Finset.univ.filter fun e : Fin 2 ⊕ Fin 2 ↦ crossedSrc bs e = v).card = 2 ∧
        ∀ e, crossedTgt bt e ≠ v) ∨
      ((Finset.univ.filter fun e : Fin 2 ⊕ Fin 2 ↦ crossedTgt bt e = v).card = 2 ∧
        ∀ e, crossedSrc bs e ≠ v) := by
    revert bs bt v
    decide
  have hs : {e : Fin 2 ⊕ Fin 2 | crossedSrc bs e = v} =
      ↑(Finset.univ.filter fun e : Fin 2 ⊕ Fin 2 ↦ crossedSrc bs e = v) := by
    ext e
    simp
  have ht : {e : Fin 2 ⊕ Fin 2 | crossedTgt bt e = v} =
      ↑(Finset.univ.filter fun e : Fin 2 ⊕ Fin 2 ↦ crossedTgt bt e = v) := by
    ext e
    simp
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨?_, h2⟩
    change Set.ncard {e : Fin 2 ⊕ Fin 2 | crossedSrc bs e = v} = 2
    rw [hs, Set.ncard_coe_finset, h1]
  · refine Or.inr ⟨?_, h2⟩
    change Set.ncard {e : Fin 2 ⊕ Fin 2 | crossedTgt bt e = v} = 2
    rw [ht, Set.ncard_coe_finset, h1]

/-- The graph `crossedThetas bs bt` in `X`, all of it mapped to the point `x₀`. -/
def GraphRep.crossedThetas (bs bt : Bool) (x₀ : X) : GraphRep X 2 where
  graph := SikoraGraph.crossedThetas bs bt
  isGn := SikoraGraph.isGn_crossedThetas bs bt
  map := liftCells (D := SikoraGraph.crossedThetas bs bt) ⟨fun _ ↦ x₀, continuous_const⟩
    fun _ _ _ ↦ rfl

/-- A graph in `X` has parallel edges: two different edges with the same beginning and the same
end.  Isomorphic graphs have them together. -/
def GraphIn.HasParallelEdges {n : ℕ} : GraphIn X n → Prop :=
  Quot.lift (fun f : GraphRep X n ↦ ∃ e e' : f.graph.E, e ≠ e' ∧
    f.graph.src e = f.graph.src e' ∧ f.graph.tgt e = f.graph.tgt e') <| by
    rintro f g ⟨φ, -⟩
    refine propext ⟨?_, ?_⟩
    · rintro ⟨e, e', hne, hs, ht⟩
      exact ⟨φ.E e, φ.E e', fun h ↦ hne (φ.E.injective h),
        by rw [φ.src_comm, φ.src_comm, hs], by rw [φ.tgt_comm, φ.tgt_comm, ht]⟩
    · rintro ⟨e, e', hne, hs, ht⟩
      refine ⟨φ.E.symm e, φ.E.symm e', fun h ↦ hne (φ.E.symm.injective h),
        φ.V.injective ?_, φ.V.injective ?_⟩
      · rw [← φ.src_comm, ← φ.src_comm, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hs]
      · rw [← φ.tgt_comm, ← φ.tgt_comm, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ht]

/-- The disjoint sum of two copies of the graph `theta 2` has parallel edges. -/
theorem GraphRep.hasParallelEdges_theta_union (x₀ : X) :
    GraphIn.HasParallelEdges
      (Quot.mk _ ((GraphRep.theta 2 x₀).union (GraphRep.theta 2 x₀)) : GraphIn X 2) :=
  ⟨(Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 2), (Sum.inl (1 : Fin 2) : Fin 2 ⊕ Fin 2),
    Sum.inl_injective.ne (by decide), rfl, rfl⟩

/-- The cycle of four edges `crossedThetas false true` has no parallel edges. -/
theorem GraphRep.not_hasParallelEdges_crossedThetas_tgt (x₀ : X) :
    ¬ GraphIn.HasParallelEdges
      (Quot.mk _ (GraphRep.crossedThetas false true x₀) : GraphIn X 2) := by
  rintro ⟨e, e', hne, hs, ht⟩
  have h : ∀ e e' : Fin 2 ⊕ Fin 2, crossedSrc false e = crossedSrc false e' →
      crossedTgt true e = crossedTgt true e' → e = e' := by decide
  exact hne (h e e' hs ht)

/-- The cycle of four edges `crossedThetas true false` has no parallel edges. -/
theorem GraphRep.not_hasParallelEdges_crossedThetas_src (x₀ : X) :
    ¬ GraphIn.HasParallelEdges
      (Quot.mk _ (GraphRep.crossedThetas true false x₀) : GraphIn X 2) := by
  rintro ⟨e, e', hne, hs, ht⟩
  have h : ∀ e e' : Fin 2 ⊕ Fin 2, crossedSrc true e = crossedSrc true e' →
      crossedTgt false e = crossedTgt false e' → e = e' := by decide
  exact hne (h e e' hs ht)

end Skein
