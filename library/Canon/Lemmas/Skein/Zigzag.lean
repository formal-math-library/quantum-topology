/-
The zigzag, a relative graph with a 2-valent sink and a 2-valent source: the graph with the edges
`0 → 1`, `2 → 1` and `2 → 3`, with either numbering of the two edges at the vertex `1`, and its
map to `X × [0, 1]` over a point.  Used by the tests of the relative graph algebra.
-/
import Canon.Lemmas.Skein.GraphFamily
import Canon.Lemmas.Skein.HalfInterval
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

universe u

open unitInterval

noncomputable section

namespace Skein

namespace SikoraGraph

/-- The numbers of the ends of the edges at a vertex fill an initial segment, if they are
different and lie in it: a criterion in which all sets are finite sets of a type with decidable
equality. -/
theorem bijOn_incidenceIndex_of_finset {E V : Type} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (idx : E × Bool → ℕ) (v : V)
    (hmaps : ∀ a : E × Bool, (bif a.2 then tgt a.1 else src a.1) = v → 1 ≤ idx a ∧ idx a ≤
      (Finset.univ.filter fun a : E × Bool ↦ (bif a.2 then tgt a.1 else src a.1) = v).card)
    (hinj : ∀ a b : E × Bool, (bif a.2 then tgt a.1 else src a.1) = v →
      (bif b.2 then tgt b.1 else src b.1) = v → idx a = idx b → a = b) :
    Set.BijOn idx {h | (bif h.2 then tgt h.1 else src h.1) = v}
      (Set.Icc 1 (Set.ncard {h : E × Bool | (bif h.2 then tgt h.1 else src h.1) = v})) := by
  classical
  have hS : {h : E × Bool | (bif h.2 then tgt h.1 else src h.1) = v} =
      ↑(Finset.univ.filter fun a : E × Bool ↦ (bif a.2 then tgt a.1 else src a.1) = v) := by
    ext a
    simp
  rw [hS, Set.ncard_coe_finset]
  set S := Finset.univ.filter fun a : E × Bool ↦ (bif a.2 then tgt a.1 else src a.1) = v
  have hmem : ∀ a, a ∈ S ↔ (bif a.2 then tgt a.1 else src a.1) = v := fun a ↦ by
    simp [S]
  have hinj' : Set.InjOn idx ↑S := fun a ha b hb h ↦
    hinj a b ((hmem a).1 ha) ((hmem b).1 hb) h
  have himg : S.image idx = Finset.Icc 1 S.card := by
    refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_Icc.2 (hmaps a ((hmem a).1 ha))
    · rw [Finset.card_image_of_injOn hinj', Nat.card_Icc]
      simp
  refine ⟨fun a ha ↦ hmaps a ((hmem a).1 ha), hinj', fun k hk ↦ ?_⟩
  have hk' : k ∈ S.image idx := by
    rw [himg]
    exact Finset.mem_Icc.2 hk
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hk'
  exact ⟨a, ha, rfl⟩

/-- The number of edges with a given beginning or end, as the number of elements of a finite
set. -/
theorem ncard_setOf_eq_card_filter {E V : Type} [Fintype E] [DecidableEq V] (f : E → V) (v : V) :
    Set.ncard {e | f e = v} = (Finset.univ.filter fun e ↦ f e = v).card := by
  have hS : {e | f e = v} = ↑(Finset.univ.filter fun e ↦ f e = v) := by
    ext a
    simp
  rw [hS, Set.ncard_coe_finset]

/-- The numbers of the ends of the edges of the zigzag: the two edges that end at the second
vertex have the numbers `1`, `2` or `2`, `1` there. -/
def zigzagIndex (b : Bool) : Fin 3 × Bool → ℕ
  | (0, false) => 1
  | (1, false) => 1
  | (2, false) => 2
  | (0, true) => bif b then 1 else 2
  | (1, true) => bif b then 2 else 1
  | (2, true) => 1

/-- The zigzag: the graph with four vertices `0`, `1`, `2`, `3` and three edges `0 → 1`, `2 → 1`
and `2 → 3`.  The vertex `0` is a 1-valent source, `1` a 2-valent sink, `2` a 2-valent source and
`3` a 1-valent sink.  The edge `0 → 1` has the number `1` at the vertex `1` if `b` is true and
the number `2` if not. -/
def zigzag (b : Bool) : SikoraGraph where
  V := Fin 4
  E := Fin 3
  L := Empty
  src := ![0, 2, 2]
  tgt := ![1, 1, 3]
  incidenceIndex := zigzagIndex b
  incidenceIndex_bijOn v := by
    refine bijOn_incidenceIndex_of_finset _ _ _ v ?_ ?_
    · revert v b
      decide
    · revert v b
      decide

/-- A vertex `v` of the zigzag is a `k`-valent source if and only if exactly `k` of its three edges
begin at `v` and none ends at `v`. -/
theorem isSource_zigzag_iff (b : Bool) (k : ℕ) (v : Fin 4) :
    (zigzag b).IsSource k v ↔
      (Finset.univ.filter fun e : Fin 3 ↦ (![0, 2, 2] : Fin 3 → Fin 4) e = v).card = k ∧
        ∀ e : Fin 3, (![1, 1, 3] : Fin 3 → Fin 4) e ≠ v := by
  change Set.ncard {e : Fin 3 | (![0, 2, 2] : Fin 3 → Fin 4) e = v} = k ∧ _ ↔ _
  rw [ncard_setOf_eq_card_filter]
  exact Iff.rfl

/-- A vertex `v` of the zigzag is a `k`-valent sink if and only if exactly `k` of its three edges
end at `v` and none begins at `v`. -/
theorem isSink_zigzag_iff (b : Bool) (k : ℕ) (v : Fin 4) :
    (zigzag b).IsSink k v ↔
      (Finset.univ.filter fun e : Fin 3 ↦ (![1, 1, 3] : Fin 3 → Fin 4) e = v).card = k ∧
        ∀ e : Fin 3, (![0, 2, 2] : Fin 3 → Fin 4) e ≠ v := by
  change Set.ncard {e : Fin 3 | (![1, 1, 3] : Fin 3 → Fin 4) e = v} = k ∧ _ ↔ _
  rw [ncard_setOf_eq_card_filter]
  exact Iff.rfl

/-- The zigzag has one 1-valent source, one 1-valent sink, a 2-valent sink and a 2-valent
source. -/
theorem isGnPrime_zigzag (b : Bool) : (zigzag b).IsGnPrime 2 (0 : Fin 4) (3 : Fin 4) := by
  have hs : ∀ v : Fin 4,
      ((Finset.univ.filter fun e : Fin 3 ↦ (![0, 2, 2] : Fin 3 → Fin 4) e = v).card = 1 ∧
        ∀ e : Fin 3, (![1, 1, 3] : Fin 3 → Fin 4) e ≠ v) → v = 0 := by decide
  have ht : ∀ v : Fin 4,
      ((Finset.univ.filter fun e : Fin 3 ↦ (![1, 1, 3] : Fin 3 → Fin 4) e = v).card = 1 ∧
        ∀ e : Fin 3, (![0, 2, 2] : Fin 3 → Fin 4) e ≠ v) → v = 3 := by decide
  have ho : ∀ v : Fin 4, v ≠ 0 → v ≠ 3 →
      ((Finset.univ.filter fun e : Fin 3 ↦ (![0, 2, 2] : Fin 3 → Fin 4) e = v).card = 2 ∧
        ∀ e : Fin 3, (![1, 1, 3] : Fin 3 → Fin 4) e ≠ v) ∨
      ((Finset.univ.filter fun e : Fin 3 ↦ (![1, 1, 3] : Fin 3 → Fin 4) e = v).card = 2 ∧
        ∀ e : Fin 3, (![0, 2, 2] : Fin 3 → Fin 4) e ≠ v) := by decide
  exact ⟨(isSource_zigzag_iff b 1 0).2 (by decide), (isSink_zigzag_iff b 1 3).2 (by decide),
    fun v hv ↦ hs v ((isSource_zigzag_iff b 1 v).1 hv),
    fun v hv ↦ ht v ((isSink_zigzag_iff b 1 v).1 hv),
    fun v h0 h3 ↦ (ho v h0 h3).imp (isSource_zigzag_iff b 2 v).2 (isSink_zigzag_iff b 2 v).2⟩

end SikoraGraph

open SikoraGraph

/-- The heights of the four vertices of the zigzag: `0`, `1/2`, `1/2` and `1`. -/
def zigzagVertexHeight : Fin 4 → I := ![0, lowerHalf 1, lowerHalf 1, 1]

/-- The height of the point `t` of an edge of the zigzag: the first edge rises from `0` to `1/2`,
the second stays at `1/2` and the third rises from `1/2` to `1`. -/
def zigzagEdgeHeight (e : Fin 3) (t : I) : I := ![lowerHalf t, lowerHalf 1, upperHalf t] e

/-- The height `zigzagEdgeHeight e` along an edge of the zigzag is continuous. -/
theorem continuous_zigzagEdgeHeight (e : Fin 3) : Continuous (zigzagEdgeHeight e) := by
  fin_cases e
  · exact continuous_lowerHalf
  · exact continuous_const
  · exact continuous_upperHalf

/-- At the parameter `0`, the height along an edge of the zigzag is the height of the vertex at
which the edge begins. -/
theorem zigzagEdgeHeight_zero (e : Fin 3) :
    zigzagEdgeHeight e 0 = zigzagVertexHeight ((![0, 2, 2] : Fin 3 → Fin 4) e) := by
  fin_cases e
  · exact lowerHalf_zero
  · rfl
  · exact lowerHalf_one.symm

/-- At the parameter `1`, the height along an edge of the zigzag is the height of the vertex at
which the edge ends. -/
theorem zigzagEdgeHeight_one (e : Fin 3) :
    zigzagEdgeHeight e 1 = zigzagVertexHeight ((![1, 1, 3] : Fin 3 → Fin 4) e) := by
  fin_cases e
  · rfl
  · rfl
  · exact upperHalf_one

variable {X : Type u} [TopologicalSpace X]

/-- The zigzag over the point `x₀`: the relative graph in `X × [0, 1]` whose graph is the zigzag,
mapped to `{x₀} × [0, 1]` by the heights of its vertices and edges. -/
def RelGraphRep.zigzag (x₀ : X) (b : Bool) : RelGraphRep X x₀ 2 where
  graph := SikoraGraph.zigzag b
  s := (0 : Fin 4)
  t := (3 : Fin 4)
  isGnPrime := isGnPrime_zigzag b
  map := liftCells (D := SikoraGraph.zigzag b)
    ⟨Sum.elim (fun v ↦ (x₀, zigzagVertexHeight v))
        (Sum.elim (fun a ↦ (x₀, zigzagEdgeHeight a.1 a.2)) fun a ↦ a.1.elim),
      continuous_of_discreteTopology.sumElim (Continuous.sumElim
        (continuous_prod_of_discrete_left.2 fun e ↦
          continuous_const.prodMk (continuous_zigzagEdgeHeight e))
        (continuous_of_discreteTopology.comp continuous_fst))⟩
    fun _ _ h ↦ by
      cases h with
      | src e => exact congrArg (Prod.mk x₀) (zigzagEdgeHeight_zero e)
      | tgt e => exact congrArg (Prod.mk x₀) (zigzagEdgeHeight_one e)
      | loop l => exact l.elim
  map_s := rfl
  map_t := rfl

end Skein

end
