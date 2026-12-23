/-
Graphs in a space used in the examples for the families of skein related
graphs: the graph with two vertices and `n` edges along given
paths, a single vertex, the straight edge, and a relative graph with a graph beside it.
-/
import Canon.Lemmas.Skein.GraphSum

universe u

open unitInterval

namespace Skein

namespace SikoraGraph

variable {D D' : SikoraGraph}

/-- A vertex of `D` is an `n`-valent source of the disjoint sum `D.sum D'` if and only if it is an
`n`-valent source of `D`. -/
theorem isSource_sum_inl_iff {n : ℕ} {v : D.V} :
    (D.sum D').IsSource n (Sum.inl v) ↔ D.IsSource n v := by
  refine ⟨fun h ↦ ⟨?_, fun e he ↦ h.2 (Sum.inl e) (congrArg Sum.inl he)⟩, isSource_sum_inl⟩
  have hS : {e : D.E ⊕ D'.E | Sum.map D.src D'.src e = Sum.inl v} =
      Sum.inl '' {e : D.E | D.src e = v} := by
    ext e
    rcases e with e | e <;> simp
  have h1 : Set.ncard {e : D.E ⊕ D'.E | Sum.map D.src D'.src e = Sum.inl v} = n := h.1
  rwa [hS, Set.ncard_image_of_injective _ Sum.inl_injective] at h1

/-- A vertex of `D'` is an `n`-valent source of the disjoint sum `D.sum D'` if and only if it is an
`n`-valent source of `D'`. -/
theorem isSource_sum_inr_iff {n : ℕ} {v : D'.V} :
    (D.sum D').IsSource n (Sum.inr v) ↔ D'.IsSource n v := by
  refine ⟨fun h ↦ ⟨?_, fun e he ↦ h.2 (Sum.inr e) (congrArg Sum.inr he)⟩, isSource_sum_inr⟩
  have hS : {e : D.E ⊕ D'.E | Sum.map D.src D'.src e = Sum.inr v} =
      Sum.inr '' {e : D'.E | D'.src e = v} := by
    ext e
    rcases e with e | e <;> simp
  have h1 : Set.ncard {e : D.E ⊕ D'.E | Sum.map D.src D'.src e = Sum.inr v} = n := h.1
  rwa [hS, Set.ncard_image_of_injective _ Sum.inr_injective] at h1

/-- A vertex of `D` is an `n`-valent sink of the disjoint sum `D.sum D'` if and only if it is an
`n`-valent sink of `D`. -/
theorem isSink_sum_inl_iff {n : ℕ} {v : D.V} :
    (D.sum D').IsSink n (Sum.inl v) ↔ D.IsSink n v := by
  refine ⟨fun h ↦ ⟨?_, fun e he ↦ h.2 (Sum.inl e) (congrArg Sum.inl he)⟩, isSink_sum_inl⟩
  have hS : {e : D.E ⊕ D'.E | Sum.map D.tgt D'.tgt e = Sum.inl v} =
      Sum.inl '' {e : D.E | D.tgt e = v} := by
    ext e
    rcases e with e | e <;> simp
  have h1 : Set.ncard {e : D.E ⊕ D'.E | Sum.map D.tgt D'.tgt e = Sum.inl v} = n := h.1
  rwa [hS, Set.ncard_image_of_injective _ Sum.inl_injective] at h1

/-- A vertex of `D'` is an `n`-valent sink of the disjoint sum `D.sum D'` if and only if it is an
`n`-valent sink of `D'`. -/
theorem isSink_sum_inr_iff {n : ℕ} {v : D'.V} :
    (D.sum D').IsSink n (Sum.inr v) ↔ D'.IsSink n v := by
  refine ⟨fun h ↦ ⟨?_, fun e he ↦ h.2 (Sum.inr e) (congrArg Sum.inr he)⟩, isSink_sum_inr⟩
  have hS : {e : D.E ⊕ D'.E | Sum.map D.tgt D'.tgt e = Sum.inr v} =
      Sum.inr '' {e : D'.E | D'.tgt e = v} := by
    ext e
    rcases e with e | e <;> simp
  have h1 : Set.ncard {e : D.E ⊕ D'.E | Sum.map D.tgt D'.tgt e = Sum.inr v} = n := h.1
  rwa [hS, Set.ncard_image_of_injective _ Sum.inr_injective] at h1

/-- A vertex is not at once a source with an edge and a sink. -/
theorem not_isSink_of_isSource {k n : ℕ} {v : D.V} (h : D.IsSource (k + 1) v) :
    ¬ D.IsSink n v := by
  intro h'
  have hne : {e | D.src e = v}.Nonempty := by
    rw [← Set.ncard_pos, h.1]
    exact Nat.succ_pos k
  obtain ⟨e, he⟩ := hne
  exact h'.2 e he

variable {Y : Type u} [TopologicalSpace Y]

/-- The map of cells of the disjoint sum of two graphs given by a map of each. -/
def sumCells (m : C(D.Realization, Y)) (m' : C(D'.Realization, Y)) : (D.sum D').Cells → Y :=
  Sum.elim
    (Sum.elim (fun v ↦ m (Quot.mk _ (.inl v))) fun v ↦ m' (Quot.mk _ (.inl v)))
    (Sum.elim
      (fun a ↦ Sum.elim (fun e ↦ m (Quot.mk _ (.inr (.inl (e, a.2)))))
        (fun e ↦ m' (Quot.mk _ (.inr (.inl (e, a.2))))) a.1)
      fun a ↦ Sum.elim (fun l ↦ m (Quot.mk _ (.inr (.inr (l, a.2)))))
        (fun l ↦ m' (Quot.mk _ (.inr (.inr (l, a.2))))) a.1)

/-- The map `sumCells m m'` of the cells of the disjoint sum of two graphs is continuous. -/
theorem continuous_sumCells (m : C(D.Realization, Y)) (m' : C(D'.Realization, Y)) :
    Continuous (sumCells m m') := by
  refine continuous_of_discreteTopology.sumElim (Continuous.sumElim ?_ ?_)
  · refine continuous_prod_of_discrete_left.2 ?_
    rintro (e | e)
    · exact m.continuous.comp (continuous_quot_mk.comp (continuous_inr.comp
        (continuous_inl.comp (continuous_const.prodMk continuous_id))))
    · exact m'.continuous.comp (continuous_quot_mk.comp (continuous_inr.comp
        (continuous_inl.comp (continuous_const.prodMk continuous_id))))
  · refine continuous_prod_of_discrete_left.2 ?_
    rintro (l | l)
    · exact m.continuous.comp (continuous_quot_mk.comp (continuous_inr.comp
        (continuous_inr.comp (continuous_const.prodMk continuous_id))))
    · exact m'.continuous.comp (continuous_quot_mk.comp (continuous_inr.comp
        (continuous_inr.comp (continuous_const.prodMk continuous_id))))

/-- The map of the disjoint sum of two graphs that restricts to `m` on the first and to `m'` on
the second. -/
def sumMap (m : C(D.Realization, Y)) (m' : C(D'.Realization, Y)) :
    C((D.sum D').Realization, Y) :=
  liftCells (D := D.sum D') ⟨sumCells m m', continuous_sumCells m m'⟩ <| by
    intro a b h
    cases h with
    | src e =>
      rcases e with e | e
      · exact congrArg m (Quot.sound (Glue.src e))
      · exact congrArg m' (Quot.sound (Glue.src e))
    | tgt e =>
      rcases e with e | e
      · exact congrArg m (Quot.sound (Glue.tgt e))
      · exact congrArg m' (Quot.sound (Glue.tgt e))
    | loop l =>
      rcases l with l | l
      · exact congrArg m (Quot.sound (Glue.loop l))
      · exact congrArg m' (Quot.sound (Glue.loop l))

/-- The graph with one vertex and no edge. -/
def point : SikoraGraph := ofSubsingleton Unit Empty Empty Empty.elim Empty.elim
  fun _ h ↦ h.1.elim

end SikoraGraph

open SikoraGraph

variable {X : Type u} [TopologicalSpace X]

/-- The graph in `X` with two vertices and `n` edges from the first to the second, the edge `i`
running along the path `p i`. -/
def GraphRep.thetaPaths {n : ℕ} {x y : X} (p : Fin n → Path x y) : GraphRep X n where
  graph := SikoraGraph.theta n
  isGn := (GraphRep.theta n x).isGn
  map := liftCells (D := SikoraGraph.theta n)
    ⟨Sum.elim (fun v ↦ bif v then y else x) (Sum.elim (fun a ↦ p a.1 a.2) fun a ↦ a.1.elim),
      continuous_of_discreteTopology.sumElim (Continuous.sumElim
        (continuous_prod_of_discrete_left.2 fun e ↦ (p e).continuous)
        (continuous_of_discreteTopology.comp continuous_fst))⟩
    fun _ _ h ↦ by
      cases h with
      | src e => exact (p e).source
      | tgt e => exact (p e).target
      | loop l => exact l.elim

/-- The graph in `X` that consists of a single vertex at the point `x`; the vertex is a
`0`-valent source and a `0`-valent sink. -/
def GraphRep.point (x : X) : GraphRep X 0 where
  graph := SikoraGraph.point
  isGn v := Or.inl ⟨by
    have h : {e : SikoraGraph.point.E | SikoraGraph.point.src e = v} = ∅ :=
      Set.eq_empty_of_forall_notMem fun e _ ↦ e.elim
    rw [h, Set.ncard_empty], fun e ↦ e.elim⟩
  map := liftCells (D := SikoraGraph.point)
    ⟨Sum.elim (fun _ ↦ x) (Sum.elim (fun a ↦ a.1.elim) fun a ↦ a.1.elim),
      continuous_of_discreteTopology.sumElim ((continuous_of_discreteTopology.comp
        continuous_fst).sumElim (continuous_of_discreteTopology.comp continuous_fst))⟩
    fun _ _ h ↦ by
      cases h with
      | src e => exact e.elim
      | tgt e => exact e.elim
      | loop l => exact l.elim

/-- The graph with one edge has one 1-valent source, one 1-valent sink and no other vertex. -/
theorem SikoraGraph.isGnPrime_interval (n : ℕ) : interval.IsGnPrime n false true := by
  constructor <;> (try intro v) <;> (try cases v) <;>
    simp only [IsSource, IsSink, interval, ofSubsingleton, Set.ofPred_true, Set.ofPred_false,
      Set.ncard_univ, Set.ncard_empty, Nat.card_eq_fintype_card, Fintype.card_unique, ne_eq,
      Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, not_true_eq_false,
      implies_true, and_self, imp_self, zero_ne_one, forall_const, and_true, and_false,
      or_false, false_or, IsEmpty.forall_iff]

/-- The straight edge: the relative graph with one edge, the point `t` of the edge going to
`(x₀, t)`. -/
def RelGraphRep.straight (x₀ : X) (n : ℕ) : RelGraphRep X x₀ n where
  graph := interval
  s := false
  t := true
  isGnPrime := SikoraGraph.isGnPrime_interval n
  map := liftCells (D := interval) ⟨Sum.elim (fun v ↦ (x₀, bif v then 1 else 0))
    (Sum.elim (fun a ↦ (x₀, a.2)) fun a ↦ a.1.elim), continuous_of_discreteTopology.sumElim
      ((continuous_const.prodMk continuous_snd).sumElim
        (continuous_of_discreteTopology.comp continuous_fst))⟩ fun _ _ h ↦ by
    cases h with
    | src e => rfl
    | tgt e => rfl
    | loop l => exact l.elim
  map_s := rfl
  map_t := rfl

/-- A relative graph with a graph in `X × [0, 1]` beside it, all of whose vertices are `n`-valent
sources or sinks, for `n ≠ 1`: the disjoint sum of the two graphs, with the source and the sink of
the relative graph. -/
def RelGraphRep.beside {x₀ : X} {n : ℕ} (f : RelGraphRep X x₀ n) (g : GraphRep (X × I) n)
    (hn : n ≠ 1) : RelGraphRep X x₀ n where
  graph := f.graph.sum g.graph
  s := .inl f.s
  t := .inl f.t
  isGnPrime := by
    refine ⟨isSource_sum_inl f.isGnPrime.source, isSink_sum_inl f.isGnPrime.sink, ?_, ?_, ?_⟩
    · rintro (v | v) hv
      · exact congrArg Sum.inl (f.isGnPrime.source_unique v (isSource_sum_inl_iff.1 hv))
      · have hv' := isSource_sum_inr_iff.1 hv
        rcases g.isGn v with h | h
        · exact absurd (h.1.symm.trans hv'.1) hn
        · exact absurd h (not_isSink_of_isSource hv')
    · rintro (v | v) hv
      · exact congrArg Sum.inl (f.isGnPrime.sink_unique v (isSink_sum_inl_iff.1 hv))
      · have hv' := isSink_sum_inr_iff.1 hv
        rcases g.isGn v with h | h
        · have hne : {e | g.graph.tgt e = v}.Nonempty := by
            rw [← Set.ncard_pos, hv'.1]
            exact Nat.one_pos
          obtain ⟨e, he⟩ := hne
          exact absurd he (h.2 e)
        · exact absurd (h.1.symm.trans hv'.1) hn
    · rintro (v | v) hs ht
      · exact (f.isGnPrime.other v (fun h ↦ hs (congrArg Sum.inl h))
          (fun h ↦ ht (congrArg Sum.inl h))).imp isSource_sum_inl isSink_sum_inl
      · exact (g.isGn v).imp isSource_sum_inr isSink_sum_inr
  map := sumMap f.map g.map
  map_s := f.map_s
  map_t := f.map_t

end Skein
