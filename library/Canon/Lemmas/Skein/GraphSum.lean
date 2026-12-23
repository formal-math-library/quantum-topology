/-
Disjoint sums of graphs in a space, and graphs without vertices: constructions over
`Canon.Skein.Graph.Basic` and `Canon.Skein.Graph.Sum` used in the examples for the graph algebra.
-/
import Canon.Skein.Graph.Sum

universe u

open unitInterval

namespace Skein

namespace SikoraGraph

variable {D D' : SikoraGraph}

theorem isSource_sum_inl {n : ℕ} {v : D.V} (h : D.IsSource n v) :
    (D.sum D').IsSource n (Sum.inl v) := by
  refine ⟨?_, ?_⟩
  · show Set.ncard {e : D.E ⊕ D'.E | Sum.map D.src D'.src e = Sum.inl v} = n
    have hS : {e : D.E ⊕ D'.E | Sum.map D.src D'.src e = Sum.inl v} =
        Sum.inl '' {e : D.E | D.src e = v} := by
      ext e
      rcases e with e | e <;> simp
    rw [hS, Set.ncard_image_of_injective _ Sum.inl_injective]
    exact h.1
  · rintro (e | e) he
    · exact h.2 e (Sum.inl_injective he)
    · exact Sum.inr_ne_inl he

theorem isSink_sum_inl {n : ℕ} {v : D.V} (h : D.IsSink n v) :
    (D.sum D').IsSink n (Sum.inl v) := by
  refine ⟨?_, ?_⟩
  · show Set.ncard {e : D.E ⊕ D'.E | Sum.map D.tgt D'.tgt e = Sum.inl v} = n
    have hS : {e : D.E ⊕ D'.E | Sum.map D.tgt D'.tgt e = Sum.inl v} =
        Sum.inl '' {e : D.E | D.tgt e = v} := by
      ext e
      rcases e with e | e <;> simp
    rw [hS, Set.ncard_image_of_injective _ Sum.inl_injective]
    exact h.1
  · rintro (e | e) he
    · exact h.2 e (Sum.inl_injective he)
    · exact Sum.inr_ne_inl he

theorem isSource_sum_inr {n : ℕ} {v : D'.V} (h : D'.IsSource n v) :
    (D.sum D').IsSource n (Sum.inr v) := by
  refine ⟨?_, ?_⟩
  · show Set.ncard {e : D.E ⊕ D'.E | Sum.map D.src D'.src e = Sum.inr v} = n
    have hS : {e : D.E ⊕ D'.E | Sum.map D.src D'.src e = Sum.inr v} =
        Sum.inr '' {e : D'.E | D'.src e = v} := by
      ext e
      rcases e with e | e <;> simp
    rw [hS, Set.ncard_image_of_injective _ Sum.inr_injective]
    exact h.1
  · rintro (e | e) he
    · exact Sum.inl_ne_inr he
    · exact h.2 e (Sum.inr_injective he)

theorem isSink_sum_inr {n : ℕ} {v : D'.V} (h : D'.IsSink n v) :
    (D.sum D').IsSink n (Sum.inr v) := by
  refine ⟨?_, ?_⟩
  · show Set.ncard {e : D.E ⊕ D'.E | Sum.map D.tgt D'.tgt e = Sum.inr v} = n
    have hS : {e : D.E ⊕ D'.E | Sum.map D.tgt D'.tgt e = Sum.inr v} =
        Sum.inr '' {e : D'.E | D'.tgt e = v} := by
      ext e
      rcases e with e | e <;> simp
    rw [hS, Set.ncard_image_of_injective _ Sum.inr_injective]
    exact h.1
  · rintro (e | e) he
    · exact Sum.inl_ne_inr he
    · exact h.2 e (Sum.inr_injective he)

/-- The disjoint sum of two graphs whose vertices are `n`-valent sources or sinks is such a
graph. -/
theorem IsGn.sum {n : ℕ} (h : D.IsGn n) (h' : D'.IsGn n) : (D.sum D').IsGn n := by
  rintro (v | v)
  · exact (h v).imp isSource_sum_inl isSink_sum_inl
  · exact (h' v).imp isSource_sum_inr isSink_sum_inr

end SikoraGraph

open SikoraGraph

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- The map of cells of the disjoint sum of two graphs in `X`. -/
def GraphRep.unionCells (f g : GraphRep X n) : (f.graph.sum g.graph).Cells → X :=
  Sum.elim
    (Sum.elim (fun v ↦ f.map (Quot.mk _ (.inl v))) fun v ↦ g.map (Quot.mk _ (.inl v)))
    (Sum.elim
      (fun a ↦ Sum.elim (fun e ↦ f.map (Quot.mk _ (.inr (.inl (e, a.2)))))
        (fun e ↦ g.map (Quot.mk _ (.inr (.inl (e, a.2))))) a.1)
      fun a ↦ Sum.elim (fun l ↦ f.map (Quot.mk _ (.inr (.inr (l, a.2)))))
        (fun l ↦ g.map (Quot.mk _ (.inr (.inr (l, a.2))))) a.1)

theorem GraphRep.continuous_unionCells (f g : GraphRep X n) : Continuous (f.unionCells g) := by
  refine continuous_of_discreteTopology.sumElim (Continuous.sumElim ?_ ?_)
  · refine continuous_prod_of_discrete_left.2 ?_
    rintro (e | e)
    · exact f.map.continuous.comp (continuous_quot_mk.comp (continuous_inr.comp
        (continuous_inl.comp (continuous_const.prodMk continuous_id))))
    · exact g.map.continuous.comp (continuous_quot_mk.comp (continuous_inr.comp
        (continuous_inl.comp (continuous_const.prodMk continuous_id))))
  · refine continuous_prod_of_discrete_left.2 ?_
    rintro (l | l)
    · exact f.map.continuous.comp (continuous_quot_mk.comp (continuous_inr.comp
        (continuous_inr.comp (continuous_const.prodMk continuous_id))))
    · exact g.map.continuous.comp (continuous_quot_mk.comp (continuous_inr.comp
        (continuous_inr.comp (continuous_const.prodMk continuous_id))))

/-- The disjoint sum `f ∪ g` of two graphs in `X`: the map on the disjoint sum of the two graphs
that restricts to `f` on the first and to `g` on the second. -/
def GraphRep.union (f g : GraphRep X n) : GraphRep X n where
  graph := f.graph.sum g.graph
  isGn := f.isGn.sum g.isGn
  map := liftCells (D := f.graph.sum g.graph) ⟨f.unionCells g, f.continuous_unionCells g⟩ <| by
    intro a b h
    cases h with
    | src e =>
      rcases e with e | e
      · exact congrArg f.map (Quot.sound (Glue.src e))
      · exact congrArg g.map (Quot.sound (Glue.src e))
    | tgt e =>
      rcases e with e | e
      · exact congrArg f.map (Quot.sound (Glue.tgt e))
      · exact congrArg g.map (Quot.sound (Glue.tgt e))
    | loop l =>
      rcases l with l | l
      · exact congrArg f.map (Quot.sound (Glue.loop l))
      · exact congrArg g.map (Quot.sound (Glue.loop l))

/-- The empty graph in `X`. -/
def GraphRep.empty : GraphRep X n where
  graph := SikoraGraph.empty
  isGn v := v.elim
  map := liftCells (D := SikoraGraph.empty)
    ⟨Sum.elim (fun v ↦ v.elim) (Sum.elim (fun a ↦ a.1.elim) fun a ↦ a.1.elim),
      continuous_of_discreteTopology.sumElim ((continuous_of_discreteTopology.comp
        continuous_fst).sumElim (continuous_of_discreteTopology.comp continuous_fst))⟩
    fun _ _ h ↦ by
      cases h with
      | src e => exact e.elim
      | tgt e => exact e.elim
      | loop l => exact l.elim

/-- The graph in `X` that consists of the single loop `p` and has no vertex. -/
def GraphRep.loop {x₀ : X} (p : Path x₀ x₀) : GraphRep X n where
  graph := circle
  isGn v := v.elim
  map := circleLoopMap p

/-- The graph in `X` that consists of a single edge along the path `p`: its two vertices are a
`1`-valent source and a `1`-valent sink. -/
def GraphRep.edge {x y : X} (p : Path x y) : GraphRep X 1 where
  graph := interval
  isGn v := by
    cases v <;>
      simp only [IsSource, IsSink, interval, ofSubsingleton, Set.ofPred_true, Set.ofPred_false,
        Set.ncard_univ, Set.ncard_empty, Nat.card_eq_fintype_card, Fintype.card_unique, ne_eq,
        Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, not_true_eq_false,
        implies_true, and_self, zero_ne_one, or_true, true_or]
  map := liftCells (D := interval)
    ⟨Sum.elim (fun v ↦ bif v then y else x) (Sum.elim (fun a ↦ p a.2) fun a ↦ a.1.elim),
      continuous_of_discreteTopology.sumElim ((p.continuous.comp continuous_snd).sumElim
        (continuous_of_discreteTopology.comp continuous_fst))⟩
    fun _ _ h ↦ by
      cases h with
      | src e => exact p.source
      | tgt e => exact p.target
      | loop l => exact l.elim

/-- The graph with two vertices and `n` edges, each running from the first vertex to the second:
the first vertex is an `n`-valent source and the second an `n`-valent sink.  The edge `i` has the
number `i + 1` at both of its ends. -/
def SikoraGraph.theta (n : ℕ) : SikoraGraph where
  V := Bool
  E := Fin n
  L := Empty
  src _ := false
  tgt _ := true
  incidenceIndex h := h.1 + 1
  incidenceIndex_bijOn v := by
    have hS : {h : Fin n × Bool | (bif h.2 then true else false) = v} =
        (fun e : Fin n ↦ (e, v)) '' Set.univ := by
      ext ⟨e, b⟩
      cases b <;> cases v <;> simp
    rw [hS, Set.ncard_image_of_injective _ (Prod.mk_left_injective v), Set.ncard_univ,
      Nat.card_fin]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨e, -, rfl⟩
      exact ⟨Nat.le_add_left 1 _, e.isLt⟩
    · rintro _ ⟨e, -, rfl⟩ _ ⟨e', -, rfl⟩ h
      have h' : e = e' := Fin.ext (Nat.add_right_cancel h)
      rw [h']
    · intro k hk
      exact ⟨(⟨k - 1, by have := hk.1; have := hk.2; omega⟩, v), ⟨_, trivial, rfl⟩,
        Nat.sub_add_cancel hk.1⟩

/-- The graph in `X` with two vertices and `n` edges from the first to the second, all of it
mapped to the point `x₀`. -/
def GraphRep.theta (n : ℕ) (x₀ : X) : GraphRep X n where
  graph := SikoraGraph.theta n
  isGn v := by
    cases v
    · exact Or.inl ⟨by simp [SikoraGraph.theta, Set.ncard_univ], fun _ h ↦ Bool.noConfusion h⟩
    · exact Or.inr ⟨by simp [SikoraGraph.theta, Set.ncard_univ], fun _ h ↦ Bool.noConfusion h⟩
  map := liftCells (D := SikoraGraph.theta n) ⟨fun _ ↦ x₀, continuous_const⟩ fun _ _ _ ↦ rfl

/-- The isomorphism of graphs that exchanges the two summands of a disjoint sum. -/
def SikoraGraph.sumComm (D D' : SikoraGraph) : Iso (D.sum D') (D'.sum D) where
  V := Equiv.sumComm D.V D'.V
  E := Equiv.sumComm D.E D'.E
  L := Equiv.sumComm D.L D'.L
  src_comm e := by rcases e with e | e <;> rfl
  tgt_comm e := by rcases e with e | e <;> rfl
  index_comm h := by rcases h with ⟨e | e, b⟩ <;> rfl

/-- The disjoint sums `f ∪ g` and `g ∪ f` are the same graph in `X`: they differ by the
isomorphism of graphs that exchanges the two summands. -/
theorem GraphRep.union_comm (f g : GraphRep X n) :
    (Quot.mk _ (f.union g) : GraphIn X n) = Quot.mk _ (g.union f) := by
  refine Quot.sound ⟨SikoraGraph.sumComm f.graph g.graph, ?_⟩
  have h : (g.union f).map.comp (SikoraGraph.sumComm f.graph g.graph).realize =
      (f.union g).map := by
    ext x
    induction x using Quot.ind with
    | mk c => rcases c with (v | v) | ⟨e | e, t⟩ | ⟨l | l, t⟩ <;> rfl
  exact ⟨(ContinuousMap.Homotopy.refl (f.union g).map).cast h.symm rfl⟩

/-- Loops that are homotopic as paths are the same graph in `X`. -/
theorem GraphRep.loop_eq_of_homotopic {x₀ : X} {p q : Path x₀ x₀} (h : p.Homotopic q) :
    (Quot.mk _ (GraphRep.loop p) : GraphIn X n) = Quot.mk _ (GraphRep.loop q) := by
  obtain ⟨F⟩ := h.symm
  let G : C(I, C(I, X)) := (F.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry
  let K : C(circle.Realization, C(I, X)) := liftCells (D := circle)
    ⟨Sum.elim (fun v ↦ v.elim) (Sum.elim (fun a ↦ a.1.elim) fun a ↦ G a.2),
      continuous_of_discreteTopology.sumElim ((continuous_of_discreteTopology.comp
        continuous_fst).sumElim (G.continuous.comp continuous_snd))⟩
    fun _ _ h ↦ by
      cases h with
      | src e => exact e.elim
      | tgt e => exact e.elim
      | loop l => exact ContinuousMap.ext fun s ↦ (F.source s).trans (F.target s).symm
  let φ : Iso (circle) (circle) := ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine Quot.sound ⟨φ, ⟨⟨K.uncurry.comp ⟨Prod.swap, continuous_swap⟩, ?_, ?_⟩⟩⟩
  · intro x
    induction x using Quot.ind with
    | mk c =>
      rcases c with v | ⟨e, t⟩ | ⟨l, t⟩
      · exact v.elim
      · exact e.elim
      · exact F.apply_zero t
  · intro x
    induction x using Quot.ind with
    | mk c =>
      rcases c with v | ⟨e, t⟩ | ⟨l, t⟩
      · exact v.elim
      · exact e.elim
      · exact F.apply_one t

/-- The equivalence relation generated by the empty relation is equality. -/
theorem eq_of_eqvGen_false {α : Type*} {a b : α} (h : Relation.EqvGen (fun _ _ : α ↦ False) a b) :
    a = b := by
  induction h with
  | rel _ _ h => exact h.elim
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Skein
