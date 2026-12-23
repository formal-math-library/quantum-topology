/-
The disjoint sum as an operation on the set of graphs in a space: it does not depend on the
representatives, is associative and commutative, and has the empty graph as unit.  Constructions
over `Canon.Lemmas.Skein.GraphSum` used by the tests of the graph algebra.
-/
import Canon.Lemmas.Skein.GraphSum

universe u

open unitInterval

namespace Skein

open SikoraGraph

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- Two maps are homotopic if they are the two ends of a map to the space of paths. -/
theorem homotopic_of_curried {A : Type*} [TopologicalSpace A] (F : C(A, C(I, X)))
    (m₀ m₁ : C(A, X)) (h0 : ∀ x, F x 0 = m₀ x) (h1 : ∀ x, F x 1 = m₁ x) : m₀.Homotopic m₁ :=
  ⟨⟨F.uncurry.comp ⟨Prod.swap, continuous_swap⟩, h0, h1⟩⟩

/-- The identity isomorphism of a graph. -/
def SikoraGraph.Iso.refl (D : SikoraGraph) : Iso D D :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The isomorphism of disjoint sums made of isomorphisms of the summands. -/
def SikoraGraph.Iso.sum {D D' E E' : SikoraGraph} (φ : Iso D D') (ψ : Iso E E') :
    Iso (D.sum E) (D'.sum E') where
  V := Equiv.sumCongr φ.V ψ.V
  E := Equiv.sumCongr φ.E ψ.E
  L := Equiv.sumCongr φ.L ψ.L
  src_comm e := by
    rcases e with e | e
    · exact congrArg Sum.inl (φ.src_comm e)
    · exact congrArg Sum.inr (ψ.src_comm e)
  tgt_comm e := by
    rcases e with e | e
    · exact congrArg Sum.inl (φ.tgt_comm e)
    · exact congrArg Sum.inr (ψ.tgt_comm e)
  index_comm h := by
    rcases h with ⟨e | e, b⟩
    · exact φ.index_comm (e, b)
    · exact ψ.index_comm (e, b)

/-- The isomorphism of graphs that moves the brackets in a disjoint sum of three graphs. -/
def SikoraGraph.sumAssoc (D D' D'' : SikoraGraph) :
    Iso ((D.sum D').sum D'') (D.sum (D'.sum D'')) where
  V := Equiv.sumAssoc D.V D'.V D''.V
  E := Equiv.sumAssoc D.E D'.E D''.E
  L := Equiv.sumAssoc D.L D'.L D''.L
  src_comm e := by rcases e with (e | e) | e <;> rfl
  tgt_comm e := by rcases e with (e | e) | e <;> rfl
  index_comm h := by rcases h with ⟨(e | e) | e, b⟩ <;> rfl

/-- The isomorphism of the disjoint sum of a graph and the empty graph with the graph. -/
def SikoraGraph.sumEmpty (D : SikoraGraph) : Iso (D.sum SikoraGraph.empty) D where
  V := Equiv.sumEmpty D.V Empty
  E := Equiv.sumEmpty D.E Empty
  L := Equiv.sumEmpty D.L Empty
  src_comm e := by
    rcases e with e | e
    · rfl
    · exact e.elim
  tgt_comm e := by
    rcases e with e | e
    · rfl
    · exact e.elim
  index_comm h := by
    rcases h with ⟨e | e, b⟩
    · rfl
    · exact e.elim

/-- A graph in `X` is identified with itself. -/
theorem GraphRep.rel_refl (f : GraphRep X n) :
    ∃ φ : Iso f.graph f.graph, (f.map.comp φ.realize).Homotopic f.map := by
  have h : f.map.comp (Iso.refl f.graph).realize = f.map := by
    ext x
    induction x using Quot.ind with
    | mk c => rcases c with v | ⟨e, t⟩ | ⟨l, t⟩ <;> rfl
  exact ⟨Iso.refl f.graph, ⟨(ContinuousMap.Homotopy.refl f.map).cast h.symm rfl⟩⟩

/-- The disjoint sum respects the identification of graphs in `X`: if `f` is identified with `f'`
and `g` with `g'`, then `f ∪ g` is identified with `f' ∪ g'`. -/
theorem GraphRep.union_congr {f f' g g' : GraphRep X n}
    (hf : ∃ φ : Iso f.graph f'.graph, (f'.map.comp φ.realize).Homotopic f.map)
    (hg : ∃ φ : Iso g.graph g'.graph, (g'.map.comp φ.realize).Homotopic g.map) :
    ∃ φ : Iso (f.union g).graph (f'.union g').graph,
      ((f'.union g').map.comp φ.realize).Homotopic (f.union g).map := by
  obtain ⟨φ, ⟨H⟩⟩ := hf
  obtain ⟨ψ, ⟨H'⟩⟩ := hg
  let fc : GraphRep C(I, X) n :=
    ⟨f.graph, f.isGn, (H.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry⟩
  let gc : GraphRep C(I, X) n :=
    ⟨g.graph, g.isGn, (H'.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry⟩
  refine ⟨φ.sum ψ, homotopic_of_curried (fc.union gc).map _ _ ?_ ?_⟩
  · intro x
    induction x using Quot.ind with
    | mk c =>
      rcases c with (v | v) | ⟨e | e, t⟩ | ⟨l | l, t⟩
      · exact H.apply_zero _
      · exact H'.apply_zero _
      · exact H.apply_zero _
      · exact H'.apply_zero _
      · exact H.apply_zero _
      · exact H'.apply_zero _
  · intro x
    induction x using Quot.ind with
    | mk c =>
      rcases c with (v | v) | ⟨e | e, t⟩ | ⟨l | l, t⟩
      · exact H.apply_one _
      · exact H'.apply_one _
      · exact H.apply_one _
      · exact H'.apply_one _
      · exact H.apply_one _
      · exact H'.apply_one _

/-- The disjoint sums `(f ∪ g) ∪ h` and `f ∪ (g ∪ h)` are the same graph in `X`. -/
theorem GraphRep.union_assoc (f g h : GraphRep X n) :
    (Quot.mk _ ((f.union g).union h) : GraphIn X n) = Quot.mk _ (f.union (g.union h)) := by
  refine Quot.sound ⟨SikoraGraph.sumAssoc f.graph g.graph h.graph, ?_⟩
  have e : (f.union (g.union h)).map.comp (SikoraGraph.sumAssoc f.graph g.graph h.graph).realize =
      ((f.union g).union h).map := by
    ext x
    induction x using Quot.ind with
    | mk c => rcases c with ((v | v) | v) | ⟨(e | e) | e, t⟩ | ⟨(l | l) | l, t⟩ <;> rfl
  exact ⟨(ContinuousMap.Homotopy.refl _).cast e.symm rfl⟩

/-- The disjoint sum of a graph in `X` and the empty graph is the graph. -/
theorem GraphRep.union_empty (f : GraphRep X n) :
    (Quot.mk _ (f.union GraphRep.empty) : GraphIn X n) = Quot.mk _ f := by
  refine Quot.sound ⟨SikoraGraph.sumEmpty f.graph, ?_⟩
  have e : f.map.comp (SikoraGraph.sumEmpty f.graph).realize = (f.union GraphRep.empty).map := by
    ext x
    induction x using Quot.ind with
    | mk c =>
      rcases c with (v | v) | ⟨e | e, t⟩ | ⟨l | l, t⟩
      · rfl
      · exact v.elim
      · rfl
      · exact e.elim
      · rfl
      · exact l.elim
  exact ⟨(ContinuousMap.Homotopy.refl _).cast e.symm rfl⟩

/-- The disjoint sum of two graphs in `X`, as an operation on the set of graphs in `X`: the sum
of the classes of `f` and `g` is the class of `f ∪ g`. -/
def GraphIn.union : GraphIn X n → GraphIn X n → GraphIn X n :=
  Quot.lift₂ (fun f g ↦ Quot.mk _ (f.union g))
    (fun f _ _ hg ↦ Quot.sound (GraphRep.union_congr f.rel_refl hg))
    (fun _ _ g hf ↦ Quot.sound (GraphRep.union_congr hf g.rel_refl))

/-- The set of graphs in `X` is a commutative monoid under the disjoint sum, with the empty graph
as unit. -/
@[reducible]
def GraphIn.commMonoid : CommMonoid (GraphIn X n) where
  mul := GraphIn.union
  one := Quot.mk _ GraphRep.empty
  mul_assoc a b c := by
    induction a using Quot.ind with
    | mk f =>
      induction b using Quot.ind with
      | mk g =>
        induction c using Quot.ind with
        | mk h => exact GraphRep.union_assoc f g h
  mul_comm a b := by
    induction a using Quot.ind with
    | mk f =>
      induction b using Quot.ind with
      | mk g => exact GraphRep.union_comm f g
  mul_one a := by
    induction a using Quot.ind with
    | mk f => exact GraphRep.union_empty f
  one_mul a := by
    induction a using Quot.ind with
    | mk f => exact (GraphRep.union_comm _ f).trans (GraphRep.union_empty f)

end Skein
