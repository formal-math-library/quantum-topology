/-
The stacking product of classes of relative graphs: the class of `RelGraphRep.stack f g` depends
only on the classes of `f` and `g`.  Used by the tests of the relative graph algebra.
-/
import Canon.Lemmas.Skein.StackingUnique
import Canon.Lemmas.Skein.GraphUnion

universe u

open unitInterval

noncomputable section

namespace Skein

open SikoraGraph CellMap

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ}

namespace RelGraphRep

/-- The relative graph `f` with another map that sends its source to `(x₀, 0)` and its sink to
`(x₀, 1)`. -/
abbrev withMap (f : RelGraphRep X x₀ n) (m : C(f.graph.Realization, X × I))
    (hs : m (f.graph.vertex f.s) = (x₀, 0)) (ht : m (f.graph.vertex f.t) = (x₀, 1)) :
    RelGraphRep X x₀ n :=
  ⟨f.graph, f.s, f.t, f.isGnPrime, m, hs, ht⟩

/-- A relative graph is identified with itself. -/
theorem rel_refl (f : RelGraphRep X x₀ n) :
    ∃ φ : Iso f.graph f.graph, (f.map.comp φ.realize).HomotopicRel f.map
      {f.graph.vertex f.s, f.graph.vertex f.t} := by
  have h : f.map.comp (Iso.refl f.graph).realize = f.map := by
    refine ContinuousMap.ext fun x ↦ ?_
    induction x using Quot.ind with
    | mk c => rcases c with v | ⟨e, t⟩ | ⟨l, t⟩ <;> rfl
  refine ⟨Iso.refl f.graph, ?_⟩
  rw [h]
  exact ContinuousMap.HomotopicRel.refl _

/-- The value at `s` of a map to the space of paths. -/
def evalAt (Y : Type u) [TopologicalSpace Y] (s : I) : C(C(I, Y), Y) :=
  ⟨fun k ↦ k s, continuous_eval_const s⟩

/-- **The stacking product respects homotopies**: the class of the stacking product does not
change when the maps of the two graphs change by homotopies that fix the sources and the
sinks. -/
theorem mk_stack_withMap (f g : RelGraphRep X x₀ n) {mf : C(f.graph.Realization, X × I)}
    {mg : C(g.graph.Realization, X × I)} (hfs : mf (f.graph.vertex f.s) = (x₀, 0))
    (hft : mf (f.graph.vertex f.t) = (x₀, 1)) (hgs : mg (g.graph.vertex g.s) = (x₀, 0))
    (hgt : mg (g.graph.vertex g.t) = (x₀, 1))
    (F : ContinuousMap.HomotopyRel mf f.map {f.graph.vertex f.s, f.graph.vertex f.t})
    (G : ContinuousMap.HomotopyRel mg g.map {g.graph.vertex g.s, g.graph.vertex g.t}) :
    (Quot.mk _ (f.stack g) : RelGraphIn X x₀ n) =
      Quot.mk _ ((f.withMap mf hfs hft).stack (g.withMap mg hgs hgt)) := by
  let cF : C(f.graph.Realization, C(I, X × I)) := ContinuousMap.curry
    ⟨fun p : f.graph.Realization × I ↦
        heightMap ⟨lowerHalf, continuous_lowerHalf⟩ (F (p.2, p.1)),
      (ContinuousMap.continuous _).comp (F.continuous.comp continuous_swap)⟩
  let cG : C(g.graph.Realization, C(I, X × I)) := ContinuousMap.curry
    ⟨fun p : g.graph.Realization × I ↦
        heightMap ⟨upperHalf, continuous_upperHalf⟩ (G (p.2, p.1)),
      (ContinuousMap.continuous _).comp (G.continuous.comp continuous_swap)⟩
  have hS : sumMap cF cG ((f.graph.sum g.graph).vertex
        ((f.graph.sum g.graph).tgt (Sum.inl f.lastEdge))) =
      sumMap cF cG ((f.graph.sum g.graph).vertex
        ((f.graph.sum g.graph).src (Sum.inr g.firstEdge))) := by
    refine ContinuousMap.ext fun s ↦ ?_
    change heightMap _ (F (s, f.graph.vertex (f.graph.tgt f.lastEdge))) =
      heightMap _ (G (s, g.graph.vertex (g.graph.src g.firstEdge)))
    rw [f.tgt_lastEdge, g.src_firstEdge, F.eq_fst s (Or.inr rfl), G.eq_fst s (Or.inl rfl), hft,
      hgs]
    exact congrArg (Prod.mk x₀) lowerHalf_one
  have h0 : (evalAt (X × I) 0).comp (sumMap cF cG) =
      (f.withMap mf hfs hft).stackSumMap (g.withMap mg hgs hgt) := by
    refine ContinuousMap.ext fun x ↦ ?_
    induction x using Quot.ind with
    | mk c =>
      rcases c with (v | v) | ⟨e | e, t⟩ | ⟨l | l, t⟩
      · exact congrArg (heightMap _) (F.apply_zero _)
      · exact congrArg (heightMap _) (G.apply_zero _)
      · exact congrArg (heightMap _) (F.apply_zero _)
      · exact congrArg (heightMap _) (G.apply_zero _)
      · exact congrArg (heightMap _) (F.apply_zero _)
      · exact congrArg (heightMap _) (G.apply_zero _)
  have h1 : (evalAt (X × I) 1).comp (sumMap cF cG) = f.stackSumMap g := by
    refine ContinuousMap.ext fun x ↦ ?_
    induction x using Quot.ind with
    | mk c =>
      rcases c with (v | v) | ⟨e | e, t⟩ | ⟨l | l, t⟩
      · exact congrArg (heightMap _) (F.apply_one _)
      · exact congrArg (heightMap _) (G.apply_one _)
      · exact congrArg (heightMap _) (F.apply_one _)
      · exact congrArg (heightMap _) (G.apply_one _)
      · exact congrArg (heightMap _) (F.apply_one _)
      · exact congrArg (heightMap _) (G.apply_one _)
  have hK0 : (evalAt (X × I) 0).comp (f.joinMap g (sumMap cF cG) hS) =
      ((f.withMap mf hfs hft).stack (g.withMap mg hgs hgt)).map :=
    (f.comp_joinMap g (sumMap cF cG) hS (evalAt (X × I) 0)).trans
      (f.joinMap_congr g _ h0 _)
  have hK1 : (evalAt (X × I) 1).comp (f.joinMap g (sumMap cF cG) hS) = (f.stack g).map :=
    (f.comp_joinMap g (sumMap cF cG) hS (evalAt (X × I) 1)).trans
      (f.joinMap_congr g _ h1 _)
  refine Quot.sound ⟨Iso.refl (f.stackGraph g),
    ⟨⟨⟨(f.joinMap g (sumMap cF cG) hS).uncurry.comp ⟨Prod.swap, continuous_swap⟩, ?_, ?_⟩, ?_⟩⟩⟩
  · intro x
    refine (congrFun (congrArg DFunLike.coe hK0) x).trans ?_
    induction x using Quot.ind with
    | mk c => rcases c with v | ⟨e, t⟩ | ⟨l, t⟩ <;> rfl
  · intro x
    exact congrFun (congrArg DFunLike.coe hK1) x
  · rintro s x (rfl | rfl)
    · change heightMap _ (F (s, f.graph.vertex f.s)) = heightMap _ (mf (f.graph.vertex f.s))
      rw [F.eq_fst s (Or.inl rfl)]
    · change heightMap _ (G (s, g.graph.vertex g.t)) = heightMap _ (mg (g.graph.vertex g.t))
      rw [G.eq_fst s (Or.inr rfl)]

section StackIso

variable {f f' g g' : RelGraphRep X x₀ n} (ψ : Iso f.graph f'.graph) (χ : Iso g.graph g'.graph)

/-- For isomorphisms `ψ`, `χ` of the graphs, a vertex of the disjoint sum is neither the sink of `f`
nor the source of `g` if and only if its image under `Sum.map ψ.V χ.V` is neither the sink of `f'`
nor the source of `g'`. -/
theorem sumMap_mem_iff (u : f.graph.V ⊕ g.graph.V) :
    u ∉ ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) ↔
      Sum.map ψ.V χ.V u ∉ ({.inl f'.t, .inr g'.s} : Set (f'.graph.V ⊕ g'.graph.V)) := by
  refine not_congr (or_congr ?_ ?_)
  · rw [← iso_t ψ]
    exact (Sum.map_injective.2 ⟨ψ.V.injective, χ.V.injective⟩).eq_iff.symm
  · rw [← iso_s χ]
    exact (Sum.map_injective.2 ⟨ψ.V.injective, χ.V.injective⟩).eq_iff.symm

/-- For isomorphisms `ψ`, `χ` of the graphs, an edge of the disjoint sum is not the first edge of
`g` if and only if its image under `Sum.map ψ.E χ.E` is not the first edge of `g'`. -/
theorem sumMap_ne_iff (e : f.graph.E ⊕ g.graph.E) :
    e ≠ .inr g.firstEdge ↔ Sum.map ψ.E χ.E e ≠ .inr g'.firstEdge := by
  refine not_congr ?_
  rw [← iso_firstEdge χ]
  exact (Sum.map_injective.2 ⟨ψ.E.injective, χ.E.injective⟩).eq_iff.symm

/-- The edges of the stacking product correspond under isomorphisms of the two graphs. -/
def stackEdgeEquiv : (f.stackGraph g).E ≃ (f'.stackGraph g').E :=
  (Equiv.sumCongr ψ.E χ.E).subtypeEquiv (sumMap_ne_iff ψ χ)

/-- The maps `stackEdge` of two stacking products correspond under the bijection `stackEdgeEquiv ψ
χ` of their edges and the map `Sum.map ψ.E χ.E`. -/
theorem stackEdge_stackEdgeEquiv (b : Bool) (e : (f.stackGraph g).E) :
    f'.stackEdge g' b (stackEdgeEquiv ψ χ e) = Sum.map ψ.E χ.E (f.stackEdge g b e) := by
  classical
  cases b
  · rfl
  · by_cases he : e.1 = .inl f.lastEdge
    · have he' : (stackEdgeEquiv ψ χ e).1 = .inl f'.lastEdge := by
        rw [← iso_lastEdge ψ]
        exact congrArg (Sum.map ψ.E χ.E) he
      rw [f'.stackEdge_true_of_eq g' he', f.stackEdge_true_of_eq g he, ← iso_firstEdge χ]
      rfl
    · have he' : (stackEdgeEquiv ψ χ e).1 ≠ .inl f'.lastEdge := by
        rw [← iso_lastEdge ψ]
        exact fun h ↦ he (Sum.map_injective.2 ⟨ψ.E.injective, χ.E.injective⟩ h)
      rw [f'.stackEdge_true_of_ne g' he', f.stackEdge_true_of_ne g he]
      rfl

/-- The isomorphism of the graphs of two stacking products given by isomorphisms of the graphs of
the factors. -/
def stackIso : Iso (f.stackGraph g) (f'.stackGraph g') where
  V := (Equiv.sumCongr ψ.V χ.V).subtypeEquiv (sumMap_mem_iff ψ χ)
  E := stackEdgeEquiv ψ χ
  L := Equiv.sumCongr ψ.L χ.L
  src_comm e := Subtype.ext (by
    change f'.endVertex g' false (f'.stackEdge g' false (stackEdgeEquiv ψ χ e)) =
      Sum.map ψ.V χ.V (f.endVertex g false (f.stackEdge g false e))
    rw [stackEdge_stackEdgeEquiv]
    rcases f.stackEdge g false e with a | a
    · exact congrArg Sum.inl (ψ.src_comm a)
    · exact congrArg Sum.inr (χ.src_comm a))
  tgt_comm e := Subtype.ext (by
    change f'.endVertex g' true (f'.stackEdge g' true (stackEdgeEquiv ψ χ e)) =
      Sum.map ψ.V χ.V (f.endVertex g true (f.stackEdge g true e))
    rw [stackEdge_stackEdgeEquiv]
    rcases f.stackEdge g true e with a | a
    · exact congrArg Sum.inl (ψ.tgt_comm a)
    · exact congrArg Sum.inr (χ.tgt_comm a))
  index_comm p := by
    obtain ⟨e, b⟩ := p
    change (f'.graph.sum g'.graph).incidenceIndex (f'.stackEdge g' b (stackEdgeEquiv ψ χ e), b) =
      (f.graph.sum g.graph).incidenceIndex (f.stackEdge g b e, b)
    rw [stackEdge_stackEdgeEquiv]
    rcases f.stackEdge g b e with a | a
    · exact ψ.index_comm (a, b)
    · exact χ.index_comm (a, b)

/-- **The stacking product respects isomorphisms**: the stacking product of two relative graphs
whose maps are the maps of `f'` and `g'` after isomorphisms of graphs has the class of the
stacking product of `f'` and `g'`. -/
theorem mk_stack_eq_of_iso (hfs : (f'.map.comp ψ.realize) (f.graph.vertex f.s) = (x₀, 0))
    (hft : (f'.map.comp ψ.realize) (f.graph.vertex f.t) = (x₀, 1))
    (hgs : (g'.map.comp χ.realize) (g.graph.vertex g.s) = (x₀, 0))
    (hgt : (g'.map.comp χ.realize) (g.graph.vertex g.t) = (x₀, 1)) :
    (Quot.mk _ ((f.withMap (f'.map.comp ψ.realize) hfs hft).stack
      (g.withMap (g'.map.comp χ.realize) hgs hgt)) : RelGraphIn X x₀ n) =
        Quot.mk _ (f'.stack g') := by
  classical
  refine mk_eq_of_reparam (h := f'.stack g') (stackIso ψ χ) (fun _ ↦ ContinuousMap.id I)
    (fun _ ↦ rfl) (fun _ ↦ rfl) ?_ (fun e u ↦ ?_) ?_
  · rintro ⟨v | v, hv⟩ <;> rfl
  · by_cases he : e.1 = .inl f.lastEdge
    · have he' : (stackEdgeEquiv ψ χ e).1 = .inl f'.lastEdge := by
        rw [← iso_lastEdge ψ]
        exact congrArg (Sum.map ψ.E χ.E) he
      refine (if_pos he).trans (Eq.trans ?_ (if_pos he').symm)
      rcases le_total (u : ℝ) (1 / 2) with hu | hu
      · obtain ⟨t, rfl⟩ := exists_lowerHalf_eq hu
        refine (joinPath_lowerHalf _ _ _ _ t).trans
          (Eq.trans ?_ (f'.joinPath_lowerHalf g' _ _ t).symm)
        exact congrArg (fun a ↦ f'.stackSumMap g' ((f'.graph.sum g'.graph).cellPoint
          (.inl (.inl a)) t)) (iso_lastEdge ψ)
      · obtain ⟨t, rfl⟩ := exists_upperHalf_eq hu
        refine (joinPath_upperHalf _ _ _ _ t).trans
          (Eq.trans ?_ (f'.joinPath_upperHalf g' _ _ t).symm)
        exact congrArg (fun a ↦ f'.stackSumMap g' ((f'.graph.sum g'.graph).cellPoint
          (.inl (.inr a)) t)) (iso_firstEdge χ)
    · have he' : (stackEdgeEquiv ψ χ e).1 ≠ .inl f'.lastEdge := by
        rw [← iso_lastEdge ψ]
        exact fun h ↦ he (Sum.map_injective.2 ⟨ψ.E.injective, χ.E.injective⟩ h)
      refine (if_neg he).trans (Eq.trans ?_ (if_neg he').symm)
      obtain ⟨a | a, ha⟩ := e <;> rfl
  · rintro (l | l) u <;> rfl

end StackIso

/-- **The stacking product is well defined on classes**: if `f` is identified with `f'` and `g`
with `g'`, then the stacking products `f.stack g` and `f'.stack g'` have the same class. -/
theorem mk_stack_congr {f f' g g' : RelGraphRep X x₀ n}
    (hf : ∃ φ : Iso f.graph f'.graph, (f'.map.comp φ.realize).HomotopicRel f.map
      {f.graph.vertex f.s, f.graph.vertex f.t})
    (hg : ∃ φ : Iso g.graph g'.graph, (g'.map.comp φ.realize).HomotopicRel g.map
      {g.graph.vertex g.s, g.graph.vertex g.t}) :
    (Quot.mk _ (f.stack g) : RelGraphIn X x₀ n) = Quot.mk _ (f'.stack g') := by
  obtain ⟨ψ, ⟨F⟩⟩ := hf
  obtain ⟨χ, ⟨G⟩⟩ := hg
  have hfs : (f'.map.comp ψ.realize) (f.graph.vertex f.s) = (x₀, 0) :=
    (congrArg (fun v ↦ f'.map (f'.graph.vertex v)) (iso_s ψ)).trans f'.map_s
  have hft : (f'.map.comp ψ.realize) (f.graph.vertex f.t) = (x₀, 1) :=
    (congrArg (fun v ↦ f'.map (f'.graph.vertex v)) (iso_t ψ)).trans f'.map_t
  have hgs : (g'.map.comp χ.realize) (g.graph.vertex g.s) = (x₀, 0) :=
    (congrArg (fun v ↦ g'.map (g'.graph.vertex v)) (iso_s χ)).trans g'.map_s
  have hgt : (g'.map.comp χ.realize) (g.graph.vertex g.t) = (x₀, 1) :=
    (congrArg (fun v ↦ g'.map (g'.graph.vertex v)) (iso_t χ)).trans g'.map_t
  exact (mk_stack_withMap f g hfs hft hgs hgt F G).trans (mk_stack_eq_of_iso ψ χ hfs hft hgs hgt)

end RelGraphRep

/-- The stacking product of two classes of relative graphs: the class of the stacking product of
representatives. -/
def RelGraphIn.stack (c d : RelGraphIn X x₀ n) : RelGraphIn X x₀ n :=
  Quot.lift₂ (fun f g : RelGraphRep X x₀ n ↦ (Quot.mk _ (f.stack g) : RelGraphIn X x₀ n))
    (fun f _ _ hg ↦ RelGraphRep.mk_stack_congr f.rel_refl hg)
    (fun _ _ g hf ↦ RelGraphRep.mk_stack_congr hf g.rel_refl) c d

/-- The class of a stacking product of `f` and `g` is the stacking product of the classes of `f`
and `g`. -/
theorem RelGraphIn.mk_eq_stack_of_isStackingOf {f g h : RelGraphRep X x₀ n}
    (hst : IsStackingOf f g h) :
    (Quot.mk _ h : RelGraphIn X x₀ n) = RelGraphIn.stack (Quot.mk _ f) (Quot.mk _ g) :=
  (RelGraphRep.mk_stack_eq_of_isStackingOf hst).symm

end Skein

end
