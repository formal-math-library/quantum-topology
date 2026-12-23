/-
The class of a relative graph does not change under a reparametrisation of its edges, and the
class of a stacking product of two relative graphs is unique: every stacking product of `f` and
`g` has the class of `RelGraphRep.stack f g`.  Used by the tests of the relative graph algebra.
-/
import Canon.Lemmas.Skein.Stacking

universe u

open unitInterval

noncomputable section

namespace Skein

open SikoraGraph CellMap

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ}

namespace RelGraphRep

/-- Two relative graphs have the same class if an isomorphism of their graphs carries the map of
the first to the map of the second up to a reparametrisation of every edge that fixes its two
ends. -/
theorem mk_eq_of_reparam {h h' : RelGraphRep X x₀ n} (φ : Iso h'.graph h.graph)
    (ρ : h'.graph.E → C(I, I)) (hρ0 : ∀ a, ρ a 0 = 0) (hρ1 : ∀ a, ρ a 1 = 1)
    (hV : ∀ v, h'.map (h'.graph.vertex v) = h.map (h.graph.vertex (φ.V v)))
    (hE : ∀ a u, h'.map (h'.graph.cellPoint (.inl a) u) =
      h.map (h.graph.cellPoint (.inl (φ.E a)) (ρ a u)))
    (hL : ∀ l u, h'.map (h'.graph.cellPoint (.inr l) u) =
      h.map (h.graph.cellPoint (.inr (φ.L l)) u)) :
    (Quot.mk _ h' : RelGraphIn X x₀ n) = Quot.mk _ h := by
  let F : ∀ a : h'.graph.E, Path.Homotopy (edgePath h.map (φ.E a))
      ((edgePath h.map (φ.E a)).reparam (ρ a) (ρ a).continuous (hρ0 a) (hρ1 a)) :=
    fun a ↦ Path.Homotopy.reparam _ _ _ _ _
  let G : h'.graph.E → C(I, C(I, X × I)) := fun a ↦ ContinuousMap.curry
    ⟨fun us : I × I ↦ F a (us.2, us.1), (F a).continuous.comp continuous_swap⟩
  let K : C(h'.graph.Realization, C(I, X × I)) := liftCells (D := h'.graph)
    ⟨Sum.elim (fun v ↦ ContinuousMap.const I (h.map (h.graph.vertex (φ.V v))))
        (Sum.elim (fun a ↦ G a.1 a.2)
          fun a ↦ ContinuousMap.const I (h.map (h.graph.cellPoint (.inr (φ.L a.1)) a.2))),
      continuous_of_discreteTopology.sumElim (Continuous.sumElim
        (continuous_prod_of_discrete_left.2 fun a ↦ (G a).continuous)
        (continuous_prod_of_discrete_left.2 fun l ↦ ContinuousMap.continuous_const'.comp
          (h.map.continuous.comp (continuous_cellPoint (.inr (φ.L l))))))⟩
    fun _ _ hg ↦ by
      cases hg with
      | src e =>
        exact ContinuousMap.ext fun s ↦ ((F e).source s).trans
          (congrArg (fun v ↦ h.map (h.graph.vertex v)) (φ.src_comm e))
      | tgt e =>
        exact ContinuousMap.ext fun s ↦ ((F e).target s).trans
          (congrArg (fun v ↦ h.map (h.graph.vertex v)) (φ.tgt_comm e))
      | loop l =>
        exact congrArg (fun p ↦ ContinuousMap.const I (h.map p))
          (Quot.sound (Glue.loop (φ.L l)))
  refine Quot.sound ⟨φ, ⟨⟨⟨K.uncurry.comp ⟨Prod.swap, continuous_swap⟩, ?_, ?_⟩, ?_⟩⟩⟩
  · intro x
    induction x using Quot.ind with
    | mk c =>
      rcases c with v | ⟨e, t⟩ | ⟨l, t⟩
      · rfl
      · exact (F e).apply_zero t
      · rfl
  · intro x
    induction x using Quot.ind with
    | mk c =>
      rcases c with v | ⟨e, t⟩ | ⟨l, t⟩
      · exact (hV v).symm
      · exact ((F e).apply_one t).trans (hE e t).symm
      · exact (hL l t).symm
  · rintro t x (rfl | rfl) <;> rfl

variable (f g : RelGraphRep X x₀ n)

/-- Edges of the disjoint sum that are joined through a chain lie on the same edge of the
stacking product. -/
theorem stackStrand_eq_of_eqvGen {e e' : f.graph.E ⊕ g.graph.E}
    (h : Relation.EqvGen (fun e e' : f.graph.E ⊕ g.graph.E ↦
      Sum.map f.graph.tgt g.graph.tgt e = .inl f.t ∧
        Sum.map f.graph.src g.graph.src e' = .inr g.s) e e') :
    f.stackStrand g e = f.stackStrand g e' := by
  induction h with
  | rel e e' hJ =>
    rw [f.eq_inl_lastEdge g hJ.1, f.eq_inr_firstEdge g hJ.2, f.stackStrand_firstEdge g]
    exact f.stackStrand_of_ne g Sum.inl_ne_inr
  | refl e => rfl
  | symm e e' _ ih => exact ih.symm
  | trans e e' e'' _ _ ih ih' => exact ih.trans ih'

variable {f g}

/-- The class of a graph described by the data of a stacking product, in terms of the disjoint
sum of the two graphs. -/
theorem mk_stack_eq_of_regluing {h : RelGraphRep X x₀ n}
    (vert : h.graph.V ≃
      {u : f.graph.V ⊕ g.graph.V // u ∉ ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V))})
    (strand : f.graph.E ⊕ g.graph.E → h.graph.E ⊕ h.graph.L)
    (param : f.graph.E ⊕ g.graph.E → I → I) (loop : f.graph.L ⊕ g.graph.L → h.graph.L)
    (h1 : ∀ e, Continuous (param e)) (h2 : Function.Injective loop)
    (h4 : ∀ a s, (∃ e t, strand e = a ∧ param e t = s) ∨ ∃ l, a = .inr (loop l))
    (h6 : ∀ e e', strand e = strand e' → Relation.EqvGen (fun e e' : f.graph.E ⊕ g.graph.E ↦
      Sum.map f.graph.tgt g.graph.tgt e = .inl f.t ∧
        Sum.map f.graph.src g.graph.src e' = .inr g.s) e e')
    (h7 : ∀ e e', Sum.map f.graph.tgt g.graph.tgt e = .inl f.t ∧
      Sum.map f.graph.src g.graph.src e' = .inr g.s → strand e = strand e' ∧
        (param e 1 = param e' 0 ∨ (strand e).isRight ∧ param e 1 = 1 ∧ param e' 0 = 0))
    (h8 : ∀ e, Sum.map f.graph.src g.graph.src e ∉
      ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) → ∃ a, strand e = .inl a ∧
        param e 0 = 0 ∧ (vert (h.graph.src a)).1 = Sum.map f.graph.src g.graph.src e ∧
          h.graph.incidenceIndex (a, false) = (f.graph.sum g.graph).incidenceIndex (e, false))
    (h9 : ∀ e, Sum.map f.graph.tgt g.graph.tgt e ∉
      ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) → ∃ a, strand e = .inl a ∧
        param e 1 = 1 ∧ (vert (h.graph.tgt a)).1 = Sum.map f.graph.tgt g.graph.tgt e ∧
          h.graph.incidenceIndex (a, true) = (f.graph.sum g.graph).incidenceIndex (e, true))
    (h10 : ∀ w, h.map (h.graph.vertex w) =
      f.stackSumMap g ((f.graph.sum g.graph).vertex (vert w).1))
    (h11 : ∀ e t, h.map (h.graph.cellPoint (strand e) (param e t)) =
      f.stackSumMap g ((f.graph.sum g.graph).cellPoint (.inl e) t))
    (h12 : ∀ l t, h.map (h.graph.cellPoint (.inr (loop l)) t) =
      f.stackSumMap g ((f.graph.sum g.graph).cellPoint (.inr l) t)) :
    (Quot.mk _ (f.stack g) : RelGraphIn X x₀ n) = Quot.mk _ h := by
  classical
  -- the data at the two ends of an edge of the stacking product
  have hend : ∀ (b : Bool) (e' : (f.stackGraph g).E), ∃ a,
      strand (f.stackEdge g b e') = .inl a ∧
      param (f.stackEdge g b e') (bif b then 1 else 0) = (bif b then 1 else 0) ∧
      (vert (bif b then h.graph.tgt a else h.graph.src a)).1 =
        f.endVertex g b (f.stackEdge g b e') ∧
      h.graph.incidenceIndex (a, b) =
        (f.graph.sum g.graph).incidenceIndex (f.stackEdge g b e', b) := by
    intro b e'
    cases b
    · exact h8 _ (f.endVertex_stackEdge_notMem g false e')
    · exact h9 _ (f.endVertex_stackEdge_notMem g true e')
  -- the last edge of `f` and the first edge of `g` lie on one edge of `h`
  have hjoin : strand (.inl f.lastEdge) = strand (.inr g.firstEdge) ∧
      param (.inl f.lastEdge) 1 = param (.inr g.firstEdge) 0 := by
    have hJ := h7 (.inl f.lastEdge) (.inr g.firstEdge)
      ⟨congrArg Sum.inl f.tgt_lastEdge, congrArg Sum.inr g.src_firstEdge⟩
    refine ⟨hJ.1, ?_⟩
    rcases hJ.2 with hp | ⟨hr, -⟩
    · exact hp
    · obtain ⟨a, ha, -⟩ := hend false ⟨.inl f.lastEdge, Sum.inl_ne_inr⟩
      rw [show strand (.inl f.lastEdge) = .inl a from ha] at hr
      exact absurd hr (by simp)
  have hstrand : ∀ e' : (f.stackGraph g).E,
      strand (f.stackEdge g true e') = strand (f.stackEdge g false e') := by
    intro e'
    by_cases he : e'.1 = .inl f.lastEdge
    · rw [f.stackEdge_true_of_eq g he]
      exact hjoin.1.symm.trans (congrArg strand he.symm)
    · rw [f.stackEdge_true_of_ne g he]
      rfl
  -- the edge of `h` on which an edge of the stacking product lies
  choose ψ hψ using fun e' ↦ hend false e'
  have hψt : ∀ e', strand (f.stackEdge g true e') = .inl (ψ e') ∧
      param (f.stackEdge g true e') 1 = 1 ∧
      (vert (h.graph.tgt (ψ e'))).1 = f.endVertex g true (f.stackEdge g true e') ∧
      h.graph.incidenceIndex (ψ e', true) =
        (f.graph.sum g.graph).incidenceIndex (f.stackEdge g true e', true) := by
    intro e'
    obtain ⟨a, ha, hp, hv, hi⟩ := hend true e'
    obtain rfl : a = ψ e' := Sum.inl_injective (ha.symm.trans ((hstrand e').trans (hψ e').1))
    exact ⟨ha, hp, hv, hi⟩
  have hinl : ∀ e, strand e = .inl (ψ (f.stackStrand g e)) := by
    intro e
    by_cases he : e = .inr g.firstEdge
    · rw [he, f.stackStrand_firstEdge g, ← hjoin.1]
      exact (hψ ⟨.inl f.lastEdge, Sum.inl_ne_inr⟩).1
    · rw [f.stackStrand_of_ne g he]
      exact (hψ ⟨e, he⟩).1
  have hinj : Function.Injective ψ := by
    intro e' e'' he
    have hs : strand e'.1 = strand e''.1 :=
      ((hψ e').1.trans (congrArg Sum.inl he)).trans (hψ e'').1.symm
    have hst := f.stackStrand_eq_of_eqvGen g (h6 _ _ hs)
    rw [f.stackStrand_of_ne g e'.2, f.stackStrand_of_ne g e''.2] at hst
    exact hst
  have hsurj : Function.Surjective ψ := by
    intro a
    rcases h4 (.inl a) 0 with ⟨e, t, hse, -⟩ | ⟨l, hl⟩
    · exact ⟨f.stackStrand g e, Sum.inl_injective ((hinl e).symm.trans hse)⟩
    · exact absurd hl Sum.inl_ne_inr
  have hlsurj : Function.Surjective loop := by
    intro l
    rcases h4 (.inr l) 0 with ⟨e, t, hse, -⟩ | ⟨l', hl⟩
    · exact absurd ((hinl e).symm.trans hse) Sum.inl_ne_inr
    · exact ⟨l', (Sum.inr_injective hl).symm⟩
  let φ : Iso (f.stackGraph g) h.graph :=
    { V := vert.symm
      E := Equiv.ofBijective ψ ⟨hinj, hsurj⟩
      L := Equiv.ofBijective loop ⟨h2, hlsurj⟩
      src_comm := fun e' ↦ (Equiv.eq_symm_apply vert).2 (Subtype.ext (hψ e').2.2.1)
      tgt_comm := fun e' ↦ (Equiv.eq_symm_apply vert).2 (Subtype.ext (hψt e').2.2.1)
      index_comm := fun p ↦ by
        obtain ⟨e', b⟩ := p
        cases b
        · exact (hψ e').2.2.2
        · exact (hψt e').2.2.2 }
  -- the parameters of the edges
  let pathOf : ∀ e, Path (param e 0) (param e 1) := fun e ↦ ⟨⟨param e, h1 e⟩, rfl, rfl⟩
  let ρ : (f.stackGraph g).E → C(I, I) := fun e' ↦
    if e'.1 = .inl f.lastEdge then
      ((pathOf (.inl f.lastEdge)).trans
        ((pathOf (.inr g.firstEdge)).cast hjoin.2 rfl)).toContinuousMap
    else ⟨param e'.1, h1 e'.1⟩
  have hρpos : ∀ e' : (f.stackGraph g).E, e'.1 = .inl f.lastEdge → ρ e' =
      ((pathOf (.inl f.lastEdge)).trans
        ((pathOf (.inr g.firstEdge)).cast hjoin.2 rfl)).toContinuousMap := fun e' he ↦ if_pos he
  have hρneg : ∀ e' : (f.stackGraph g).E, e'.1 ≠ .inl f.lastEdge →
      ρ e' = ⟨param e'.1, h1 e'.1⟩ := fun e' he ↦ if_neg he
  have hS : ∀ e t, f.stackSumMap g ((f.graph.sum g.graph).cellPoint (.inl e) t) =
      h.map (h.graph.cellPoint (.inl (ψ (f.stackStrand g e))) (param e t)) := fun e t ↦ by
    rw [← hinl e]
    exact (h11 e t).symm
  refine mk_eq_of_reparam (h := h) (h' := f.stack g) φ ρ (fun e' ↦ ?_) (fun e' ↦ ?_)
    (fun v ↦ ?_) (fun e' u ↦ ?_) (fun l u ↦ (h12 l u).symm)
  · by_cases he : e'.1 = .inl f.lastEdge
    · rw [hρpos e' he]
      exact (Path.source _).trans (hψ ⟨.inl f.lastEdge, Sum.inl_ne_inr⟩).2.1
    · rw [hρneg e' he]
      exact (hψ e').2.1
  · by_cases he : e'.1 = .inl f.lastEdge
    · rw [hρpos e' he]
      have h1' := (hψt e').2.1
      rw [f.stackEdge_true_of_eq g he] at h1'
      exact (Path.target _).trans h1'
    · rw [hρneg e' he]
      have h1' := (hψt e').2.1
      rw [f.stackEdge_true_of_ne g he] at h1'
      exact h1'
  · exact ((h10 (vert.symm v)).trans (congrArg
      (fun w ↦ f.stackSumMap g ((f.graph.sum g.graph).vertex w.1)) (vert.apply_symm_apply v))).symm
  · have hstr : f.stackStrand g e'.1 = e' := f.stackStrand_of_ne g e'.2
    by_cases he : e'.1 = .inl f.lastEdge
    · rw [hρpos e' he]
      refine (if_pos he).trans ?_
      have hL := hS (.inl f.lastEdge)
      have hF := hS (.inr g.firstEdge)
      rw [f.stackStrand_firstEdge g] at hF
      rw [f.stackStrand_of_ne g Sum.inl_ne_inr] at hL
      have he' : e' = ⟨.inl f.lastEdge, Sum.inl_ne_inr⟩ := Subtype.ext he
      subst he'
      change (f.joinPath g (f.stackSumMap g) (f.stackSumMap_mid g)) u = _
      unfold joinPath
      rw [Path.trans_apply]
      change _ = h.map (h.graph.cellPoint (.inl (ψ ⟨.inl f.lastEdge, Sum.inl_ne_inr⟩))
        (((pathOf (.inl f.lastEdge)).trans ((pathOf (.inr g.firstEdge)).cast hjoin.2 rfl)) u))
      rw [Path.trans_apply]
      by_cases hu : (u : ℝ) ≤ 1 / 2
      · rw [dif_pos hu, dif_pos hu]
        exact hL _
      · rw [dif_neg hu, dif_neg hu]
        exact hF _
    · rw [hρneg e' he]
      refine (if_neg he).trans ?_
      have h' := hS e'.1 u
      rw [hstr] at h'
      exact h'

/-- **The class of a stacking product is unique**: every stacking product of `f` and `g` has the
class of the stacking product `f.stack g`. -/
theorem mk_stack_eq_of_isStackingOf {h : RelGraphRep X x₀ n} (hst : IsStackingOf f g h) :
    (Quot.mk _ (f.stack g) : RelGraphIn X x₀ n) = Quot.mk _ h := by
  obtain ⟨vert, strand, param, loop, h1, h2, -, h4, -, h6, h7, h8, h9, h10, h11, h12⟩ := hst
  exact mk_stack_eq_of_regluing vert strand param loop (fun e ↦ (h1 e).2) h2 h4 h6 h7 h8 h9 h10
    h11 h12

end RelGraphRep

end Skein

end
