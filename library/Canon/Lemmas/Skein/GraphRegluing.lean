/-
The combinatorial data of a regluing of a graph, and maps of the reglued graph: a map of the
given graph that is constant on the removed vertices descends to the reglued graph, and so does a
family of reparametrisations of the edges.  Used for the independence of the relative skein
algebra of the base point.
-/
import Canon.Lemmas.Skein.Stacking

universe u

open unitInterval

noncomputable section

namespace Skein

open SikoraGraph CellMap

/-- The combinatorial data of a regluing of the graph `B` to the graph `D`, in which the vertices
in `del` are removed and the edges are joined by `J`: the data of `CellMap.IsRegluing` without
the maps, for a joining `J` in which every edge that begins at a removed vertex continues an edge
and every edge that ends at a removed vertex is continued by an edge. -/
structure Regluing (B D : SikoraGraph) (del : Set B.V) (J : B.E → B.E → Prop) where
  vert : D.V ≃ {u // u ∉ del}
  strand : B.E → D.E ⊕ D.L
  param : B.E → I → I
  loop : B.L → D.L
  mono : ∀ e, StrictMono (param e)
  cont : ∀ e, Continuous (param e)
  loop_injective : Function.Injective loop
  strand_ne : ∀ e l, strand e ≠ .inr (loop l)
  cover : ∀ a s, (∃ e t, strand e = a ∧ param e t = s) ∨ ∃ l, a = .inr (loop l)
  inj : ∀ e e' t t', strand e = strand e' → param e t = param e' t' → 0 < t → t < 1 →
    e = e' ∧ t = t'
  eqv : ∀ e e', strand e = strand e' → Relation.EqvGen J e e'
  join : ∀ e e', J e e' → strand e = strand e' ∧
    (param e 1 = param e' 0 ∨ (strand e).isRight ∧ param e 1 = 1 ∧ param e' 0 = 0)
  src : ∀ e, B.src e ∉ del → ∃ a, strand e = .inl a ∧ param e 0 = 0 ∧
    (vert (D.src a)).1 = B.src e ∧ D.incidenceIndex (a, false) = B.incidenceIndex (e, false)
  tgt : ∀ e, B.tgt e ∉ del → ∃ a, strand e = .inl a ∧ param e 1 = 1 ∧
    (vert (D.tgt a)).1 = B.tgt e ∧ D.incidenceIndex (a, true) = B.incidenceIndex (e, true)
  pred : ∀ e, B.src e ∈ del → ∃ e', J e' e
  succ : ∀ e, B.tgt e ∈ del → ∃ e', J e e'

namespace Regluing

variable {B D : SikoraGraph} {del : Set B.V} {J : B.E → B.E → Prop} (R : Regluing B D del J)

/-- Along an edge of the given graph the parameter of a regluing increases from its beginning to its
end. -/
theorem param_zero_lt_one (e : B.E) : R.param e 0 < R.param e 1 := R.mono e zero_lt_one

/-- The end of an edge of the given graph does not lie at the parameter `0` of the reglued graph. -/
theorem param_one_ne_zero (e : B.E) : R.param e 1 ≠ 0 := fun h ↦
  absurd (R.param_zero_lt_one e) (by rw [h]; exact not_lt.2 unitInterval.nonneg')

/-- The beginning of an edge of the given graph does not lie at the parameter `1` of the reglued
graph. -/
theorem param_zero_ne_one (e : B.E) : R.param e 0 ≠ 1 := fun h ↦
  absurd (R.param_zero_lt_one e) (by rw [h]; exact not_lt.2 unitInterval.le_one')

/-- An edge that lies on an edge of the reglued graph and begins at its beginning does not begin
at a removed vertex. -/
theorem src_notMem {e : B.E} {a : D.E} (hs : R.strand e = .inl a) (h0 : R.param e 0 = 0) :
    B.src e ∉ del := by
  intro h
  obtain ⟨e₀, hJ⟩ := R.pred e h
  obtain ⟨hs', h' | ⟨hr, -⟩⟩ := R.join _ _ hJ
  · exact R.param_one_ne_zero e₀ (h'.trans h0)
  · rw [hs', hs] at hr
    exact absurd hr (by simp)

/-- An edge that lies on an edge of the reglued graph and ends at its end does not end at a
removed vertex. -/
theorem tgt_notMem {e : B.E} {a : D.E} (hs : R.strand e = .inl a) (h1 : R.param e 1 = 1) :
    B.tgt e ∉ del := by
  intro h
  obtain ⟨e₀, hJ⟩ := R.succ e h
  obtain ⟨hs', h' | ⟨hr, -⟩⟩ := R.join _ _ hJ
  · exact R.param_zero_ne_one e₀ (h'.symm.trans h1)
  · rw [hs] at hr
    exact absurd hr (by simp)

/-- The beginning of an edge of the reglued graph is the beginning of an edge of the given graph
at a vertex that is not removed. -/
theorem exists_first (a : D.E) : ∃ e, R.strand e = .inl a ∧ R.param e 0 = 0 ∧ B.src e ∉ del ∧
    (R.vert (D.src a)).1 = B.src e := by
  rcases R.cover (.inl a) 0 with ⟨e, t, he, ht⟩ | ⟨l, hl⟩
  · obtain rfl := eq_zero_of_strictMono (R.mono e) ht
    have hd := R.src_notMem he ht
    obtain ⟨a', ha', -, hv, -⟩ := R.src e hd
    obtain rfl : a' = a := Sum.inl_injective (ha'.symm.trans he)
    exact ⟨e, he, ht, hd, hv⟩
  · exact absurd hl Sum.inl_ne_inr

/-- The end of an edge of the reglued graph is the end of an edge of the given graph at a vertex
that is not removed. -/
theorem exists_last (a : D.E) : ∃ e, R.strand e = .inl a ∧ R.param e 1 = 1 ∧ B.tgt e ∉ del ∧
    (R.vert (D.tgt a)).1 = B.tgt e := by
  rcases R.cover (.inl a) 1 with ⟨e, t, he, ht⟩ | ⟨l, hl⟩
  · obtain rfl := eq_one_of_strictMono (R.mono e) ht
    have hd := R.tgt_notMem he ht
    obtain ⟨a', ha', -, hv, -⟩ := R.tgt e hd
    obtain rfl : a' = a := Sum.inl_injective (ha'.symm.trans he)
    exact ⟨e, he, ht, hd, hv⟩
  · exact absurd hl Sum.inl_ne_inr

/-- Two different edges that begin at the same point of an edge or loop of the reglued graph
begin at removed vertices. -/
theorem src_mem_of_ne {e e' : B.E} (hs : R.strand e = R.strand e')
    (hp : R.param e 0 = R.param e' 0) (hne : e ≠ e') : B.src e ∈ del := by
  by_contra h
  obtain ⟨a, ha, h0, hv, hi⟩ := R.src e h
  have h0' : R.param e' 0 = 0 := hp.symm.trans h0
  have ha' : R.strand e' = .inl a := hs.symm.trans ha
  obtain ⟨a', ha'', -, hv', hi'⟩ := R.src e' (R.src_notMem ha' h0')
  obtain rfl : a' = a := Sum.inl_injective (ha''.symm.trans ha')
  have hsrc : B.src e' = B.src e := hv'.symm.trans hv
  have := (B.incidenceIndex_bijOn (B.src e)).injOn (x₁ := (e, false)) (x₂ := (e', false)) rfl hsrc
    (hi.symm.trans hi')
  exact hne (congrArg Prod.fst this)

/-- Two different edges that end at the same point of an edge or loop of the reglued graph end
at removed vertices. -/
theorem tgt_mem_of_ne {e e' : B.E} (hs : R.strand e = R.strand e')
    (hp : R.param e 1 = R.param e' 1) (hne : e ≠ e') : B.tgt e ∈ del := by
  by_contra h
  obtain ⟨a, ha, h1, hv, hi⟩ := R.tgt e h
  have h1' : R.param e' 1 = 1 := hp.symm.trans h1
  have ha' : R.strand e' = .inl a := hs.symm.trans ha
  obtain ⟨a', ha'', -, hv', hi'⟩ := R.tgt e' (R.tgt_notMem ha' h1')
  obtain rfl : a' = a := Sum.inl_injective (ha''.symm.trans ha')
  have htgt : B.tgt e' = B.tgt e := hv'.symm.trans hv
  have := (B.incidenceIndex_bijOn (B.tgt e)).injOn (x₁ := (e, true)) (x₂ := (e', true)) rfl htgt
    (hi.symm.trans hi')
  exact hne (congrArg Prod.fst this)

/-- A point of the unit interval is `0`, `1` or an interior point. -/
theorem eq_zero_or_eq_one_or (t : I) : t = 0 ∨ t = 1 ∨ (0 < t ∧ t < 1) := by
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with h | h
  · exact Or.inl h.symm
  · rcases eq_or_lt_of_le (unitInterval.le_one' (t := t)) with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨h, h'⟩)

/-- Two points of edges of the given graph that are the same point of the reglued graph are the
same point of the same edge, or ends of edges at removed vertices. -/
theorem fibre {e e' : B.E} {t t' : I} (hs : R.strand e = R.strand e')
    (hp : R.param e t = R.param e' t') :
    (e = e' ∧ t = t') ∨
      ((t = 0 ∧ B.src e ∈ del) ∨ (t = 1 ∧ B.tgt e ∈ del)) ∧
        ((t' = 0 ∧ B.src e' ∈ del) ∨ (t' = 1 ∧ B.tgt e' ∈ del)) := by
  rcases eq_zero_or_eq_one_or t with rfl | rfl | ⟨h0, h1⟩
  · rcases eq_zero_or_eq_one_or t' with rfl | rfl | ⟨h0', h1'⟩
    · by_cases hne : e = e'
      · exact Or.inl ⟨hne, rfl⟩
      · exact Or.inr ⟨Or.inl ⟨rfl, R.src_mem_of_ne hs hp hne⟩,
          Or.inl ⟨rfl, R.src_mem_of_ne hs.symm hp.symm (Ne.symm hne)⟩⟩
    · refine Or.inr ⟨Or.inl ⟨rfl, ?_⟩, Or.inr ⟨rfl, ?_⟩⟩
      · by_contra h
        obtain ⟨a, -, h0, -⟩ := R.src e h
        exact R.param_one_ne_zero e' (hp.symm.trans h0)
      · by_contra h
        obtain ⟨a, -, h1, -⟩ := R.tgt e' h
        exact R.param_zero_ne_one e (hp.trans h1)
    · exact Or.inl (let ⟨h, h'⟩ := R.inj e' e t' 0 hs.symm hp.symm h0' h1'; ⟨h.symm, h'.symm⟩)
  · rcases eq_zero_or_eq_one_or t' with rfl | rfl | ⟨h0', h1'⟩
    · refine Or.inr ⟨Or.inr ⟨rfl, ?_⟩, Or.inl ⟨rfl, ?_⟩⟩
      · by_contra h
        obtain ⟨a, -, h1, -⟩ := R.tgt e h
        exact R.param_zero_ne_one e' (hp.symm.trans h1)
      · by_contra h
        obtain ⟨a, -, h0, -⟩ := R.src e' h
        exact R.param_one_ne_zero e (hp.trans h0)
    · by_cases hne : e = e'
      · exact Or.inl ⟨hne, rfl⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, R.tgt_mem_of_ne hs hp hne⟩,
          Or.inr ⟨rfl, R.tgt_mem_of_ne hs.symm hp.symm (Ne.symm hne)⟩⟩
    · exact Or.inl (let ⟨h, h'⟩ := R.inj e' e t' 1 hs.symm hp.symm h0' h1'; ⟨h.symm, h'.symm⟩)
  · exact Or.inl (R.inj e e' t t' hs hp h0 h1)

/-- **Functions on the edges of the given graph descend to an edge or loop of the reglued
graph**: continuous functions `φ e` on the edges `e` that lie on `c`, whose values at the ends at
removed vertices are given by a function `Φ` of the parameter on `c`, are the restrictions of one
continuous function on `c`. -/
theorem exists_lift (c : D.E ⊕ D.L) (hc : ∀ l, c ≠ .inr (R.loop l)) {Z : Type*}
    [TopologicalSpace Z] (φ : B.E → I → Z) (hφ : ∀ e, Continuous (φ e)) (Φ : I → Z)
    (h0 : ∀ e, R.strand e = c → B.src e ∈ del → φ e 0 = Φ (R.param e 0))
    (h1 : ∀ e, R.strand e = c → B.tgt e ∈ del → φ e 1 = Φ (R.param e 1)) :
    ∃ g : C(I, Z), ∀ e t, R.strand e = c → g (R.param e t) = φ e t := by
  let q : C({e : B.E // R.strand e = c} × I, I) :=
    ⟨fun x ↦ R.param x.1.1 x.2, continuous_prod_of_discrete_left.2 fun e ↦ R.cont e.1⟩
  have hsurj : Function.Surjective q := by
    intro s
    rcases R.cover c s with ⟨e, t, he, ht⟩ | ⟨l, hl⟩
    · exact ⟨(⟨e, he⟩, t), ht⟩
    · exact absurd hl (hc l)
  have hQ : Topology.IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hsurj
  let ψ : C({e : B.E // R.strand e = c} × I, Z) :=
    ⟨fun x ↦ φ x.1.1 x.2, continuous_prod_of_discrete_left.2 fun e ↦ hφ e.1⟩
  have hval : ∀ (e : B.E) (t : I), R.strand e = c →
      ((t = 0 ∧ B.src e ∈ del) ∨ (t = 1 ∧ B.tgt e ∈ del)) → φ e t = Φ (R.param e t) := by
    rintro e t he (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact h0 e he h
    · exact h1 e he h
  have hfac : Function.FactorsThrough ψ q := by
    rintro ⟨⟨e, he⟩, t⟩ ⟨⟨e', he'⟩, t'⟩ h
    rcases R.fibre (he.trans he'.symm) h with ⟨rfl, rfl⟩ | ⟨hx, hy⟩
    · rfl
    · exact (hval e t he hx).trans ((congrArg Φ h).trans (hval e' t' he' hy).symm)
  exact ⟨hQ.lift ψ hfac, fun e t he ↦
    congrFun (congrArg DFunLike.coe (hQ.lift_comp ψ hfac)) (⟨e, he⟩, t)⟩

/-- A map of the reglued graph with the data of the regluing is a regluing of the given graph
with its map. -/
theorem isRegluing {Y : Type u} [TopologicalSpace Y] (m : C(B.Realization, Y))
    (m' : C(D.Realization, Y)) (hV : ∀ w, m' (D.vertex w) = m (B.vertex (R.vert w).1))
    (hE : ∀ e t, m' (D.cellPoint (R.strand e) (R.param e t)) = m (B.cellPoint (.inl e) t))
    (hL : ∀ l t, m' (D.cellPoint (.inr (R.loop l)) t) = m (B.cellPoint (.inr l) t)) :
    (ofMap B m).IsRegluing del J D m' :=
  ⟨R.vert, R.strand, R.param, R.loop, fun e ↦ ⟨R.mono e, R.cont e⟩, R.loop_injective,
    R.strand_ne, R.cover, R.inj, R.eqv, R.join, R.src, R.tgt, hV, hE, hL⟩

/-- **A map of the given graph that is constant on the removed vertices descends to the reglued
graph.** -/
theorem exists_map {Z : Type u} [TopologicalSpace Z] (m₁ : C(B.Realization, Z)) (z : Z)
    (hdel : ∀ u ∈ del, m₁ (B.vertex u) = z) :
    ∃ m' : C(D.Realization, Z), (∀ w, m' (D.vertex w) = m₁ (B.vertex (R.vert w).1)) ∧
      (∀ e t, m' (D.cellPoint (R.strand e) (R.param e t)) = m₁ (B.cellPoint (.inl e) t)) ∧
      ∀ l t, m' (D.cellPoint (.inr (R.loop l)) t) = m₁ (B.cellPoint (.inr l) t) := by
  let φ : B.E → I → Z := fun e t ↦ m₁ (B.cellPoint (.inl e) t)
  have hφ : ∀ e, Continuous (φ e) := fun e ↦ m₁.continuous.comp (continuous_cellPoint (.inl e))
  have h0 : ∀ e, B.src e ∈ del → φ e 0 = z := fun e h ↦
    (congrArg m₁ (Quot.sound (Glue.src e))).trans (hdel _ h)
  have h1 : ∀ e, B.tgt e ∈ del → φ e 1 = z := fun e h ↦
    (congrArg m₁ (Quot.sound (Glue.tgt e))).trans (hdel _ h)
  have hE : ∀ a : D.E, ∃ g : C(I, Z), ∀ e t, R.strand e = .inl a → g (R.param e t) = φ e t :=
    fun a ↦ R.exists_lift (.inl a) (fun l ↦ Sum.inl_ne_inr) φ hφ (fun _ ↦ z)
      (fun e _ h ↦ h0 e h) (fun e _ h ↦ h1 e h)
  have hL : ∀ l : D.L, ∃ g : C(I, Z), (∀ e t, R.strand e = .inr l → g (R.param e t) = φ e t) ∧
      (∀ l₀ t, R.loop l₀ = l → g t = m₁ (B.cellPoint (.inr l₀) t)) ∧ g 0 = g 1 := by
    intro l
    by_cases h : ∃ l₀, R.loop l₀ = l
    · obtain ⟨l₀, rfl⟩ := h
      refine ⟨⟨fun t ↦ m₁ (B.cellPoint (.inr l₀) t),
        m₁.continuous.comp (continuous_cellPoint (.inr l₀))⟩,
        fun e t he ↦ absurd he (R.strand_ne e l₀), fun l₁ t hl ↦ ?_,
        congrArg m₁ (Quot.sound (Glue.loop l₀))⟩
      obtain rfl := R.loop_injective hl
      rfl
    · obtain ⟨g, hg⟩ := R.exists_lift (.inr l)
        (fun l₀ hl ↦ h ⟨l₀, (Sum.inr_injective hl).symm⟩) φ hφ (fun _ ↦ z)
        (fun e _ h ↦ h0 e h) (fun e _ h ↦ h1 e h)
      refine ⟨g, hg, fun l₀ t hl ↦ absurd ⟨l₀, hl⟩ h, ?_⟩
      rcases R.cover (.inr l) 0 with ⟨e, t, he, ht⟩ | ⟨l₀, hl⟩
      · obtain rfl := eq_zero_of_strictMono (R.mono e) ht
        have hsrc : B.src e ∈ del := by
          by_contra hd
          obtain ⟨a, ha, -⟩ := R.src e hd
          exact Sum.inl_ne_inr (ha.symm.trans he)
        obtain ⟨e₀, hJ⟩ := R.pred e hsrc
        obtain ⟨hs', h' | ⟨-, h', -⟩⟩ := R.join _ _ hJ
        · exact absurd (h'.trans ht) (R.param_one_ne_zero e₀)
        · have he₀ : R.strand e₀ = .inr l := hs'.trans he
          have htgt : B.tgt e₀ ∈ del := by
            by_contra hd
            obtain ⟨a, ha, -⟩ := R.tgt e₀ hd
            exact Sum.inl_ne_inr (ha.symm.trans he₀)
          calc g 0 = g (R.param e 0) := by rw [ht]
            _ = z := (hg e 0 he).trans (h0 e hsrc)
            _ = g (R.param e₀ 1) := ((hg e₀ 1 he₀).trans (h1 e₀ htgt)).symm
            _ = g 1 := by rw [h']
      · exact absurd ⟨l₀, (Sum.inr_injective hl).symm⟩ h
  choose gE hgE using hE
  choose gL hgL using hL
  refine ⟨liftCells (D := D) ⟨Sum.elim (fun w ↦ m₁ (B.vertex (R.vert w).1))
      (Sum.elim (fun x ↦ gE x.1 x.2) fun x ↦ gL x.1 x.2),
    continuous_of_discreteTopology.sumElim (Continuous.sumElim
      (continuous_prod_of_discrete_left.2 fun a ↦ (gE a).continuous)
      (continuous_prod_of_discrete_left.2 fun l ↦ (gL l).continuous))⟩ ?_, fun _ ↦ rfl,
    fun e t ↦ ?_, fun l t ↦ (hgL (R.loop l)).2.1 l t rfl⟩
  · intro x y h
    cases h with
    | src a =>
      obtain ⟨e, he, h0e, -, hv⟩ := R.exists_first a
      change gE a 0 = m₁ (B.vertex (R.vert (D.src a)).1)
      rw [hv, ← h0e, hgE a e 0 he]
      exact congrArg m₁ (Quot.sound (Glue.src e))
    | tgt a =>
      obtain ⟨e, he, h1e, -, hv⟩ := R.exists_last a
      change gE a 1 = m₁ (B.vertex (R.vert (D.tgt a)).1)
      rw [hv, ← h1e, hgE a e 1 he]
      exact congrArg m₁ (Quot.sound (Glue.tgt e))
    | loop l => exact (hgL l).2.2
  · rcases h : R.strand e with a | l
    · exact hgE a e t h
    · exact (hgL l).1 e t h

/-! ### Reparametrisations -/

open scoped Classical in
/-- The position of a point of an edge or loop `c` of the reglued graph after the edges have been
prolonged at both ends: the point `t` of an edge goes to `t / 4 + 1 / 2`, a point of a loop stays
where it is. -/
def pos (c : D.E ⊕ D.L) (t : I) : I :=
  if c.isLeft then upperHalf (lowerHalf t) else t

/-- On an edge of the reglued graph the position of the parameter `t` is the point `t / 4 + 1 / 2`,
in the third quarter of the unit interval. -/
theorem pos_inl (a : D.E) (t : I) : pos (.inl a : D.E ⊕ D.L) t = upperHalf (lowerHalf t) :=
  if_pos rfl

/-- On a loop of the reglued graph the position of the parameter `t` is `t` itself. -/
theorem pos_inr (l : D.L) (t : I) : pos (.inr l : D.E ⊕ D.L) t = t :=
  if_neg (by simp)

/-- The position along an edge or a loop of the reglued graph is continuous in the parameter. -/
theorem continuous_pos (c : D.E ⊕ D.L) : Continuous (pos c) := by
  unfold pos
  split_ifs
  · exact continuous_upperHalf.comp continuous_lowerHalf
  · exact continuous_id

open scoped Classical in
/-- The first part of the reparametrisation of the edge `e`: the first half of the edge of the
reglued graph if `e` begins at a vertex that is not removed, and the point where `e` begins
otherwise. -/
def reparamFirst (e : B.E) (t : I) : I :=
  if B.src e ∈ del then pos (R.strand e) (R.param e 0) else lowerHalf t

open scoped Classical in
/-- The last part of the reparametrisation of the edge `e`: the last quarter of the edge of the
reglued graph if `e` ends at a vertex that is not removed, and the point where `e` ends
otherwise. -/
def reparamLast (e : B.E) (t : I) : I :=
  if B.tgt e ∈ del then pos (R.strand e) (R.param e 1) else upperHalf (upperHalf t)

/-- On an edge that begins at a removed vertex the first reparametrisation is constant, at the
position of the beginning of the edge. -/
theorem reparamFirst_of_mem {e : B.E} (h : B.src e ∈ del) (t : I) :
    R.reparamFirst e t = pos (R.strand e) (R.param e 0) := if_pos h

/-- On an edge that does not begin at a removed vertex the first reparametrisation is the lower half
of the unit interval. -/
theorem reparamFirst_of_notMem {e : B.E} (h : B.src e ∉ del) (t : I) :
    R.reparamFirst e t = lowerHalf t := if_neg h

/-- On an edge that ends at a removed vertex the last reparametrisation is constant, at the position
of the end of the edge. -/
theorem reparamLast_of_mem {e : B.E} (h : B.tgt e ∈ del) (t : I) :
    R.reparamLast e t = pos (R.strand e) (R.param e 1) := if_pos h

/-- On an edge that does not end at a removed vertex the last reparametrisation runs through the
last quarter of the unit interval. -/
theorem reparamLast_of_notMem {e : B.E} (h : B.tgt e ∉ del) (t : I) :
    R.reparamLast e t = upperHalf (upperHalf t) := if_neg h

/-- The first reparametrisation of an edge ends at the position of the beginning of the edge. -/
theorem reparamFirst_one (e : B.E) : R.reparamFirst e 1 = pos (R.strand e) (R.param e 0) := by
  by_cases h : B.src e ∈ del
  · exact R.reparamFirst_of_mem h 1
  · obtain ⟨a, ha, h0, -⟩ := R.src e h
    rw [R.reparamFirst_of_notMem h, ha, h0, pos_inl, lowerHalf_zero, lowerHalf_one]

/-- The last reparametrisation of an edge begins at the position of the end of the edge. -/
theorem reparamLast_zero (e : B.E) : R.reparamLast e 0 = pos (R.strand e) (R.param e 1) := by
  by_cases h : B.tgt e ∈ del
  · exact R.reparamLast_of_mem h 0
  · obtain ⟨a, ha, h1, -⟩ := R.tgt e h
    rw [R.reparamLast_of_notMem h, ha, h1, pos_inl, lowerHalf_one]

/-- The first reparametrisation of an edge is continuous. -/
theorem continuous_reparamFirst (e : B.E) : Continuous (R.reparamFirst e) := by
  by_cases h : B.src e ∈ del
  · exact (continuous_const (y := pos (R.strand e) (R.param e 0))).congr
      fun t ↦ (R.reparamFirst_of_mem h t).symm
  · exact continuous_lowerHalf.congr fun t ↦ (R.reparamFirst_of_notMem h t).symm

/-- The last reparametrisation of an edge is continuous. -/
theorem continuous_reparamLast (e : B.E) : Continuous (R.reparamLast e) := by
  by_cases h : B.tgt e ∈ del
  · exact (continuous_const (y := pos (R.strand e) (R.param e 1))).congr
      fun t ↦ (R.reparamLast_of_mem h t).symm
  · exact (continuous_upperHalf.comp continuous_upperHalf).congr
      fun t ↦ (R.reparamLast_of_notMem h t).symm

/-- The first part of the reparametrisation of the edge `e`, as a path. -/
def reparamFirstPath (e : B.E) : Path (R.reparamFirst e 0) (pos (R.strand e) (R.param e 0)) :=
  ⟨⟨R.reparamFirst e, R.continuous_reparamFirst e⟩, rfl, R.reparamFirst_one e⟩

/-- The middle part of the reparametrisation of the edge `e`, as a path: the position of the
points of `e` on the edge or loop of the reglued graph. -/
def reparamMidPath (e : B.E) :
    Path (pos (R.strand e) (R.param e 0)) (pos (R.strand e) (R.param e 1)) :=
  ⟨⟨fun t ↦ pos (R.strand e) (R.param e t), (continuous_pos _).comp (R.cont e)⟩, rfl, rfl⟩

/-- The last part of the reparametrisation of the edge `e`, as a path. -/
def reparamLastPath (e : B.E) : Path (pos (R.strand e) (R.param e 1)) (R.reparamLast e 1) :=
  ⟨⟨R.reparamLast e, R.continuous_reparamLast e⟩, R.reparamLast_zero e, rfl⟩

/-- The reparametrisation of the edge `e` of the given graph, prolonged at both ends by the
paths of its ends, on its edge or loop of the reglued graph, prolonged at both ends: the first
half goes to the path of the beginning, the third quarter to `e` and the last quarter to the
path of the end, where the path of a removed vertex is constant. -/
def reparamPath (e : B.E) : Path (R.reparamFirst e 0) (R.reparamLast e 1) :=
  (R.reparamFirstPath e).trans ((R.reparamMidPath e).trans (R.reparamLastPath e))

/-- **The reparametrisations of the edges on an edge or loop of the reglued graph are the
restrictions of one reparametrisation** that fixes the two ends. -/
theorem exists_reparam (c : D.E ⊕ D.L) (hc : ∀ l, c ≠ .inr (R.loop l)) :
    ∃ ρ : C(I, I), (∀ e t, R.strand e = c → ρ (R.param e t) = R.reparamPath e t) ∧
      ρ 0 = 0 ∧ ρ 1 = 1 := by
  obtain ⟨ρ, hρ⟩ := R.exists_lift c hc (fun e t ↦ R.reparamPath e t)
    (fun e ↦ (R.reparamPath e).continuous) (pos c)
    (fun e he h ↦ (R.reparamPath e).source.trans ((R.reparamFirst_of_mem h 0).trans (by rw [he])))
    (fun e he h ↦ (R.reparamPath e).target.trans ((R.reparamLast_of_mem h 1).trans (by rw [he])))
  refine ⟨ρ, hρ, ?_, ?_⟩
  · rcases c with a | l
    · obtain ⟨e, he, h0, hd, -⟩ := R.exists_first a
      exact (congrArg ρ h0.symm).trans ((hρ e 0 he).trans ((R.reparamPath e).source.trans
        ((R.reparamFirst_of_notMem hd 0).trans lowerHalf_zero)))
    · rcases R.cover (.inr l) 0 with ⟨e, t, he, ht⟩ | ⟨l₀, hl⟩
      · obtain rfl := eq_zero_of_strictMono (R.mono e) ht
        have hsrc : B.src e ∈ del := by
          by_contra hd
          obtain ⟨a, ha, -⟩ := R.src e hd
          exact Sum.inl_ne_inr (ha.symm.trans he)
        refine (congrArg ρ ht.symm).trans ((hρ e 0 he).trans ((R.reparamPath e).source.trans
          ((R.reparamFirst_of_mem hsrc 0).trans ?_)))
        rw [he, pos_inr, ht]
      · exact absurd hl (hc l₀)
  · rcases c with a | l
    · obtain ⟨e, he, h1, hd, -⟩ := R.exists_last a
      exact (congrArg ρ h1.symm).trans ((hρ e 1 he).trans ((R.reparamPath e).target.trans
        ((R.reparamLast_of_notMem hd 1).trans
          ((congrArg upperHalf upperHalf_one).trans upperHalf_one))))
    · rcases R.cover (.inr l) 1 with ⟨e, t, he, ht⟩ | ⟨l₀, hl⟩
      · obtain rfl := eq_one_of_strictMono (R.mono e) ht
        have htgt : B.tgt e ∈ del := by
          by_contra hd
          obtain ⟨a, ha, -⟩ := R.tgt e hd
          exact Sum.inl_ne_inr (ha.symm.trans he)
        refine (congrArg ρ ht.symm).trans ((hρ e 1 he).trans ((R.reparamPath e).target.trans
          ((R.reparamLast_of_mem htgt 1).trans ?_)))
        rw [he, pos_inr, ht]
      · exact absurd hl (hc l₀)

/-! ### The source and the sink -/

/-- The source of the reglued graph is the source of the given graph. -/
theorem vert_source {n : ℕ} {s t : B.V} {s' t' : D.V} (hB : B.IsGnPrime n s t)
    (hD : D.IsGnPrime n s' t') (hn : n ≠ 1) : (R.vert s').1 = s := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, {a | D.src a = s'} = {a₀} := Set.ncard_eq_one.1 hD.source.1
  have hsrc₀ : D.src a₀ = s' := (Set.ext_iff.1 ha₀ a₀).2 rfl
  obtain ⟨e, he, h0, hd, hv⟩ := R.exists_first a₀
  rw [hsrc₀] at hv
  rw [hv]
  by_contra hne
  rcases hB.other _ hne (hB.sink.2 e) with h | h
  · have hsub : {e' | B.src e' = B.src e} = {e} := by
      ext e'
      constructor
      · intro h'
        have hd' : B.src e' ∉ del := fun hm ↦ hd (h' ▸ hm)
        obtain ⟨a', ha', -, hv', hi'⟩ := R.src e' hd'
        obtain ⟨a, ha, -, hv0, hi⟩ := R.src e hd
        obtain rfl : a = a₀ := Sum.inl_injective (ha.symm.trans he)
        have hsa : D.src a' = D.src a :=
          R.vert.injective (Subtype.ext (hv'.trans (h'.trans hv0.symm)))
        obtain rfl : a' = a := (Set.ext_iff.1 ha₀ a').1 (hsa.trans hsrc₀)
        exact congrArg Prod.fst ((B.incidenceIndex_bijOn (B.src e)).injOn (x₁ := (e', false))
          (x₂ := (e, false)) h' rfl (hi'.symm.trans hi))
      · rintro rfl
        rfl
    have h1 := h.1
    rw [hsub, Set.ncard_singleton] at h1
    exact hn h1.symm
  · exact h.2 e rfl

/-- The sink of the reglued graph is the sink of the given graph. -/
theorem vert_sink {n : ℕ} {s t : B.V} {s' t' : D.V} (hB : B.IsGnPrime n s t)
    (hD : D.IsGnPrime n s' t') (hn : n ≠ 1) : (R.vert t').1 = t := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, {a | D.tgt a = t'} = {a₀} := Set.ncard_eq_one.1 hD.sink.1
  have htgt₀ : D.tgt a₀ = t' := (Set.ext_iff.1 ha₀ a₀).2 rfl
  obtain ⟨e, he, h1, hd, hv⟩ := R.exists_last a₀
  rw [htgt₀] at hv
  rw [hv]
  by_contra hne
  rcases hB.other _ (hB.source.2 e) hne with h | h
  · exact h.2 e rfl
  · have hsub : {e' | B.tgt e' = B.tgt e} = {e} := by
      ext e'
      constructor
      · intro h'
        have hd' : B.tgt e' ∉ del := fun hm ↦ hd (h' ▸ hm)
        obtain ⟨a', ha', -, hv', hi'⟩ := R.tgt e' hd'
        obtain ⟨a, ha, -, hv0, hi⟩ := R.tgt e hd
        obtain rfl : a = a₀ := Sum.inl_injective (ha.symm.trans he)
        have hsa : D.tgt a' = D.tgt a :=
          R.vert.injective (Subtype.ext (hv'.trans (h'.trans hv0.symm)))
        obtain rfl : a' = a := (Set.ext_iff.1 ha₀ a').1 (hsa.trans htgt₀)
        exact congrArg Prod.fst ((B.incidenceIndex_bijOn (B.tgt e)).injOn (x₁ := (e', true))
          (x₂ := (e, true)) h' rfl (hi'.symm.trans hi))
      · rintro rfl
        rfl
    have h1 := h.1
    rw [hsub, Set.ncard_singleton] at h1
    exact hn h1.symm

end Regluing

end Skein

end
