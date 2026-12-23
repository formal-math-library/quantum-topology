/-
The vertex steps of a growing stage.
-/
import Canon.Lemmas.NormalSurfaces.Sweep.ColourLinks
import Canon.Lemmas.NormalSurfaces.Sweep.Growth

/-!
# A vertex step of a sweep

Along the growth of a skeleton all present vertices are coloured, except a new vertex with two
present neighbours along the edges of the gluing, which stays hidden until its edge to the second
of them arrives.  A new vertex changes the state by nothing, by a good band, by moving ends or by
a new small sphere.

## Main definitions

* `NormalSurfaces.SweepStage.IsReached`: a stage reached from the empty state.

## Main results

* `NormalSurfaces.SweepStage.IsReached.exists_vertex`: a vertex step reaches a stage.
-/

open Relation

namespace NormalSurfaces

variable {τ : Type} {V : Type*} {g : TetrahedralGluing τ} {N : ℕ}
  {D : SweptSkeleton g N V}

namespace SweptSkeleton

/-- Neighbours at different places stand at different vertices. -/
theorem proj_ne_of_adj {t : τ} {p q : Point N} (h : p.Adj q) (hne : D.pos t p ≠ D.pos t q) :
    D.proj t (D.pos t p) ≠ D.proj t (D.pos t q) :=
  (D.adj_proj t _ _ ((D.pos_adj t p q h).resolve_left hne)).ne

/-- Different vertices at neighbouring points are ends of an edge. -/
theorem Along.graph_adj {a b : V} (h : D.Along a b) (hne : a ≠ b) : D.graph.Adj a b := by
  obtain ⟨t, p, q, hpq, rfl, rfl⟩ := h
  exact D.adj_proj t _ _ ((D.pos_adj t p q hpq).resolve_left fun e => hne (by rw [e]))

/-- A vertex that stands at no corner has at most two neighbours along the edges. -/
theorem Along.eq_or_eq {w m n x : V} (hv : ∀ t a, D.proj t (D.pos t (Point.corner N a)) ≠ w)
    (hm : D.Along w m) (hn : D.Along w n) (hx : D.Along w x) (hwm : m ≠ w) (hwn : n ≠ w)
    (hwx : x ≠ w) (hmn : m ≠ n) : x = m ∨ x = n := by
  obtain ⟨t, p, q, hpq, hp, -⟩ := id hm
  subst hp
  obtain ⟨s, r, hrun⟩ := exists_run (D := D) (t := t) (p := p)
    fun c hc => hv t c (by rw [← Point.eq_corner hc])
  have key : ∀ {z}, D.Along (D.proj t (D.pos t p)) z → z ≠ D.proj t (D.pos t p) →
      z = D.proj t (D.pos t s) ∨ z = D.proj t (D.pos t r) := by
    rintro z ⟨t', a, b, hab, ha, rfl⟩ hne
    exact hrun.neighbours.2.2 t' a b hab ha hne
  grind

end SweptSkeleton

namespace SweepStage

/-- Coloured vertices at neighbouring points are joined by an edge of the stage. -/
theorem pos_mem_of_along (S : SweepStage D) {a b : V} (ha : a ∈ S.coloured) (hb : b ∈ S.coloured)
    (hab : D.Along a b) (hne : a ≠ b) : S.edges.Adj a b := by
  obtain ⟨t, p, q, hpq, rfl, rfl⟩ := hab
  exact S.pos_mem t p q hpq ha hb fun e => hne (by rw [e])

end SweepStage

variable [DecidableEq V] {F : Set (Finset V)} {K : Finset (Finset V)}

/-- The stage of a sweep with the edges of `K` and the coloured vertices `C`. -/
def stageOf (D : SweptSkeleton g N V) (K : Finset (Finset V)) (C : Set V)
    (hgr : stageGraph K ≤ D.graph)
    (hcor : ∀ t a, D.proj t (D.pos t (Point.corner N a)) ∉ C)
    (hpos : ∀ a ∈ C, ∀ b ∈ C, D.Along a b → a ≠ b → {a, b} ∈ K) : SweepStage D where
  edges := stageGraph K
  coloured := C
  edges_le := hgr
  corner_notMem := hcor
  pos_mem t p q hpq hp hq hne :=
    ⟨SweptSkeleton.proj_ne_of_adj hpq hne,
      hpos _ hp _ hq ⟨t, p, q, hpq, rfl, rfl⟩ (SweptSkeleton.proj_ne_of_adj hpq hne)⟩

namespace SweepStage

/-- A hidden vertex `w`: the one vertex present but not coloured, with an edge to its coloured
neighbour `n` along the edges of the gluing and none to the other, `o`. -/
structure IsHidden (S : SweepStage D) (K : Finset (Finset V)) (w n o : V) : Prop where
  /-- The vertex is present. -/
  mem : {w} ∈ K
  /-- All others are coloured. -/
  coloured_eq : S.coloured = {x | {x} ∈ K ∧ x ≠ w}
  /-- The first neighbour is coloured. -/
  left_mem : n ∈ S.coloured
  /-- The second neighbour is coloured. -/
  right_mem : o ∈ S.coloured
  /-- The first is next to the vertex along an edge. -/
  along_left : D.Along w n
  /-- So is the second. -/
  along_right : D.Along w o
  /-- The edge to the first is present. -/
  left : {w, n} ∈ K
  /-- The edge to the second is missing. -/
  right : {w, o} ∉ K

/-- The coloured vertices beside a hidden one. -/
theorem IsHidden.mem_iff {S : SweepStage D} {w n o x : V} (h : S.IsHidden K w n o) :
    x ∈ S.coloured ↔ {x} ∈ K ∧ x ≠ w := by
  rw [h.coloured_eq]; rfl

/-- A stage of `K` reached from the empty state: its state is spherical and linked to it, and all
present vertices are coloured but at most one hidden one. -/
structure IsReached (S : SweepStage D) (K : Finset (Finset V)) : Prop where
  /-- The edges of the stage are those of `K`. -/
  edges_eq : S.edges = stageGraph K
  /-- The state is spherical. -/
  isSpherical : S.state.IsSpherical
  /-- The state is linked to the empty one. -/
  linked : State.IsMoveLinked ⊥ S.state
  /-- All present vertices are coloured, or all but a hidden one. -/
  coloured : S.coloured = {x | {x} ∈ K} ∨ ∃ w n o, S.IsHidden K w n o

/-- The edges of a reached stage. -/
theorem IsReached.adj_iff {S : SweepStage D} (hS : S.IsReached K) {a b : V} :
    S.edges.Adj a b ↔ a ≠ b ∧ {a, b} ∈ K := by
  rw [hS.edges_eq]; rfl

/-- A stage with a hidden vertex or without is attached. -/
theorem IsReached.isAttached {S : SweepStage D} (hS : S.IsReached K) (hv : HasVertices K)
    (hcorK : ∀ t a, {D.proj t (D.pos t (Point.corner N a))} ∉ K) : S.IsAttached := by
  intro t p y hadj hpC
  have hmem : {D.proj t (D.pos t p)} ∈ K := by
    have : (stageGraph K).Adj (D.proj t (D.pos t p)) (D.proj t y) := hS.edges_eq ▸ hadj.2
    exact hv _ this.2 _ (Finset.mem_insert_self _ _)
  rcases hS.coloured with hC | ⟨w, n, o, hh⟩
  · exact absurd (hC ▸ hmem) hpC
  have hw : D.proj t (D.pos t p) = w := by
    by_contra e
    exact hpC (hh.mem_iff.2 ⟨hmem, e⟩)
  have hnw : n ≠ w := (hh.mem_iff.1 hh.left_mem).2
  subst hw
  obtain ⟨q, r, hrun, hr⟩ := SweptSkeleton.exists_run_to
    (fun c hc => hcorK t c (Point.eq_corner hc ▸ hmem)) hh.along_left hnw
  refine ⟨r, hr ▸ hh.left_mem, fun a ha => ⟨(hrun.onFace ha).2,
    SimpleGraph.Adj.reachable ⟨⟨hrun.cell_adj, ?_⟩, (D.pos_eq_zero_iff _ _ _).2 ha,
      (D.pos_eq_zero_iff _ _ _).2 (hrun.onFace ha).2⟩⟩⟩
  rw [hS.edges_eq, hr]
  exact ⟨hnw.symm, hh.left⟩

end SweepStage

/-- After a step the simplices with at least two vertices are faces again. -/
theorem GrowthStep.mem_of_one_lt_card {K' : Finset (Finset V)}
    (h : GrowthStep F D.Along K K') (hgraph : ∀ a b, D.graph.Adj a b ↔ a ≠ b ∧ {a, b} ∈ F)
    (hTri : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → {a, b, c} ∈ F → D.Tri a b c)
    (hK : ∀ s ∈ K, 1 < s.card → s ∈ F) : ∀ s ∈ K', 1 < s.card → s ∈ F := by
  intro s hs hcard
  cases h with
  | vertex w u hwu hu hw hF hpref hfull =>
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with hs | rfl | rfl
    · exact hK s hs hcard
    · simp at hcard
    · exact hF
  | edge w u u' hwu hwu' huu' h₁ h₂ hnew hF =>
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with hs | rfl | rfl
    · exact hK s hs hcard
    · obtain ⟨t, y, y', y'', -, -, h'', hy, -, hy''⟩ :=
        D.tri_lift w u u' (hTri w u u' hwu huu' hwu' hF)
      exact ((hgraph _ _).1 (hy ▸ hy'' ▸ D.adj_proj t y y'' h'' : D.graph.Adj w u')).2
    · exact hF
  | triangle w u u' hwu hwu' huu' h₁ h₂ h₃ hF =>
    simp only [Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact hK s hs hcard
    · exact hF

/-- A stage whose simplices are faces has edges of the subdivision alone. -/
theorem stageGraph_le_of_mem (hgraph : ∀ a b, D.graph.Adj a b ↔ a ≠ b ∧ {a, b} ∈ F)
    (hK : ∀ s ∈ K, 1 < s.card → s ∈ F) : stageGraph K ≤ D.graph :=
  fun a b h => (hgraph a b).2 ⟨h.1, hK _ h.2 (by rw [Finset.card_pair h.1]; omega)⟩

/-- Adding simplices of which one alone is an edge adds that edge alone to the graph. -/
theorem stageGraph_union_adj {X : Finset (Finset V)} {a b : V} (hab : a ≠ b)
    (hmem : {a, b} ∈ X) (honly : ∀ s ∈ X, s.card = 2 → s = {a, b}) (x y : V) :
    (stageGraph (K ∪ X)).Adj x y ↔
      (stageGraph K).Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  constructor
  · rintro ⟨hxy, hm⟩
    rcases Finset.mem_union.1 hm with hm | hm
    · exact .inl ⟨hxy, hm⟩
    · have e := honly _ hm (Finset.card_pair hxy)
      have hx : x ∈ ({a, b} : Finset V) := e ▸ Finset.mem_insert_self x _
      have hy : y ∈ ({a, b} : Finset V) :=
        e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      grind
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨h.1, Finset.mem_union_left _ h.2⟩
    · exact ⟨hab, Finset.mem_union_right _ hmem⟩
    · exact ⟨hab.symm, Finset.mem_union_right _ (Finset.pair_comm x y ▸ hmem)⟩

namespace SweepStage

section

variable [Finite τ]

omit [Finite τ] in
/-- A new vertex with two present neighbours along the edges of the gluing stays hidden: the
state does not change. -/
theorem IsReached.exists_hidden_vertex {S : SweepStage D} (hS : S.IsReached K)
    (hv : HasVertices K) {w u o : V} (hwu : w ≠ u) (hw : {w} ∉ K)
    (hgr : stageGraph (K ∪ {{w}, {w, u}}) ≤ D.graph)
    (hpresent : {x | {x} ∈ K ∪ {{w}, {w, u}}} = insert w S.coloured)
    (hcor : ∀ t a, D.proj t (D.pos t (Point.corner N a)) ∉ insert w S.coloured)
    (hold : ∀ a ∈ S.coloured, ∀ b ∈ S.coloured, D.Along a b → a ≠ b → {a, b} ∈ K)
    (hwC : w ∉ S.coloured) (huC : u ∈ S.coloured) (hwu' : D.Along w u)
    (hoC : o ∈ S.coloured) (ho : D.Along w o) (hou : o ≠ u) :
    ∃ S' : SweepStage D, S'.IsReached (K ∪ {{w}, {w, u}}) := by
  set K' : Finset (Finset V) := K ∪ {{w}, {w, u}} with hK'
  have hsub : K ⊆ K' := Finset.subset_union_left
  have hedges : ∀ x y, (stageGraph K').Adj x y ↔
      S.edges.Adj x y ∨ (x = w ∧ y = u) ∨ (x = u ∧ y = w) := fun x y => by
    rw [hS.edges_eq]
    exact stageGraph_union_adj hwu (by simp) (fun s hs hc => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      exact hs.resolve_left fun e => by simp [e] at hc) x y
  have hiso : ∀ x, ¬S.edges.Adj w x := fun x h =>
    hw (hv _ (hS.adj_iff.1 h).2 _ (Finset.mem_insert_self _ _))
  let T : SweepStage D := stageOf D K' S.coloured hgr
    (fun t a h => hcor t a (Set.mem_insert_of_mem w h))
    (fun a ha b hb hab hne => hsub (hold a ha b hb hab hne))
  have he : T.state = S.state := state_eq_of_isLeaf (S := S) (S' := T) rfl hedges hwC hiso hwu
    fun f y z z' hz hz' _ _ hy hzu hz'u => by
      obtain ⟨t', a', b', hab', ha', hb'⟩ := id hwu'
      obtain ⟨a, b, hab, rfl, rfl⟩ := D.edge_lift f.1 y z hz
        (.inr ⟨t', a', b', hab', ha'.trans hy.symm, hb'.trans hzu.symm⟩)
      obtain ⟨a₂, b₂, hab₂, ha₂, rfl⟩ := D.edge_lift f.1 _ z' hz'
        (.inr ⟨t', a', b', hab', ha'.trans hy.symm, hb'.trans hz'u.symm⟩)
      obtain ⟨q, r, hrun, hr⟩ := SweptSkeleton.exists_run_to
        (fun c hc => hcor f.1 c (by
          rw [← Point.eq_corner hc, hy]
          exact Set.mem_insert w _))
        (hy.symm ▸ hwu') (hy.symm ▸ hwu.symm)
      have end_eq : ∀ {a₀ b₀ : Point N}, D.pos f.1 a₀ = D.pos f.1 a → a₀.Adj b₀ →
          D.proj f.1 (D.pos f.1 b₀) = u → D.pos f.1 b₀ = D.pos f.1 r := by
        intro a₀ b₀ ha₀ hadj hb₀
        have hne : D.pos f.1 b₀ ≠ D.pos f.1 a := fun e =>
          hwu (hy.symm.trans ((congrArg (D.proj f.1) e).symm.trans hb₀))
        have hin : Point.StrictBetween q a₀ r := (hrun.pos_iff a₀).2 ha₀
        have hrun₀ : D.IsRun f.1 q a₀ r :=
          ⟨hin, fun z => (hrun.pos_iff z).trans (by rw [ha₀])⟩
        rcases hrun₀.eq_or_eq_of_adj hadj (ha₀ ▸ hne) with rfl | rfl
        · exact absurd (hb₀.trans hr.symm) hrun.neighbours.2.1
        · rfl
      rw [end_eq rfl hab hzu, end_eq ha₂ hab₂ hz'u]
  refine ⟨T, rfl, he ▸ hS.isSpherical, he ▸ hS.linked, .inr ⟨w, u, o, ?_⟩⟩
  refine ⟨by simp [hK'], ?_, huC, hoC, hwu', ho, by simp [hK'], fun h => ?_⟩
  · ext z
    show z ∈ S.coloured ↔ _
    have := Set.ext_iff.1 hpresent z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff] at this ⊢
    grind
  · simp only [hK', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact hw (hv _ h _ (Finset.mem_insert_self _ _))
    · have := congrArg Finset.card h
      have hwo : w ≠ o := fun e => hwC (e ▸ hoC)
      simp [hwo] at this
    · have : o ∈ ({w, u} : Finset V) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self o)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e | e
      exacts [hwC (e ▸ hoC), hou e]

/-- **A vertex step.** -/
theorem IsReached.exists_vertex (hgraph : ∀ a b, D.graph.Adj a b ↔ a ≠ b ∧ {a, b} ∈ F)
    {S : SweepStage D} (hS : S.IsReached K) (hv : HasVertices K) {w u : V}
    (hwu : w ≠ u) (hu : {u} ∈ K) (hw : {w} ∉ K) (hpref : ∀ x, {x} ∈ K → {w, x} ∈ F → D.Along w x →
      D.Along w u)
    (hfull : ∀ x y, x ≠ y → {x} ∈ K → {y} ∈ K → {x, y} ∈ F → {x, y} ∈ K)
    (hgr : stageGraph (K ∪ {{w}, {w, u}}) ≤ D.graph)
    (hcor : ∀ t a, {D.proj t (D.pos t (Point.corner N a))} ∉ K ∪ {{w}, {w, u}}) :
    ∃ S' : SweepStage D, S'.IsReached (K ∪ {{w}, {w, u}}) := by
  set K' : Finset (Finset V) := K ∪ {{w}, {w, u}} with hK'
  have hsub : K ⊆ K' := Finset.subset_union_left
  -- before a vertex step nothing is hidden
  have hC : S.coloured = {x | {x} ∈ K} := hS.coloured.resolve_right fun ⟨h, n, o, hh⟩ => by
    have ho := hh.mem_iff.1 hh.right_mem
    exact hh.right (hfull h o ho.2.symm hh.mem ho.1
      ((hgraph h o).1 (hh.along_right.graph_adj ho.2.symm)).2)
  have hwC : w ∉ S.coloured := hC ▸ hw
  have huC : u ∈ S.coloured := hC ▸ hu
  have hedges : ∀ x y, (stageGraph K').Adj x y ↔
      S.edges.Adj x y ∨ (x = w ∧ y = u) ∨ (x = u ∧ y = w) := fun x y => by
    rw [hS.edges_eq]
    exact stageGraph_union_adj hwu (by simp) (fun s hs hc => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      exact hs.resolve_left fun e => by simp [e] at hc) x y
  have hiso : ∀ x, ¬S.edges.Adj w x := fun x h =>
    hw (hv _ (hS.adj_iff.1 h).2 _ (Finset.mem_insert_self _ _))
  have hpresent : {x | {x} ∈ K'} = insert w S.coloured := by
    ext x
    simp only [hC, hK', Set.mem_ofPred_eq, Set.mem_insert_iff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact .inr h
      · exact .inl (Finset.singleton_inj.1 h)
      · have := congrArg Finset.card h
        simp [hwu] at this
    · rintro (rfl | h)
      · exact .inr (.inl rfl)
      · exact .inl h
  have hcor' : ∀ t a, D.proj t (D.pos t (Point.corner N a)) ∉ insert w S.coloured :=
    fun t a h => hcor t a (by rw [← hpresent] at h; exact h)
  have hold : ∀ a ∈ S.coloured, ∀ b ∈ S.coloured, D.Along a b → a ≠ b → {a, b} ∈ K :=
    fun a ha b hb hab hne => hfull a b hne (hC ▸ ha :) (hC ▸ hb :)
      ((hgraph a b).1 (hab.graph_adj hne)).2
  by_cases hex : ∃ x ∈ S.coloured, D.Along w x
  swap
  · -- a small sphere, then a band to `u`
    push Not at hex
    let T : SweepStage D := stageOf D K (insert w S.coloured)
      (fun a b h => S.edges_le (hS.adj_iff.2 h)) hcor' (by
        rintro a (rfl | ha) b (rfl | hb) hab hne
        exacts [absurd rfl hne, absurd hab (hex b hb), absurd hab.symm (hex a ha),
          hold a ha b hb hab hne])
    have hfill := state_eq_fill (S := S) (S' := T) (w := w) rfl (fun x y h => hS.adj_iff.1 h)
      (fun x y h => .inl (hS.adj_iff.2 h)) (.inl hiso)
    obtain ⟨hT, hlink⟩ :=
      isMoveLinked_of_no_neighbour (S' := T) rfl hwC hex hfill hS.isSpherical
    let T' : SweepStage D := stageOf D K' (insert w S.coloured) hgr hcor'
      (fun a ha b hb hab hne => hsub (T.pos_mem_of_along ha hb hab hne).2)
    rcases state_eq_or_isGoodBand_of_isolated (S := T) (S' := T') (a := w) (b := u) rfl
      (fun x y => (hedges x y).trans (or_congr_left (by rw [hS.edges_eq]; exact Iff.rfl)))
      (fun x h => hiso x (hS.adj_iff.2 h)) hwu (hex u huC) with e | e
    · exact ⟨T', rfl, e ▸ hT, e ▸ hS.linked.trans hlink, .inl hpresent.symm⟩
    · obtain ⟨hT', hlink'⟩ := State.Similar.isMoveLinked (.inl e) hT
      exact ⟨T', rfl, hT', (hS.linked.trans hlink).trans hlink', .inl hpresent.symm⟩
  obtain ⟨x, hxC, hx⟩ := hex
  have hwu' : D.Along w u := hpref x (hC ▸ hxC :)
    ((hgraph w x).1 (hx.graph_adj fun e => hwC (e ▸ hxC))).2 hx
  by_cases htwo : ∃ o ∈ S.coloured, D.Along w o ∧ o ≠ u
  · -- the vertex stays hidden
    obtain ⟨o, hoC, ho, hou⟩ := htwo
    exact hS.exists_hidden_vertex hv hwu hw hgr hpresent hcor' hold hwC huC hwu' hoC ho hou
  · -- one neighbour: the ends move
    push Not at htwo
    have hadj : (stageGraph K').Adj w u := (hedges w u).2 (.inr (.inl ⟨rfl, rfl⟩))
    let T : SweepStage D := stageOf D K' (insert w S.coloured) hgr hcor' (by
      rintro a (rfl | ha) b (rfl | hb) hab hne
      · exact absurd rfl hne
      · exact (htwo b hb hab) ▸ hadj.2
      · rw [htwo a ha hab.symm]; exact hadj.symm.2
      · exact hsub (hold a ha b hb hab hne))
    have hfill := state_eq_fill (S := S) (S' := T) (w := w) rfl
      (fun a b h => (hedges a b).2 (.inl h))
      (fun a b h => ((hedges a b).1 h).imp id (Or.imp
        (fun ⟨e, e'⟩ => ⟨e, e' ▸ huC, by rw [e, e']; exact hwu'⟩)
        fun ⟨e, e'⟩ => ⟨e', e ▸ huC, by rw [e, e']; exact hwu'.symm⟩)) (.inl hiso)
    obtain ⟨hT, hlink⟩ :=
      isMoveLinked_of_one_neighbour (S' := T) rfl hwC huC hwu' htwo hfill hS.isSpherical
    exact ⟨T, rfl, hT, hS.linked.trans hlink, .inl hpresent.symm⟩

end

end SweepStage

end NormalSurfaces
