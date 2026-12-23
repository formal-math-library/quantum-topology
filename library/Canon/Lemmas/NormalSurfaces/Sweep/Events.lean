/-
The states of a growing stage are linked by moves.
-/
import Canon.Lemmas.NormalSurfaces.Sweep.VertexStep

/-!
# The states of a sweep are linked

Each step of the growth of a skeleton changes the state by nothing, by a good band, by moving
ends, by a new small sphere, or by filling a gap that is short or leads between two components.

## Main results

* `NormalSurfaces.SweptSkeleton.exists_stage_isMoveLinked`: **the state of the last stage is
  linked to the empty state.**
-/

open Relation

namespace NormalSurfaces

variable {τ : Type} {V : Type*} {g : TetrahedralGluing τ} {N : ℕ}
  {D : SweptSkeleton g N V} [DecidableEq V] {F : Set (Finset V)} {K : Finset (Finset V)}

namespace SweepStage

section

variable [Finite τ]

/-- An edge step off the edges of the gluing is a good band or changes nothing. -/
theorem IsReached.exists_edge_not_along {S : SweepStage D} (hS : S.IsReached K)
    (hv : HasVertices K) {K' : Finset (Finset V)} (hsub : K ⊆ K') (hex : IsExactGraph S.edges D.Tri)
    {w u u' : V} (hwu : w ≠ u) (huu' : u ≠ u') (h₁ : {w, u} ∈ K) (h₂ : {u, u'} ∈ K)
    (htri : D.Tri w u u') (halong : ¬D.Along w u') (hgr : stageGraph K' ≤ D.graph)
    (hcor : ∀ t a, {D.proj t (D.pos t (Point.corner N a))} ∉ K')
    (hpresent : ∀ x, ({x} ∈ K' ↔ {x} ∈ K))
    (hedges : ∀ x y, (stageGraph K').Adj x y ↔
      S.edges.Adj x y ∨ (x = w ∧ y = u') ∨ (x = u' ∧ y = w)) :
    ∃ S' : SweepStage D, S'.IsReached K' := by
  let T : SweepStage D := stageOf D K' S.coloured hgr S.corner_notMem
    fun a ha b hb hab hne => hsub (hS.adj_iff.1 (S.pos_mem_of_along ha hb hab hne)).2
  have hcol : T.coloured = {x | {x} ∈ K'} ∨ ∃ h n o, T.IsHidden K' h n o := by
    rcases hS.coloured with hC | ⟨h, n, o, hh⟩
    · exact .inl (hC.trans (Set.ext fun x => (hpresent x).symm))
    · refine .inr ⟨h, n, o, (hpresent h).2 hh.mem, hh.coloured_eq.trans
        (Set.ext fun x => and_congr_left' (hpresent x).symm), hh.left_mem, hh.right_mem,
        hh.along_left, hh.along_right, hsub hh.left, fun he => ?_⟩
      have hho : h ≠ o := fun e => (hh.mem_iff.1 hh.right_mem).2 e.symm
      rcases (hedges h o).1 ⟨hho, he⟩ with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hh.right (hS.adj_iff.1 e).2, halong hh.along_right,
        halong hh.along_right.symm]
  have hcor₀ : ∀ t a, {D.proj t (D.pos t (Point.corner N a))} ∉ K :=
    fun t a h => hcor t a (hsub h)
  rcases state_eq_or_isGoodBand (S := S) (S' := T) rfl hedges hex
    (hS.isAttached hv hcor₀) (hS.adj_iff.2 ⟨hwu, h₁⟩) (hS.adj_iff.2 ⟨huu', h₂⟩)
    htri halong with e | e
  · exact ⟨T, rfl, e ▸ hS.isSpherical, e ▸ hS.linked, hcol⟩
  · obtain ⟨hT, hlink⟩ := State.Similar.isMoveLinked (.inl e) hS.isSpherical
    exact ⟨T, rfl, hT, hS.linked.trans hlink, hcol⟩

/-- An edge that closes the hidden vertex fills a gap. -/
theorem IsReached.exists_edge_closing (hrev : g.HasNoReversedEdge) {S : SweepStage D}
    (hS : S.IsReached K) (hv : HasVertices K) (hex : IsExactGraph S.edges D.Tri)
    {K' : Finset (Finset V)} (hsub : K ⊆ K') {h n o x u : V} (hh : S.IsHidden K h n o)
    (hxC : x ∈ S.coloured) (hx : D.Along h x) (huh : {h, u} ∈ K) (hux : {u, x} ∈ K)
    (htri : D.Tri h u x) (huh' : u ≠ h) (hux' : u ≠ x) (hnew : {h, x} ∉ K)
    (hgr : stageGraph K' ≤ D.graph)
    (hcor : ∀ t a, {D.proj t (D.pos t (Point.corner N a))} ∉ K')
    (hpresent : ∀ x, ({x} ∈ K' ↔ {x} ∈ K))
    (hedges' : ∀ a b, (stageGraph K').Adj a b ↔
      S.edges.Adj a b ∨ (a = h ∧ b = x) ∨ (a = x ∧ b = h)) :
    ∃ S' : SweepStage D, S'.IsReached K' := by
  have hh_ne : ∀ {x}, x ∈ S.coloured → x ≠ h := fun hx => (hh.mem_iff.1 hx).2
  have hxne : x ≠ h := hh_ne hxC
  have hnx : n ≠ x := by
    rintro rfl
    exact hnew hh.left
  have hcorH : ∀ t a, D.proj t (D.pos t (Point.corner N a)) ≠ h := fun t a e =>
    hcor t a (e ▸ (hpresent h).2 hh.mem)
  have hall : ({z | {z} ∈ K'} : Set V) = insert h S.coloured := by
    ext z
    rw [Set.mem_ofPred_eq, hpresent, Set.mem_insert_iff, hh.coloured_eq]
    by_cases e : z = h
    · simp [e, hh.mem]
    · simp [e]
  let T : SweepStage D := stageOf D K' (insert h S.coloured) hgr
    (fun t a => by
      rintro (e | e)
      exacts [hcorH t a e, S.corner_notMem t a e]) (by
      have star : ∀ b ∈ S.coloured, D.Along h b → (stageGraph K').Adj h b := by
        intro b hb hab
        rcases SweptSkeleton.Along.eq_or_eq hcorH hh.along_left hx hab (hh_ne hh.left_mem) hxne
          (hh_ne hb) hnx with e | e
        · exact e ▸ ⟨(hh_ne hh.left_mem).symm, hsub hh.left⟩
        · exact e ▸ (hedges' h x).2 (.inr (.inl ⟨rfl, rfl⟩))
      rintro a (rfl | ha) b (rfl | hb) hab hne
      exacts [absurd rfl hne, (star b hb hab).2, (star a ha hab.symm).symm.2,
        hsub (hS.adj_iff.1 (S.pos_mem_of_along ha hb hab hne)).2])
  have hadj : ∀ {a b}, a ≠ b → {a, b} ∈ K → S.edges.Adj a b :=
    fun hab hm => hS.adj_iff.2 ⟨hab, hm⟩
  obtain ⟨t, q, r, hgap, hfill, hgood⟩ := exists_state_eq_fillGap (S := S) (S' := T) (w := h)
    (n := n) (o := x) (u := u) rfl hedges' (fun e => hh_ne e rfl) hh.left_mem
    (hadj (hh_ne hh.left_mem).symm hh.left) hh.along_left hxC hx
    (fun e => hnew (hS.adj_iff.1 e).2) hex
    (hS.isAttached hv fun t a h => hcor t a (hsub h)) (hadj huh'.symm huh) (hadj hux' hux) htri
  obtain ⟨hT, hlink⟩ := hgap.isMoveLinked_fillGap hrev hS.isSpherical hgood
  exact ⟨T, rfl, hfill ▸ hT, hfill ▸ hS.linked.trans hlink, .inl hall.symm⟩

/-- **An edge step.** -/
theorem IsReached.exists_edge (hrev : g.HasNoReversedEdge)
    (hTri : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → {a, b, c} ∈ F → D.Tri a b c)
    {S : SweepStage D} (hS : S.IsReached K) (hv : HasVertices K)
    (hexact : IsExactStage K) (hKF : ∀ s ∈ K, 1 < s.card → s ∈ F) {w u u' : V}
    (hwu : w ≠ u) (hwu' : w ≠ u') (huu' : u ≠ u')
    (h₁ : {w, u} ∈ K) (h₂ : {u, u'} ∈ K) (hnew : {w, u'} ∉ K) (hF : {w, u, u'} ∈ F)
    (hgr : stageGraph (K ∪ {{w, u'}, {w, u, u'}}) ≤ D.graph)
    (hcor : ∀ t a, {D.proj t (D.pos t (Point.corner N a))} ∉ K ∪ {{w, u'}, {w, u, u'}}) :
    ∃ S' : SweepStage D, S'.IsReached (K ∪ {{w, u'}, {w, u, u'}}) := by
  set K' : Finset (Finset V) := K ∪ {{w, u'}, {w, u, u'}} with hK'
  have hsub : K ⊆ K' := Finset.subset_union_left
  have hex : IsExactGraph S.edges D.Tri := fun z hsymm hz => by
    rw [hS.edges_eq] at hz ⊢
    exact hexact z hsymm fun a b c ht hab hbc hac => hz a b c (by
      exact hTri a b c hab.1 hbc.1 hac.1 (hKF _ ht (by simp [hab.1, hbc.1, hac.1]))) hab hbc hac
  have hedges : ∀ x y, (stageGraph K').Adj x y ↔
      S.edges.Adj x y ∨ (x = w ∧ y = u') ∨ (x = u' ∧ y = w) := fun x y => by
    rw [hS.edges_eq]
    exact stageGraph_union_adj hwu' (by simp) (fun s hs hc => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      exact hs.resolve_right fun e => by simp [e, hwu, hwu', huu'] at hc) x y
  have hpresent : ∀ x, ({x} ∈ K' ↔ {x} ∈ K) := by
    intro x
    simp only [hK', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, Or.inl⟩
    rintro (h | h | h)
    · exact h
    all_goals
      have := congrArg Finset.card h
      simp [hwu, hwu', huu'] at this
  have hwK : {w} ∈ K := hv _ h₁ _ (Finset.mem_insert_self _ _)
  have hu'K : {u'} ∈ K := hv _ h₂ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  by_cases halong : D.Along w u'
  swap
  · exact hS.exists_edge_not_along hv hsub hex hwu huu' h₁ h₂ (hTri w u u' hwu huu' hwu' hF)
      halong hgr hcor hpresent hedges
  -- the edge closes the hidden vertex
  have hno : ¬(w ∈ S.coloured ∧ u' ∈ S.coloured) := fun h =>
    hnew (hS.adj_iff.1 (S.pos_mem_of_along h.1 h.2 halong hwu')).2
  rcases hS.coloured with hC | ⟨h, n, o, hh⟩
  · exact absurd ⟨hC ▸ hwK, hC ▸ hu'K⟩ hno
  have hh_ne : ∀ {x}, x ∈ S.coloured → x ≠ h := fun hx => (hh.mem_iff.1 hx).2
  have hcase : h = w ∨ h = u' := by
    by_contra e
    simp only [not_or] at e
    exact hno ⟨hh.mem_iff.2 ⟨hwK, Ne.symm e.1⟩, hh.mem_iff.2 ⟨hu'K, Ne.symm e.2⟩⟩
  obtain ⟨x, hwx, hxC, hx, huh, hux, htri⟩ : ∃ x, ({w, u'} : Finset V) = {h, x} ∧
      x ∈ S.coloured ∧ D.Along h x ∧ {h, u} ∈ K ∧ {u, x} ∈ K ∧ D.Tri h u x := by
    rcases hcase with rfl | rfl
    · exact ⟨u', rfl, hh.mem_iff.2 ⟨hu'K, hwu'.symm⟩, halong, h₁, h₂,
        hTri _ _ _ hwu huu' hwu' hF⟩
    · refine ⟨w, Finset.pair_comm _ _, hh.mem_iff.2 ⟨hwK, hwu'⟩, halong.symm,
        Finset.pair_comm u h ▸ h₂, Finset.pair_comm w u ▸ h₁,
        hTri _ _ _ huu'.symm hwu.symm hwu'.symm ?_⟩
      have : ({h, u, w} : Finset V) = {w, u, h} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rwa [this]
  have hedges' : ∀ a b, (stageGraph K').Adj a b ↔
      S.edges.Adj a b ∨ (a = h ∧ b = x) ∨ (a = x ∧ b = h) := by
    intro a b
    refine (hedges a b).trans (or_congr_right ?_)
    have h1 : h ∈ ({w, u'} : Finset V) := hwx ▸ Finset.mem_insert_self h _
    have h2 : x ∈ ({w, u'} : Finset V) :=
      hwx ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have := hh_ne hxC
    grind
  have huh' : u ≠ h := by rintro rfl; rcases hcase with e | e; exacts [hwu e.symm, huu' e]
  have hux' : u ≠ x := by
    have h2 : x ∈ ({w, u'} : Finset V) :=
      hwx ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with rfl | rfl
    exacts [hwu.symm, huu']
  exact hS.exists_edge_closing hrev hv hex hsub hh hxC hx huh hux htri huh' hux'
    (fun e => hnew (hwx ▸ e)) hgr hcor hpresent hedges'

omit [Finite τ] in
/-- **A triangle step** changes nothing. -/
theorem IsReached.exists_triangle {S : SweepStage D} (hS : S.IsReached K) {w u u' : V}
    (hwu : w ≠ u) (hwu' : w ≠ u') (huu' : u ≠ u') :
    ∃ S' : SweepStage D, S'.IsReached (K ∪ {{w, u, u'}}) := by
  have hmem : ∀ s : Finset V, s.card ≤ 2 → (s ∈ K ∪ {{w, u, u'}} ↔ s ∈ K) := by
    intro s hs
    simp only [Finset.mem_union, Finset.mem_singleton, or_iff_left_iff_imp]
    rintro rfl
    simp [hwu, hwu', huu'] at hs
  have hsingle : ∀ x : V, ({x} ∈ K ∪ {{w, u, u'}} ↔ {x} ∈ K) := fun x => hmem _ (by simp)
  have hedges : stageGraph (K ∪ {{w, u, u'}}) = stageGraph K :=
    SimpleGraph.ext (funext fun a => funext fun b =>
      propext (and_congr_right fun _ => hmem _ (Finset.card_le_two)))
  refine ⟨S, ⟨hS.edges_eq.trans hedges.symm, hS.isSpherical, hS.linked, hS.coloured.imp
    (fun h => h.trans (Set.ext fun x => (hsingle x).symm)) fun ⟨h, n, o, hh⟩ => ⟨h, n, o, ?_⟩⟩⟩
  exact ⟨(hsingle h).2 hh.mem,
    hh.coloured_eq.trans (Set.ext fun x => and_congr_left' (hsingle x).symm), hh.left_mem,
    hh.right_mem, hh.along_left, hh.along_right, (hmem _ Finset.card_le_two).2 hh.left,
    fun e => hh.right ((hmem _ Finset.card_le_two).1 e)⟩

end

end SweepStage

namespace SweptSkeleton

open SweepStage

variable [Finite τ]

/-- **The state of the last stage is linked to the empty state.**  If the last stage has every
edge between its vertices and no corner, all its vertices are coloured and the state is
spherical. -/
theorem exists_stage_isMoveLinked (hrev : g.HasNoReversedEdge)
    (hgraph : ∀ a b, D.graph.Adj a b ↔ a ≠ b ∧ {a, b} ∈ F)
    (hTri : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → {a, b, c} ∈ F → D.Tri a b c) {w₀ : V}
    (hK : ReflTransGen (GrowthStep F D.Along) {{w₀}} K)
    (hcor : ∀ t a, {D.proj t (D.pos t (Point.corner N a))} ∉ K)
    (hfull : ∀ a b, a ≠ b → {a} ∈ K → {b} ∈ K → {a, b} ∈ F → {a, b} ∈ K) :
    ∃ S : SweepStage D, S.coloured = {x | {x} ∈ K} ∧ S.edges = stageGraph K ∧
      S.state.IsSpherical ∧ State.IsMoveLinked ⊥ S.state := by
  suffices key : ∀ K', ReflTransGen (GrowthStep F D.Along) {{w₀}} K' → K' ⊆ K →
      (∀ s ∈ K', 1 < s.card → s ∈ F) ∧ ∃ S : SweepStage D, S.IsReached K' by
    obtain ⟨-, S, hS⟩ := key K hK subset_rfl
    refine ⟨S, hS.coloured.resolve_right fun ⟨h, n, o, hh⟩ => ?_, hS.edges_eq, hS.isSpherical,
      hS.linked⟩
    have ho := hh.mem_iff.1 hh.right_mem
    exact hh.right (hfull h o ho.2.symm hh.mem ho.1
      ((hgraph h o).1 (hh.along_right.graph_adj ho.2.symm)).2)
  intro K' hK'
  induction hK' with
  | refl =>
    intro hsub
    refine ⟨fun s hs hc => by simp [Finset.mem_singleton.1 hs] at hc, ?_⟩
    have hedge : ∀ a b, ¬(stageGraph ({{w₀}} : Finset (Finset V))).Adj a b := fun a b h => by
      have := congrArg Finset.card (Finset.mem_singleton.1 h.2)
      simp [h.1] at this
    have hgr : stageGraph ({{w₀}} : Finset (Finset V)) ≤ D.graph :=
      fun a b h => absurd h (hedge a b)
    let E : SweepStage D := stageOf D {{w₀}} ∅ hgr (fun t a => Set.notMem_empty _)
      fun a ha => absurd ha (Set.notMem_empty a)
    have hE : E.state = ⊥ := le_bot_iff.1 (State.le_iff.2
      ⟨fun t p hp => absurd hp (Set.notMem_empty _),
        fun f p q h => absurd h.2.2.1 (Set.notMem_empty _)⟩)
    have hempty : IsEmpty E.state.Crossing := ⟨fun φ => Set.notMem_empty _ φ.near_mem⟩
    have hsph : E.state.IsSpherical := by
      simp [State.IsSpherical, State.chi, State.numComponents, FlagSurface.eulerChar,
        StateCircles.numCircles]
    let S : SweepStage D := stageOf D {{w₀}} {w₀} hgr
      (fun t a h => hcor t a (hsub (by rw [Set.mem_singleton_iff.1 h]; simp)))
      fun a ha b hb _ hne => absurd ((ha : a = w₀).trans (hb : b = w₀).symm) hne
    have hins : S.coloured = insert w₀ E.coloured := (insert_empty_eq w₀).symm
    obtain ⟨hS, hlink⟩ := isMoveLinked_of_no_neighbour (S := E) (S' := S) hins
      (Set.notMem_empty w₀) (fun x hx => absurd hx (Set.notMem_empty x))
      (state_eq_fill (S := E) (S' := S) hins le_rfl (fun x y h => .inl h)
        (.inl fun x => hedge w₀ x)) hsph
    refine ⟨S, rfl, hS, hE ▸ hlink, .inl (Set.ext fun x => ?_)⟩
    show x = w₀ ↔ _
    simp
  | @tail K₁ K₂ hK₁ hstep ih =>
    intro hsub
    obtain ⟨hF, S, hS⟩ := ih (hstep.subset.trans hsub)
    have hF' := hstep.mem_of_one_lt_card hgraph hTri hF
    have hgr := stageGraph_le_of_mem hgraph hF'
    have hcor' : ∀ t a, {D.proj t (D.pos t (Point.corner N a))} ∉ K₂ :=
      fun t a h => hcor t a (hsub h)
    obtain ⟨hv, hexact⟩ := isExact_of_reflTransGen hK₁
    refine ⟨hF', ?_⟩
    cases hstep with
    | vertex w u hwu hu hw hwuF hpref hfull' =>
      exact hS.exists_vertex hgraph hv hwu hu hw hpref hfull' hgr hcor'
    | edge w u u' hwu hwu' huu' h₁ h₂ hnew hF₃ =>
      exact hS.exists_edge hrev hTri hv hexact hF hwu hwu' huu' h₁ h₂ hnew hF₃ hgr hcor'
    | triangle w u u' hwu hwu' huu' h₁ h₂ h₃ hF₃ =>
      exact hS.exists_triangle hwu hwu' huu'

end SweptSkeleton

end NormalSurfaces
