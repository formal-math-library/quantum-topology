/-
A stage with one more coloured vertex.
-/
import Canon.Lemmas.NormalSurfaces.Pattern.FillRel
import Canon.Lemmas.NormalSurfaces.Sweep.EdgeStep
import Canon.Lemmas.NormalSurfaces.Sweep.Runs

/-!
# A stage with one more coloured vertex

Colouring a vertex together with its edges to coloured neighbours along the edges of the gluing
fills the points at the vertex, if it had no edge before or already an edge to one of them.  When
it had an edge to the one neighbour and the edge to the other closes a triangle of an exact
attached stage, the filled points are a gap which is short or leads between two components.

## Main results

* `NormalSurfaces.SweepStage.state_eq_fill`: **colouring a vertex fills its points.**
* `NormalSurfaces.SweepStage.exists_state_eq_fillGap`: **colouring a hidden vertex fills a short
  gap or one between two components.**
-/

open Relation

namespace NormalSurfaces

variable {τ : Type} {V : Type*} {g : TetrahedralGluing τ} {N : ℕ}
  {D : SweptSkeleton g N V}

namespace SweptSkeleton

/-- A neighbour at another place of a point of a run stands at one of its ends. -/
theorem IsRun.eq_or_eq_of_adj {t : τ} {q p r x : Point N} (h : D.IsRun t q p r) (hx : p.Adj x)
    (hne : D.pos t x ≠ D.pos t p) : x = q ∨ x = r := by
  obtain ⟨a, b, hab, h0, h1, h2⟩ := h.between
  obtain ⟨hx0, hx1, hx2⟩ := hx.onEdge hab h0 h1 h2
  rcases hx1.lt_or_eq with e | e
  · rcases hx2.lt_or_eq with e' | e'
    · exact absurd ((h.pos_iff x).1 ⟨a, b, hab,
        fun c ha hb => ⟨(h0 c ha hb).1, hx0 c ha hb, (h0 c ha hb).2.2⟩, e, e'⟩) hne
    · exact .inr (Point.eq_of_edge hab hx0 (fun c ha hb => (h0 c ha hb).2.2) e')
  · exact .inl (Point.eq_of_edge hab hx0 (fun c ha hb => (h0 c ha hb).1) e.symm)

/-- The run of a point, turned so that it ends at the given neighbour of its vertex. -/
theorem exists_run_to {t : τ} {x : Point N} {n : V} (hx : ∀ c, x.1 c ≠ N + 1)
    (hn : D.Along (D.proj t (D.pos t x)) n) (hne : n ≠ D.proj t (D.pos t x)) :
    ∃ q r, D.IsRun t q x r ∧ D.proj t (D.pos t r) = n := by
  obtain ⟨q, r, h⟩ := exists_run (D := D) hx
  obtain ⟨t', a, b, hab, ha, rfl⟩ := hn
  rcases h.neighbours.2.2 t' a b hab ha hne with e | e
  exacts [⟨r, q, h.symm, e.symm⟩, ⟨q, r, h, e.symm⟩]

end SweptSkeleton

namespace SweepStage

variable {S S' : SweepStage D} {w : V}

/-- A vertex that gets coloured stands at no corner. -/
theorem inner_of_coloured {t : τ} {x : Point N} (hx : D.proj t (D.pos t x) ∈ S.coloured) :
    ∀ c, x.1 c ≠ N + 1 :=
  fun c hc => S.corner_notMem t c (Point.eq_corner hc ▸ hx)

/-- The points at one place are joined by filling their vertex. -/
theorem eqvGen_fillStep_of_pos_eq (Q : State g N) {f : τ × Fin 4} {x x' : Point N}
    (hx : x.OnFace f.2) (hw : D.proj f.1 (D.pos f.1 x) = w) (h : D.pos f.1 x' = D.pos f.1 x) :
    EqvGen (Q.FillStep (D.vertexPoints w) f) x x' := by
  have key : ∀ y, ReflTransGen (fun a b => a.Adj b ∧ D.pos f.1 b = D.pos f.1 a) x y →
      D.pos f.1 y = D.pos f.1 x ∧ EqvGen (Q.FillStep (D.vertexPoints w) f) x y := by
    intro y hy
    induction hy with
    | refl => exact ⟨rfl, EqvGen.refl _⟩
    | @tail a b _ hab ih =>
      refine ⟨hab.2.trans ih.1, EqvGen.trans _ _ _ ih.2 (EqvGen.rel _ _ (.inr ⟨?_, ?_, hab.1,
        .inr ?_, .inr ?_⟩))⟩
      · exact (SweptSkeleton.onFace_iff_of_pos_eq ih.1 _).2 hx
      · exact (SweptSkeleton.onFace_iff_of_pos_eq (hab.2.trans ih.1) _).2 hx
      · show D.proj f.1 (D.pos f.1 a) = w
        rw [ih.1, hw]
      · show D.proj f.1 (D.pos f.1 b) = w
        rw [hab.2, ih.1, hw]
  exact (key x' (D.pos_connected f.1 x x' h.symm)).2

/-- **Colouring a vertex fills its points.**  The vertex `w` had no edge, or one to a coloured
neighbour along an edge of the gluing, and it is coloured with new edges of that kind alone. -/
theorem state_eq_fill (hC : S'.coloured = insert w S.coloured) (hE : S.edges ≤ S'.edges)
    (hnew : ∀ x y, S'.edges.Adj x y → S.edges.Adj x y ∨
      x = w ∧ y ∈ S.coloured ∧ D.Along x y ∨ y = w ∧ x ∈ S.coloured ∧ D.Along x y)
    (hanchor : (∀ x, ¬S.edges.Adj w x) ∨ ∃ n ∈ S.coloured, S.edges.Adj w n ∧ D.Along w n) :
    S'.state = S.state.fill (D.vertexPoints w) (D.isGlueInvariant_vertexPoints w) := by
  have hsub : S.coloured ⊆ S'.coloured := hC ▸ Set.subset_insert w S.coloured
  have hwC : w ∈ S'.coloured := hC ▸ Set.mem_insert w S.coloured
  have hmem : ∀ {t} {x : Point N}, D.proj t (D.pos t x) ∈ S'.coloured →
      x ∈ S.state.pts t ∨ x ∈ D.vertexPoints w t := fun {t x} hx => by
    rw [hC] at hx
    exact hx.symm.imp id id
  have hle : S.state ≤ S'.state := State.le_iff.2 ⟨fun t x hx => hsub hx, fun f p q h =>
    ⟨h.1, h.2.1, hsub h.2.2.1, hsub h.2.2.2.1, h.2.2.2.2.mono (faceGraph_mono hE f)⟩⟩
  refine le_antisymm (State.le_iff.2 ⟨fun t x hx => (State.mem_fill_pts _ _).2 (hmem hx), ?_⟩)
    ((State.fill_le_iff _ _).2 ⟨hle, fun t x hx => ?_⟩)
  swap
  · show D.proj t (D.pos t x) ∈ S'.coloured
    rw [show D.proj t (D.pos t x) = w from hx]
    exact hwC
  rintro f p q ⟨hp, hq, hpC, hqC, ⟨W⟩⟩
  refine (S.state.rel_fill_iff _).2 ⟨hp, hmem hpC, ?_⟩
  -- coloured points that the old stage joins in the face are joined by filling
  have rep : ∀ x : Point N, x.OnFace f.2 → D.proj f.1 (D.pos f.1 x) ∈ S'.coloured →
      (∀ y, (S.faceGraph f).Reachable (D.pos f.1 x) y → y = D.pos f.1 x) ∧
          D.proj f.1 (D.pos f.1 x) = w ∨
        ∃ x', x'.OnFace f.2 ∧ D.proj f.1 (D.pos f.1 x') ∈ S.coloured ∧
          EqvGen (S.state.FillStep (D.vertexPoints w) f) x x' ∧
            (S.faceGraph f).Reachable (D.pos f.1 x) (D.pos f.1 x') := by
    intro x hx hxC
    rcases hmem hxC with h | h
    · exact .inr ⟨x, hx, h, EqvGen.refl _, SimpleGraph.Reachable.refl _⟩
    replace h : D.proj f.1 (D.pos f.1 x) = w := h
    rcases hanchor with hiso | ⟨n, hnC, hwn, hal⟩
    · exact .inl ⟨fun y hy => eq_of_reachable_of_isolated hy fun z => h.symm ▸ hiso z, h⟩
    obtain ⟨q', r, hrun, hr⟩ := SweptSkeleton.exists_run_to (inner_of_coloured hxC)
      (h.symm ▸ hal) (h.symm ▸ hwn.ne.symm)
    obtain ⟨x₁, hx₁, hadj⟩ := hrun.exists_adj
    have hrf : r.OnFace f.2 := (hrun.onFace hx).2
    have hx₁f : x₁.OnFace f.2 := (SweptSkeleton.onFace_iff_of_pos_eq hx₁ _).2 hx
    refine .inr ⟨r, hrf, hr ▸ hnC, EqvGen.trans _ _ _
      (eqvGen_fillStep_of_pos_eq _ hx h hx₁) (EqvGen.rel _ _ (.inr ⟨hx₁f, hrf, hadj, .inr ?_,
        .inl (show D.proj f.1 (D.pos f.1 r) ∈ S.coloured from hr ▸ hnC)⟩)), ?_⟩
    · show D.proj f.1 (D.pos f.1 x₁) = w
      rw [hx₁, h]
    · exact SimpleGraph.Adj.reachable (G := S.faceGraph f)
        ⟨⟨hrun.cell_adj, by rw [h, hr]; exact hwn⟩,
        (D.pos_eq_zero_iff _ _ _).2 hx, (D.pos_eq_zero_iff _ _ _).2 hrf⟩
  have join : ∀ x x' : Point N, x.OnFace f.2 → x'.OnFace f.2 →
      D.proj f.1 (D.pos f.1 x) ∈ S'.coloured → D.proj f.1 (D.pos f.1 x') ∈ S'.coloured →
        (S.faceGraph f).Reachable (D.pos f.1 x) (D.pos f.1 x') →
          EqvGen (S.state.FillStep (D.vertexPoints w) f) x x' := by
    intro x x' hx hx' hxC hxC' hr
    rcases rep x hx hxC with ⟨hone, hw⟩ | ⟨y, hy, hyC, hxy, hry⟩
    · exact eqvGen_fillStep_of_pos_eq _ hx hw (hone _ hr)
    rcases rep x' hx' hxC' with ⟨hone, hw⟩ | ⟨y', hy', hyC', hxy', hry'⟩
    · exact EqvGen.symm _ _ (eqvGen_fillStep_of_pos_eq _ hx' hw (hone _ hr.symm))
    exact EqvGen.trans _ _ _ hxy (EqvGen.trans _ _ _ (EqvGen.rel _ _ (.inl
      ⟨hy, hy', hyC, hyC', (hry.symm.trans hr).trans hry'⟩)) (EqvGen.symm _ _ hxy'))
  -- along a path of the new stage
  let Good : (Fin 4 → ℝ) → Prop := fun y => ∀ x : Point N, x.OnFace f.2 →
    D.proj f.1 (D.pos f.1 x) ∈ S'.coloured → (S.faceGraph f).Reachable y (D.pos f.1 x) →
      EqvGen (S.state.FillStep (D.vertexPoints w) f) p x
  have step : ∀ {y y'}, (S'.faceGraph f).Adj y y' → Good y → Good y' := by
    intro y y' hadj hgood x hx hxC hr
    rcases hnew _ _ hadj.1.2 with h | h
    · exact hgood x hx hxC
        ((SimpleGraph.Adj.reachable (G := S.faceGraph f) ⟨⟨hadj.1.1, h⟩, hadj.2⟩).trans hr)
    obtain ⟨hyC, hy'C, hal⟩ : D.proj f.1 y ∈ S'.coloured ∧ D.proj f.1 y' ∈ S'.coloured ∧
        D.Along (D.proj f.1 y) (D.proj f.1 y') := by
      rcases h with ⟨e, e', hal⟩ | ⟨e, e', hal⟩
      exacts [⟨e ▸ hwC, hsub e', hal⟩, ⟨hsub e', e ▸ hwC, hal⟩]
    obtain ⟨t', a', b', hab', ha', hb'⟩ := hal
    obtain ⟨a, b, hab, rfl, rfl⟩ :=
      D.edge_lift f.1 y y' hadj.1.1 (.inr ⟨t', a', b', hab', ha', hb'⟩)
    have ha : a.OnFace f.2 := (D.pos_eq_zero_iff _ _ _).1 hadj.2.1
    have hb : b.OnFace f.2 := (D.pos_eq_zero_iff _ _ _).1 hadj.2.2
    exact EqvGen.trans _ _ _ (hgood a ha hyC (SimpleGraph.Reachable.refl _))
      (EqvGen.trans _ _ _ (EqvGen.rel _ _ (.inr ⟨ha, hb, hab, hmem hyC, hmem hy'C⟩))
        (join b x hb hx hy'C hxC hr))
  have walk : ∀ {y y'}, (S'.faceGraph f).Walk y y' → Good y → Good y' := by
    intro y y' W
    induction W with
    | nil => exact id
    | cons h _ ih => exact fun hy => ih (step h hy)
  exact walk W (fun x hx hxC hr => join p x hp hx hpC hxC hr) q hq hqC
    (SimpleGraph.Reachable.refl _)

/-- **Colouring a hidden vertex fills a short gap or one between two components.**  The vertex
`w` has an edge to the coloured neighbour `n` along an edge of the gluing and gets one to the
other neighbour `o`, closing a triangle of an exact attached stage. -/
theorem exists_state_eq_fillGap {n o u : V} (hC : S'.coloured = insert w S.coloured)
    (hE : ∀ x y, S'.edges.Adj x y ↔ S.edges.Adj x y ∨ (x = w ∧ y = o) ∨ (x = o ∧ y = w))
    (hw : w ∉ S.coloured) (hnC : n ∈ S.coloured) (hwn : S.edges.Adj w n) (hn : D.Along w n)
    (hoC : o ∈ S.coloured) (ho : D.Along w o) (hwo : ¬S.edges.Adj w o)
    (hex : IsExactGraph S.edges D.Tri) (hS : S.IsAttached) (hwu : S.edges.Adj w u)
    (huo : S.edges.Adj u o) (htri : D.Tri w u o) :
    ∃ t q r, S.state.IsGap t q r ∧ S'.state = S.state.fillGap t q r ∧
      (S.state.Conn t q r ∨ ∀ φ ψ : S.state.Crossing, φ.tetrahedron = t → φ.near = q →
        ψ.tetrahedron = t → ψ.near = r → ¬S.state.componentSetoid φ ψ) := by
  have hfill := state_eq_fill hC (fun x y h => (hE x y).2 (.inl h)) (fun x y h => by
    rcases (hE x y).1 h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl h, .inr (.inl ⟨rfl, hoC, ho⟩), .inr (.inr ⟨rfl, hoC, ho.symm⟩)])
    (.inr ⟨n, hnC, hwn, hn⟩)
  have hwo' : w ≠ o := fun e => hw (e ▸ hoC)
  obtain ⟨t, y, y', y'', hy, hy', hy'', rfl, rfl, rfl⟩ := D.tri_lift w u o htri
  obtain ⟨t', a', b', hab', ha', hb'⟩ := id ho
  obtain ⟨a, b, hab, rfl, rfl⟩ := D.edge_lift t y y'' hy'' (.inr ⟨t', a', b', hab', ha', hb'⟩)
  have hin : ∀ c, a.1 c ≠ N + 1 :=
    inner_of_coloured (S := S') (by rw [hC]; exact Set.mem_insert _ _)
  obtain ⟨r, q, hrun, hq⟩ := SweptSkeleton.exists_run_to hin hn hwn.ne.symm
  replace hrun := hrun.symm
  have hbr : b = r := (hrun.eq_or_eq_of_adj hab fun e => hwo' (congrArg (D.proj t) e).symm
    ).resolve_left fun e => hwo (by rw [e, hq]; exact hwn)
  subst hbr
  have hgap : S.state.IsGap t q b :=
    ⟨show D.proj t (D.pos t q) ∈ S.coloured from hq ▸ hnC, hoC, ⟨a, hrun.between⟩,
      fun x hx => show D.proj t (D.pos t x) ∉ S.coloured from
        ((hrun.pos_iff x).1 hx).symm ▸ hw⟩
  refine ⟨t, q, b, hgap, hfill.trans ?_, conn_or_not_component hex hS (hq ▸ hnC) hoC ?_⟩
  · simp only [State.fillGap, SweptSkeleton.gapPoints_eq_vertexPoints hrun]
  exact (SimpleGraph.Adj.reachable (G := S.cellGraph t) (v := D.pos t a)
    ⟨hrun.symm.cell_adj.symm, by rw [hq]; exact hwn.symm⟩).trans
      ((SimpleGraph.Adj.reachable (G := S.cellGraph t) ⟨hy, hwu⟩).trans
        (SimpleGraph.Adj.reachable (G := S.cellGraph t) ⟨hy', huo⟩))

end SweepStage

end NormalSurfaces
