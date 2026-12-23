/-
A stage with one more edge.
-/
import Canon.Lemmas.NormalSurfaces.Pattern.BandEnds
import Canon.Lemmas.NormalSurfaces.Sweep.Boundary

/-!
# A stage with one more edge

A new edge that does not run along an edge of the gluing leaves the state of a stage as it is or
joins two regions of one face.  This band is good if the edge closes a triangle with two edges of
an exact attached stage, or if one of its ends had no edge before: then the two regions are joined
on the boundary of the tetrahedron or the crossings at them lie in different components.

## Main results

* `NormalSurfaces.SweepStage.state_eq_of_isLeaf`: an edge to a new uncoloured vertex changes
  nothing.
* `NormalSurfaces.SweepStage.state_eq_or_isBandAt`: an edge gives a band or nothing.
* `NormalSurfaces.SweepStage.state_eq_or_isGoodBand`: **an edge with a triangle gives a good band
  or nothing**, and so does an edge from a vertex without edges
  (`NormalSurfaces.SweepStage.state_eq_or_isGoodBand_of_isolated`).
-/

namespace NormalSurfaces

/-- In a graph with one more edge a walk is one of the old graph or runs once over that edge. -/
theorem reachable_of_adj_or_eq {W : Type*} {G H : SimpleGraph W} {u u' : W}
    (h : ∀ x y, H.Adj x y → G.Adj x y ∨ (x = u ∧ y = u') ∨ (x = u' ∧ y = u)) {x y : W}
    (hxy : H.Reachable x y) : G.Reachable x y ∨ (G.Reachable x u ∧ G.Reachable u' y) ∨
      (G.Reachable x u' ∧ G.Reachable u y) := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact .inl (SimpleGraph.Reachable.refl _)
  | cons hxy _ ih =>
    rcases h _ _ hxy with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ih with e | ⟨e, e'⟩ | ⟨e, e'⟩
      · exact .inl (h'.reachable.trans e)
      · exact .inr (.inl ⟨h'.reachable.trans e, e'⟩)
      · exact .inr (.inr ⟨h'.reachable.trans e, e'⟩)
    · rcases ih with e | ⟨-, e'⟩ | ⟨-, e'⟩
      · exact .inr (.inl ⟨SimpleGraph.Reachable.refl _, e⟩)
      · exact .inr (.inl ⟨SimpleGraph.Reachable.refl _, e'⟩)
      · exact .inl e'
    · rcases ih with e | ⟨-, e'⟩ | ⟨-, e'⟩
      · exact .inr (.inr ⟨SimpleGraph.Reachable.refl _, e⟩)
      · exact .inl e'
      · exact .inr (.inr ⟨SimpleGraph.Reachable.refl _, e'⟩)

variable {τ : Type} {V : Type*} {g : TetrahedralGluing τ} {N : ℕ}
  {D : SweptSkeleton g N V}

namespace SweptSkeleton

/-- The two vertices stand at neighbouring points. -/
def Along (D : SweptSkeleton g N V) (a b : V) : Prop :=
  ∃ t p q, Point.Adj p q ∧ D.proj t (D.pos t p) = a ∧ D.proj t (D.pos t q) = b

/-- Standing at neighbouring points is symmetric. -/
theorem Along.symm {a b : V} (h : D.Along a b) : D.Along b a := by
  obtain ⟨t, p, q, hpq, hp, hq⟩ := h
  exact ⟨t, q, p, hpq.symm, hq, hp⟩

/-- An edge that runs along no edge of the gluing lies in at most one face of a tetrahedron. -/
theorem eq_of_bothOnFace {t : τ} {y y' : Fin 4 → ℝ} (hy : (D.cell t).Adj y y')
    (hab : ¬D.Along (D.proj t y) (D.proj t y')) {c c' : Fin 4} (hc : BothOnFace c y y')
    (hc' : BothOnFace c' y y') : c' = c := by
  by_contra hne
  obtain ⟨p, q, hpq, rfl, rfl⟩ := D.edge_lift t y y' hy (.inl ⟨c, c', Ne.symm hne, hc, hc'⟩)
  exact hab ⟨t, p, q, hpq, rfl, rfl⟩

/-- An edge in one face of a tetrahedron, and its place on the partner face, are its only
readings in a face. -/
theorem eq_or_eq_partner {f f' : τ × Fin 4} {y y' z z' : Fin 4 → ℝ}
    (hy : (D.cell f.1).Adj y y') (hab : ¬D.Along (D.proj f.1 y) (D.proj f.1 y'))
    (hyf : BothOnFace f.2 y y') (hz : (D.cell f'.1).Adj z z') (hzf : BothOnFace f'.2 z z')
    (h₁ : D.proj f'.1 z = D.proj f.1 y) (h₂ : D.proj f'.1 z' = D.proj f.1 y') :
    f' = f ∧ z = y ∧ z' = y' ∨ f' = g.partner f ∧ z = relabel (g.vertexMap f) y ∧
      z' = relabel (g.vertexMap f) y' := by
  have honly : ∀ b, BothOnFace b y y' → b = f.2 := fun b hb => eq_of_bothOnFace hy hab hyf hb
  rcases D.face_unique f y y' hy hyf honly f'.1 z z' hz h₁ h₂ with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · exact .inl ⟨Prod.ext e (honly _ hzf), rfl, rfl⟩
  · refine .inr ⟨Prod.ext e ?_, rfl, rfl⟩
    have hback : BothOnFace ((g.vertexMap f).symm f'.2) y y' := hzf
    rw [← g.vertexMap_self f, ← honly _ hback, Equiv.apply_symm_apply]

end SweptSkeleton

namespace SweepStage

variable {S S' : SweepStage D}

/-- An edge to a vertex that is not coloured and has no other edge leaves the state as it is. -/
theorem state_eq_of_isLeaf {w u : V} (hC : S'.coloured = S.coloured)
    (hE : ∀ x y, S'.edges.Adj x y ↔ S.edges.Adj x y ∨ (x = w ∧ y = u) ∨ (x = u ∧ y = w))
    (hw : w ∉ S.coloured) (hiso : ∀ x, ¬S.edges.Adj w x) (hwu : w ≠ u)
    (hone : ∀ (f : τ × Fin 4) y z z', (D.cell f.1).Adj y z → (D.cell f.1).Adj y z' →
      BothOnFace f.2 y z → BothOnFace f.2 y z' → D.proj f.1 y = w → D.proj f.1 z = u →
      D.proj f.1 z' = u → z = z') :
    S'.state = S.state := by
  have key : ∀ (f : τ × Fin 4) {x y : Fin 4 → ℝ}, D.proj f.1 y ≠ w →
      (S'.faceGraph f).Walk x y → (D.proj f.1 x ≠ w → (S.faceGraph f).Reachable x y) ∧
        (D.proj f.1 x = w → ∀ z, (S'.faceGraph f).Adj x z → (S.faceGraph f).Reachable z y) := by
    intro f x y hy p
    induction p with
    | nil => exact ⟨fun _ => SimpleGraph.Reachable.refl _, fun h => absurd h hy⟩
    | @cons a b c hab p ih =>
      obtain ⟨ihw, ihw'⟩ := ih hy
      obtain ⟨⟨hcell, hedge⟩, hface⟩ := hab
      refine ⟨fun ha => ?_, fun ha z hz => ?_⟩
      · by_cases hb : D.proj f.1 b = w
        · exact ihw' hb a ⟨⟨hcell.symm, hedge.symm⟩, hface.2, hface.1⟩
        · refine (SimpleGraph.Adj.reachable (G := S.faceGraph f) ⟨⟨hcell, ?_⟩, hface⟩).trans
            (ihw hb)
          rcases (hE _ _).1 hedge with h | ⟨h, -⟩ | ⟨-, h⟩
          exacts [h, absurd h ha, absurd h hb]
      · have hu : ∀ {q}, (S'.faceGraph f).Adj a q → D.proj f.1 q = u := fun {q} hq => by
          have := hq.1.2
          rw [ha] at this
          rcases (hE _ _).1 this with h | ⟨-, h⟩ | ⟨h, -⟩
          exacts [absurd h (hiso _), h, absurd h hwu]
        obtain rfl := hone f a z b hz.1.1 hcell hz.2 hface ha (hu hz)
          (hu (q := b) ⟨⟨hcell, hedge⟩, hface⟩)
        exact ihw fun h => hwu (h.symm.trans (hu hz))
  refine State.ext (funext fun t => by simp [state, hC])
    (funext fun f => funext fun p => funext fun q => propext ?_)
  show _ ∧ _ ∧ _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [hC]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hp =>
    and_congr_right fun hq => ⟨fun ⟨W⟩ => ?_, fun h => ?_⟩
  swap
  · exact h.mono fun x y (hxy : (S.faceGraph f).Adj x y) =>
      ⟨⟨hxy.1.1, (hE _ _).2 (.inl hxy.1.2)⟩, hxy.2⟩
  exact (key f (fun h => hw (h ▸ hq)) W).1 fun h => hw (h ▸ hp)

/-- The graphs of the faces grow with the stage. -/
theorem faceGraph_mono (hE : S.edges ≤ S'.edges) (f : τ × Fin 4) :
    S.faceGraph f ≤ S'.faceGraph f :=
  fun _ _ h => ⟨⟨h.1.1, hE h.1.2⟩, h.2⟩

/-- With the same colours and no more edges in a face, its regions stay. -/
theorem state_rel_eq (hC : S'.coloured = S.coloured) (hE : S.edges ≤ S'.edges) {f : τ × Fin 4}
    (hle : S'.faceGraph f ≤ S.faceGraph f) : S'.state.rel f = S.state.rel f :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.1, h.2.1, hC ▸ h.2.2.1, hC ▸ h.2.2.2.1, h.2.2.2.2.mono hle⟩,
      fun h => ⟨h.1, h.2.1, hC ▸ h.2.2.1, hC ▸ h.2.2.2.1,
        h.2.2.2.2.mono (faceGraph_mono hE f)⟩⟩

/-- **An edge gives a band or nothing.**  Let the new edge `z z'` of a tetrahedron run along no
edge of the gluing.  Then the state stays, or the regions that reach its two ends in one face are
joined. -/
theorem state_eq_or_isBandAt {t : τ} {z z' : Fin 4 → ℝ} (hC : S'.coloured = S.coloured)
    (hE : ∀ x y, S'.edges.Adj x y ↔ S.edges.Adj x y ∨ (x = D.proj t z ∧ y = D.proj t z') ∨
      (x = D.proj t z' ∧ y = D.proj t z))
    (hzz : (D.cell t).Adj z z') (hab : ¬D.Along (D.proj t z) (D.proj t z')) :
    S'.state = S.state ∨ ∃ (c : Fin 4) (p q : Point N),
      State.IsBandAt S.state S'.state (t, c) p q ∧
        (S.faceGraph (t, c)).Reachable (D.pos t p) z ∧
          (S.faceGraph (t, c)).Reachable z' (D.pos t q) := by
  have hmono : ∀ f : τ × Fin 4, S.faceGraph f ≤ S'.faceGraph f :=
    faceGraph_mono fun _ _ h => (hE _ _).2 (.inl h)
  have hpts : S'.state.pts = S.state.pts := funext fun t => by simp [state, hC]
  have hsame : ∀ f : τ × Fin 4, S'.faceGraph f ≤ S.faceGraph f →
      S'.state.rel f = S.state.rel f :=
    fun f => state_rel_eq hC fun _ _ h => (hE _ _).2 (.inl h)
  by_cases hin : ∀ c, ¬BothOnFace c z z'
  · left
    refine State.ext hpts (funext fun f => hsame f fun x y hxy => ⟨⟨hxy.1.1, ?_⟩, hxy.2⟩)
    rcases (hE _ _).1 hxy.1.2 with h | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact h
    · obtain ⟨-, rfl, rfl⟩ := D.interior_unique t z z' hzz hin f.1 x y hxy.1.1 hx hy
      exact absurd hxy.2 (hin f.2)
    · obtain ⟨-, rfl, rfl⟩ := D.interior_unique t z z' hzz hin f.1 y x hxy.1.1.symm hy hx
      exact absurd ⟨hxy.2.2, hxy.2.1⟩ (hin f.2)
  push Not at hin
  obtain ⟨c, hc⟩ := hin
  have read : ∀ {f : τ × Fin 4} {x y}, (D.cell f.1).Adj x y → BothOnFace f.2 x y →
      D.proj f.1 x = D.proj t z → D.proj f.1 y = D.proj t z' → f = (t, c) ∧ x = z ∧ y = z' ∨
        f = g.partner (t, c) ∧ x = relabel (g.vertexMap (t, c)) z ∧
          y = relabel (g.vertexMap (t, c)) z' :=
    fun {f x y} h h' h₁ h₂ => D.eq_or_eq_partner (f := (t, c)) hzz hab hc h h' h₁ h₂
  have hother : ∀ f', f' ≠ (t, c) → f' ≠ g.partner (t, c) → S'.state.rel f' = S.state.rel f' := by
    refine fun f' h₁ h₂ => hsame f' fun x y hxy => ⟨⟨hxy.1.1, ?_⟩, hxy.2⟩
    rcases (hE _ _).1 hxy.1.2 with h | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact h
    · rcases read hxy.1.1 hxy.2 hx hy with ⟨e, -⟩ | ⟨e, -⟩
      exacts [absurd e h₁, absurd e h₂]
    · rcases read hxy.1.1.symm ⟨hxy.2.2, hxy.2.1⟩ hy hx with ⟨e, -⟩ | ⟨e, -⟩
      exacts [absurd e h₁, absurd e h₂]
  have hnew : ∀ x y, (S'.faceGraph (t, c)).Adj x y →
      (S.faceGraph (t, c)).Adj x y ∨ (x = z ∧ y = z') ∨ (x = z' ∧ y = z) := by
    intro x y hxy
    rcases (hE _ _).1 hxy.1.2 with h | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact .inl ⟨⟨hxy.1.1, h⟩, hxy.2⟩
    · rcases read hxy.1.1 hxy.2 hx hy with ⟨-, h⟩ | ⟨e, -⟩
      exacts [.inr (.inl h), absurd e.symm (g.partner_ne _)]
    · rcases read hxy.1.1.symm ⟨hxy.2.2, hxy.2.1⟩ hy hx with ⟨-, h₁, h₂⟩ | ⟨e, -⟩
      exacts [.inr (.inr ⟨h₂, h₁⟩), absurd e.symm (g.partner_ne _)]
  have hback : (S'.faceGraph (t, c)).Adj z z' :=
    ⟨⟨hzz, (hE _ _).2 (.inr (.inl ⟨rfl, rfl⟩))⟩, hc⟩
  -- points of the regions at the ends of the new edge
  by_cases hp : ∃ p q : Point N, p.OnFace c ∧ q.OnFace c ∧ D.proj t (D.pos t p) ∈ S.coloured ∧
      D.proj t (D.pos t q) ∈ S.coloured ∧ (S.faceGraph (t, c)).Reachable (D.pos t p) z ∧
        (S.faceGraph (t, c)).Reachable z' (D.pos t q) ∧ ¬S.state.rel (t, c) p q
  · obtain ⟨p, q, hp, hq, hpC, hqC, hpz, hqz, hne⟩ := hp
    have hrel : ∀ x y, S'.state.rel (t, c) x y ↔ S.state.rel (t, c) x y ∨
        (S.state.rel (t, c) x p ∧ S.state.rel (t, c) q y) ∨
          (S.state.rel (t, c) x q ∧ S.state.rel (t, c) p y) := by
      intro x y
      constructor
      · rintro ⟨hx, hy, hxC, hyC, h⟩
        rw [hC] at hxC hyC
        rcases reachable_of_adj_or_eq hnew h with e | ⟨e, e'⟩ | ⟨e, e'⟩
        · exact .inl ⟨hx, hy, hxC, hyC, e⟩
        · exact .inr (.inl ⟨⟨hx, hp, hxC, hpC, e.trans hpz.symm⟩,
            hq, hy, hqC, hyC, hqz.symm.trans e'⟩)
        · exact .inr (.inr ⟨⟨hx, hq, hxC, hqC, e.trans hqz⟩, hp, hy, hpC, hyC, hpz.trans e'⟩)
      · have old : ∀ {x y}, S.state.rel (t, c) x y → S'.state.rel (t, c) x y := fun h =>
          ⟨h.1, h.2.1, hC ▸ h.2.2.1, hC ▸ h.2.2.2.1, h.2.2.2.2.mono (hmono (t, c))⟩
        have hpq : S'.state.rel (t, c) p q := ⟨hp, hq, hC ▸ hpC, hC ▸ hqC,
          ((hpz.mono (hmono (t, c))).trans hback.reachable).trans (hqz.mono (hmono (t, c)))⟩
        rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
        · exact old h
        · exact S'.state.rel_trans _ _ _ _ (old h) (S'.state.rel_trans _ _ _ _ hpq (old h'))
        · exact S'.state.rel_trans _ _ _ _ (old h)
            (S'.state.rel_trans _ _ _ _ (S'.state.rel_symm _ _ _ hpq) (old h'))
    exact .inr ⟨c, p, q, ⟨S.state.rel_refl (t, c) p hp hpC, S.state.rel_refl (t, c) q hq hqC,
      hne, hpts, hother, hrel⟩, hpz, hqz⟩
  · push Not at hp
    left
    have hfc : S'.state.rel (t, c) = S.state.rel (t, c) := funext fun x => funext fun y => by
      refine propext ⟨fun ⟨hx, hy, hxC, hyC, h⟩ => ?_, fun h => ⟨h.1, h.2.1, hC ▸ h.2.2.1,
        hC ▸ h.2.2.2.1, h.2.2.2.2.mono (hmono (t, c))⟩⟩
      rw [hC] at hxC hyC
      rcases reachable_of_adj_or_eq hnew h with e | ⟨e, e'⟩ | ⟨e, e'⟩
      · exact ⟨hx, hy, hxC, hyC, e⟩
      · exact hp x y hx hy hxC hyC e e'
      · exact S.state.rel_symm _ _ _ (hp y x hy hx hyC hxC e'.symm e.symm)
    refine State.ext hpts (funext fun f => ?_)
    by_cases h₁ : f = (t, c)
    · exact h₁ ▸ hfc
    by_cases h₂ : f = g.partner (t, c)
    · subst h₂
      refine funext fun x => funext fun y => propext ⟨fun h => ?_, fun h => ?_⟩
      all_goals
        have e := State.rel_map _ _ _ _ h
        rw [g.partner_partner, g.vertexMap_partner] at e
      · rw [hfc] at e
        simpa [← Point.map_mul] using S.state.rel_map (t, c) _ _ e
      · rw [← hfc] at e
        simpa [← Point.map_mul] using S'.state.rel_map (t, c) _ _ e
    · exact hother f h₁ h₂

/-- **An edge with a triangle gives a good band or nothing.**  The new edge runs along no edge
of the gluing and closes a triangle with two edges of an exact attached stage. -/
theorem state_eq_or_isGoodBand {a b u : V} (hC : S'.coloured = S.coloured)
    (hE : ∀ x y, S'.edges.Adj x y ↔ S.edges.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (hex : IsExactGraph S.edges D.Tri) (hS : S.IsAttached) (hau : S.edges.Adj a u)
    (hub : S.edges.Adj u b) (htri : D.Tri a u b) (hab : ¬D.Along a b) :
    S'.state = S.state ∨ S.state.IsGoodBand S'.state := by
  obtain ⟨t, z, zu, z', hzu, hzu', hzz, rfl, rfl, rfl⟩ := D.tri_lift a u b htri
  refine (state_eq_or_isBandAt hC hE hzz hab).imp id fun ⟨c, p, q, hb, hpz, hqz⟩ =>
    hb.isGoodBand fun p' q' hp hq => conn_or_not_component hex hS hp.2.2.2.1 hq.2.2.2.1 ?_
  have hle : S.faceGraph (t, c) ≤ S.cellGraph t := fun _ _ h => h.1
  exact (((hp.2.2.2.2.symm.trans hpz).mono hle).trans
    ((SimpleGraph.Adj.reachable (G := S.cellGraph t) ⟨hzu, hau⟩).trans
      (SimpleGraph.Adj.reachable (G := S.cellGraph t) ⟨hzu', hub⟩))).trans
        ((hqz.trans hq.2.2.2.2).mono hle)

/-- A point at a vertex without edges is alone. -/
theorem eq_of_reachable_of_isolated {f : τ × Fin 4} {y y' : Fin 4 → ℝ}
    (h : (S.faceGraph f).Reachable y y') (hy : ∀ x, ¬S.edges.Adj (D.proj f.1 y) x) : y' = y := by
  obtain ⟨W⟩ := h
  cases W with
  | nil => rfl
  | cons hadj _ => exact absurd hadj.1.2 (hy _)

/-- **An edge from a vertex without edges gives a good band or nothing**, if it runs along no edge
of the gluing: the crossings at the vertex make up components of their own. -/
theorem state_eq_or_isGoodBand_of_isolated {a b : V} (hC : S'.coloured = S.coloured)
    (hE : ∀ x y, S'.edges.Adj x y ↔ S.edges.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (hiso : ∀ x, ¬S.edges.Adj a x) (hne : a ≠ b) (hab : ¬D.Along a b) :
    S'.state = S.state ∨ S.state.IsGoodBand S'.state := by
  by_cases hlift : ∃ t z z', (D.cell t).Adj z z' ∧ D.proj t z = a ∧ D.proj t z' = b
  · obtain ⟨t, z, z', hzz, rfl, rfl⟩ := hlift
    refine (state_eq_or_isBandAt hC hE hzz hab).imp id fun ⟨c, p, q, hb, hpz, hqz⟩ =>
      hb.isGoodBand fun p' q' hp hq => .inr fun φ ψ hφ hφn hψ hψn hc => ?_
    have hp' : D.pos t p' = z :=
      eq_of_reachable_of_isolated (f := (t, c)) (hpz.symm.trans hp.2.2.2.2) hiso
    have hq' : D.proj t (D.pos t q') ≠ D.proj t z := fun e => by
      have := eq_of_reachable_of_isolated (f := (t, c)) (hqz.trans hq.2.2.2.2).symm
        fun x => e ▸ hiso x
      exact hne (e.symm.trans (congrArg (D.proj t) this.symm))
    have key := reachable_skeletonGraph_of_component hc
    rw [hφ, hφn, hψ, hψn, hp'] at key
    obtain ⟨W⟩ := key
    have hskel : ∀ {x y : V}, S.skeletonGraph.Adj x y → S.edges.Adj x y := by
      rintro x y ⟨t', w, w', hw, rfl, rfl⟩
      exact hw.1.2
    generalize hy : D.proj t (D.pos t q') = y at W hq'
    cases W with
    | nil => exact hq' rfl
    | cons h _ => exact hiso _ (hskel h)
  · left
    refine State.ext (funext fun t => by simp [state, hC]) (funext fun f =>
      state_rel_eq hC (fun _ _ h => (hE _ _).2 (.inl h)) fun x y hxy => ⟨⟨hxy.1.1, ?_⟩, hxy.2⟩)
    rcases (hE _ _).1 hxy.1.2 with h | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact h
    · exact absurd ⟨f.1, x, y, hxy.1.1, hx, hy⟩ hlift
    · exact absurd ⟨f.1, y, x, hxy.1.1.symm, hy, hx⟩ hlift

end SweepStage

end NormalSurfaces
