/-
All reroutings at one free vertex are joined by moves.
-/
import Canon.Lemmas.SpineCalculus.Moves.Addition.Reroute
import Canon.Lemmas.SpineCalculus.Moves.FlipAbsorbs
import Canon.Lemmas.SpineCalculus.Moves.Sweep.Chain
import Canon.Lemmas.SpineCalculus.QuasiRegular.VertexSphere

/-!
# Reroutings at one free vertex

In a 3-manifold a sweep of the link of a free vertex `v` joins by moves the reroutings at any two
touches of `v` at different edges of the link. So two absorptions of a mark are joined by moves
unless the mark can grow, and every mark is joined to one that a 1–4 move has added.

## Main results

* `SpineCalculus.LinkedTriangulation.Touch.eqvGen_reroute`: two reroutings are joined by moves.
* `SpineCalculus.LinkedTriangulation.Marked.Red.eqvGen_or_exists_grow`: so are two absorptions,
  or the mark can grow.
* `SpineCalculus.LinkedTriangulation.Marked.exists_joined_add`: every mark is joined to an added
  vertex.
-/

open TuraevViro Finset Equiv Relation SpineCalculus.Flip

noncomputable section

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  {R : LinkedTriangulation M → LinkedTriangulation M → Prop}
  {X Y : LinkedTriangulation M}

omit [T2Space M] in
/-- A touch can be read in either tetrahedron of its face. -/
theorem Touch.exists_reroute_eq_tet_ne (c : X.Touch) (t : X.tri.Tet) :
    ∃ d : X.Touch,
      d.point = c.point ∧ d.oldEdge = c.oldEdge ∧ d.reroute = c.reroute ∧ d.tet ≠ t := by
  by_cases h : c.tet = t
  swap
  · exact ⟨c, rfl, rfl, rfl, h⟩
  obtain ⟨i, hf, hm, hs⟩ : ∃ i, c.fst ≠ i ∧ c.mid ≠ i ∧ c.snd ≠ i :=
    (by decide : ∀ a b d : Fin 4, ∃ i, a ≠ i ∧ b ≠ i ∧ d ≠ i) _ _ _
  set σ := sideGluing X.tri (c.tet, i)
  have hedge : ∀ {a b : Fin 4}, a ≠ b → a ≠ i → b ≠ i →
      edgeOf X.tri (otherSide X.tri (c.tet, i)).1 (σ a) (σ b) = edgeOf X.tri c.tet a b :=
    fun hab ha hb => edgeOf_sideGluing (c.tet, i) hab ha hb
  have hpt : cornerPoint X.quasiRegular (otherSide X.tri (c.tet, i)).1 (σ c.mid) = c.point :=
    cornerPoint_sideGluing X.quasiRegular (c.tet, i) hm
  refine ⟨{ tet := (otherSide X.tri (c.tet, i)).1
            fst := σ c.fst, mid := σ c.mid, snd := σ c.snd
            fst_ne_mid := σ.injective.ne c.fst_ne_mid
            snd_ne_mid := σ.injective.ne c.snd_ne_mid
            fst_ne_snd := σ.injective.ne c.fst_ne_snd
            free := hpt.symm ▸ c.free
            mem := (hedge c.fst_ne_snd hf hs).symm ▸ c.mem }, hpt, hedge c.fst_ne_snd hf hs,
    Touch.reroute_eq_of_edges (hedge c.fst_ne_snd hf hs) (hedge c.fst_ne_mid hf hm)
      (hedge c.snd_ne_mid.symm hm hs), ?_⟩
  rw [← h]
  exact otherSide_fst_ne X.quasiRegular (c.tet, i)

/-- Linked triangulations joined by flip steps have the same free vertices, and their marks are
joined by moves that keep them. -/
theorem eqvGen_markedMove_of_flips (hle : ∀ X Y : LinkedTriangulation M, IsStep X Y → R X Y)
    (h : EqvGen IsFlipStep X Y) :
    (∀ p, X.IsFree p ↔ Y.IsFree p) ∧ ∀ P Q : Marked M, P.base = X → Q.base = Y →
      P.mark = Q.mark → EqvGen (MarkedMove R) P Q := by
  induction h with
  | rel X Y h =>
    exact ⟨fun p => (h.isFree_iff p).symm, fun P Q hP hQ hm =>
      .rel _ _ (Or.inr ⟨hP ▸ hQ ▸ hle _ _ (Or.inl h), hm⟩)⟩
  | refl X =>
    refine ⟨fun _ => Iff.rfl, fun ⟨A, a, _⟩ ⟨B, b, _⟩ hP hQ hm => ?_⟩
    dsimp only at hP hQ hm
    subst hP hQ hm
    exact .refl _
  | symm X Y _ ih =>
    exact ⟨fun p => (ih.1 p).symm, fun P Q hP hQ hm => (ih.2 Q P hQ hP hm.symm).symm _ _⟩
  | trans X Z Y _ _ ih ih' =>
    refine ⟨fun p => (ih.1 p).trans (ih'.1 p), fun P Q hP hQ hm => ?_⟩
    let P' : Marked M := ⟨Z, P.mark, (ih.1 _).1 (hP ▸ P.isFree)⟩
    exact (ih.2 P P' hP rfl rfl).trans _ _ _ (ih'.2 P' Q rfl hQ hm)

/-- Rerouting through the new vertex of a 1–4 move, for a triangulation given as its result. -/
theorem FlipSite.eqvGen_reroute_of_flip_eq
    (hle : ∀ X Y : LinkedTriangulation M, IsStep X Y → R X Y) {Q : Finset (Fin 5)}
    (s : X.FlipSite Q) (ord : ↥Qᶜ → Perm (Fin 4)) (hQ : Q.card = 1) (h : s.flip ord = Y)
    (c : Y.Touch) (hc : c.point = s.centre) : EqvGen (Move R) X c.reroute := by
  subst h
  exact (s.eqvGen_reroute_centre ord hQ c hc).1.mono fun _ _ => Move.mono hle

/-- Rerouting through an added vertex is joined to the state it was added to. -/
theorem Add.eqvGen_reroute (hle : ∀ X Y : LinkedTriangulation M, IsStep X Y → R X Y)
    {P : Marked M} (h : X.Add P) (c : P.base.Touch) (hc : c.point = P.mark) :
    EqvGen (Move R) X c.reroute := by
  obtain ⟨Q, s, ord, hQ, ⟨C⟩, hm⟩ := h
  have hc' : (C.symm.touch c).point = s.centre :=
    (C.symm.point_touch c).trans (hc.trans hm)
  exact (s.eqvGen_reroute_of_flip_eq hle ord hQ rfl _ hc').trans _ _ _
    (.symm _ _ (.rel _ _ (Or.inl (IsIsotopicTo.of_carrying (C.symm.reroute c)))))

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The sweep from the tetrahedron of a touch to another one of the star. -/
theorem Touch.exists_sweep_at (e : X.Touch) {t : X.tri.Tet}
    (ht : ∃ a, cornerPoint X.quasiRegular t a = e.point) (hne : t ≠ e.tet) :
    ∃ (P : Finset (Fin 5)) (s : X.FlipSite P) (ord : ↥Pᶜ → Perm (Fin 4))
      (c₁ : (s.flip ord).Touch) (W : LinkedTriangulation M) (Q : Marked M),
      P.card = 1 ∧ c₁.point = s.centre ∧ EqvGen IsFlipStep c₁.reroute Q.base ∧
        e.reroute.IsIsotopicTo W ∧ W.Add Q ∧ Q.mark = e.point ∧
        ∀ d : X.Touch, d.point = e.point → d.tet = t → d.oldEdge ≠ e.oldEdge →
          ∃ (hd : d.tet ∉ Set.range s.tet) (hp : (s.keptTouch ord d hd).point ≠ c₁.point)
            (ho : (s.keptTouch ord d hd).oldEdge ≠ c₁.oldEdge) (c : Q.base.Touch),
              c.point = e.point ∧
                EqvGen IsFlipStep (c₁.after (s.keptTouch ord d hd) hp ho).reroute c.reroute :=
  e.exists_sweep (K := vertexSphere X.quasiRegular e.point ⟨e.tet, e.mid, rfl⟩) rfl
    (vertexSphere_sides _ _ _) (vertexSphere_ends _ _ _) ⟨t, ht⟩ hne

/-- Reroutings at touches of one free vertex at different edges of the link are joined by moves. -/
theorem Touch.eqvGen_reroute (hle : ∀ X Y : LinkedTriangulation M, IsStep X Y → R X Y)
    (c d : X.Touch) (hp : c.point = d.point) (ho : d.oldEdge ≠ c.oldEdge) :
    EqvGen (Move R) c.reroute d.reroute := by
  obtain ⟨d', hd', hdo, hdr, hne⟩ := d.exists_reroute_eq_tet_ne c.tet
  rw [← hdr]
  obtain ⟨P, s, ord, c₁, W, Q, hP, hc₁, -, hiso, hadd, hQ, hall⟩ :=
    c.exists_sweep_at ⟨d'.mid, hd'.trans hp.symm⟩ hne
  obtain ⟨hd, hp₁, ho₁, cQ, hcQ, hflips⟩ :=
    hall d' (hd'.trans hp.symm) rfl (hdo ▸ ho)
  set dk := s.keptTouch ord d' hd
  have h1 : EqvGen (Move R) d'.reroute (c₁.after dk hp₁ ho₁).reroute := by
    rw [Touch.reroute_after_comm]
    exact (s.keptSite d' hd).eqvGen_reroute_of_flip_eq hle ord hP
      (s.flip_rerouteSite_kept ord d' hd) _ hc₁
  have h2 : EqvGen (Move R) (c₁.after dk hp₁ ho₁).reroute cQ.reroute :=
    hflips.mono fun _ _ h => Or.inr (hle _ _ (Or.inl h))
  have h3 : EqvGen (Move R) W cQ.reroute := hadd.eqvGen_reroute hle cQ (hcQ.trans hQ.symm)
  exact (EqvGen.rel c.reroute W (Or.inl hiso : Move R c.reroute W)).trans _ _ _
    (h3.trans _ _ _ ((h1.trans _ _ _ h2).symm _ _))

namespace Marked

variable [PreconnectedSpace M] {P : Marked M}

/-- Two absorptions of a mark are joined by moves, or the mark can grow. -/
theorem Red.eqvGen_or_exists_grow (hle : ∀ X Y : LinkedTriangulation M, IsStep X Y → R X Y)
    {x y : LinkedTriangulation M} (hx : P.Red x) (hy : P.Red y) :
    EqvGen (Move R) x y ∨ ∃ Q, P.Grow Q := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  by_cases ho : d.oldEdge = c.oldEdge
  swap
  · exact Or.inl (c.eqvGen_reroute hle d (hc.trans hd.symm) ho)
  by_cases hthird : ∃ f : P.base.Touch, f.point = P.mark ∧ f.oldEdge ≠ c.oldEdge
  · obtain ⟨f, hf, hfo⟩ := hthird
    exact Or.inl ((c.eqvGen_reroute hle f (hc.trans hf.symm) hfo).trans _ _ _
      ((d.eqvGen_reroute hle f (hd.trans hf.symm) (ho ▸ hfo)).symm _ _))
  -- Another edge of the link at an end of the touched one is touched nowhere.
  have hmem : c.oldEdge ∈ {e ∈ P.base.linkEdges |
      cornerPoint P.base.quasiRegular c.tet c.fst ∈ edgeEnds P.base.quasiRegular e} :=
    ⟨c.mem, by rw [c.ends_oldEdge]; exact Sym2.mem_mk_left _ _⟩
  have h2 := (P.base.ncard_ends c.tet c.fst).resolve_right
    (Set.ncard_ne_zero_of_mem hmem (Set.toFinite _))
  obtain ⟨g, hg, hgne⟩ := Set.exists_ne_of_one_lt_ncard (one_lt_two.trans_eq h2.symm) c.oldEdge
  have hnot : ¬ IsTouchedAt P.base.quasiRegular P.mark g := by
    rintro ⟨t, a, b, m, hab, hma, hmb, rfl, hm⟩
    exact hthird ⟨⟨t, a, m, b, hma.symm, hmb.symm, hab, hm.symm ▸ P.isFree, hg.1⟩, hm, hgne⟩
  obtain ⟨S, hS⟩ := exists_isGrowPatch P.vertexStar_nonempty (P.notMem_edgeEnds hg.1) hnot
  exact Or.inr ⟨_, P.grow_grown (growSite hS) (fun _ => 1) hS⟩

/-- Every mark is joined by moves and growing to a vertex added by a 1–4 move. -/
theorem exists_joined_add (hle : ∀ X Y : LinkedTriangulation M, IsStep X Y → R X Y)
    (P : Marked M) : ∃ x P', EqvGen (JoinStep R) P P' ∧ Add x P' := by
  obtain ⟨_, P₁, hgrow, c, hc, -⟩ := exists_reaches P
  obtain ⟨d, hd, -, -, hne⟩ := c.exists_reroute_eq_tet_ne c.tet
  obtain ⟨Q, s, ord, c₁, W, P₂, hQ, hc₁, hflips, -, hadd, hm, -⟩ :=
    c.exists_sweep_at ⟨d.mid, hd⟩ hne
  have hmark : P₁.mark = P₂.mark := hc.symm.trans hm.symm
  have hfree : c₁.reroute.IsFree P₁.mark :=
    hmark ▸ ((eqvGen_markedMove_of_flips hle hflips).1 _).2 P₂.isFree
  refine ⟨W, P₂, ?_, hadd⟩
  have h0 : EqvGen (JoinStep R) P P₁ :=
    EqvGen.mono (fun _ _ h => Or.inr h) _ _ (EqvGen.reflTransGen_le_eqvGen Grow _ _ hgrow)
  have h1 : EqvGen (MarkedMove R) P₁ ⟨c₁.reroute, P₁.mark, hfree⟩ :=
    ((s.eqvGen_reroute_centre ord hQ c₁ hc₁).2 P₁ ⟨c₁.reroute, P₁.mark, hfree⟩ rfl rfl rfl).mono
      fun _ _ => MarkedMove.mono hle
  have h2 : EqvGen (MarkedMove R) (⟨c₁.reroute, P₁.mark, hfree⟩ : Marked M) P₂ :=
    (eqvGen_markedMove_of_flips hle hflips).2 _ _ rfl rfl hmark
  exact h0.trans _ _ _ ((h1.trans _ _ _ h2).mono fun _ _ => Or.inl)

end Marked

end SpineCalculus.LinkedTriangulation

end
