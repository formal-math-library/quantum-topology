/-
Rerouting through an added vertex.
-/
import Canon.Lemmas.SpineCalculus.Moves.Addition.Joined
import Canon.Lemmas.SpineCalculus.Moves.RedGrow

/-!
# Rerouting through an added vertex

After a 1–4 move two edges between the same two vertices at the new tetrahedra are one edge, so a
rerouting through the centre is fixed by the link edge at which it is made. It is joined to the
triangulation before by a bubble at a face with that edge, one 2–3 move and an isotopy, and all
three keep the free vertices.

## Main results

* `SpineCalculus.LinkedTriangulation.FlipSite.reroute_eq_of_oldEdge_eq`: the edge fixes the
  rerouting.
* `SpineCalculus.LinkedTriangulation.FlipSite.eqvGen_reroute_centre`: it is joined to the
  triangulation before, with the old marks carried along.
-/

noncomputable section

open Finset Equiv Relation TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic
  SpineCalculus.Flip
open scoped unitInterval

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] {X : LinkedTriangulation M}

/-- Some point of an edge that is not in the link is off the link. -/
theorem exists_mem_edgeSet_notMem_carrier (Y : LinkedTriangulation M) {e : Y.tri.Edge}
    (he : e ∉ Y.linkEdges) : ∃ p ∈ Y.tri.edgeSet e, p ∉ Y.carrier := by
  obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
  refine ⟨_, ?_, mt (Y.mem_carrier_iff_of_inside hab (edgeMiddle_ne_zero_iff hab)).1 he⟩
  rw [edgeSet_edgeOf Y.quasiRegular.1 hab]
  exact ⟨edgeMiddle hab, fun c hca hcb => by_contra fun h =>
    ((edgeMiddle_ne_zero_iff hab c).1 h).elim hca hcb, rfl⟩

namespace FlipSite

variable [T2Space M] {Q : Finset (Fin 5)} (s : X.FlipSite Q) (ord : ↥Qᶜ → Perm (Fin 4))

omit [T2Space M] in
/-- The new vertex is no old vertex. -/
theorem centre_ne_cornerPoint (t : X.tri.Tet) (a : Fin 4) :
    s.centre ≠ cornerPoint X.quasiRegular t a := by
  intro h
  obtain ⟨b, hb⟩ := exists_ne a
  refine centre_notMem_edgeSet (s.tet ⟨_, s.nonempty.choose_spec⟩) (edgeOf X.tri t a b) ?_
  rw [show point X.tri X.quasiRegular.1 _ stdSimplex.barycenter = cornerPoint X.quasiRegular t a
    from h, cornerPoint_mem_edgeSet_iff, edgeEnds_edgeOf _ hb.symm]
  exact Sym2.mem_mk_left _ _

/-- The corner of a new tetrahedron with the name of the single old one is the new vertex. -/
theorem cornerPoint_inr_eq_centre (hQ : Q.card = 1) (q : ↥Qᶜ) (i : Fin 4) {p : ↥Q}
    (hi : name (q : Fin 5) (ord q) i = p) :
    cornerPoint (s.isQuasiRegular_flipTri ord) (.inr q) i = s.centre := by
  have hp : Q = {(p : Fin 5)} := by
    obtain ⟨w, rfl⟩ := card_eq_one.1 hQ
    rw [mem_singleton.1 p.2]
  have he : (⟨_, s.nonempty.choose_spec⟩ : ↥Q) = p :=
    Subtype.ext (card_le_one.1 hQ.le _ s.nonempty.choose_spec _ p.2)
  rw [centre, he]
  exact s.toPatch.corner_flipped_centre ord _ _ _ q i p hp hi

/-- Corners of new tetrahedra at one point have one name. -/
theorem name_eq_of_cornerPoint_eq (hQ : Q.card = 1) {q q' : ↥Qᶜ} {i i' : Fin 4}
    (h : cornerPoint (s.isQuasiRegular_flipTri ord) (.inr q) i =
      cornerPoint (s.isQuasiRegular_flipTri ord) (.inr q') i') :
    name (q : Fin 5) (ord q) i = name q' (ord q') i' := by
  obtain ⟨p, hp⟩ := s.nonempty
  have key : ∀ (q : ↥Qᶜ) (i : Fin 4), name (q : Fin 5) (ord q) i ≠ p →
      cornerPoint (s.isQuasiRegular_flipTri ord) (.inr q) i = cornerPoint X.quasiRegular
        (s.tet ⟨p, hp⟩) (place p (s.order ⟨p, hp⟩) (name q (ord q) i)) := fun q i hi =>
    s.cornerPoint_inr ord q i ⟨p, hp⟩ hi.symm
  by_cases h1 : name (q : Fin 5) (ord q) i = p <;>
    by_cases h2 : name (q' : Fin 5) (ord q') i' = p
  · exact h1.trans h2.symm
  · rw [s.cornerPoint_inr_eq_centre ord hQ q i (p := ⟨p, hp⟩) h1, key q' i' h2] at h
    exact absurd h (s.centre_ne_cornerPoint _ _)
  · rw [s.cornerPoint_inr_eq_centre ord hQ q' i' (p := ⟨p, hp⟩) h2, key q i h1] at h
    exact absurd h.symm (s.centre_ne_cornerPoint _ _)
  · rw [key q i h1, key q' i' h2] at h
    exact Patch.place_injOn h1 h2 (cornerPoint_injective X.quasiRegular _ h)

/-- Two edges of new tetrahedra with the same ends are one edge. -/
theorem edgeOf_inr_eq_of_cornerPoint_eq (hQ : Q.card = 1) {q q' : ↥Qᶜ} {i j i' j' : Fin 4}
    (hij : i ≠ j)
    (hi : cornerPoint (s.isQuasiRegular_flipTri ord) (.inr q) i =
      cornerPoint (s.isQuasiRegular_flipTri ord) (.inr q') i')
    (hj : cornerPoint (s.isQuasiRegular_flipTri ord) (.inr q) j =
      cornerPoint (s.isQuasiRegular_flipTri ord) (.inr q') j') :
    edgeOf (s.flipTri ord) (.inr q) i j = edgeOf (s.flipTri ord) (.inr q') i' j' := by
  have ni := s.name_eq_of_cornerPoint_eq ord hQ hi
  have nj := s.name_eq_of_cornerPoint_eq ord hQ hj
  obtain rfl | hne := eq_or_ne q q'
  · rw [name_injective _ _ ni, name_injective _ _ nj]
  obtain ⟨h1, h2⟩ := s.toPatch.glue_flipped ord X.quasiRegular.1 s.nonempty s.nonempty_compl
    (.inner q q' hne)
  dsimp only at h1 h2
  have hoff : ∀ k, name (q : Fin 5) (ord q) k = name q' (ord q') i' ∨
      name (q : Fin 5) (ord q) k = name q' (ord q') j' →
        k ≠ place (q : Fin 5) (ord q) q' ∧
          corr (q : Fin 5) q' (ord q) (ord q') k =
            place (q' : Fin 5) (ord q') (name (q : Fin 5) (ord q) k) := by
    intro k hk
    have hk' : name (q : Fin 5) (ord q) k ≠ q' := by
      rcases hk with hk | hk <;> rw [hk] <;> exact name_ne _ _ _
    refine ⟨fun e => hk' ?_, name_injective (q' : Fin 5) (ord q') ?_⟩
    · rw [e, name_place _ (Subtype.coe_injective.ne hne.symm)]
    · rw [name_corr, name_place _ hk', Equiv.swap_apply_of_ne_of_ne (name_ne _ _ _) hk']
  obtain ⟨oi, ci⟩ := hoff i (Or.inl ni)
  obtain ⟨oj, cj⟩ := hoff j (Or.inr nj)
  rw [ni, place_name] at ci
  rw [nj, place_name] at cj
  have hij' : i' ≠ j' := fun e => hij ((corr (q : Fin 5) q' (ord q) (ord q')).injective
    (ci.trans (e.trans cj.symm)))
  rw [edgeOf_eq hij, edgeOf_eq hij']
  refine (edge_neighbourSide (T := s.flipTri ord) (Sum.inr q : s.toPatch.NewTet)
    (a := place (q : Fin 5) (ord q) q') (s := ⟨{i, j}, card_pair hij⟩)
    (by simp [oi.symm, oj.symm])).symm.trans ?_
  rw [h1, h2]
  refine congrArg ((s.flipTri ord).edge _) (Subtype.ext ?_)
  simp [TetEdge.map, Finset.image_insert, ci, cj]

/-- A touch at the new vertex is in a new tetrahedron. -/
theorem exists_eq_inr_of_point_eq {c : (s.flip ord).Touch} (hc : c.point = s.centre) :
    ∃ q, c.tet = .inr q := by
  obtain ⟨tet, fst, mid, snd, h1, h2, h3, hf, hm⟩ := c
  rcases tet with u | q
  · exact absurd hc.symm (s.centre_ne_cornerPoint u.1 mid)
  · exact ⟨q, rfl⟩

/-- Reroutings through the new vertex at one edge of the link are equal. -/
theorem reroute_eq_of_oldEdge_eq (hQ : Q.card = 1) (c d : (s.flip ord).Touch)
    (hc : c.point = s.centre) (hd : d.point = s.centre) (h : c.oldEdge = d.oldEdge) :
    c.reroute = d.reroute := by
  have key : ∀ d : (s.flip ord).Touch, d.point = s.centre → c.oldEdge = d.oldEdge →
      cornerPoint (s.flip ord).quasiRegular c.tet c.fst =
        cornerPoint (s.flip ord).quasiRegular d.tet d.fst →
      cornerPoint (s.flip ord).quasiRegular c.tet c.snd =
        cornerPoint (s.flip ord).quasiRegular d.tet d.snd →
      c.reroute = d.reroute := by
    intro d hd h hf hs
    obtain ⟨q, hq⟩ := s.exists_eq_inr_of_point_eq ord hc
    obtain ⟨q', hq'⟩ := s.exists_eq_inr_of_point_eq ord hd
    obtain ⟨tet, fst, mid, snd, h1, h2, h3, hfree, hmem⟩ := c
    obtain ⟨tet', fst', mid', snd', h1', h2', h3', hfree', hmem'⟩ := d
    subst hq hq'
    have hm := hc.trans hd.symm
    exact Touch.reroute_eq_of_edges h (s.edgeOf_inr_eq_of_cornerPoint_eq ord hQ h1 hf hm)
      (s.edgeOf_inr_eq_of_cornerPoint_eq ord hQ h2.symm hm hs)
  have he := congrArg (edgeEnds (s.flip ord).quasiRegular) h
  rw [c.ends_oldEdge, d.ends_oldEdge, Sym2.eq_iff] at he
  rcases he with ⟨hf, hs⟩ | ⟨hf, hs⟩
  · exact key d hd h hf hs
  · exact (key d.swap hd (h.trans (edgeOf_swap _ _ _)) hf hs).trans d.reroute_swap

/-- The link edge at a touch of the new vertex is, with its points, an edge of the old
tetrahedron in the link. -/
theorem exists_oldEdge_eq (hQ : Q.card = 1) (c : (s.flip ord).Touch) (hc : c.point = s.centre) :
    ∃ a b : Fin 4, a ≠ b ∧
      edgeOf X.tri (s.tet ⟨_, s.nonempty.choose_spec⟩) a b ∈ X.linkEdges ∧
      (s.flipTri ord).edgeSet c.oldEdge =
        X.tri.edgeSet (edgeOf X.tri (s.tet ⟨_, s.nonempty.choose_spec⟩) a b) := by
  obtain ⟨tet, fst, mid, snd, h1, h2, h3, hf, hm⟩ := c
  obtain ⟨q, hq⟩ := s.exists_eq_inr_of_point_eq ord hc
  dsimp only at hq
  subst hq
  obtain ⟨p, hp⟩ : ∃ p : ↥Q, p = ⟨_, s.nonempty.choose_spec⟩ := ⟨_, rfl⟩
  rw [← hp]
  have hne : ∀ k, k ≠ mid → name (q : Fin 5) (ord q) k ≠ p := fun k hk e => hk
    (cornerPoint_injective (s.isQuasiRegular_flipTri ord) _
      ((s.cornerPoint_inr_eq_centre ord hQ q k e).trans hc.symm))
  have hvw := (name_injective (q : Fin 5) (ord q)).ne h3
  have he := s.toPatch.edgeSet_flipped_inr ord X.quasiRegular.1 s.nonempty s.nonempty_compl p q
    hvw (hne _ h1) (hne _ h2) (name_ne _ _ _) (name_ne _ _ _)
  rw [place_name, place_name] at he
  exact ⟨_, _, fun e => hvw (Patch.place_injOn (hne _ h1) (hne _ h2) e),
    (s.mem_linkEdges_flip_iff ord he).1 hm, he⟩

/-- Rerouting through the vertex of a 1–4 move is joined to the triangulation before by moves,
and so are their marks. -/
theorem eqvGen_reroute_centre (hQ : Q.card = 1) (c : (s.flip ord).Touch)
    (hc : c.point = s.centre) :
    EqvGen (Move IsStep) X c.reroute ∧ ∀ P P' : Marked M, P.base = X → P'.base = c.reroute →
      P.mark = P'.mark → EqvGen (MarkedMove IsStep) P P' := by
  obtain ⟨a, b, hab, he, hec⟩ := s.exists_oldEdge_eq ord hQ c hc
  obtain ⟨site, d, hd, hsite⟩ := X.exists_bubbleSite_of_mem hab he
  set e := edgeOf X.tri (s.tet ⟨_, s.nonempty.choose_spec⟩) a b
  -- a point of the edge off the link after the bubble
  obtain ⟨m, hm, hm'⟩ := exists_mem_edgeSet_notMem_carrier site.result
    (e := bubbleEdge X.quasiRegular site.face e)
    fun h => ((site.bubbleEdge_mem_result_iff e).1 h).2 hsite.symm
  have hme : m ∈ X.tri.edgeSet e := edgeSet_bubbleEdge X.quasiRegular site.face e ▸ hm
  obtain ⟨y, hy, t, ord₂, ⟨C₂⟩⟩ := Marked.Red.exists_flip_of_grow
    (P := X.bubbleMarked site.face) ⟨site.touch, rfl, rfl⟩ (X.grow_pillowSite site.face d)
  have hyc : y.carrier = site.result.carrier :=
    C₂.image_carrier.symm.trans ((Set.image_id _).trans (t.carrier_flip ord₂))
  obtain ⟨h, hcont, h0, ⟨C⟩, hcentre, hfix⟩ := X.exists_isotopy_pillow site.face d
  obtain ⟨z, hz, ⟨Cz⟩⟩ := hy.of_carrying (Q := X.sideMarked site.face d) C.symm
    ((h 1).symm_apply_eq.2 hcentre.symm)
  obtain ⟨D⟩ := s.nonempty_carrying_centreSite ord hQ ⟨_, s.nonempty.choose_spec⟩
    (sideOrder (bubbleApex site.face d) 0) (sideOrders (bubbleApex site.face d))
  rw [← hd] at D
  obtain ⟨z', hz', ⟨Dz⟩⟩ := hz.of_carrying (Q := s.addMarked ord hQ) D.symm (by
    show point X.tri X.quasiRegular.1 _ _ = point X.tri X.quasiRegular.1 _ _
    rw [← hd])
  obtain ⟨c', hc', rfl⟩ := hz'
  -- the edge is taken out of the link, so the two reroutings are made at the same edge
  have hzc : z.carrier = c'.reroute.carrier := by
    rw [← Dz.image_carrier]
    exact (Set.image_id _).symm
  have hmz : m ∉ c'.reroute.carrier := by
    rw [← hzc, ← Cz.image_carrier, hyc]
    rintro ⟨p, hp, hpm⟩
    have := congrArg (h 1) hpm
    rw [Homeomorph.apply_symm_apply, hfix 1 e m hme] at this
    exact hm' (this ▸ hp)
  have hold : c.oldEdge = c'.oldEdge := by
    by_contra hne
    refine hmz (Set.mem_biUnion (x := c.oldEdge) ?_ (hec ▸ hme))
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨c.mem, hne⟩)
  have hcc : c.reroute = c'.reroute := s.reroute_eq_of_oldEdge_eq ord hQ c c' hc hc' hold
  rw [hcc]
  have hstep : IsStep site.result y := Or.inl ⟨poles, t, ord₂, by decide, ⟨C₂⟩⟩
  have hbubble : IsStep X site.result := Or.inr ⟨site, ⟨Carrying.refl _⟩⟩
  have hiso : z.IsIsotopicTo y := ⟨h, hcont, h0, ⟨Cz.symm⟩⟩
  have g₁ : EqvGen (Move IsStep) X site.result := .rel _ _ (Or.inr hbubble)
  have g₂ : EqvGen (Move IsStep) site.result y := .rel _ _ (Or.inr hstep)
  have g₃ : EqvGen (Move IsStep) z y := .rel _ _ (Or.inl hiso)
  have g₄ : EqvGen (Move IsStep) z c'.reroute := .rel _ _ (Or.inl (IsIsotopicTo.of_carrying Dz))
  refine ⟨g₁.trans _ _ _ (g₂.trans _ _ _ ((g₃.symm _ _).trans _ _ _ g₄)), ?_⟩
  rintro ⟨B, p, hp⟩ ⟨B', p', hp'⟩ hB hB' hpp
  dsimp only at hB hB' hpp
  obtain rfl : X = B := hB.symm
  obtain rfl : c'.reroute = B' := hB'.symm
  subst hpp
  have hp₁ : site.result.IsFree p := (isStepRelation_isStep.isFree_iff hbubble p).2 hp
  have hp₂ : y.IsFree p := (isStepRelation_isStep.isFree_iff hstep p).2 hp₁
  have hfixp : h 1 p = p := by
    obtain ⟨e', he'⟩ := exists_edgeSet_mem_of_isFree hp
    exact hfix 1 e' p he'
  have hp₃ : z.IsFree p := (h 1).symm_apply_eq.2 hfixp.symm ▸ Cz.isFree_apply hp₂
  have k₁ : EqvGen (MarkedMove IsStep) (⟨X, p, hp⟩ : Marked M) ⟨site.result, p, hp₁⟩ :=
    .rel _ _ (Or.inr ⟨hbubble, rfl⟩)
  have k₂ : EqvGen (MarkedMove IsStep) (⟨site.result, p, hp₁⟩ : Marked M) ⟨y, p, hp₂⟩ :=
    .rel _ _ (Or.inr ⟨hstep, rfl⟩)
  have k₃ : EqvGen (MarkedMove IsStep) (⟨z, p, hp₃⟩ : Marked M) ⟨y, p, hp₂⟩ :=
    .rel _ _ (Or.inl ⟨h, hcont, h0, ⟨Cz.symm⟩, hfixp⟩)
  have k₄ : EqvGen (MarkedMove IsStep) (⟨z, p, hp₃⟩ : Marked M) ⟨c'.reroute, p, hp'⟩ :=
    .rel _ _ (Or.inl ⟨fun _ => Homeomorph.refl M, by simpa using continuous_snd, rfl, ⟨Dz⟩, rfl⟩)
  exact k₁.trans _ _ _ (k₂.trans _ _ _ ((k₃.symm _ _).trans _ _ _ k₄))

end FlipSite

end SpineCalculus.LinkedTriangulation

end
