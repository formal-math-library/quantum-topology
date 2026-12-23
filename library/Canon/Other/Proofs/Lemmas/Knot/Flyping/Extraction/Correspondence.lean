import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.PathPotential
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Correspondence.Common
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Correspondence.Sideways
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Reading

/-!
# One system of arcs read in two frames

The white surfaces of two frames on one link meet in arcs. Read in either frame they make a
system, and the halves of the two systems at one point and on one side correspond. So the link
passes them in one order, and the sides of an arc seen from the second frame are those seen from
the first with the two at one end exchanged.

## Main results

* `Canon.Flyping.FrameCells.IsDrawn.halfEquiv_across`
* `Canon.Flyping.FrameCells.Reading.exists_systemHalfEquiv`
-/

noncomputable section

namespace Canon.Flyping

open Finset TriangleSurface PLDisc Relation Function

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace FrameCells

variable [DecidableEq E] {C C₁ C₂ : Type}

/-- A system read off a surface is drawn by it. -/
theorem Reading.isDrawn {F : Frame C} {S : FrameCells F E} {T : Finset (Finset E)}
    (Q : S.Reading T) : S.IsDrawn Q.refined Q.state.toArcSystem Q.linkTrace
      fun i => Q.position.node (.inl i) := by
  classical
  refine ⟨Q.isCut, Q.node_end, fun v => ?_, Q.position.node_flip, Q.axisPlace_mono, fun i => ?_⟩
  · exact (Q.mem_axisPoints_iff v.1.1 v.1.2 _).2 ⟨v.2, rfl⟩
  · refine ReflTransGen.mono ?_ _ _ (Q.face_linked i)
    rintro a b ⟨e, he, ha, hb⟩
    rw [Q.white_eq, mem_filter] at he
    exact ⟨e, he.1, ha, hb⟩

namespace Trace

variable {F : Frame C} {S : FrameCells F E} {T R : Finset (Finset E)} {A : ArcSystem F}
  {Tr : S.Trace T A.toMarks}

/-- The darts at an endpoint are those of its two halves. -/
theorem exists_dart_eq (hR : IsCutRim R Tr) (p : A.Endpoint) (z : BoundaryDart R)
    (hz : z.1.1 = Tr.rim p.1 (Tr.endPlace p)) : ∃ b, Tr.dart hR (.inl (p, b)) = z := by
  have hv := (Tr.dart_end hR p false).1
  by_cases he : (Tr.dart hR (.inl (p, false))).1.2 = z.1.2
  · exact ⟨false, Subtype.ext (Prod.ext (hv.trans hz.symm) he)⟩
  · exact ⟨true, (Tr.dart_halfTurn hR (.inl (p, false))).trans
      (boundaryTurn_eq hR.isSurface (hz.trans hv.symm) (Ne.symm he))⟩

/-- A half is placed on the boundary once. -/
theorem dart_injective (hR : IsCutRim R Tr) : Injective (Tr.dart hR) :=
  (Tr.isFirstReturn_dart hR).injective

/-- The count at an endpoint is odd. -/
theorem odd_numBefore_endPlace (Tr : S.Trace T A.toMarks) (p : A.Endpoint) :
    Odd (Tr.numBefore p.1 (Tr.endPlace p)) := by
  obtain ⟨k, i⟩ := p
  by_cases hi : (i : ℕ) < A.numLetters k
  · exact Tr.odd_numBefore_end k i hi
  refine Tr.odd_numBefore_of_le (fun a => (Tr.endPlace_strictMono k).monotone ?_)
    fun j => (Tr.letterPlace_lt k i j (by omega)).le
  have hl : A.numLetters k = A.numEnds k - 1 := by
    have := i.isLt
    simp only [Marks.numLetters, Marks.listLength, Tr.band_eq, Bool.false_eq_true, if_false,
      Nat.zero_add]
    rw [if_neg (by omega)]
  have ha : (a : ℕ) < A.numEnds k := a.isLt
  exact Fin.le_def.2 (by omega)

end Trace

variable {F₁ : Frame C₁} {F₂ : Frame C₂} {S₁ : FrameCells F₁ E} {S₂ : FrameCells F₂ E}
  {R : Finset (Finset E)} {side : Finset E → Bool}

/-- The side at a half of the first system is its own. -/
theorem IsCut.side_dart {T : Finset (Finset E)} (h : S₁.IsCut T R)
    (hs : Sided R (S₁.cutGraph R) side)
    (hpar : ∀ s ∈ R, ∀ z ∈ openFace s, side s = decide (S₁.parity z = 0))
    {A : ArcSystem F₁} {Tr : S₁.Trace T A.toMarks} (hR : IsCutRim R Tr) (p : A.Endpoint) (b : Bool)
    {s : Finset E} (hsR : s ∈ R) (hgs : (Tr.dart hR (.inl (p, b))).1.2 ⊆ s) : side s = b := by
  obtain ⟨h0, h1⟩ := Tr.endPlace_mem p
  obtain ⟨m, hm⟩ : ∃ m, Tr.endPlace p = m + 1 := ⟨Tr.endPlace p - 1, by omega⟩
  have hodd := Tr.odd_numBefore_endPlace p
  have hd := (Tr.dart_end hR p b).2
  cases b
  · rw [cond_false] at hd
    rw [h.side_eq_even Tr hs hpar h1 hd hsR hgs]
    simp [Nat.not_even_iff_odd.2 hodd]
  · rw [cond_true, hm, Nat.add_sub_cancel] at hd
    rw [h.side_eq_even Tr hs hpar (show m < Tr.rimLength p.1 by omega) hd hsR hgs,
      decide_eq_true_eq]
    rw [hm, Tr.numBefore_succ_of_mark (.inl ⟨p.2, hm⟩), Nat.odd_add_one, Nat.not_odd_iff_even]
      at hodd
    exact hodd

variable {R₁ R₂ : Finset (Finset E)} {A₁ : ArcSystem F₁} {A₂ : ArcSystem F₂}
  {Tr₁ : S₁.Trace S₂.whiteTriangles A₁.toMarks} {Tr₂ : S₂.Trace S₁.whiteTriangles A₂.toMarks}
  {node₁ : A₁.FaceItem → E} {node₂ : A₂.FaceItem → E}

/-- The side at a half of the second system is seen next to its item. -/
theorem IsDrawn.hasSideAt_dart (hA : S₂.IsDrawn R₂ A₂ Tr₂ node₂)
    (h : S₁.IsCut S₂.whiteTriangles R)
    (hparts : ∀ l, IsSurfaceRefinement (surfacePart R (S₂.white l)) (S₂.white l))
    (hlink : S₂.linkSet = S₁.linkSet) (hred₂ : F₂.IsReduced)
    (hs : Sided R (S₁.cutGraph R) side)
    (hU : ∀ k j, j < Tr₂.rimLength k → IsCutSegment R (Tr₂.rim k j) (Tr₂.rim k (j + 1)))
    (hR : IsCutRim R Tr₂) (q : A₂.Endpoint) (b : Bool) {s : Finset E} (hsR : s ∈ R)
    (hgs : (Tr₂.dart hR (.inl (q, b))).1.2 ⊆ s) :
    HasSideAt R side Tr₂ node₂ (.inl q) b (side s) := by
  classical
  obtain ⟨g, -, σ, hgE, -, -, hev, hall, hside⟩ :=
    hA.exists_sideEdge h hparts hlink hred₂ hs hU (.inl q) b
  obtain ⟨h0, h1⟩ := Tr₂.endPlace_mem q
  obtain ⟨m, hm⟩ : ∃ m, Tr₂.endPlace q = m + 1 := ⟨Tr₂.endPlace q - 1, by omega⟩
  set x := Tr₂.rim q.1 (Tr₂.endPlace q) with hx
  obtain ⟨u, hu, hseg, hd⟩ : ∃ u, sideTarget Tr₂ node₂ (.inl q) b = u ∧ IsCutSegment R x u ∧
      (Tr₂.dart hR (.inl (q, b))).1.2 ∈ subedges R x u := by
    have hd := (Tr₂.dart_end hR q b).2
    refine ⟨_, rfl, ?_⟩
    cases b
    · exact ⟨hU _ _ h1, hd⟩
    · simp only [sideTarget, cond_true] at hd ⊢
      rw [hm, Nat.add_sub_cancel] at hd ⊢
      rw [hx, hm, subedges_comm]
      exact ⟨(hU _ _ (by omega)).symm, hd⟩
  rw [hA.node_end, hu] at hev
  have hxd : x ∈ (Tr₂.dart hR (.inl (q, b))).1.2 := by
    rw [hx, ← (Tr₂.dart_end hR q b).1]
    exact (Tr₂.dart hR (.inl (q, b))).2.2
  have hxv : x ∈ vertices R := by
    obtain ⟨-, t, ht, hgt⟩ := mem_edges.1 (mem_subedges.1 hd).1
    exact mem_vertices.2 ⟨t, ht, hgt hxd⟩
  obtain ⟨g', hg', hxg', hev'⟩ :=
    hseg.exists_germ h.refinement.isEmbedded hxv (left_mem_segment ℝ _ _) hseg.ne
  obtain rfl : g' = (Tr₂.dart hR (.inl (q, b))).1.2 :=
    card_le_one.1 (hseg.card_subedges_at_end h.refinement.isEmbedded).le g'
      (mem_filter.2 ⟨hg', hxg'⟩) _
      (mem_filter.2 ⟨hd, hxd⟩)
  obtain rfl := h.refinement.isEmbedded.eq_of_germ hgE (mem_subedges.1 hd).1 hev
    (hev'.mono fun _ h => openFace_subset_convexHull _ h)
  exact hall s hsR hgs ▸ hside

omit [DecidableEq E] in
/-- Without bands the halves of a system are at endpoints. -/
private theorem exists_eq_inl {F : Frame C} {A : ArcSystem F} (hb : ∀ c, A.band c = false)
    (x : {h // A.IsSystemHalf h = true}) : ∃ z, x.1 = .inl z := by
  obtain ⟨z | w, hx⟩ := x
  · exact ⟨z, rfl⟩
  · simp [ArcSystem.IsSystemHalf, hb] at hx

/-- **The correspondence of the halves.** -/
theorem exists_halfEquiv (hR₁ : IsCutRim R Tr₁) (hR₂ : IsCutRim R Tr₂)
    (h₁₂ : ∀ p : A₁.Endpoint, ∃ q : A₂.Endpoint,
      Tr₂.rim q.1 (Tr₂.endPlace q) = Tr₁.rim p.1 (Tr₁.endPlace p))
    (h₂₁ : ∀ q : A₂.Endpoint, ∃ p : A₁.Endpoint,
      Tr₁.rim p.1 (Tr₁.endPlace p) = Tr₂.rim q.1 (Tr₂.endPlace q)) :
    ∃ ψ : {h // A₁.IsSystemHalf h = true} ≃ {h // A₂.IsSystemHalf h = true},
      ∀ x, Tr₂.dart hR₂ (ψ x).1 = Tr₁.dart hR₁ x.1 := by
  have hf : ∀ x : {h // A₁.IsSystemHalf h = true}, ∃ y : {h // A₂.IsSystemHalf h = true},
      Tr₂.dart hR₂ y.1 = Tr₁.dart hR₁ x.1 := fun x => by
    obtain ⟨⟨p, b⟩, hx⟩ := exists_eq_inl Tr₁.band_eq x
    obtain ⟨q, hq⟩ := h₁₂ p
    obtain ⟨b', hb'⟩ := Tr₂.exists_dart_eq hR₂ q _ ((Tr₁.dart_end hR₁ p b).1.trans hq.symm)
    exact ⟨⟨.inl (q, b'), rfl⟩, hx ▸ hb'⟩
  have hg : ∀ y : {h // A₂.IsSystemHalf h = true}, ∃ x : {h // A₁.IsSystemHalf h = true},
      Tr₁.dart hR₁ x.1 = Tr₂.dart hR₂ y.1 := fun y => by
    obtain ⟨⟨q, b⟩, hy⟩ := exists_eq_inl Tr₂.band_eq y
    obtain ⟨p, hp⟩ := h₂₁ q
    obtain ⟨b', hb'⟩ := Tr₁.exists_dart_eq hR₁ p _ ((Tr₂.dart_end hR₂ q b).1.trans hp.symm)
    exact ⟨⟨.inl (p, b'), rfl⟩, hy ▸ hb'⟩
  choose f hf using hf
  choose g hg using hg
  exact ⟨⟨f, g, fun x => Subtype.ext (Tr₁.dart_injective hR₁ ((hg _).trans (hf x))),
    fun y => Subtype.ext (Tr₂.dart_injective hR₂ ((hf _).trans (hg y)))⟩, hf⟩

variable [Finite C₁] [Finite C₂] {hR₁ : IsCutRim R Tr₁} {hR₂ : IsCutRim R Tr₂}
  {ψ : {h // A₁.IsSystemHalf h = true} ≃ {h // A₂.IsSystemHalf h = true}}
  (hψ : ∀ x, Tr₂.dart hR₂ (ψ x).1 = Tr₁.dart hR₁ x.1)

include hψ

/-- Turning at a point corresponds. -/
theorem halfEquiv_turn (x : {h // A₁.IsSystemHalf h = true}) :
    ψ (A₁.chain.turn x) = A₂.chain.turn (ψ x) := by
  refine Subtype.ext (Tr₂.dart_injective hR₂ ?_)
  rw [hψ, ArcSystem.chain_turn_val, ArcSystem.chain_turn_val, Tr₁.dart_halfTurn hR₁,
    Tr₂.dart_halfTurn hR₂, hψ]

/-- **Passing along the link corresponds.** -/
theorem halfEquiv_link (x : {h // A₁.IsSystemHalf h = true}) :
    ψ (A₁.chain.link x) = A₂.chain.link (ψ x) := by
  have h₁ := (Tr₁.isFirstReturn_dart hR₁).comp
    (isFirstReturn_returnPerm A₁.halfLink A₁.halfTurn A₁.IsSystemHalf)
  have h₂ := ((Tr₂.isFirstReturn_dart hR₂).comp
    (isFirstReturn_returnPerm A₂.halfLink A₂.halfTurn A₂.IsSystemHalf)).reindex ψ
  have heq : (Tr₂.dart hR₂ ∘ Subtype.val) ∘ ψ = Tr₁.dart hR₁ ∘ Subtype.val := funext hψ
  rw [heq] at h₂
  have hx := congrArg ψ (Equiv.ext_iff.1 (h₁.unique h₂) x)
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at hx
  refine Subtype.ext (Tr₂.dart_injective hR₂ ?_)
  rw [hψ, ArcSystem.chain_link, ArcSystem.chain_link, passLink_val, passLink_val,
    Tr₁.dart_halfTurn hR₁, Tr₂.dart_halfTurn hR₂, ← hψ, hx]

/-- **The sides of the arcs are exchanged.** -/
theorem IsDrawn.halfEquiv_across (hA₁ : S₁.IsDrawn R₁ A₁ Tr₁ node₁)
    (hA₂ : S₂.IsDrawn R₂ A₂ Tr₂ node₂) (h : S₁.IsCut S₂.whiteTriangles R)
    (hparts : ∀ l, IsSurfaceRefinement (surfacePart R (S₂.white l)) (S₂.white l))
    (hlink : S₂.linkSet = S₁.linkSet) (hred₁ : F₁.IsReduced) (hred₂ : F₂.IsReduced)
    (hU : ∀ k j, j < Tr₂.rimLength k → IsCutSegment R (Tr₂.rim k j) (Tr₂.rim k (j + 1)))
    (h₂₁ : ∀ q : A₂.Endpoint, ∃ p : A₁.Endpoint,
      Tr₁.rim p.1 (Tr₁.endPlace p) = Tr₂.rim q.1 (Tr₂.endPlace q))
    (x : {h // A₁.IsSystemHalf h = true}) :
    ψ (A₁.chain.turn (A₁.chain.across x)) = A₂.chain.across (ψ x) := by
  classical
  obtain ⟨side, hs, hpar⟩ := h.exists_sided
  obtain ⟨⟨p, b⟩, hx⟩ := exists_eq_inl Tr₁.band_eq x
  obtain ⟨⟨q, σ⟩, hy⟩ := exists_eq_inl Tr₂.band_eq (ψ x)
  set z := A₁.chain.turn (A₁.chain.across x) with hz
  obtain ⟨⟨r, τ⟩, hw⟩ := exists_eq_inl Tr₂.band_eq (ψ z)
  set p' := (A₁.otherSide (p, b)).1
  set b' := (A₁.otherSide (p, b)).2
  obtain ⟨hr'ne, hside₂, -⟩ := A₂.otherSide_spec (q, σ)
  set r' := (A₂.otherSide (q, σ)).1
  set τ' := (A₂.otherSide (q, σ)).2
  have hzval : z.1 = .inl (p', !b') := by
    rw [hz, ArcSystem.chain_turn_val, ArcSystem.chain_across_val, hx]
    rfl
  have hpq : Tr₂.dart hR₂ (.inl (q, σ)) = Tr₁.dart hR₁ (.inl (p, b)) := by rw [← hy, hψ, hx]
  have hpr : Tr₂.dart hR₂ (.inl (r, τ)) = Tr₁.dart hR₁ (.inl (p', !b')) := by
    rw [← hw, hψ, hzval]
  -- the points
  have hnq : node₂ (.inl q) = node₁ (.inl p) := by
    rw [hA₂.node_end, hA₁.node_end, ← (Tr₂.dart_end hR₂ q σ).1, hpq, (Tr₁.dart_end hR₁ p b).1]
  have hnr : node₂ (.inl r) = node₁ (.inl p') := by
    rw [hA₂.node_end, hA₁.node_end, ← (Tr₂.dart_end hR₂ r τ).1, hpr,
      (Tr₁.dart_end hR₁ p' (!b')).1]
  have hinj₁ : ∀ {a c : A₁.Endpoint}, node₁ (.inl a) = node₁ (.inl c) → a = c := fun {a c} e => by
    rw [hA₁.node_end, hA₁.node_end] at e
    exact Sum.inl_injective (Tr₁.points_injective h.isTransverse.isSurface e)
  have hinj₂ : ∀ {a c : A₂.Endpoint}, node₂ (.inl a) = node₂ (.inl c) → a = c := fun {a c} e => by
    rw [hA₂.node_end, hA₂.node_end] at e
    exact Sum.inl_injective (Tr₂.points_injective isSurface_whiteTriangles e)
  have hone : ∀ a : A₁.Endpoint, ((S₁.whiteGraph R).filter (node₁ (.inl a) ∈ ·)).card = 1 :=
    fun a => hA₁.node_end a ▸ h.card_whiteGraph_end Tr₁ a
  have h2 : ∀ e ∈ S₁.whiteGraph R, e.card = 2 := fun e he =>
    (mem_edges.1 (whiteGraph_subset_edges he)).1
  have hdeg := fun u => h.card_whiteGraph_le hred₁ Tr₁ u
  have hpot : ∀ a : A₁.Endpoint, ∃ d, S₁.PathMarks R (node₁ (.inl a)) d := fun a =>
    exists_pathPotential h2 hdeg (hone a) S₁.axisMark
  obtain ⟨d, hd⟩ := hpot p
  -- the other ends of the two arcs are one point
  have hspec := A₁.otherSide_spec (p, b)
  have hlink₁ : ReflTransGen (EdgeLinked (S₁.whiteGraph R)) (node₁ (.inl p)) (node₁ (.inl p')) :=
    hA₁.linked_of_sameSide h hred₁ hspec.2.1
  obtain ⟨hiff, hval⟩ := hA₂.add_eq_of_sameSide h hparts hlink hred₂ hs hU hred₁ Tr₁ hpar hd
    hside₂
  have hxq : ReflTransGen (EdgeLinked (S₁.whiteGraph R)) (node₁ (.inl p)) (node₂ (.inl q)) :=
    hnq ▸ ReflTransGen.refl
  obtain ⟨a, ha⟩ := h₂₁ r'
  have har : node₁ (.inl a) = node₂ (.inl r') := by rw [hA₁.node_end, hA₂.node_end, ha]
  obtain rfl : a = p' := by
    obtain ⟨w, -, huniq⟩ := existsUnique_other_end h2 hdeg (hone p)
    refine hinj₁ ((huniq _ ⟨fun e => hr'ne (hinj₂ ?_), hone a, har ▸ hiff.1 hxq⟩).trans
      (huniq _ ⟨fun e => hspec.1 (hinj₁ e), hone p', hlink₁⟩).symm)
    rw [← har, e, hnq]
  obtain rfl : r' = r := hinj₂ (har.symm.trans hnr.symm)
  -- the sides there
  have hsideq : HasSideAt R side Tr₂ node₂ (.inl q) σ b := by
    obtain ⟨-, s, hsR, hgs⟩ :=
      mem_edges.1 (boundary_subset_edges (Tr₁.dart hR₁ (.inl (p, b))).2.1)
    have := hA₂.hasSideAt_dart h hparts hlink hred₂ hs hU hR₂ q σ hsR (hpq ▸ hgs)
    rwa [h.side_dart hs hpar hR₁ p b hsR hgs] at this
  have hsider : HasSideAt R side Tr₂ node₂ (.inl r') τ (!b') := by
    obtain ⟨-, s, hsR, hgs⟩ :=
      mem_edges.1 (boundary_subset_edges (Tr₁.dart hR₁ (.inl (p', !b'))).2.1)
    have := hA₂.hasSideAt_dart h hparts hlink hred₂ hs hU hR₂ r' τ hsR (hpr ▸ hgs)
    rwa [h.side_dart hs hpar hR₁ p' (!b') hsR hgs] at this
  obtain ⟨-, -, c, -, -, -, -, -, hc⟩ :=
    hA₂.exists_sideEdge h hparts hlink hred₂ hs hU (.inl r') τ'
  obtain ⟨e, he⟩ := card_eq_one.1 (hone p)
  obtain ⟨e', he'⟩ := card_eq_one.1 (hone p')
  obtain ⟨heW, hpe⟩ := mem_filter.1 (he ▸ mem_singleton_self e)
  obtain ⟨he'W, hpe'⟩ := mem_filter.1 (he' ▸ mem_singleton_self e')
  have hnode : ∀ (a : A₁.Endpoint) (g : Finset E),
      (S₁.whiteGraph R).filter (node₁ (.inl a) ∈ ·) = {g} →
      S₁.nodeValue R A₁ node₁ d (.inl a) = d g := fun a g hg => by
    obtain ⟨f, hf⟩ := card_eq_one.1 (hA₁.card_at_node hred₁ h (.inl a))
    obtain ⟨hfW, haf⟩ := mem_filter.1 (hf ▸ mem_singleton_self f)
    have hfg : f ∈ ({g} : Finset (Finset E)) :=
      hg ▸ mem_filter.2 ⟨whiteEdges_subset_whiteGraph _ hfW, haf⟩
    rw [nodeValue, hf, sum_singleton, mem_singleton.1 hfg]
  have hsum := hA₁.add_otherSide_eq_one h hred₁ (p, b) hd
  rw [hnode p e he, hnode p' e' he', hval hxq b c hsideq hc e heW (hnq ▸ hpe) e' he'W
    (hnr ▸ hpe')] at hsum
  obtain rfl : c = !b' := by
    have key : ∀ (c b' : Bool) (t : ZMod 2),
        (bif c then 1 else 0) + t + ((bif b' then 1 else 0) + t) = 1 → c = !b' := by decide
    exact key c b' (d e') hsum
  -- so it is the same side
  have hτ : τ' = τ := by
    by_contra hne
    obtain ⟨d', hd'⟩ := hpot p'
    rw [← hnr] at hd'
    have hττ : τ' = !τ := Bool.eq_not.2 hne
    rw [hττ] at hc
    cases τ
    · exact hA₂.side_ne h hparts hlink hred₂ hs hU hred₁ Tr₁ hpar _ hd' hsider hc rfl
    · exact hA₂.side_ne h hparts hlink hred₂ hs hU hred₁ Tr₁ hpar _ hd' hc hsider rfl
  refine Subtype.ext ?_
  rw [hw, ArcSystem.chain_across_val, hy]
  exact congrArg Sum.inl (Prod.ext rfl hτ.symm)

omit hψ

/-- **One system read in two frames.** Of two reduced frames on one link the halves of the systems
that each white surface leaves in the other frame correspond, in the order along the link and with
the sides of the arcs exchanged. -/
theorem Reading.exists_systemHalfEquiv (hred₁ : F₁.IsReduced) (hred₂ : F₂.IsReduced)
    (hlink : S₂.linkSet = S₁.linkSet) (Q₁ : S₁.Reading S₂.whiteTriangles)
    (Q₂ : S₂.Reading S₁.whiteTriangles) :
    ∃ ψ : {h // Q₁.state.IsSystemHalf h = true} ≃ {h // Q₂.state.IsSystemHalf h = true},
      (∀ x, ψ (Q₁.state.chain.turn x) = Q₂.state.chain.turn (ψ x)) ∧
      (∀ x, ψ (Q₁.state.chain.link x) = Q₂.state.chain.link (ψ x)) ∧
      ∀ x, ψ (Q₁.state.chain.turn (Q₁.state.chain.across x)) =
        Q₂.state.chain.across (ψ x) := by
  obtain ⟨R, hcut, hparts, hU⟩ := Q₁.isCut.isTransverse.exists_commonCut hlink Q₂.linkTrace
  have h₁₂ := Trace.exists_end_eq Q₁.isCut.isTransverse hlink Q₁.linkTrace Q₂.linkTrace
  have h₂₁ := Trace.exists_end_eq Q₂.isCut.isTransverse hlink.symm Q₂.linkTrace Q₁.linkTrace
  obtain ⟨ψ, hψ⟩ := exists_halfEquiv (A₁ := Q₁.state.toArcSystem) (A₂ := Q₂.state.toArcSystem)
    (hcut.isCutRim Q₁.linkTrace) (hcut.isCutRim_other hlink Q₂.linkTrace hU) h₁₂ h₂₁
  exact ⟨ψ, halfEquiv_turn hψ, halfEquiv_link hψ,
    IsDrawn.halfEquiv_across hψ Q₁.isDrawn Q₂.isDrawn hcut hparts hlink hred₁ hred₂ hU h₂₁⟩

end FrameCells

end Canon.Flyping
