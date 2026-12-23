import Canon.Other.Proofs.Lemmas.Knot.Flyping.AlternateEnds
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Correspondence.Graph
import Canon.Other.Proofs.Lemmas.Knot.Flyping.SystemChain

/-!
# The sides of a drawn arc and a potential on its path

Let a function of the white edges of a cut surface have the sum one at the events and zero at the
other inner points of the path of an arc from an endpoint. It is constant along each chord and
changes at each event, so with the side it gives one at the two ends of a side of the arc.

## Main definitions

* `Canon.Flyping.FrameCells.PathMarks`: a function with these sums.
* `Canon.Flyping.FrameCells.nodeValue`: its value at an item.

## Main results

* `Canon.Flyping.FrameCells.IsDrawn.linked_of_sameSide`: an arc runs along one path.
* `Canon.Flyping.FrameCells.IsDrawn.add_otherSide_eq_one`
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc Relation

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {C : Type} {F : Frame C} {S : FrameCells F E} {T R : Finset (Finset E)}

/-- At the inner points of the path from a point the sums are the marks. -/
def PathMarks (S : FrameCells F E) (R : Finset (Finset E)) (x : E)
    (d : Finset E → ZMod 2) : Prop :=
  ∀ u, ReflTransGen (EdgeLinked (S.whiteGraph R)) x u →
    ((S.whiteGraph R).filter (u ∈ ·)).card = 2 →
      ∑ e ∈ (S.whiteGraph R).filter (u ∈ ·), d e = S.axisMark u

/-- At a point with two edges the values add up to the mark. -/
theorem PathMarks.add_eq {x u : E} {d : Finset E → ZMod 2} (hd : S.PathMarks R x d)
    (hle : ((S.whiteGraph R).filter (u ∈ ·)).card ≤ 2)
    (hu : ReflTransGen (EdgeLinked (S.whiteGraph R)) x u) {e g : Finset E} (hne : e ≠ g)
    (he : e ∈ S.whiteGraph R) (hue : u ∈ e) (hg : g ∈ S.whiteGraph R) (hug : u ∈ g) :
    d e + d g = S.axisMark u := by
  have heq : ({e, g} : Finset (Finset E)) = (S.whiteGraph R).filter (u ∈ ·) :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff, he, hue, hg, hug])
      (by rw [card_pair hne]; exact hle)
  have := hd u hu (heq ▸ card_pair hne)
  rwa [← heq, sum_pair hne] at this

open Classical in
/-- The value of a function of edges at an item: that at its edge in its face. -/
def nodeValue (S : FrameCells F E) (R : Finset (Finset E)) (A : ArcSystem F)
    (node : A.FaceItem → E) (d : Finset E → ZMod 2) (i : A.FaceItem) : ZMod 2 :=
  ∑ e ∈ (S.whiteEdges R (A.faceCorner i)).filter (node i ∈ ·), d e

namespace IsDrawn

variable {R₀ : Finset (Finset E)} {A : ArcSystem F} {Tr : S.Trace T A.toMarks}
  {node : A.FaceItem → E} (hA : S.IsDrawn R₀ A Tr node) (h : S.IsCut T R) (hred : F.IsReduced)
  {x : E} {d : Finset E → ZMod 2}

include hA h hred in
/-- **An arc runs along one path.** -/
theorem linked_of_sameSide {a b : A.FaceItem × Bool} (hab : A.SameSide a b) :
    ReflTransGen (EdgeLinked (S.whiteGraph R)) (node a.1) (node b.1) := by
  induction hab with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · exact ReflTransGen.mono
        (fun u w ⟨e, he, hu, hw⟩ => ⟨e, whiteEdges_subset_whiteGraph _ he, hu, hw⟩) _ _
        (hA.linked_chord h hred a.1)
    · obtain ⟨p | v, b⟩ := a
      · exact .refl
      · exact (hA.node_flip v).symm ▸ ReflTransGen.refl
  | refl a => exact .refl
  | symm a b _ ih => exact reflTransGen_edgeLinked_symm ih
  | trans a b c _ _ i₁ i₂ => exact i₁.trans i₂

include hA h hred in
/-- Along a chord the value stays. -/
theorem nodeValue_faceMate (hd : S.PathMarks R x d) {i : A.FaceItem}
    (hx : ReflTransGen (EdgeLinked (S.whiteGraph R)) x (node i)) :
    S.nodeValue R A node d (A.faceMate i) = S.nodeValue R A node d i := by
  classical
  set k := A.faceCorner i
  set B := S.whiteEdges R k
  obtain ⟨e₀, he₀⟩ := card_eq_one.1 (hA.card_at_node hred h i)
  obtain ⟨he₀B, hie₀⟩ := mem_filter.1 (he₀ ▸ mem_singleton_self e₀)
  -- where two edges of one face meet the value does not change
  have step : ∀ u, ReflTransGen (EdgeLinked (S.whiteGraph R)) x u →
      ∀ e ∈ B, ∀ g ∈ B, u ∈ e → u ∈ g → d e = d g := by
    intro u hu e he g hg hue hug
    by_contra hne
    have hne' : e ≠ g := fun h => hne (h ▸ rfl)
    have heZ := whiteEdges_subset_whiteGraph k he
    have hgZ := whiteEdges_subset_whiteGraph k hg
    have hle := h.card_whiteGraph_le hred Tr u
    have hlink : u ∉ S.linkSet := fun hul => by
      obtain ⟨p, rfl⟩ := h.exists_end_of_mem_linkSet Tr heZ hue hul
      exact hne' (card_le_one.1 (h.card_whiteGraph_end Tr p).le e
        (mem_filter.2 ⟨heZ, hue⟩) g (mem_filter.2 ⟨hgZ, hug⟩))
    have hax : ∀ c, ∀ ε ∈ chainEdges (S.axis c) (S.axisLength c), u ∉ openFace ε := by
      intro c ε hε hueps
      obtain ⟨b, hb⟩ := (eqvGen_axis hε hueps hue k).1 he
      exact hne' (card_le_one.1
        ((h.card_axis hred hε hueps (h.exists_triangle_of_edge heZ hue)).2.2 b).1.le e
        (mem_filter.2 ⟨whiteEdges_eq hb ▸ he, hue⟩) g
        (mem_filter.2 ⟨whiteEdges_eq hb ▸ hg, hug⟩))
    have := hd.add_eq hle hu hne' heZ hue hgZ hug
    rw [axisMark_eq_zero hax, CharTwo.add_eq_zero] at this
    exact hne this
  -- so it is constant along the chord
  have hall : ∀ u, ReflTransGen (EdgeLinked B) (node i) u →
      ReflTransGen (EdgeLinked (S.whiteGraph R)) x u ∧ ∀ e ∈ B, u ∈ e → d e = d e₀ := by
    intro u hu
    induction hu with
    | refl => exact ⟨hx, fun e he hue => step _ hx e he e₀ he₀B hue hie₀⟩
    | @tail a b _ hab ih =>
      obtain ⟨g, hg, hag, hbg⟩ := hab
      have hb := ih.1.tail ⟨g, whiteEdges_subset_whiteGraph k hg, hag, hbg⟩
      exact ⟨hb, fun e he hbe => (step _ hb e he g hg hbe hbg).trans (ih.2 g hg hag)⟩
  obtain ⟨-, hm⟩ := hall _ (hA.linked_chord h hred i)
  obtain ⟨e₁, he₁⟩ := card_eq_one.1 (hA.card_at_node hred h (A.faceMate i))
  obtain ⟨he₁B, hie₁⟩ := mem_filter.1 (he₁ ▸ mem_singleton_self e₁)
  rw [← whiteEdges_eq (A.faceMate_same i)] at he₁B
  rw [nodeValue, nodeValue, he₀, he₁, sum_singleton, sum_singleton, hm e₁ he₁B hie₁]

include hA h hred in
/-- At an event it changes. -/
theorem nodeValue_eventFlip (hd : S.PathMarks R x d) {v : A.Event}
    (hx : ReflTransGen (EdgeLinked (S.whiteGraph R)) x (node (.inr v))) :
    S.nodeValue R A node d (.inr (A.eventFlip v)) = S.nodeValue R A node d (.inr v) + 1 := by
  classical
  obtain ⟨e, he⟩ := card_eq_one.1 (hA.card_at_node hred h (.inr v))
  obtain ⟨g, hg⟩ := card_eq_one.1 (hA.card_at_node hred h (.inr (A.eventFlip v)))
  obtain ⟨heB, hve⟩ := mem_filter.1 (he ▸ mem_singleton_self e)
  obtain ⟨hgB, hvg⟩ := mem_filter.1 (hg ▸ mem_singleton_self g)
  rw [hA.node_flip] at hvg
  have hne : e ≠ g := fun heg => (hred v.1).2 (by
    simpa [Marks.faceCorner, Marks.eventFlip] using
      h.eqvGen_of_mem_whiteEdges heB (heg ▸ hgB))
  have := hd.add_eq (h.card_whiteGraph_le hred Tr _) hx hne (whiteEdges_subset_whiteGraph _ heB)
    hve (whiteEdges_subset_whiteGraph _ hgB) hvg
  rw [axisMark_of_mem_axisPoints (hA.node_mem v)] at this
  rw [nodeValue, nodeValue, he, hg, sum_singleton, sum_singleton, ← this, ← add_assoc,
    CharTwo.add_self_eq_zero, zero_add]

include hA h hred in
/-- **The two ends of a side.** -/
theorem add_otherSide_eq_one [Finite C] (p : A.Endpoint × Bool)
    (hd : S.PathMarks R (node (.inl p.1)) d) :
    (bif p.2 then 1 else 0) + S.nodeValue R A node d (.inl p.1) +
      ((bif (A.otherSide p).2 then 1 else 0) +
        S.nodeValue R A node d (.inl (A.otherSide p).1)) = 1 := by
  classical
  let _ : Fintype A.FaceItem := Fintype.ofFinite _
  obtain ⟨hne, hside, huniq⟩ := A.otherSide_spec p
  set e : A.FaceItem × Bool := (.inl p.1, p.2) with hep
  set e' : A.FaceItem × Bool := (.inl (A.otherSide p).1, (A.otherSide p).2) with hep'
  set O := (univ : Finset (A.FaceItem × Bool)).filter (A.SameSide e ·)
  have hlink : ∀ z ∈ O, ReflTransGen (EdgeLinked (S.whiteGraph R)) (node (.inl p.1)) (node z.1) :=
    fun z hz => hA.linked_of_sameSide h hred (mem_filter.1 hz).2
  have key : ∀ b : Bool, (bif !b then 1 else 0 : ZMod 2) = (bif b then 1 else 0) + 1 := by decide
  refine add_eq_one_of_alternating (O := O) (μ := A.sideMate) (ρ := A.sideFlip) (e := e) (e' := e')
    (c := fun z => (bif z.2 then 1 else 0) + S.nodeValue R A node d z.1)
    (fun z => by simp [ArcSystem.sideMate, A.faceMate_mate])
    (fun z => Prod.ext (A.flipItem_involutive z.1) rfl)
    (fun z hz => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.trans _ _ _ (.rel _ _ (.inl rfl))⟩)
    (fun z hz => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.trans _ _ _ (.rel _ _ (.inr rfl))⟩)
    (mem_filter.2 ⟨mem_univ _, EqvGen.refl _⟩) (mem_filter.2 ⟨mem_univ _, hside⟩)
    (fun heq => hne (Sum.inl.inj (congrArg Prod.fst heq)).symm)
    ((A.sideFlip_eq_self_iff e).2 ⟨_, rfl⟩) ((A.sideFlip_eq_self_iff e').2 ⟨_, rfl⟩)
    (fun z hz => ?_) fun z hz hze hze' => ?_
  · simp only [ArcSystem.sideMate, key, hA.nodeValue_faceMate h hred hd (hlink z hz)]
    ring
  · obtain ⟨q | v, b⟩ := z
    · rcases huniq (q, b) (mem_filter.1 hz).2 with hq | hq
      · exact absurd (by rw [hep, ← hq]) hze
      · exact absurd (by rw [hep', ← hq]) hze'
    · simp only [ArcSystem.sideFlip, ArcSystem.flipItem, Sum.elim_inr,
        hA.nodeValue_eventFlip h hred hd (hlink _ hz), add_assoc]

end IsDrawn

end Canon.Flyping.FrameCells
