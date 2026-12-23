import Canon.Lemmas.WFoam.RelSpan.SplitSum

/-!
# The unzip of a capped edge in closed form

The unzip of the capped edge that starts at the stem of a vertex continues the strands that
stop at the inner and at the outer leg of the vertex by the two copies of the edge and keeps
the other strands (`WFoamB.Diagram.discGlue`, `WFoamB.Diagram.discUnzipWith_eq`). On a valid
arrow diagram in which the edge can be unzipped, the unzip on formal combinations
(`WFoamB.ArrowOp.discTerms`) is the sum of these diagrams over the distributions of the marks
of the edge between its two copies (`WFoamB.ArrowSpace.opLin_discTerms_single`), and it
returns the other valid diagrams unchanged
(`WFoamB.ArrowSpace.opLin_discTerms_single_of_not`).
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-- The strands that the unzip of the capped edge at the vertex `v` keeps: those that neither
start at the stem of `v` nor stop at its inner or outer leg. -/
def discRest (v : ℕ) (L : List Strand) : List Strand :=
  L.filter fun t => decide (t.1 ≠ End.leg v 0 ∧ t.2.2 ≠ End.leg v 1 ∧ t.2.2 ≠ End.leg v 2)

/-- The unzip of the capped edge from the stem of the vertex `v` to the cap `c`, in closed
form: the strand `x1` into the inner leg is continued by the word `wi` up to the cap `c`, the
strand `x2` into the outer leg by the word `wo` up to a new cap, the other strands are kept,
and the vertex is removed. -/
def discGlue (v c : ℕ) (x1 x2 : Strand) (wi wo : List Mark) (d : Diagram σ) : Diagram σ :=
  ((mk d.ends d.vertices (d.caps + 1)
    ((x2.1, x2.2.1 ++ wo, End.cap d.caps) :: (x1.1, x1.2.1 ++ wi, End.cap c) ::
      discRest v d.strands) d.loops d.chords).mapEnds
        (End.map id (shiftDown [v]) id)).setVertices (d.vertices.eraseIdx v)

/-- Erasing an element of a list whose images under `f` are pairwise different keeps the
elements with another image. -/
theorem erase_eq_filter_of_nodup_map {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq β]
    (f : α → β) : ∀ {L : List α}, (L.map f).Nodup → ∀ {a : α}, a ∈ L →
      L.erase a = L.filter fun t => decide (f t ≠ f a)
  | [], _, _, ha => absurd ha List.not_mem_nil
  | b :: L, h, a, ha => by
    rw [List.map_cons, List.nodup_cons] at h
    by_cases e : b = a
    · subst e
      rw [List.erase_cons_head, List.filter_cons_of_neg (by simp)]
      refine (List.filter_eq_self.2 fun t ht => ?_).symm
      have : f t ≠ f b := fun e' => h.1 (e' ▸ List.mem_map_of_mem ht)
      simpa using this
    · have hfb : f b ≠ f a := fun e' =>
        h.1 (e' ▸ List.mem_map_of_mem ((List.mem_cons.1 ha).resolve_left (Ne.symm e)))
      rw [List.erase_cons_tail (by simpa using e), List.filter_cons_of_pos (by simpa using hfb),
        erase_eq_filter_of_nodup_map f h.2 ((List.mem_cons.1 ha).resolve_left (Ne.symm e))]

/-- Erasing a third element and then the first of two elements at the head of a list. -/
theorem erase_erase_head {α : Type} [BEq α] [LawfulBEq α] {a b x : α} (L : List α)
    (h1 : a ≠ x) (h2 : b ≠ x) : ((a :: b :: L).erase x).erase a = b :: L.erase x := by
  have e : (a :: b :: L).erase x = a :: b :: L.erase x := by
    rw [List.erase_cons_tail (by simpa using h1), List.erase_cons_tail (by simpa using h2)]
  rw [e, List.erase_cons_head]

/-- Erasing a third element and then the second of two elements at the head of a list. -/
theorem erase_erase_second {α : Type} [BEq α] [LawfulBEq α] {a b x : α} (L : List α)
    (h1 : a ≠ x) (h2 : b ≠ x) (h3 : a ≠ b) :
    ((a :: b :: L).erase x).erase b = a :: L.erase x := by
  have e : (a :: b :: L).erase x = a :: b :: L.erase x := by
    rw [List.erase_cons_tail (by simpa using h1), List.erase_cons_tail (by simpa using h2)]
  rw [e, List.erase_cons_tail (by simpa using h3), List.erase_cons_head]

/-- The strands that the unzip of a capped edge keeps, by successive erasures. -/
theorem erase_erase_erase_eq_discRest {d : Diagram σ} (hd : d.HasSkeleton) {v c : ℕ}
    {s x1 x2 : Strand} (hs : d.strandFrom (End.leg v 0) = some s) (hc : s.2.2 = End.cap c)
    (h1 : d.strandInto (End.leg v 1) = some x1) (h2 : d.strandInto (End.leg v 2) = some x2) :
    ((d.strands.erase s).erase x1).erase x2 = discRest v d.strands := by
  have hsm : s ∈ d.strands := List.mem_of_find?_eq_some hs
  have hx1m : x1 ∈ d.strands := List.mem_of_find?_eq_some h1
  have hx2m : x2 ∈ d.strands := List.mem_of_find?_eq_some h2
  have es : s.1 = End.leg v 0 := by simpa using List.find?_some hs
  have e1 : x1.2.2 = End.leg v 1 := by simpa using List.find?_some h1
  have e2 : x2.2.2 = End.leg v 2 := by simpa using List.find?_some h2
  have nS : (d.strands.map fun t : Strand => t.1).Nodup := hd.nodup_starts
  have nT : (d.strands.map fun t : Strand => t.2.2).Nodup := hd.nodup_stops
  have hx1s : x1.1 ≠ s.1 := fun e => by
    have := List.inj_on_of_nodup_map nS hx1m hsm e
    rw [this, hc] at e1
    exact leg_ne_cap _ _ _ e1.symm
  have hx2s : x2.1 ≠ s.1 := fun e => by
    have := List.inj_on_of_nodup_map nS hx2m hsm e
    rw [this, hc] at e2
    exact leg_ne_cap _ _ _ e2.symm
  have hx21 : x2.2.2 ≠ x1.2.2 := by
    rw [e1, e2]
    exact fun e => absurd (leg_inj.1 e).2 (by decide)
  have E1 : d.strands.erase s = d.strands.filter fun t => decide (t.1 ≠ s.1) :=
    erase_eq_filter_of_nodup_map (fun t : Strand => t.1) nS hsm
  have m1 : x1 ∈ d.strands.filter fun t => decide (t.1 ≠ s.1) :=
    List.mem_filter.2 ⟨hx1m, by simpa using hx1s⟩
  have n1 : ((d.strands.filter fun t => decide (t.1 ≠ s.1)).map fun t : Strand => t.2.2).Nodup :=
    nT.sublist (List.filter_sublist.map _)
  have E2 : (d.strands.filter fun t => decide (t.1 ≠ s.1)).erase x1 =
      (d.strands.filter fun t => decide (t.1 ≠ s.1)).filter fun t => decide (t.2.2 ≠ x1.2.2) :=
    erase_eq_filter_of_nodup_map (fun t : Strand => t.2.2) n1 m1
  have m2 : x2 ∈ (d.strands.filter fun t => decide (t.1 ≠ s.1)).filter
      fun t => decide (t.2.2 ≠ x1.2.2) :=
    List.mem_filter.2 ⟨List.mem_filter.2 ⟨hx2m, by simpa using hx2s⟩, by simpa using hx21⟩
  have n2 : (((d.strands.filter fun t => decide (t.1 ≠ s.1)).filter
      fun t => decide (t.2.2 ≠ x1.2.2)).map fun t : Strand => t.2.2).Nodup :=
    n1.sublist (List.filter_sublist.map _)
  rw [E1, E2, erase_eq_filter_of_nodup_map (fun t : Strand => t.2.2) n2 m2, List.filter_filter,
    List.filter_filter, es, e1, e2]
  unfold discRest
  refine List.filter_congr fun t _ => ?_
  rw [Bool.decide_and, Bool.decide_and, Bool.and_comm (decide (t.2.2 ≠ End.leg v 2)),
    Bool.and_comm (decide (t.2.2 ≠ End.leg v 1) && decide (t.2.2 ≠ End.leg v 2)),
    Bool.and_comm (decide (t.2.2 ≠ End.leg v 1))]

/-- The unzip of a capped edge in closed form: in a diagram with its skeleton in which the
capped edge starts at the stem of the vertex `v` and strands stop at its inner and outer leg,
the unzip continues these two strands by the two copies and keeps the other strands. -/
theorem discUnzipWith_eq {d : Diagram σ} (hd : d.HasSkeleton) {v c : ℕ} {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c)) {x1 x2 : Strand}
    (h1 : d.strandInto (End.leg v 1) = some x1) (h2 : d.strandInto (End.leg v 2) = some x2)
    (wi wo : List Mark) : discUnzipWith v c wi wo d = discGlue v c x1 x2 wi wo d := by
  have hsm : (End.leg v 0, w, End.cap c) ∈ d.strands := List.mem_of_find?_eq_some hs
  have hx1m : x1 ∈ d.strands := List.mem_of_find?_eq_some h1
  have hx2m : x2 ∈ d.strands := List.mem_of_find?_eq_some h2
  have e1 : x1.2.2 = End.leg v 1 := by simpa using List.find?_some h1
  have e2 : x2.2.2 = End.leg v 2 := by simpa using List.find?_some h2
  have hne := fun {s s' : Strand} (a : s ∈ d.strands) (b : s' ∈ d.strands) =>
    eq_of_nodup_endsOf hd.nodup_strandEnds a b
  have hx1s : x1 ≠ (End.leg v 0, w, End.cap c) := fun e => by
    rw [e] at e1
    exact leg_ne_cap _ _ _ e1.symm
  have hx2s : x2 ≠ (End.leg v 0, w, End.cap c) := fun e => by
    rw [e] at e2
    exact leg_ne_cap _ _ _ e2.symm
  have hx12 : x1 ≠ x2 := fun e => by
    rw [e, e2] at e1
    exact absurd (leg_inj.1 e1).2 (by decide)
  have hx1leg : x1.1 ≠ End.leg v 2 := fun e => (hne hx1m hx2m).1 (e.trans e2.symm)
  -- the first joining
  have i1 : (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
      d.loops d.chords).strandInto (End.leg v 1) = some x1 := by
    unfold strandInto
    rw [strands_mk, List.find?_cons_of_neg (by simpa using (leg_ne_cap v 1 c).symm),
      List.find?_cons_of_neg (by simpa using (leg_ne_cap v 1 d.caps).symm)]
    exact find?_erase_of_ne _ d.strands x1 _ h1 hx1s.symm
  have f1 : (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
      d.loops d.chords).strandFrom (End.leg v 1) = some (End.leg v 1, wi, End.cap c) := by
    unfold strandFrom
    rw [strands_mk, List.find?_cons_of_pos (by simp)]
  have n1 : x1 ≠ (End.leg v 1, wi, End.cap c) := fun e => by
    rw [e] at e1
    exact leg_ne_cap _ _ _ e1.symm
  have n1' : x1 ≠ (End.leg v 2, wo, End.cap d.caps) := fun e => by
    rw [e] at e1
    exact leg_ne_cap _ _ _ e1.symm
  have F1 : fuse (End.leg v 1) (mk d.ends d.vertices (d.caps + 1)
      ((End.leg v 1, wi, End.cap c) :: (End.leg v 2, wo, End.cap d.caps) ::
        d.strands.erase (End.leg v 0, w, End.cap c)) d.loops d.chords) =
      (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
        (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
        d.loops d.chords).setStrands ((x1.1, x1.2.1 ++ wi, End.cap c) ::
          (End.leg v 2, wo, End.cap d.caps) ::
            (d.strands.erase (End.leg v 0, w, End.cap c)).erase x1) := by
    rw [fuse_of_ne i1 f1 n1, strands_mk, erase_erase_head _ n1.symm n1'.symm]
  -- the second joining
  have i2 : ((mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
      d.loops d.chords).setStrands ((x1.1, x1.2.1 ++ wi, End.cap c) ::
        (End.leg v 2, wo, End.cap d.caps) ::
          (d.strands.erase (End.leg v 0, w, End.cap c)).erase x1)).strandInto (End.leg v 2) =
      some x2 := by
    unfold strandInto
    simp only [setStrands, strands_mk]
    rw [List.find?_cons_of_neg (by simpa using (leg_ne_cap v 2 c).symm),
      List.find?_cons_of_neg (by simpa using (leg_ne_cap v 2 d.caps).symm)]
    exact find?_erase_of_ne _ _ x2 _ (find?_erase_of_ne _ d.strands x2 _ h2 hx2s.symm) hx12
  have f2 : ((mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
      d.loops d.chords).setStrands ((x1.1, x1.2.1 ++ wi, End.cap c) ::
        (End.leg v 2, wo, End.cap d.caps) ::
          (d.strands.erase (End.leg v 0, w, End.cap c)).erase x1)).strandFrom (End.leg v 2) =
      some (End.leg v 2, wo, End.cap d.caps) := by
    unfold strandFrom
    simp only [setStrands, strands_mk]
    rw [List.find?_cons_of_neg (by simpa using hx1leg), List.find?_cons_of_pos (by simp)]
  have n2 : x2 ≠ (End.leg v 2, wo, End.cap d.caps) := fun e => by
    rw [e] at e2
    exact leg_ne_cap _ _ _ e2.symm
  have n2' : x2 ≠ (x1.1, x1.2.1 ++ wi, End.cap c) := fun e => by
    rw [e] at e2
    exact leg_ne_cap _ _ _ e2.symm
  have n3 : ((End.leg v 2, wo, End.cap d.caps) : Strand) ≠ (x1.1, x1.2.1 ++ wi, End.cap c) :=
    fun e => hx1leg (Prod.mk.inj e).1.symm
  unfold discUnzipWith discGlue
  rw [hs]
  simp only []
  rw [F1, fuse_of_ne i2 f2 n2]
  simp only [setStrands, strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk]
  rw [erase_erase_second _ n2'.symm n2.symm n3.symm,
    erase_erase_erase_eq_discRest hd hs rfl h1 h2]

/-- The strands that the unzip of a capped edge keeps, after a change of the strands that
keeps their ends. -/
theorem discRest_map (v : ℕ) {g : Strand → Strand}
    (hg : ∀ t, (g t).1 = t.1 ∧ (g t).2.2 = t.2.2) (L : List Strand) :
    discRest v (L.map g) = (discRest v L).map g := by
  unfold discRest
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun t _ => ?_
  simp only [Function.comp_apply, (hg t).1, (hg t).2]

/-- The unzip of a capped edge in closed form depends on the diagram only through its tangle
ends, vertices, caps, closed components, chords and kept strands, and on the two continued
strands only through their starts and the words of the new edges. -/
theorem discGlue_congr {d d' : Diagram σ} {v c : ℕ} {x1 x2 x1' x2' : Strand}
    {a b a' b' : List Mark} (he : d'.ends = d.ends) (hv : d'.vertices = d.vertices)
    (hc : d'.caps = d.caps) (hl : d'.loops = d.loops) (hch : d'.chords = d.chords)
    (hr : discRest v d'.strands = discRest v d.strands) (h1 : x1'.1 = x1.1)
    (h1w : x1'.2.1 ++ a' = x1.2.1 ++ a) (h2 : x2'.1 = x2.1)
    (h2w : x2'.2.1 ++ b' = x2.2.1 ++ b) :
    discGlue v c x1' x2' a' b' d' = discGlue v c x1 x2 a b d := by
  unfold discGlue
  rw [he, hv, hc, hl, hch, hr, h1, h1w, h2, h2w]

/-- In a valid diagram an arrow end that lies on a strand lies on no other strand and on no
closed component. -/
theorem Valid.not_mem_of_mem_strand {d : Diagram σ} (hd : d.Valid) {s : Strand}
    (hs : s ∈ d.strands) {x : Mark} (hx : x ≠ Mark.wen) (h : x ∈ s.2.1) :
    (∀ t ∈ d.strands.erase s, x ∉ t.2.1) ∧ ∀ l ∈ d.loops, x ∉ l := by
  have hnd : (d.marks.filter fun x => x ≠ Mark.wen).Nodup :=
    hd.2.nodup_iff.2 (nodup_flatMap_passages List.nodup_range)
  unfold marks words at hnd
  rw [List.filter_flatten] at hnd
  have hp := (List.nodup_flatten.1 hnd).2
  have hperm : (d.strands.map (fun s => s.2.1) ++ d.loops).Perm
      (s.2.1 :: ((d.strands.erase s).map (fun s => s.2.1) ++ d.loops)) :=
    ((List.perm_cons_erase hs).map _).append_right _
  have hp' := ((hperm.map (List.filter fun x => decide (x ≠ Mark.wen))).pairwise_iff
    (fun hab => hab.symm)).1 hp
  rw [List.map_cons, List.pairwise_cons] at hp'
  have key : ∀ u ∈ (d.strands.erase s).map (fun s => s.2.1) ++ d.loops, x ∉ u :=
    fun u hu hxu => hp'.1 _ (List.mem_map_of_mem hu) (List.mem_filter.2 ⟨h, decide_eq_true hx⟩)
      (List.mem_filter.2 ⟨hxu, decide_eq_true hx⟩)
  exact ⟨fun t ht => key _ (List.mem_append_left _ (List.mem_map_of_mem ht)),
    fun l hl => key _ (List.mem_append_right _ hl)⟩

/-- In a valid diagram an arrow end on the strand that starts at an end lies on no strand that
starts elsewhere and on no closed component. -/
theorem Valid.not_mem_of_mem_strandFrom {d : Diagram σ} (hd : d.Valid) {ε : End} {s : Strand}
    (hs : d.strandFrom ε = some s) {x : Mark} (hx : x ≠ Mark.wen) (h : x ∈ s.2.1) :
    (∀ t ∈ d.strands, t.1 ≠ ε → x ∉ t.2.1) ∧ ∀ l ∈ d.loops, x ∉ l := by
  have hsm : s ∈ d.strands := List.mem_of_find?_eq_some hs
  have es : s.1 = ε := by simpa using List.find?_some hs
  obtain ⟨k1, k2⟩ := hd.not_mem_of_mem_strand hsm hx h
  exact ⟨fun t ht hne => k1 t ((List.mem_erase_of_ne fun e : t = s => hne (e ▸ es)).2 ht), k2⟩

/-- A capped edge that can be unzipped starts at the stem of its vertex, and strands stop at
the inner and at the outer leg of the vertex. -/
theorem exists_of_discUnzippable {d : Diagram σ} {v c : ℕ} (h : DiscUnzippable v c d) :
    ∃ (w : List Mark) (x1 x2 : Strand),
      d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c) ∧
      d.strandInto (End.leg v 1) = some x1 ∧ d.strandInto (End.leg v 2) = some x2 := by
  obtain ⟨h1, h2, w, hw⟩ := h
  unfold isOut at h1 h2
  obtain ⟨x1, e1⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨x2, e2⟩ := Option.isSome_iff_exists.1 h2
  exact ⟨w, x1, x2, hw, e1, e2⟩

end Diagram

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- The unzip of a capped edge returns unchanged a valid diagram in which the edge cannot be
unzipped. -/
theorem opLin_discTerms_single_of_not {d : Diagram Unit} (hd : d.Valid) {v c : ℕ}
    (h : ¬DiscUnzippable v c d) :
    opLin K (ArrowOp.discTerms v c) (Finsupp.single d 1) = Finsupp.single d 1 := by
  have hT : ArrowOp.discTerms v c d = [(1, d)] := by
    unfold ArrowOp.discTerms
    cases hs : d.strandFrom (End.leg v 0) with
    | none => rfl
    | some s => exact if_neg fun hh => h hh.2
  rw [opLin_single, one_smul, hT]
  unfold guard
  rw [if_pos hd, if_pos (by simpa using hd)]
  simp [ArrowRel.formalSum]

/-- The terms of the unzip of a capped edge of a valid diagram are valid. -/
theorem valid_discUnzipWith {d : Diagram Unit} (hd : d.Valid) {v c : ℕ}
    (hD : DiscUnzippable v c d) {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c))
    {p : List Mark × List Mark} (hp : p ∈ ArrowOp.splitWord w) :
    (discUnzipWith v c p.1 p.2 d).Valid := by
  refine ArrowOp.valid_of_mem_unzipFrom hd v (t := (1, discUnzipWith v c p.1 p.2 d)) ?_
  rw [ArrowOp.unzipFrom_of_cap hs, if_pos hD]
  exact List.mem_map.2 ⟨p, hp, rfl⟩

/-- The unzip of a capped edge of a valid diagram in which the edge can be unzipped: the sum
of the unzipped diagrams over the distributions of the marks of the edge between its two
copies. -/
theorem opLin_discTerms_single {d : Diagram Unit} (hd : d.Valid) {v c : ℕ}
    (hD : DiscUnzippable v c d) {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c)) :
    opLin K (ArrowOp.discTerms v c) (Finsupp.single d 1) =
      ArrowOp.splitSum (fun a b => Finsupp.single (discUnzipWith v c a b d) (1 : K)) w := by
  have hT : ArrowOp.discTerms v c d =
      (ArrowOp.splitWord w).map fun p => (1, discUnzipWith v c p.1 p.2 d) := by
    unfold ArrowOp.discTerms
    rw [hs]
    exact if_pos ⟨rfl, hD⟩
  have hV : ∀ t ∈ (ArrowOp.splitWord w).map fun p => ((1 : ℤ), discUnzipWith v c p.1 p.2 d),
      t.2.Valid := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    exact valid_discUnzipWith hd hD hs hp
  rw [opLin_single, one_smul, hT]
  unfold guard
  rw [if_pos hd, if_pos hV]
  unfold ArrowRel.formalSum ArrowOp.splitSum
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  simp

end ArrowSpace

end WFoamB
