import Canon.Lemmas.WFoam.SKTG.Opened
import Canon.Lemmas.WFoam.FuseComm
import Canon.Lemmas.WFoam.SkeletonLoops

/-!
# Joining edges in a diagram with the closed components cut open

Joining edges at an end commutes with cutting the closed components open, unless it closes an
edge up: then the new component is the edge that started at this end, cut there. So joining at
several ends is, in the diagram with the components cut open, first cutting some edges open at
their starts and then joining, and which edges are cut depends only on the ends of the edges.

## Main definitions

* `WFoamB.Diagram.openStart`: the edge that starts at an end cut open there.
* `WFoamB.Diagram.closings`: the ends at which a closed component appears.

## Main results

* `WFoamB.Diagram.same_openLoops_foldr_fuse`: cutting open after joining at several ends.
-/

namespace WFoamB

namespace Diagram

variable {σ : Type}

/-- Joining at an end at which no edge closes up makes no closed component. -/
theorem loops_fuse_of_not_mem {ε : End} {d : Diagram σ} (hc : (ε, ε) ∉ d.arcs) :
    (fuse ε d).loops = d.loops := by
  cases hx : d.strandInto ε with
  | none => rw [fuse_of_strandInto_eq_none hx]
  | some x =>
    cases hy : d.strandFrom ε with
    | none => rw [fuse_of_strandFrom_eq_none hy]
    | some y =>
      have hxe : x.2.2 = ε := by simpa using List.find?_some hx
      have hye : y.1 = ε := by simpa using List.find?_some hy
      rw [Diagram.fuse_of_ne hx hy fun h => hc (List.mem_map.2
        ⟨y, List.mem_of_find?_eq_some hy, by rw [hye, ← h, hxe]⟩)]
      rfl

/-- The edge that starts at the end `δ` cut open there, at two new tangle ends numbered last. -/
def openStart (δ : End) (d : Diagram σ) : Diagram σ :=
  match d.strandFrom δ with
  | none => d.setEnds (d.ends + 2)
  | some s => mk (d.ends + 2) d.vertices d.caps
      ((s.1, [], End.tangle d.ends) :: (End.tangle (d.ends + 1), s.2.1, s.2.2) :: d.strands.erase s)
      d.loops d.chords

/-- The ends of the edges are no tangle ends numbered after those of the diagram. -/
def Fresh (d : Diagram σ) : Prop :=
  ∀ k, d.ends ≤ k → End.tangle k ∉ d.starts ∧ End.tangle k ∉ d.stops

/-- The ends of a list at which a closed component appears when edges are joined there, in the
order of the joinings. -/
def closings : List End → List (End × End) → List End
  | [], _ => []
  | ε :: εs, l =>
    if (ε, ε) ∈ εs.foldr fuseArcs l then ε :: closings εs l else closings εs l

/-- The ends at which closed components appear do not depend on the order of the edges. -/
theorem closings_perm (εs : List End) {d : Diagram σ} (hs : d.starts.Nodup) (ht : d.stops.Nodup)
    {l' : List (End × End)} (h : d.arcs.Perm l') : closings εs d.arcs = closings εs l' := by
  induction εs with
  | nil => rfl
  | cons ε εs ih =>
    unfold closings
    rw [ih]
    exact if_congr (foldr_fuseArcs_perm εs hs ht h).mem_iff rfl rfl

variable {d d' : Diagram σ} {δ ε : End}

/-- Where no edge starts only the number of ends changes. -/
theorem openStart_of_not_mem (h : δ ∉ d.starts) : openStart δ d = d.setEnds (d.ends + 2) := by
  unfold openStart
  rw [Option.not_isSome_iff_eq_none.1 fun h' => h (strandFrom_isSome_iff.1 h')]

/-- Cutting open an edge that is in front of the others, up to their order. -/
theorem same_openStart_of_perm (hs : d.starts.Nodup) {w : List Mark} {b : End} {R : List Strand}
    (hp : d.strands.Perm ((δ, w, b) :: R)) :
    Same (openStart δ d) (mk (d.ends + 2) d.vertices d.caps
      ((δ, [], End.tangle d.ends) :: (End.tangle (d.ends + 1), w, b) :: R) d.loops d.chords) := by
  have hm : (δ, w, b) ∈ d.strands := hp.symm.subset List.mem_cons_self
  unfold openStart
  rw [strandFrom_eq_some_of_mem hs hm]
  refine ⟨rfl, rfl, rfl, rfl, ((List.Perm.cons _ ?_).cons _).symm, List.Perm.refl _⟩
  have h := hp.erase (δ, w, b)
  rwa [List.erase_cons_head] at h

/-- The starts and the stops after an edge is cut open at its start. -/
theorem starts_openStart_perm (hδ : δ ∈ d.starts) :
    (openStart δ d).starts.Perm (End.tangle (d.ends + 1) :: d.starts) ∧
      (openStart δ d).stops.Perm (End.tangle d.ends :: d.stops) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (strandFrom_isSome_iff.2 hδ)
  have h := List.perm_cons_erase (List.mem_of_find?_eq_some hs)
  unfold openStart
  rw [hs]
  simp only [starts, stops, strands_mk, List.map_cons]
  exact ⟨(List.Perm.swap ..).trans ((h.map fun t : Strand => t.1).symm.cons _),
    (h.map fun t : Strand => t.2.2).symm.cons _⟩

/-- The number of ends after an edge is cut open at its start. -/
theorem ends_openStart (δ : End) (d : Diagram σ) : (openStart δ d).ends = d.ends + 2 := by
  unfold openStart
  cases d.strandFrom δ <;> rfl

/-- Cutting open at a start keeps what is needed to cut open and to join. -/
theorem Fresh.openStart (hf : Fresh d) (hs : d.starts.Nodup) (ht : d.stops.Nodup) (δ : End) :
    Fresh (openStart δ d) ∧ (openStart δ d).starts.Nodup ∧ (openStart δ d).stops.Nodup := by
  by_cases hδ : δ ∈ d.starts
  · obtain ⟨h1, h2⟩ := starts_openStart_perm hδ
    refine ⟨fun k hk => ?_, h1.nodup_iff.2 (List.nodup_cons.2 ⟨(hf _ (Nat.le_succ _)).1, hs⟩),
      h2.nodup_iff.2 (List.nodup_cons.2 ⟨(hf _ le_rfl).2, ht⟩)⟩
    rw [ends_openStart] at hk
    rw [h1.mem_iff, h2.mem_iff, List.mem_cons, List.mem_cons]
    exact ⟨fun h => h.elim (fun e => by have := ChordRel.tangle_inj.1 e; omega)
        (hf k (by omega)).1,
      fun h => h.elim (fun e => by have := ChordRel.tangle_inj.1 e; omega) (hf k (by omega)).2⟩
  · rw [openStart_of_not_mem hδ]
    exact ⟨fun k hk => hf k (le_trans (Nat.le_add_right _ 2) hk), hs, ht⟩

/-- Cutting several edges open at their starts keeps what is needed to cut open and to join. -/
theorem Fresh.foldr_openStart (hf : Fresh d) (hs : d.starts.Nodup) (ht : d.stops.Nodup)
    (C : List End) :
    Fresh (C.foldr Diagram.openStart d) ∧ (C.foldr Diagram.openStart d).starts.Nodup ∧
      (C.foldr Diagram.openStart d).stops.Nodup := by
  induction C with
  | nil => exact ⟨hf, hs, ht⟩
  | cons δ C ih => exact ih.1.openStart ih.2.1 ih.2.2 δ

/-- Joining keeps the ends fresh. -/
theorem Fresh.fuse (hf : Fresh d) (hs : d.starts.Nodup) (ht : d.stops.Nodup) (ε : End) :
    Fresh (fuse ε d) := fun k hk => by
  rw [ends_fuse] at hk
  by_cases h1 : ε ∈ d.stops
  · by_cases h2 : ε ∈ d.starts
    · exact ⟨fun h => (hf k hk).1 ((mem_fuse hs ht h1 h2 _).1.1 h).1,
        fun h => (hf k hk).2 ((mem_fuse hs ht h1 h2 _).2.1 h).1⟩
    · rw [fuse_of_not_mem (Or.inr h2)]
      exact hf k hk
  · rw [fuse_of_not_mem (Or.inl h1)]
    exact hf k hk

/-- Cutting open at a start respects the equality of diagrams on a skeleton. -/
theorem Same.openStart (h : Same d d') (hs : d.starts.Nodup) (δ : End) :
    Same (openStart δ d) (openStart δ d') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hF : d'.strandFrom δ = d.strandFrom δ :=
    (find?_eq_of_perm h5.symm fun a ha b hb pa pb =>
      List.inj_on_of_nodup_map hs ha hb
        ((of_decide_eq_true pa : a.1 = δ).trans (of_decide_eq_true pb : b.1 = δ).symm)).symm
  unfold Diagram.openStart
  rw [hF]
  cases d.strandFrom δ with
  | none => exact ⟨congrArg (· + 2) h1, h2, h3, h4, h5, h6⟩
  | some s =>
    rw [h1]
    exact ⟨rfl, h2, h3, h4, ((h5.erase s).cons _).cons _, h6⟩

/-- Joining does not look at the number of ends. -/
theorem fuse_setEnds (ε : End) (n : ℕ) (d : Diagram σ) :
    fuse ε (d.setEnds n) = (fuse ε d).setEnds n := by
  have h1 : (d.setEnds n).strandInto ε = d.strandInto ε := rfl
  have h2 : (d.setEnds n).strandFrom ε = d.strandFrom ε := rfl
  unfold Diagram.fuse
  rw [h1, h2]
  cases d.strandInto ε with
  | none => rfl
  | some x =>
    cases d.strandFrom ε with
    | none => rfl
    | some y => by_cases h : x = y <;> simp only [h, if_true, if_false] <;> rfl

/-- Cutting an edge open at its start commutes with joining at another end. -/
theorem same_fuse_openStart (hf : Fresh d) (hs : d.starts.Nodup) (ht : d.stops.Nodup)
    (hne : ε ≠ δ) (hε : ∀ k, ε ≠ End.tangle k) :
    Same (fuse ε (openStart δ d)) (openStart δ (fuse ε d)) := by
  have hrefl : ∀ X : Diagram σ, Same X X := fun X =>
    ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, List.Perm.refl _⟩
  by_cases hε2 : ε ∈ d.stops ∧ ε ∈ d.starts
  swap
  · rw [not_and_or] at hε2
    rw [fuse_of_not_mem hε2]
    by_cases hδ : δ ∈ d.starts
    · obtain ⟨h1, h2⟩ := starts_openStart_perm hδ
      rw [fuse_of_not_mem]
      · exact hrefl _
      · rw [h1.mem_iff, h2.mem_iff, List.mem_cons, List.mem_cons]
        exact hε2.imp (fun h e => e.elim (hε _) h) fun h e => e.elim (hε _) h
    · rw [openStart_of_not_mem hδ, fuse_setEnds, fuse_of_not_mem hε2]
      exact hrefl _
  by_cases hδ : δ ∈ d.starts
  swap
  · rw [openStart_of_not_mem hδ, fuse_setEnds, openStart_of_not_mem fun h =>
      hδ ((mem_fuse hs ht hε2.1 hε2.2 δ).1.1 h).1, ends_fuse]
    exact hrefl _
  obtain ⟨x, hx, hxε⟩ := List.mem_map.1 hε2.1
  obtain ⟨z, hz, hzε⟩ := List.mem_map.1 hε2.2
  obtain ⟨y, hy, hyδ⟩ := List.mem_map.1 hδ
  obtain ⟨hfo, hso, hto⟩ := hf.openStart hs ht δ
  have hno := nodup_fuse (ε := ε) hs ht
  have hzy : z ≠ y := fun e => hne (by rw [← hzε, e, hyδ])
  obtain ⟨xa, xw, xb⟩ := x
  obtain ⟨za, zw, zb⟩ := z
  obtain ⟨ya, yw, yb⟩ := y
  simp only at hxε hzε hyδ
  subst xb za ya
  obtain ⟨R₀, p₀⟩ := exists_perm_cons hx
  have mem₀ : ∀ {s}, s ∈ d.strands → s ≠ (xa, xw, ε) → s ∈ R₀ := fun hs' h =>
    (List.mem_cons.1 (p₀.subset hs')).resolve_left h
  -- the two sides computed up to the order of the edges
  have hl : ∀ {w b R X}, d.strands.Perm ((δ, w, b) :: R) →
      (∀ D₁ : Diagram σ, D₁ = mk (d.ends + 2) d.vertices d.caps
          ((δ, [], End.tangle d.ends) :: (End.tangle (d.ends + 1), w, b) :: R) d.loops d.chords →
        D₁.starts.Nodup → D₁.stops.Nodup → Same (fuse ε D₁) X) →
      Same (fuse ε (openStart δ d)) X := fun {w b R X} hp h => by
    have hS := same_openStart_of_perm hs hp
    exact (hS.fuse hso hto ε).trans (h _ rfl ((hS.2.2.2.2.1.map _).nodup_iff.2 hso)
      ((hS.2.2.2.2.1.map _).nodup_iff.2 hto))
  have hr : ∀ {D₂ : Diagram σ} {w b R}, Same (fuse ε d) D₂ →
      D₂.strands.Perm ((δ, w, b) :: R) →
      Same (openStart δ (fuse ε d)) (mk (D₂.ends + 2) D₂.vertices D₂.caps
        ((δ, [], End.tangle D₂.ends) :: (End.tangle (D₂.ends + 1), w, b) :: R) D₂.loops
        D₂.chords) := fun {D₂ w b R} hD hp =>
    (hD.openStart hno.1 δ).trans
      (same_openStart_of_perm ((hD.2.2.2.2.1.map _).nodup_iff.2 hno.1) hp)
  by_cases hxz : (xa, xw, ε) = (ε, zw, zb)
  · simp only [Prod.mk.injEq] at hxz
    obtain ⟨ha, hw, hb⟩ := hxz
    subst xa zw zb
    obtain ⟨R, p₁⟩ := exists_perm_cons (mem₀ hy hzy.symm)
    have p : d.strands.Perm ((ε, xw, ε) :: (δ, yw, yb) :: R) := p₀.trans (p₁.cons _)
    refine Same.trans ?_ (Same.symm (hr (same_fuse_self hs ht p rfl rfl) (List.Perm.refl _)))
    refine hl (p.trans (List.Perm.swap ..)) fun D₁ hD₁ s t => ?_
    subst hD₁
    exact same_fuse_self s t (R := (δ, [], End.tangle d.ends) ::
      (End.tangle (d.ends + 1), yw, yb) :: R) ((List.Perm.swap ..).cons _ |>.trans
        (List.Perm.swap ..)) rfl rfl
  by_cases hxy : (δ, yw, yb) = (xa, xw, ε)
  · simp only [Prod.mk.injEq] at hxy
    obtain ⟨ha, hw, hb⟩ := hxy
    subst xa xw yb
    obtain ⟨R, p₁⟩ := exists_perm_cons (mem₀ hz hzy)
    have p : d.strands.Perm ((δ, yw, ε) :: (ε, zw, zb) :: R) := p₀.trans (p₁.cons _)
    refine Same.trans ?_ (Same.symm
      (hr (same_fuse_of_perm hs ht p rfl rfl) (List.Perm.refl _)))
    refine hl p fun D₁ hD₁ s t => ?_
    subst hD₁
    refine (same_fuse_of_perm s t (R := [(δ, [], End.tangle d.ends)] ++ R)
      ((List.Perm.swap ..).trans ((List.Perm.swap ..).cons _)) rfl rfl).trans ?_
    exact ⟨rfl, rfl, rfl, rfl, List.Perm.swap .., List.Perm.refl _⟩
  obtain ⟨R₁, p₁⟩ := exists_perm_cons (mem₀ hz (Ne.symm hxz))
  obtain ⟨R, p₂⟩ := exists_perm_cons ((List.mem_cons.1
    (p₁.subset (mem₀ hy hxy))).resolve_left hzy.symm)
  have p : d.strands.Perm ((xa, xw, ε) :: (ε, zw, zb) :: (δ, yw, yb) :: R) :=
    p₀.trans (((p₁.trans (p₂.cons _))).cons _)
  refine Same.trans ?_ (Same.symm (hr (same_fuse_of_perm hs ht p rfl rfl)
    (List.Perm.swap ..)))
  refine hl (R := (xa, xw, ε) :: (ε, zw, zb) :: R)
    (p.trans (((List.Perm.swap ..).cons _).trans (List.Perm.swap ..))) fun D₁ hD₁ s t => ?_
  subst hD₁
  refine (same_fuse_of_perm s t (x := (xa, xw, ε)) (y := (ε, zw, zb))
    (R := (δ, [], End.tangle d.ends) :: (End.tangle (d.ends + 1), yw, yb) :: R) ?_ rfl rfl).trans
    ⟨rfl, rfl, rfl, rfl, ((List.Perm.swap ..).cons _).trans (List.Perm.swap ..),
      List.Perm.refl _⟩
  simp [List.perm_iff_count, List.count_cons]
  intros; omega

/-- Cutting an edge open at its start commutes with joining at several other ends. -/
theorem same_foldr_fuse_openStart (hf : Fresh d) (hs : d.starts.Nodup) (ht : d.stops.Nodup)
    {εs : List End} (hne : δ ∉ εs) (hεs : ∀ e ∈ εs, ∀ k, e ≠ End.tangle k) :
    Fresh (εs.foldr fuse d) ∧
      Same (εs.foldr fuse (openStart δ d)) (openStart δ (εs.foldr fuse d)) := by
  induction εs with
  | nil => exact ⟨hf, rfl, rfl, rfl, rfl, List.Perm.refl _, List.Perm.refl _⟩
  | cons e εs ih =>
    rw [List.mem_cons, not_or] at hne
    obtain ⟨hF, hS⟩ := ih hne.2 fun a ha => hεs a (List.mem_cons_of_mem _ ha)
    have hn := nodup_foldr_fuse εs hs ht
    obtain ⟨-, hso, hto⟩ := hf.openStart hs ht δ
    have hno := nodup_foldr_fuse εs hso hto
    exact ⟨hF.fuse hn.1 hn.2 e, (hS.fuse hno.1 hno.2 e).trans
      (same_fuse_openStart hF hn.1 hn.2 (Ne.symm hne.1) (hεs e List.mem_cons_self))⟩

/-- Where no edge closes up, joining commutes with cutting the closed components open. -/
theorem openLoops_fuse
    (hε : ∀ k, ε ≠ End.tangle k) (hc : (ε, ε) ∉ d.arcs) :
    openLoops (fuse ε d) = fuse ε (openLoops d) := by
  have hnew : ∀ p ∈ d.loops.reverse.zipIdx.map (fun a =>
      ((End.tangle (d.ends + 2 * a.2 + 1), a.1, End.tangle (d.ends + 2 * a.2)) : Strand)),
      p.1 ≠ ε ∧ p.2.2 ≠ ε := fun p hp => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨Ne.symm (hε _), Ne.symm (hε _)⟩
  have hI : (openLoops d).strandInto ε = d.strandInto ε := by
    unfold strandInto
    simp only [openLoops, strands_mk, List.find?_append]
    rw [List.find?_eq_none.2 fun p hp e => (hnew p hp).2 (of_decide_eq_true e), Option.or_none]
  have hF : (openLoops d).strandFrom ε = d.strandFrom ε := by
    unfold strandFrom
    simp only [openLoops, strands_mk, List.find?_append]
    rw [List.find?_eq_none.2 fun p hp e => (hnew p hp).1 (of_decide_eq_true e), Option.or_none]
  cases hx : d.strandInto ε with
  | none =>
    rw [fuse_of_strandInto_eq_none hx, fuse_of_strandInto_eq_none (hI.trans hx)]
  | some x =>
    cases hy : d.strandFrom ε with
    | none =>
      rw [fuse_of_strandFrom_eq_none hy, fuse_of_strandFrom_eq_none (hF.trans hy)]
    | some y =>
      have hxm : x ∈ d.strands := List.mem_of_find?_eq_some hx
      have hxe : x.2.2 = ε := by simpa using List.find?_some hx
      have hym : y ∈ d.strands := List.mem_of_find?_eq_some hy
      have hye : y.1 = ε := by simpa using List.find?_some hy
      have hxy : x ≠ y := fun e => hc (List.mem_map.2 ⟨y, hym, by rw [hye, ← e, hxe]⟩)
      rw [fuse_of_ne hx hy hxy, fuse_of_ne (hI.trans hx) (hF.trans hy) hxy]
      have hye' : y ∈ d.strands.erase x := (List.mem_erase_of_ne hxy.symm).2 hym
      simp only [openLoops, setStrands, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk,
        chords_mk, List.cons_append]
      rw [List.erase_append_left _ hxm, List.erase_append_left _ hye']

/-- **Where an edge closes up**, joining and then cutting open is cutting the edge open at this
end and joining. -/
theorem same_openLoops_fuse (hf : Fresh (openLoops d)) (hso : (openLoops d).starts.Nodup)
    (hto : (openLoops d).stops.Nodup) (hs : d.starts.Nodup) (ht : d.stops.Nodup)
    (hc : (ε, ε) ∈ d.arcs) :
    Same (openLoops (fuse ε d)) (fuse ε (openStart ε (openLoops d))) := by
  obtain ⟨⟨a, w, b⟩, hxm, hxe⟩ := List.mem_map.1 hc
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨hae, hbe⟩ := hxe
  subst a b
  obtain ⟨R, hp⟩ := exists_perm_cons hxm
  have hS := same_openStart_of_perm (δ := ε) hso (w := w) (b := ε)
    (R := R ++ d.loops.reverse.zipIdx.map fun p =>
      ((End.tangle (d.ends + 2 * p.2 + 1), p.1, End.tangle (d.ends + 2 * p.2)) : Strand))
    (by simpa [openLoops] using hp.append_right _)
  obtain ⟨-, hso', hto'⟩ := hf.openStart hso hto ε
  refine Same.trans ?_ ((hS.fuse hso' hto' ε).trans (same_fuse_of_perm
    ((hS.2.2.2.2.1.map _).nodup_iff.2 hso') ((hS.2.2.2.2.1.map _).nodup_iff.2 hto')
    (List.Perm.swap ..) rfl rfl)).symm
  have hI : d.strandInto ε = some (ε, w, ε) := strandInto_of_mem_of_nodup ht hxm
  rw [fuse_of_eq hI (strandFrom_eq_some_of_mem hs hxm)]
  have hR : R.Perm (d.strands.erase (ε, w, ε)) := by
    have h := hp.erase (ε, w, ε)
    rw [List.erase_cons_head] at h
    exact h.symm
  refine ⟨?_, rfl, rfl, rfl, ?_, List.Perm.refl _⟩
  · simp [openLoops]
    omega
  · simp only [openLoops, setStrands, setLoops, strands_mk, loops_mk, ends_mk, List.append_nil,
      List.reverse_cons, List.zipIdx_append, List.zipIdx_cons, List.zipIdx_nil, List.map_append,
      List.map_cons, List.map_nil, List.length_reverse, Nat.zero_add]
    rw [← List.append_assoc]
    exact ((hR.append_right _).cons _).trans (List.perm_append_singleton _ _).symm

/-- Joining at several ends keeps the ends fresh. -/
theorem Fresh.foldr_fuse (hf : Fresh d) (hs : d.starts.Nodup) (ht : d.stops.Nodup)
    (εs : List End) : Fresh (εs.foldr Diagram.fuse d) := by
  induction εs with
  | nil => exact hf
  | cons e εs ih =>
    exact ih.fuse (nodup_foldr_fuse εs hs ht).1 (nodup_foldr_fuse εs hs ht).2 e

/-- **Joining at several ends and then cutting the closed components open** is, up to the order
of the edges, cutting them open, cutting the edges that close up at their starts and joining. -/
theorem same_openLoops_foldr_fuse {P : Diagram σ} (hf : Fresh (openLoops P))
    (hs : (openLoops P).starts.Nodup) (ht : (openLoops P).stops.Nodup) {εs : List End}
    (hn : εs.Nodup) (hεs : ∀ e ∈ εs, ∀ k, e ≠ End.tangle k) :
    Same (openLoops (εs.foldr fuse P))
      (εs.foldr fuse ((closings εs P.arcs).foldr openStart (openLoops P))) := by
  have hsP : P.starts.Nodup := hs.sublist ((List.sublist_append_left _ _).map _)
  have htP : P.stops.Nodup := ht.sublist ((List.sublist_append_left _ _).map _)
  induction εs with
  | nil => exact ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, List.Perm.refl _⟩
  | cons e εs ih =>
    rw [List.nodup_cons] at hn
    have IH := ih hn.2 fun a ha => hεs a (List.mem_cons_of_mem _ ha)
    obtain ⟨hC, hCs, hCt⟩ := hf.foldr_openStart hs ht (closings εs P.arcs)
    have hnQ := nodup_foldr_fuse εs hCs hCt
    have hnY := nodup_foldr_fuse εs hsP htP
    have hY1 := (IH.symm.2.2.2.2.1.map _).nodup_iff.2 hnQ.1
    have hY2 := (IH.symm.2.2.2.2.1.map _).nodup_iff.2 hnQ.2
    have he := hεs e List.mem_cons_self
    rw [List.foldr_cons]
    unfold closings
    rw [← arcs_foldr_fuse εs hsP htP]
    split_ifs with hc
    · have hYf : Fresh (openLoops (εs.foldr fuse P)) := fun k hk => by
        obtain ⟨h1, h2⟩ := hC.foldr_fuse hCs hCt εs k (by rw [IH.1]; exact hk)
        exact ⟨fun h => h1 ((IH.2.2.2.2.1.map _).mem_iff.2 h),
          fun h => h2 ((IH.2.2.2.2.1.map _).mem_iff.2 h)⟩
      obtain ⟨-, hoY1, hoY2⟩ := hYf.openStart hY1 hY2 e
      obtain ⟨-, hcomm⟩ := same_foldr_fuse_openStart hC hCs hCt hn.1
        fun a ha => hεs a (List.mem_cons_of_mem _ ha)
      refine (same_openLoops_fuse hYf hY1 hY2 hnY.1 hnY.2 hc).trans ?_
      refine (((IH.openStart hY1 e).trans hcomm.symm).fuse hoY1 hoY2 e).trans ?_
      rw [List.foldr_cons, List.foldr_cons]
      exact ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, List.Perm.refl _⟩
    · rw [openLoops_fuse he hc]
      exact IH.fuse hY1 hY2 e

end Diagram

end WFoamB
