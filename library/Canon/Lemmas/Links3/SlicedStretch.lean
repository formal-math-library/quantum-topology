import Canon.Lemmas.FoamCategories.Sl2.SlicedDiagram
import Canon.Lemmas.FoamCategories.Sl2.SmoothedStrands

/-!
# Longer strands in a sliced link diagram

When neighbouring pieces of a row of a sliced link diagram are moved to different heights, the
strands between the pieces become longer: they run through more vertical strands.  The link diagram
that is read off the picture does not change.

## Main definitions and results

* `Published3.SlicedStretch.IsStretch`: the pieces of one picture in another one with longer
  strands.
* `IsStretch.isLabelling`: the labels of the ends.
* `IsStretch.length_freeLeaders`: the components without crossings.
* `IsStretch.iso_toPD`: the link diagram.
-/

namespace Published3.SlicedStretch

open Diagram Diagram.Sliced FoamCat
open BorderedKnot.StateSum (Reaches)

/-- The picture `w'` has the pieces of the picture `w`, joined by longer vertical strands.  The map
`lift` sends an end of a piece of `w` to the same end in `w'`.  The map `drop` sends an end at which
a strand enters a piece of `w'` to the end at which the strand next enters a piece of `w`. -/
structure IsStretch (w w' : List (List Elementary))
    (lift drop : ℕ × Bool × ℕ → ℕ × Bool × ℕ) : Prop where
  /-- The end of a piece of `w` is an end of a piece of `w'`. -/
  isEnd_lift : ∀ g, IsEnd w g → IsEnd w' (lift g)
  /-- A strand of `w'` next enters a piece of `w` at an end of this piece. -/
  isEnd_drop : ∀ x, IsEnd w' x → IsEnd w (drop x)
  /-- A strand that enters a piece of `w` does so at once. -/
  drop_lift : ∀ g, IsEnd w g → drop (lift g) = g
  /-- Followed in the other direction a strand arrives at the other side of the line of `w`. -/
  drop_cross : ∀ x, IsEnd w' x → drop (cross x) = cross (drop x)
  /-- The strands of the pieces are the same. -/
  exit_lift : ∀ g, IsEnd w g → exit w' (lift g) = lift (exit w g)
  /-- The other pieces of `w'` are vertical strands. -/
  vertical : ∀ x, IsEnd w' x → lift (drop x) = x ∨
    isCrossEnd w' x = false ∧ (exit w' x).2.1 = !x.2.1 ∧ drop (exit w' x) = cross (drop x)
  /-- The crossings are the same and are listed in the same order. -/
  dartEnds_eq : dartEnds w' = (dartEnds w).map lift
  /-- The crossings are of the same kind. -/
  isNegEnd_lift : ∀ g, IsEnd w g → isNegEnd w' (lift g) = isNegEnd w g

variable {w w' : List (List Elementary)} {lift drop : ℕ × Bool × ℕ → ℕ × Bool × ℕ}

/-- Either end of a strand is an end. -/
theorem isEnd_dirEnd (hw : IsSliced w 0 0) {y : ℕ × Bool × ℕ} (hy : IsEnd w y) (e : Bool) :
    IsEnd w (dirEnd e y) := by
  cases e
  · exact hy
  · exact hy.cross hw

/-- The other side of one end of a strand is its other end. -/
theorem cross_dirEnd (hw : IsSliced w 0 0) {y : ℕ × Bool × ℕ} (hy : IsEnd w y) (e : Bool) :
    cross (dirEnd e y) = dirEnd (!e) y := by
  cases e
  · rfl
  · exact hy.cross_cross hw

/-- A map of ends that takes different components without crossings to different components
without crossings shows that there are at most as many of them in the second picture. -/
theorem length_freeLeaders_le (hw : IsSliced w 0 0) (hw' : IsSliced w' 0 0)
    (F : ℕ × Bool × ℕ → ℕ × Bool × ℕ) (hF : ∀ x, IsEnd w x → IsEnd w' (F x))
    (hfree : ∀ x, IsEnd w x → Reaches w' (F x) → Reaches w x)
    (hleads : ∀ x y e, IsEnd w x → IsEnd w y → Leads w' (F x) (dirEnd e (F y)) →
      Leads w x (dirEnd e y)) :
    (freeLeaders w).length ≤ (freeLeaders w').length := by
  have hmem : ∀ i : Fin (freeLeaders w).length,
      IsEnd w (freeLeaders w)[i.1] ∧ ¬ Reaches w (freeLeaders w)[i.1] := fun i =>
    ⟨(mem_freeLeaders hw (List.getElem_mem i.2)).1, (mem_freeLeaders hw (List.getElem_mem i.2)).2.2⟩
  choose J E hJ using fun i => exists_freeLeader hw' (hF _ (hmem i).1)
    fun h => (hmem i).2 (hfree _ (hmem i).1 h)
  have hJi : Function.Injective J := by
    intro i i' hii
    have hl : IsEnd w' (freeLeaders w')[(J i).1] :=
      (mem_freeLeaders hw' (List.getElem_mem (J i).2)).1
    have h₂ := hJ i'
    rw [← hii] at h₂
    have h₃ := ((hJ i).symm hw' hl).trans h₂
    have hx := hF _ (hmem i).1
    have hx' := hF _ (hmem i').1
    obtain ⟨e, he⟩ :
        ∃ e, Leads w' (F (freeLeaders w)[i.1]) (dirEnd e (F (freeLeaders w)[i'.1])) := by
      cases hE : E i
      · rw [hE] at h₃
        exact ⟨_, h₃⟩
      · rw [hE] at h₃
        have h₄ := h₃.cross hw' (hx.cross hw')
        rw [cross_dirEnd hw' hx', hx.cross_cross hw'] at h₄
        exact ⟨_, h₄.symm hw' (isEnd_dirEnd hw' hx' _)⟩
    exact (freeLeader_unique hw (hmem i').1 (hleads _ _ e (hmem i).1 (hmem i').1 he)
      (e' := false) (Leads.refl _)).1
  simpa using Fintype.card_le_of_injective J hJi

namespace IsStretch

/-- An end of a piece belongs to a crossing in both pictures or in none. -/
theorem isCrossEnd_lift (h : IsStretch w w' lift drop) {g : ℕ × Bool × ℕ} (hg : IsEnd w g) :
    isCrossEnd w' (lift g) = isCrossEnd w g := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro hc
    have hm := mem_dartEnds_iff.2 ⟨h.isEnd_lift g hg, hc⟩
    rw [h.dartEnds_eq, List.mem_map] at hm
    obtain ⟨y, hy, e⟩ := hm
    obtain ⟨hy, hyc⟩ := mem_dartEnds_iff.1 hy
    rw [← h.drop_lift g hg, ← e, h.drop_lift y hy]
    exact hyc
  · intro hc
    have hm : lift g ∈ dartEnds w' := by
      rw [h.dartEnds_eq]
      exact List.mem_map_of_mem (mem_dartEnds_iff.2 ⟨hg, hc⟩)
    exact (mem_dartEnds_iff.1 hm).2

/-- **The labels of the ends.** Labels of the ends of `w` give labels of the ends of `w'`: a strand
keeps its label along the vertical strands. -/
theorem isLabelling (h : IsStretch w w' lift drop) (hw : IsSliced w 0 0) (hw' : IsSliced w' 0 0)
    {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {isOver : Fin n × ZMod 4 → Bool}
    (hee : ∀ d, edge (edge d) = d) {ks : List (Fin n × ZMod 4)}
    {val : ℕ × Bool × ℕ → Option (Fin n × ZMod 4)} (hl : IsLabelling edge isOver w [] ks val) :
    ∃ val', IsLabelling edge isOver w' [] ks val' := by
  classical
  refine ⟨fun x => if IsEnd w' x then val (drop x) else none, fun a => ?_, fun x hx hc => ?_,
    fun j a _ => ?_, ?_⟩
  · have hn : ¬ IsEnd w' (0, true, a) := fun hx => by simpa [isOuter] using hx.isOuter hw'
    rw [if_neg hn]
    rfl
  · rw [if_pos hx, if_pos hx.exit]
    rcases h.vertical x hx with e | ⟨-, -, e⟩
    · have hg := h.isEnd_drop x hx
      have hc' : isCrossEnd w (drop x) = false := by rw [← h.isCrossEnd_lift hg, e, hc]
      have e' := h.exit_lift _ hg
      rw [e] at e'
      rw [e', h.drop_lift _ hg.exit]
      exact hl.exit _ hg hc'
    · rw [e]
      exact hl.val_cross hee hw (h.isEnd_drop x hx)
  · by_cases hx : IsEnd w' (j, false, a)
    · have hx' : IsEnd w' (j + 1, true, a) := hx.cross hw'
      rw [if_pos hx, if_pos hx']
      have e := h.drop_cross _ hx
      rw [show cross (j, false, a) = (j + 1, true, a) from rfl] at e
      rw [e]
      exact hl.val_cross hee hw (h.isEnd_drop _ hx)
    · have hx' : ¬ IsEnd w' (j + 1, true, a) := fun h' => hx (h'.cross hw')
      rw [if_neg hx, if_neg hx']
      rfl
  · rw [h.dartEnds_eq, List.map_map, ← hl.darts]
    refine List.map_congr_left fun g hg => ?_
    have hg := (mem_dartEnds_iff.1 hg).1
    simp only [Function.comp_apply, if_pos (h.isEnd_lift g hg), h.drop_lift g hg,
      h.isNegEnd_lift g hg]

/-- Along a vertical strand of `w'` the piece of `w` that comes next stays the same. -/
theorem drop_next (h : IsStretch w w' lift drop) (hw : IsSliced w 0 0) {x : ℕ × Bool × ℕ}
    (hx : IsEnd w' x) (e : drop (exit w' x) = cross (drop x)) : drop (next w' x) = drop x := by
  rw [next, h.drop_cross _ hx.exit, e, (h.isEnd_drop x hx).cross_cross hw]

/-- Every strand of `w'` comes to the next piece of `w`. -/
theorem leads_lift_drop (h : IsStretch w w' lift drop) (hw : IsSliced w 0 0)
    (hw' : IsSliced w' 0 0) {x : ℕ × Bool × ℕ} (hx : IsEnd w' x) :
    Leads w' x (lift (drop x)) := by
  obtain ⟨m, hm⟩ : ∃ m, (if x.2.1 then w'.length - x.1 else x.1 + 1) ≤ m := ⟨_, le_rfl⟩
  induction m generalizing x with
  | zero =>
    have := lt_length_of_lt_simpleEnds hx
    split_ifs at hm <;> omega
  | succ m ih =>
    rcases h.vertical x hx with e | ⟨-, e₁, e₂⟩
    · rw [e]
      exact Leads.refl x
    · have hn := ih (hx.next hw') ?_
      · rw [h.drop_next hw hx e₂] at hn
        exact Leads.trans ⟨1, rfl⟩ hn
      · have hlen := lt_length_of_lt_simpleEnds hx
        have hout := hx.exit.isOuter hw'
        obtain ⟨j, b, a⟩ := x
        have e₀ : exit w' (j, b, a) = (j, !b, (exit w' (j, b, a)).2.2) :=
          Prod.ext rfl (Prod.ext e₁ rfl)
        rw [next, e₀]
        rw [e₀] at hout
        cases b
        · simp only [Bool.not_false, isOuter, if_true, decide_eq_false_iff_not] at hout
          simp only [Bool.not_false, cross, if_true, Bool.false_eq_true, if_false] at hm ⊢
          omega
        · simp only [Bool.not_true, cross, if_true, Bool.false_eq_true, if_false] at hm ⊢
          simp only at hlen
          omega

/-- Following a strand of `w'` is following the strand of `w`. -/
theorem leads_drop (h : IsStretch w w' lift drop) (hw : IsSliced w 0 0) (hw' : IsSliced w' 0 0)
    {x y : ℕ × Bool × ℕ} (hx : IsEnd w' x) (hl : Leads w' x y) : Leads w (drop x) (drop y) := by
  obtain ⟨k, rfl⟩ := hl
  induction k generalizing x with
  | zero => exact Leads.refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine Leads.trans ?_ (ih (hx.next hw'))
    rcases h.vertical x hx with e | ⟨-, -, e⟩
    · have hg := h.isEnd_drop x hx
      have e' := h.exit_lift _ hg
      rw [e] at e'
      refine ⟨1, ?_⟩
      rw [Function.iterate_one, next, next, h.drop_cross _ hx.exit, e', h.drop_lift _ hg.exit]
    · rw [h.drop_next hw hx e]
      exact Leads.refl _

/-- Following a strand of `w` is following the strand of `w'`. -/
theorem leads_lift (h : IsStretch w w' lift drop) (hw : IsSliced w 0 0) (hw' : IsSliced w' 0 0)
    {g g' : ℕ × Bool × ℕ} (hg : IsEnd w g) (hl : Leads w g g') : Leads w' (lift g) (lift g') := by
  obtain ⟨k, rfl⟩ := hl
  induction k generalizing g with
  | zero => exact Leads.refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine Leads.trans ?_ (ih (hg.next hw))
    have hx := h.isEnd_lift g hg
    have h1 := h.leads_lift_drop hw hw' (hx.next hw')
    rw [next, h.drop_cross _ hx.exit, h.exit_lift g hg, h.drop_lift _ hg.exit] at h1
    refine Leads.trans ⟨1, ?_⟩ h1
    rw [Function.iterate_one, next, h.exit_lift g hg]

/-- A strand of `w'` meets a crossing if and only if the strand of `w` does. -/
theorem reaches_drop (h : IsStretch w w' lift drop) (hw : IsSliced w 0 0) (hw' : IsSliced w' 0 0)
    {x : ℕ × Bool × ℕ} (hx : IsEnd w' x) : Reaches w (drop x) ↔ Reaches w' x := by
  constructor
  · rintro ⟨k, hk⟩
    have hg := h.isEnd_drop x hx
    refine ((h.leads_lift_drop hw hw' hx).trans (h.leads_lift hw hw' hg ⟨k, rfl⟩)).meets ⟨0, ?_⟩
    exact (h.isCrossEnd_lift (hg.iterate_next hw k)).trans hk
  · rintro ⟨k, hk⟩
    refine (h.leads_drop hw hw' hx ⟨k, rfl⟩).meets ⟨0, ?_⟩
    have hy := hx.iterate_next hw' k
    rcases h.vertical _ hy with e | ⟨e, -, -⟩
    · have e' := h.isCrossEnd_lift (h.isEnd_drop _ hy)
      rw [e] at e'
      exact e'.symm.trans hk
    · rw [e] at hk
      exact absurd hk Bool.false_ne_true

/-- **The components without crossings.** The two pictures have as many of them. -/
theorem length_freeLeaders (h : IsStretch w w' lift drop) (hw : IsSliced w 0 0)
    (hw' : IsSliced w' 0 0) : (freeLeaders w').length = (freeLeaders w).length := by
  refine le_antisymm ?_ ?_
  · refine length_freeLeaders_le hw' hw drop h.isEnd_drop
      (fun x hx => (h.reaches_drop hw hw' hx).1) fun x y e hx hy hl => ?_
    have hy' := isEnd_dirEnd hw' hy e
    have e' : dirEnd e (drop y) = drop (dirEnd e y) := by
      cases e
      · rfl
      · exact (h.drop_cross y hy).symm
    rw [e'] at hl
    exact ((h.leads_lift_drop hw hw' hx).trans (h.leads_lift hw hw' (h.isEnd_drop x hx) hl)).trans
      ((h.leads_lift_drop hw hw' hy').symm hw' hy')
  · refine length_freeLeaders_le hw hw' lift h.isEnd_lift (fun g hg => ?_)
      fun g g' e hg hg' hl => ?_
    · rw [← h.reaches_drop hw hw' (h.isEnd_lift g hg), h.drop_lift g hg]
      exact id
    · have hl' := h.leads_drop hw hw' (h.isEnd_lift g hg) hl
      have e' : drop (dirEnd e (lift g')) = dirEnd e g' := by
        cases e
        · exact h.drop_lift g' hg'
        · exact (h.drop_cross _ (h.isEnd_lift g' hg')).trans (congrArg cross (h.drop_lift g' hg'))
      rwa [h.drop_lift g hg, e'] at hl'

/-- **The link diagram.** If the ends of `w` have labels in a planar code, each crossing once, and
`w` has as many components without crossings as the code, then the picture with longer strands is a
picture of this code. -/
theorem iso_toPD (h : IsStretch w w' lift drop) (hw : IsSliced w 0 0) (hw' : IsSliced w' 0 0)
    {D : PD} {ks : List (D.Crossing × ZMod 4)} {val : ℕ × Bool × ℕ → Option D.Dart}
    (hl : IsLabelling D.edge D.isOver w [] ks val) (hnd : (ks.map Prod.fst).Nodup)
    (hall : ∀ c, c ∈ ks.map Prod.fst) (hfree : (freeLeaders w).length = D.loops) :
    (toPD w').Iso D := by
  obtain ⟨val', hl'⟩ := h.isLabelling hw hw' D.edge_edge hl
  exact hl'.iso_toPD hw' hnd hall ((h.length_freeLeaders hw hw').trans hfree)

end IsStretch

end Published3.SlicedStretch
