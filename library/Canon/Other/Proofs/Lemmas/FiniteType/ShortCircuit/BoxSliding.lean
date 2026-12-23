import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.Words
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Insertion
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turnable

/-!
# Sliding a long word along a closed word

A long word put on a downward strand, and turned half round on an upward one, slides along the
strands of a closed word through crossings and round extrema. In a colour-connected closed word it
may therefore be put at any place, and outside the window of any move. So the closed word of a
product of two long words depends on the closed words of the factors alone, and not on their order.

## Main results

* `Canon.SlicedTangle.plainIsotopic_closeLong_append_comm`
* `Canon.SlicedTangle.plainIsotopic_closeLong_append_right`
-/

namespace Canon.SlicedTangle

open CodeValue (Word)

variable {m x y : Word}

/-- The long word `m` on a strand: turned half round when the strand points up. -/
def boxAt (m : Word) (a : TangleEnd Unit) : Word :=
  cond a.2 (rightTurn [downEnd] [downEnd] m) m

theorem isPath_boxAt (hm : IsPath [downEnd] m [downEnd]) :
    ∀ a : TangleEnd Unit, IsPath [a] (boxAt m a) [a]
  | ((), false) => hm
  | ((), true) => isPath_rightTurn hm

/-- The box on the turned strand is the turned box. -/
theorem wordIsotopic_boxAt_flip (hm : IsPath [downEnd] m [downEnd]) : ∀ a : TangleEnd Unit,
    WordIsotopic [a.flip] [a.flip] (boxAt m a.flip) (rightTurn [a] [a] (boxAt m a))
  | ((), false) => .refl (isPath_rightTurn hm)
  | ((), true) => (wordIsotopic_rightTurn_rightTurn hm).symm

/-- A box slides round a minimum. -/
theorem wordIsotopic_cup_boxAt (hm : IsPath [downEnd] m [downEnd]) (a : TangleEnd Unit) :
    WordIsotopic [] [a, a.flip]
      (⟨[], .cup a, []⟩ :: (boxAt m a).map (Slice.whisker · [] [a.flip]))
      (⟨[], .cup a, []⟩ :: (boxAt m a.flip).map (Slice.whisker · [a] [])) := by
  have pc : IsPath (Coupon := NoCoupon Unit) [] [⟨[], .cup a, []⟩] [a, a.flip] :=
    ⟨rfl, rfl⟩
  have pQ : IsPath [] (⟨[], .cup a, []⟩ :: (boxAt m a).map (Slice.whisker · [] [a.flip]))
      [a, a.flip] := pc.append ((isPath_boxAt hm a).whisker [] [a.flip])
  have h₁ := (((wordIsotopic_boxAt_flip hm a).whisker [a] []).cast (s' := [a, a.flip])
    (t' := [a, a.flip]) rfl rfl).appendLeft pc
  have pz : IsPath (Coupon := NoCoupon Unit) [a, a.flip, a, a.flip]
      [⟨[a], .cap a.flip, [a.flip]⟩] [a, a.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have h₂ := ((wordIsotopic_comm pc pQ []).cast (t' := [a, a.flip, a, a.flip]) rfl
    (by simp)).appendRight pz
  have h₃ := (wordIsotopic_cup_cap_right (Coupon := NoCoupon Unit) a [] [a.flip]).appendLeft pQ
  simp only [rightTurn, cupsWord, capsWord, dualEnds_cons, dualEnds_nil, List.map_cons,
    List.map_nil, List.map_append, List.map_map, Function.comp_def, Slice.whisker,
    List.append_nil, List.nil_append, List.cons_append, List.append_assoc,
    TangleEnd.flip_flip] at h₁ h₂ h₃ ⊢
  exact (h₁.trans (h₂.trans h₃)).symm

/-- A box slides round a maximum. -/
theorem wordIsotopic_boxAt_cap (hm : IsPath [downEnd] m [downEnd]) (a : TangleEnd Unit) :
    WordIsotopic [a, a.flip] []
      ((boxAt m a).map (Slice.whisker · [] [a.flip]) ++ [⟨[], .cap a, []⟩])
      ((boxAt m a.flip).map (Slice.whisker · [a] []) ++ [⟨[], .cap a, []⟩]) := by
  have pc : IsPath (Coupon := NoCoupon Unit) [a, a.flip] [⟨[], .cap a, []⟩] [] :=
    ⟨rfl, rfl⟩
  have pQ : IsPath [a, a.flip]
      ((boxAt m a).map (Slice.whisker · [] [a.flip]) ++ [⟨[], .cap a, []⟩]) [] :=
    ((isPath_boxAt hm a).whisker [] [a.flip]).append pc
  have h₁ := ((((wordIsotopic_boxAt_flip hm a).trans (turnable (isPath_boxAt hm a))).whisker [a]
    []).cast (s' := [a, a.flip]) (t' := [a, a.flip]) rfl rfl).appendRight pc
  have pu : IsPath (Coupon := NoCoupon Unit) [a, a.flip]
      [⟨[a], .cup a.flip, [a.flip]⟩] [a, a.flip, a, a.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have h₂ := ((wordIsotopic_comm pc pQ []).symm.cast (s' := [a, a.flip, a, a.flip]) (by simp)
    rfl).appendLeft pu
  have h₃ := (wordIsotopic_cup_cap_left (Coupon := NoCoupon Unit) a [] [a.flip]).appendRight pQ
  simp only [leftTurn, cupsWord, capsWord, dualEnds_cons, dualEnds_nil, List.map_cons,
    List.map_nil, List.map_append, List.map_map, Function.comp_def, Slice.whisker,
    List.append_nil, List.nil_append, List.cons_append, List.append_assoc,
    TangleEnd.flip_flip] at h₁ h₂ h₃ ⊢
  exact (h₁.trans (h₂.trans h₃)).symm

/-- The word with the box put on the end `a` of the line `l ++ a :: r` between `x` and `y`. -/
abbrev insertBox (m x : Word) (l : List (TangleEnd Unit)) (a : TangleEnd Unit)
    (r : List (TangleEnd Unit)) (y : Word) : Word :=
  x ++ ((boxAt m a).map (Slice.whisker · l r) ++ y)

/-- `w` is the closed word `u` with the box `m` put at one of its places. -/
def IsBoxed (m u w : Word) : Prop :=
  ∃ (x y : Word) (l r : List (TangleEnd Unit)) (a : TangleEnd Unit), u = x ++ y ∧
    IsPath [] x (l ++ a :: r) ∧ IsPath (l ++ a :: r) y [] ∧ w = insertBox m x l a r y

theorem IsBoxed.isPath {u w : Word} (hm : IsPath [downEnd] m [downEnd]) (h : IsBoxed m u w) :
    IsPath [] w [] := by
  obtain ⟨x, y, l, r, a, -, hx, hy, rfl⟩ := h
  exact hx.append (((isPath_boxAt hm a).whisker l r).append hy)

section Slide

variable (hm : IsPath [downEnd] m [downEnd])
include hm

theorem wordIsotopic_insertBox_left {g : Generator Unit (NoCoupon Unit)}
    {pre q R : List (TangleEnd Unit)} (a : TangleEnd Unit)
    (hx : IsPath [] x (pre ++ a :: (q ++ (g.src ++ R))))
    (hy : IsPath (pre ++ a :: (q ++ (g.tgt ++ R))) y []) :
    WordIsotopic [] [] (insertBox m x pre a (q ++ (g.src ++ R)) (⟨pre ++ a :: q, g, R⟩ :: y))
      (insertBox m (x ++ [⟨pre ++ a :: q, g, R⟩]) pre a (q ++ (g.tgt ++ R)) y) := by
  have h := (wordIsotopic_comm (isPath_boxAt hm a) (v := [⟨q, g, R⟩])
    (s' := q ++ (g.src ++ R)) (t' := q ++ (g.tgt ++ R)) ⟨rfl, rfl⟩ []).window (x := x) (y := y)
    (l := pre) (r := []) (by simpa using hx) (by simpa using hy)
  simpa [insertBox, Function.comp_def, Slice.whisker, List.append_assoc] using h

theorem wordIsotopic_insertBox_right {g : Generator Unit (NoCoupon Unit)}
    {L q post : List (TangleEnd Unit)} (a : TangleEnd Unit)
    (hx : IsPath [] x ((L ++ (g.src ++ q)) ++ a :: post))
    (hy : IsPath ((L ++ (g.tgt ++ q)) ++ a :: post) y []) :
    WordIsotopic [] [] (insertBox m x (L ++ (g.src ++ q)) a post (⟨L, g, q ++ a :: post⟩ :: y))
      (insertBox m (x ++ [⟨L, g, q ++ a :: post⟩]) (L ++ (g.tgt ++ q)) a post y) := by
  have h := (wordIsotopic_comm (w := [⟨L, g, q⟩]) (s := L ++ (g.src ++ q))
    (t := L ++ (g.tgt ++ q)) ⟨rfl, rfl⟩ (isPath_boxAt hm a) []).window (x := x) (y := y)
    (l := []) (r := post) (by simpa using hx) (by simpa using hy)
  refine WordIsotopic.symm ?_
  simpa [insertBox, Function.comp_def, Slice.whisker, List.append_assoc] using h

open Classical in
/-- In a colour-connected word a box may be put at any place. -/
theorem IsBoxed.wordIsotopic {u u₁ u₂ : Word} (hc : ColourConnected u) (h₁ : IsBoxed m u u₁)
    (h₂ : IsBoxed m u u₂) : WordIsotopic [] [] u₁ u₂ := by
  obtain ⟨x, y, l, r, a, hu, hx, hy, rfl⟩ := h₁
  obtain ⟨x', y', l', r', a', hu', hx', hy', rfl⟩ := h₂
  let M := fun x₀ y₀ l₀ a₀ r₀ =>
    decide (WordIsotopic [] [] (insertBox m x₀ l₀ a₀ r₀ y₀) (insertBox m x l a r y))
  have of : ∀ {w w' : Word}, WordIsotopic [] [] w w' →
      decide (WordIsotopic [] [] w (insertBox m x l a r y)) =
        decide (WordIsotopic [] [] w' (insertBox m x l a r y)) := fun e =>
    decide_eq_decide.2 ⟨fun h => e.symm.trans h, fun h => e.trans h⟩
  have hM : IsInvariantMarking M := by
    refine ⟨fun x y g pre q R b hx hy => of (wordIsotopic_insertBox_left hm b hx hy),
      fun x y g L q post b hx hy => of (wordIsotopic_insertBox_right hm b hx hy),
      fun x y l r c d o hx hy => ⟨of ?_, of ?_⟩, fun x y l r c hx hy => of ?_,
      fun x y l r c hx hy => of ?_⟩
    · have h := (wordIsotopic_braidWord_natural_left (Coupon := NoCoupon Unit) o [d]
        (isPath_boxAt hm c)).window (x := x) (y := y) (l := l) (r := r) (by simpa using hx)
        (by simpa using hy)
      simpa [insertBox, braidWord, passRight, Function.comp_def, Slice.whisker,
        List.append_assoc] using h
    · have h := (wordIsotopic_braidWord_natural_right (Coupon := NoCoupon Unit) o [c]
        (isPath_boxAt hm d)).window (x := x) (y := y) (l := l) (r := r) (by simpa using hx)
        (by simpa using hy)
      simpa [insertBox, braidWord, passRight, Function.comp_def, Slice.whisker,
        List.append_assoc] using h
    · have h := (wordIsotopic_cup_boxAt hm c).window (x := x) (y := y) (l := l) (r := r)
        (by simpa using hx) (by simpa using hy)
      simpa [insertBox, Function.comp_def, Slice.whisker, List.append_assoc] using h
    · have h := (wordIsotopic_boxAt_cap hm c).window (x := x) (y := y) (l := l) (r := r)
        (by simpa using hx) (by simpa using hy)
      simpa [insertBox, Function.comp_def, Slice.whisker, List.append_assoc] using h
  have e := hc.mark_eq hM hu hu' hx hy hx' hy' (Subsingleton.elim _ _)
  have hrefl : M x y l a r = true :=
    decide_eq_true (.refl (hx.append (((isPath_boxAt hm a).whisker l r).append hy)))
  rw [e] at hrefl
  exact (of_decide_eq_true hrefl).symm

/-- Outside the window of a move there is a place for a box. -/
theorem exists_isBoxed_outside {b c v v' : Word} {l r s t : List (TangleEnd Unit)}
    (hb : IsPath [] b (l ++ (s ++ r))) (hv : IsPath s v t) (hv' : IsPath s v' t)
    (hc : IsPath (l ++ (t ++ r)) c []) (hne : l ++ (s ++ r) ≠ [] ∨ l ++ (t ++ r) ≠ []) :
    ∃ b₁ c₁, IsPath [] b₁ (l ++ (s ++ r)) ∧ IsPath (l ++ (t ++ r)) c₁ [] ∧
      IsBoxed m (b ++ (v.map (Slice.whisker · l r) ++ c))
        (b₁ ++ (v.map (Slice.whisker · l r) ++ c₁)) ∧
      IsBoxed m (b ++ (v'.map (Slice.whisker · l r) ++ c))
        (b₁ ++ (v'.map (Slice.whisker · l r) ++ c₁)) := by
  have hV := hv.whisker l r
  have hV' := hv'.whisker l r
  rcases hne with h | h <;> obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ h <;>
    obtain ⟨lz, rz, hlr⟩ := List.append_of_mem ha
  · refine ⟨b ++ (boxAt m a).map (Slice.whisker · lz rz), c, ?_, hc,
      ⟨b, v.map (Slice.whisker · l r) ++ c, lz, rz, a, rfl, hlr ▸ hb, ?_, by simp [insertBox]⟩,
      ⟨b, v'.map (Slice.whisker · l r) ++ c, lz, rz, a, rfl, hlr ▸ hb, ?_, by simp [insertBox]⟩⟩
    · rw [hlr] at hb ⊢
      exact hb.append ((isPath_boxAt hm a).whisker lz rz)
    · exact hlr ▸ hV.append hc
    · exact hlr ▸ hV'.append hc
  · refine ⟨b, (boxAt m a).map (Slice.whisker · lz rz) ++ c, hb, ?_,
      ⟨b ++ v.map (Slice.whisker · l r), c, lz, rz, a, by simp, hlr ▸ hb.append hV, hlr ▸ hc,
        by simp [insertBox]⟩,
      ⟨b ++ v'.map (Slice.whisker · l r), c, lz, rz, a, by simp, hlr ▸ hb.append hV', hlr ▸ hc,
        by simp [insertBox]⟩⟩
    rw [hlr] at hc ⊢
    exact ((isPath_boxAt hm a).whisker lz rz).append hc

end Slide

/-- A move has an end on one of the two lines that bound it. -/
theorem exists_end_of_plainMove {v v' : Word} {s t : List (TangleEnd Unit)}
    (h : PlainMove v v') (hv : IsPath s v t) : s ≠ [] ∨ t ≠ [] := by
  by_contra hh
  rw [not_or, not_not, not_not] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have hne : v ≠ [] := by
    rcases h with ⟨m⟩ | _
    · cases m <;> simp
    · simp
  obtain ⟨⟨l, g, r⟩, w, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨hsrc, hw⟩ := hv
  have key : ∀ z ∈ (⟨l, g, r⟩ :: w : Word), z.tgt = [] := fun z hz => by
    refine List.eq_nil_iff_forall_not_mem.2 fun b hb => ?_
    simpa using coloursFrom_of_plainMove h ⟨hsrc, hw⟩ z (List.mem_append_left _ hz) b hb
  have h₀ : (⟨l, g, r⟩ : Slice Unit (NoCoupon Unit)).tgt = [] := key _ List.mem_cons_self
  cases g <;> simp_all [Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  rename_i box
  exact box.elim

/-- Isotopic colour-connected words keep isotopic boxed words. -/
theorem IsBoxed.exists_of_plainIsotopic {u u' u₁ : Word} (hm : IsPath [downEnd] m [downEnd])
    (h : IsBoxed m u u₁) (hc : ColourConnected u) (e : PlainIsotopic [] [] u u') :
    ∃ u₁', IsBoxed m u' u₁' ∧ PlainIsotopic [] [] u₁ u₁' := by
  suffices ∀ d d' : SlicedTangle Unit (NoCoupon Unit) [] [], LocallyEquivalent PlainMove d d' →
      (ColourConnected d.slices → ∀ w, IsBoxed m d.slices w →
        ∃ w', IsBoxed m d'.slices w' ∧ PlainIsotopic [] [] w w') ∧
      (ColourConnected d'.slices → ∀ w, IsBoxed m d'.slices w →
        ∃ w', IsBoxed m d.slices w' ∧ PlainIsotopic [] [] w w') by
    obtain ⟨h₁, h₂, e⟩ := e
    exact (this ⟨u, h₁⟩ ⟨u', h₂⟩ e).1 hc u₁ h
  intro d d' e
  induction e with
  | refl x =>
    exact ⟨fun _ w hw => ⟨w, hw, .refl (hw.isPath hm)⟩,
      fun _ w hw => ⟨w, hw, .refl (hw.isPath hm)⟩⟩
  | symm x y _ ih => exact ⟨ih.2, ih.1⟩
  | trans x y z e₁ e₂ ih ih' =>
    have hxy : PlainIsotopic [] [] x.slices y.slices := ⟨x.isPath, y.isPath, e₁⟩
    have hyz : PlainIsotopic [] [] y.slices z.slices := ⟨y.isPath, z.isPath, e₂⟩
    refine ⟨fun hc w hw => ?_, fun hc w hw => ?_⟩
    · obtain ⟨w', hw', e'⟩ := ih.1 hc w hw
      obtain ⟨w'', hw'', e''⟩ := ih'.1 (hc.of_plainIsotopic hxy) w' hw'
      exact ⟨w'', hw'', e'.trans e''⟩
    · obtain ⟨w', hw', e'⟩ := ih'.2 hc w hw
      obtain ⟨w'', hw'', e''⟩ := ih.2 (hc.of_plainIsotopic hyz.symm) w' hw'
      exact ⟨w'', hw'', e'.trans e''⟩
  | rel x y hxy =>
    obtain ⟨b, c, v, v', l, r, mv, hx, hy⟩ := hxy
    have hpx := x.isPath
    have hpy := y.isPath
    rw [hx] at hpx
    rw [hy] at hpy
    obtain ⟨S, hb, hx'⟩ := isPath_append_iff.1 hpx
    obtain ⟨T, hvw, hcp⟩ := isPath_append_iff.1 hx'
    obtain ⟨S', hb', hy'⟩ := isPath_append_iff.1 hpy
    obtain ⟨T', hvw', -⟩ := isPath_append_iff.1 hy'
    obtain rfl := hb.tgt_unique hb'
    obtain ⟨s, t, hv, hv', rfl, rfl⟩ := plainMove_window mv hvw hvw'
    have hmv : PlainIsotopic s t v v' :=
      ⟨hv, hv', .rel _ _ ⟨[], [], v, v', [], [], mv, by simp, by simp⟩⟩
    have hne : l ++ (s ++ r) ≠ [] ∨ l ++ (t ++ r) ≠ [] := by
      rcases exists_end_of_plainMove mv hv with h | h <;> simp [h]
    obtain ⟨b₁, c₁, hb₁, hc₁, i, i'⟩ := exists_isBoxed_outside hm hb hv hv' hcp hne
    have hstep := (PlainIsotopic.refl hb₁).append ((hmv.whisker l r).append (.refl hc₁))
    rw [hx, hy]
    exact ⟨fun hc w hw => ⟨_, i', (IsBoxed.wordIsotopic hm hc hw i).plain.trans hstep⟩,
      fun hc w hw => ⟨_, i, (IsBoxed.wordIsotopic hm hc hw i').plain.trans hstep.symm⟩⟩

theorem closeLong_append_eq_insertBox (l m : Word) :
    closeLong (l ++ m) = insertBox m
      (⟨[], .cup upEnd, []⟩ :: l.map (Slice.whisker · [upEnd] [])) [upEnd] downEnd []
      [⟨[], .cap upEnd, []⟩] := by
  simp [closeLong, insertBox, boxAt]

theorem isBoxed_closeLong {l m : Word} (hl : IsPath [downEnd] l [downEnd]) :
    IsBoxed m (closeLong l) (closeLong (l ++ m)) := by
  refine ⟨_, _, _, _, _, ?_, ?_, ?_, closeLong_append_eq_insertBox l m⟩
  · simp [closeLong]
  · exact IsPath.append (w := [⟨[], .cup upEnd, []⟩]) (t := [upEnd, downEnd]) ⟨rfl, rfl⟩
      (by simpa using hl.whisker [upEnd] [])
  · exact ⟨rfl, rfl⟩

theorem isBoxed_closeLong_bottom {l m : Word} (hl : IsPath [downEnd] l [downEnd]) :
    IsBoxed m (closeLong l) (closeLong (m ++ l)) := by
  refine ⟨[⟨[], .cup upEnd, []⟩],
    l.map (Slice.whisker · [upEnd] []) ++ [⟨[], .cap upEnd, []⟩], [upEnd], [], downEnd, ?_, ?_,
    ?_, ?_⟩
  · simp [closeLong]
  · exact ⟨rfl, rfl⟩
  · exact IsPath.append (t := [upEnd, downEnd]) (by simpa using hl.whisker [upEnd] []) ⟨rfl, rfl⟩
  · simp [closeLong, insertBox, boxAt]

/-- In the closed word of a knot the factors of a product may be exchanged. -/
theorem plainIsotopic_closeLong_append_comm {l m : Word} (hl : IsPath [downEnd] l [downEnd])
    (hm : IsPath [downEnd] m [downEnd]) (hc : ColourConnected (closeLong l)) :
    PlainIsotopic [] [] (closeLong (l ++ m)) (closeLong (m ++ l)) :=
  (IsBoxed.wordIsotopic hm hc (isBoxed_closeLong hl) (isBoxed_closeLong_bottom hl)).plain

/-- The closed word of a product depends only on the closed word of its first factor. -/
theorem plainIsotopic_closeLong_append_right {l l' m : Word}
    (hl : IsPath [downEnd] l [downEnd]) (hl' : IsPath [downEnd] l' [downEnd])
    (hm : IsPath [downEnd] m [downEnd]) (hc : ColourConnected (closeLong l))
    (e : PlainIsotopic [] [] (closeLong l) (closeLong l')) :
    PlainIsotopic [] [] (closeLong (l ++ m)) (closeLong (l' ++ m)) := by
  obtain ⟨w, hw, i⟩ := (isBoxed_closeLong hl).exists_of_plainIsotopic hm hc e
  exact i.trans (IsBoxed.wordIsotopic hm (hc.of_plainIsotopic e) hw
    (isBoxed_closeLong hl')).plain

end Canon.SlicedTangle
