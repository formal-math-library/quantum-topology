import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.Words
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Loose

/-!
# Marks on sliced words

A mark is a point of a line of a sliced word. Pulling up a finger at every mark, over all strands
to its right, turns the word into a presentation under pairs of maxima, so that a pure braid box
may be put on the fingers. One marked word refines another when the fingers of the second are,
up to a braid that the maxima absorb, some of those of the first.

## Main definitions

* `Canon.SlicedTangle.Marked.sweep`: the word with the fingers pulled up.
* `Canon.SlicedTangle.Marked.Refines`: refinement of marked words.

## Main results

* `Canon.SlicedTangle.Marked.Refines.trans`
* `Canon.SlicedTangle.Marked.Refines.append_right`, `Canon.SlicedTangle.Marked.Refines.append_left`
-/

namespace Canon.SlicedTangle

open CodeValue (Word)

variable {s t u : List (TangleEnd Unit)} {as bs cs : List (TangleEnd Unit)} {g h : Word}

theorem pairEnds_append :
    ∀ as bs : List (TangleEnd Unit), pairEnds (as ++ bs) = pairEnds as ++ pairEnds bs
  | [], _ => rfl
  | a :: r, bs => by simp [pairEnds, pairEnds_append r bs]

theorem pairCaps_append : ∀ as bs : List (TangleEnd Unit),
    pairCaps (as ++ bs) = (pairCaps bs).map (Slice.whisker · (pairEnds as) []) ++ pairCaps as
  | [], bs => by simp [pairEnds, pairCaps]
  | a :: r, bs => by
    simp [pairEnds, pairCaps, pairCaps_append r bs, Function.comp_def, Slice.whisker_whisker]

theorem IsPath.trans_eq {w : Word} (h : IsPath s w t) (e : t = u) : IsPath s w u := e ▸ h

/-- The word is isotopic to that of a braid. -/
def IsBraiding (s t : List (TangleEnd Unit)) (h : Word) : Prop :=
  ∃ (n : ℕ) (w : BraidWord n), s.length = n ∧ braidEnds s w = t ∧
    PlainIsotopic s t (braidSlices s w) h

theorem IsBraiding.isPath (hb : IsBraiding s t h) : IsPath s h t :=
  let ⟨_, _, _, _, e⟩ := hb
  e.2.1

theorem IsBraiding.refl (s : List (TangleEnd Unit)) : IsBraiding s s [] :=
  ⟨s.length, [], rfl, rfl, .refl rfl⟩

theorem IsBraiding.congr (hb : IsBraiding s t h) (e : PlainIsotopic s t h g) : IsBraiding s t g :=
  let ⟨n, w, hn, ht, i⟩ := hb
  ⟨n, w, hn, ht, i.trans e⟩

theorem IsBraiding.append (hg : IsBraiding s t g) (hh : IsBraiding t u h) :
    IsBraiding s u (g ++ h) := by
  obtain ⟨n, w, hn, rfl, i⟩ := hg
  obtain ⟨m, v, hm, rfl, j⟩ := hh
  obtain rfl : m = n := by rw [length_braidEnds] at hm; exact hm.symm.trans hn
  exact ⟨m, v ++ w, hn, by simp, by simpa using i.append j⟩

theorem IsBraiding.whisker (hb : IsBraiding s t h) (l r : List (TangleEnd Unit)) :
    IsBraiding (l ++ (s ++ r)) (l ++ (t ++ r)) (h.map (Slice.whisker · l r)) := by
  obtain ⟨n, w, hn, rfl, i⟩ := hb
  have hk : l.length + n ≤ (l ++ (s ++ r)).length := by simp [hn]
  refine ⟨_, shiftWord l.length hk w, rfl, braidEnds_shiftWord hn hk w, ?_⟩
  rw [braidSlices_shiftWord hn hk w]
  exact i.whisker l r

theorem isBraiding_crossing (a b : TangleEnd Unit) (o : Bool) :
    IsBraiding [a, b] [b, a] [⟨[], .crossing a b o, []⟩] :=
  ⟨2, [(⟨0, by omega⟩, o)], rfl, rfl, .refl (isPath_crossingAt [a, b] 0 o)⟩

theorem isBraiding_passRight (x : TangleEnd Unit) (o : Bool) : ∀ s : List (TangleEnd Unit),
    IsBraiding (x :: s) (s ++ [x]) (passRight x o s)
  | [] => .refl [x]
  | a :: s => by
    have h₁ := (isBraiding_crossing x a o).whisker [] s
    have h₂ := (isBraiding_passRight x o s).whisker [a] []
    simp only [List.cons_append, List.nil_append, List.append_nil] at h₁ h₂
    simpa [passRight, Slice.whisker] using h₁.append h₂

theorem isBraiding_braidWord (o : Bool) : ∀ s t : List (TangleEnd Unit),
    IsBraiding (s ++ t) (t ++ s) (braidWord o s t)
  | [], t => by simpa [braidWord] using IsBraiding.refl t
  | a :: s, t => by
    have h₁ := (isBraiding_braidWord o s t).whisker [a] []
    have h₂ := (isBraiding_passRight a o t).whisker [] s
    simpa [braidWord] using IsBraiding.append (by simpa using h₁) (by simpa using h₂)

/-- A braiding has an inverse braiding. -/
theorem IsBraiding.exists_inverse (hb : IsBraiding s t h) :
    ∃ g, IsBraiding t s g ∧ PlainIsotopic s s (h ++ g) [] ∧ PlainIsotopic t t (g ++ h) [] := by
  obtain ⟨n, w, hn, rfl, i⟩ := hb
  obtain ⟨v, hv⟩ := BraidGroup.ofWord_surjective (BraidGroup.ofWord w)⁻¹
  have ht : (braidEnds s w).length = n := by simp [hn]
  have e : BraidGroup.ofWord (v ++ w) = BraidGroup.ofWord ([] : BraidWord n) := by simp [hv]
  have e' : BraidGroup.ofWord (w ++ v) = BraidGroup.ofWord ([] : BraidWord n) := by simp [hv]
  have es : braidEnds (braidEnds s w) v = s := by simpa [braidEnds] using braidEnds_congr hn e
  have pv : IsPath (braidEnds s w) (braidSlices (braidEnds s w) v) s :=
    (isPath_braidSlices (Coupon := NoCoupon Unit) (braidEnds s w) v).trans_eq es
  refine ⟨braidSlices (braidEnds s w) v, ⟨n, v, ht, es, .refl (es.symm ▸ pv)⟩, ?_, ?_⟩
  · have := ((wordIsotopic_braidSlices (Coupon := NoCoupon Unit) hn e).cast rfl
      (by simpa using es)).plain
    simp only [braidSlices_append, braidSlices] at this
    exact (i.symm.append (.refl pv)).trans this
  · have := ((wordIsotopic_braidSlices (Coupon := NoCoupon Unit) ht e').cast rfl
      (t' := braidEnds s w) (by simp [es])).plain
    simp only [braidSlices_append, braidSlices, es] at this
    exact ((PlainIsotopic.refl pv).append i.symm).trans this

/-- A braiding of pairs of ends that the maxima over the pairs absorb. -/
def Absorbed (as bs : List (TangleEnd Unit)) (h : Word) : Prop :=
  IsBraiding (pairEnds as) (pairEnds bs) h ∧
    PlainIsotopic (pairEnds as) [] (h ++ pairCaps bs) (pairCaps as)

theorem Absorbed.refl (as : List (TangleEnd Unit)) : Absorbed as as [] :=
  ⟨.refl _, .refl (isPath_pairCaps as)⟩

theorem Absorbed.trans (hg : Absorbed as bs g) (hh : Absorbed bs cs h) :
    Absorbed as cs (g ++ h) :=
  ⟨hg.1.append hh.1, by
    simpa [List.append_assoc] using ((PlainIsotopic.refl hg.1.isPath).append hh.2).trans hg.2⟩

theorem Absorbed.exists_inverse (hh : Absorbed as bs h) :
    ∃ g, Absorbed bs as g ∧ PlainIsotopic (pairEnds as) (pairEnds as) (h ++ g) [] ∧
      PlainIsotopic (pairEnds bs) (pairEnds bs) (g ++ h) [] := by
  obtain ⟨g, hg, hhg, hgh⟩ := hh.1.exists_inverse
  refine ⟨g, ⟨hg, ?_⟩, hhg, hgh⟩
  have h₁ := (PlainIsotopic.refl hg.isPath).append hh.2.symm
  have h₂ := hgh.append (PlainIsotopic.refl (isPath_pairCaps bs))
  simp only [List.nil_append, List.append_assoc] at h₂
  exact h₁.trans h₂

theorem Absorbed.append_right (hh : Absorbed as bs h) (cs : List (TangleEnd Unit)) :
    Absorbed (as ++ cs) (bs ++ cs) (h.map (Slice.whisker · [] (pairEnds cs))) := by
  refine ⟨by simpa [pairEnds_append] using hh.1.whisker [] (pairEnds cs), ?_⟩
  have c := (wordIsotopic_comm hh.1.isPath (isPath_pairCaps cs) []).plain
  simp only [pairCaps_append]
  simp only [List.nil_append, List.append_nil] at c
  have h₁ := (c.cast (s' := pairEnds (as ++ cs)) (t' := pairEnds bs) (by simp [pairEnds_append])
    rfl).append (PlainIsotopic.refl (isPath_pairCaps bs))
  have h₂ := (PlainIsotopic.refl (((isPath_pairCaps cs).whisker (pairEnds as) []))).append
    (hh.2.cast (s' := pairEnds as ++ ([] ++ [])) (by simp) rfl)
  simp only [List.append_nil, List.append_assoc, map_whisker_nil] at h₁ h₂
  exact h₁.trans (h₂.cast (by simp [pairEnds_append]) rfl)

theorem Absorbed.append_left (hh : Absorbed as bs h) (cs : List (TangleEnd Unit)) :
    Absorbed (cs ++ as) (cs ++ bs) (h.map (Slice.whisker · (pairEnds cs) [])) := by
  refine ⟨by simpa [pairEnds_append] using hh.1.whisker (pairEnds cs) [], ?_⟩
  simp only [pairCaps_append]
  have := ((hh.2.whisker (pairEnds cs) []).cast (s' := pairEnds (cs ++ as)) (t' := pairEnds cs)
    (by simp [pairEnds_append]) (by simp)).append (.refl (isPath_pairCaps cs))
  simpa [List.append_assoc] using this

/-- Bundles of pairs may be passed across one another. -/
theorem absorbed_braidWord (o : Bool) (as bs : List (TangleEnd Unit)) :
    Absorbed (as ++ bs) (bs ++ as) (braidWord o (pairEnds as) (pairEnds bs)) := by
  refine ⟨by simpa [pairEnds_append] using isBraiding_braidWord o (pairEnds as) (pairEnds bs), ?_⟩
  have n := (wordIsotopic_braidWord_natural_left o (pairEnds bs) (isPath_pairCaps as)).symm.plain
  have c := (wordIsotopic_comm (isPath_pairCaps as) (isPath_pairCaps bs) []).plain
  simp only [braidWord_nil_left, List.nil_append, List.append_nil, map_whisker_nil] at n c
  simp only [pairCaps_append]
  have h₁ := n.append (.refl (isPath_pairCaps bs))
  simp only [List.append_assoc] at h₁
  exact (h₁.trans c).cast (by simp [pairEnds_append]) rfl

namespace Marked

/-- A point of a line: the ends to its left, its end, the ends to its right. -/
structure Mark where
  /-- The ends to the left. -/
  left : List (TangleEnd Unit)
  /-- The marked end. -/
  point : TangleEnd Unit
  /-- The ends to the right. -/
  right : List (TangleEnd Unit)

/-- A slice or a mark. -/
inductive Item
  /-- A slice of the word. -/
  | slice (x : Slice Unit (NoCoupon Unit))
  /-- A marked point. -/
  | mark (m : Mark)

/-- The items lead from the ends `s` to the ends `t`. -/
def IsItemsPath : List (TangleEnd Unit) → List Item → List (TangleEnd Unit) → Prop
  | s, [], t => s = t
  | s, .slice x :: E, t => x.src = s ∧ IsItemsPath x.tgt E t
  | s, .mark m :: E, t => m.left ++ m.point :: m.right = s ∧ IsItemsPath s E t

/-- The word without the marks. -/
def erase : List Item → Word
  | [] => []
  | .slice x :: E => x :: erase E
  | .mark _ :: E => erase E

/-- The marked ends, the highest first. -/
def park : List Item → List (TangleEnd Unit)
  | [] => []
  | .slice _ :: E => park E
  | .mark m :: E => park E ++ [m.point]

/-- The finger at a mark: a pair carried over the ends to the right of it. -/
def finger (m : Mark) : Word :=
  ⟨m.left, .cup m.point, m.point :: m.right⟩ ::
    (braidWord true [m.point.flip, m.point] m.right).map
      (Slice.whisker · (m.left ++ [m.point]) [])

/-- The word with all fingers pulled up and kept on the right. -/
def sweep : List Item → Word
  | [] => []
  | .slice x :: E => x :: sweep E
  | .mark m :: E => finger m ++ (sweep E).map (Slice.whisker · [] [m.point.flip, m.point])

theorem isPath_finger (m : Mark) :
    IsPath (m.left ++ m.point :: m.right) (finger m)
      (m.left ++ m.point :: m.right ++ [m.point.flip, m.point]) := by
  refine ⟨by simp [Slice.src, Generator.src], ?_⟩
  have h :=
    (isPath_braidWord (Coupon := NoCoupon Unit) true [m.point.flip, m.point] m.right).whisker
    (m.left ++ [m.point]) []
  simpa [Slice.tgt, Generator.tgt] using h

theorem IsItemsPath.isPath_erase {E : List Item} :
    ∀ {s : List (TangleEnd Unit)}, IsItemsPath s E t → IsPath s (erase E) t := by
  induction E with
  | nil => exact fun h => h
  | cons i E ih =>
    intro s h
    cases i with
    | slice x => exact ⟨h.1, ih h.2⟩
    | mark m => exact ih h.2

theorem IsItemsPath.isPath_sweep {E : List Item} :
    ∀ {s : List (TangleEnd Unit)},
      IsItemsPath s E t → IsPath s (sweep E) (t ++ pairEnds (park E)) := by
  induction E with
  | nil => intro s h; obtain rfl : s = t := h; simp [sweep, park, pairEnds, IsPath]
  | cons i E ih =>
    intro s h
    cases i with
    | slice x => exact ⟨h.1, ih h.2⟩
    | mark m =>
      obtain ⟨rfl, h⟩ := h
      refine (isPath_finger m).append ?_
      simpa [sweep, park, pairEnds_append, pairEnds] using
        (ih h).whisker [] [m.point.flip, m.point]

theorem IsItemsPath.append {E F : List Item} :
    ∀ {s : List (TangleEnd Unit)},
      IsItemsPath s E t → IsItemsPath t F u → IsItemsPath s (E ++ F) u := by
  induction E with
  | nil => intro s h k; exact (h : s = t) ▸ k
  | cons i E ih =>
    intro s h k
    cases i <;> exact ⟨h.1, ih h.2 k⟩

theorem park_append : ∀ E F : List Item, park (E ++ F) = park F ++ park E
  | [], F => by simp [park]
  | .slice _ :: E, F => park_append E F
  | .mark m :: E, F => by simp [park, park_append E F]

theorem erase_append : ∀ E F : List Item, erase (E ++ F) = erase E ++ erase F
  | [], F => rfl
  | .slice x :: E, F => by simp [erase, erase_append E F]
  | .mark _ :: E, F => erase_append E F

theorem sweep_append : ∀ E F : List Item,
    sweep (E ++ F) = sweep E ++ (sweep F).map (Slice.whisker · [] (pairEnds (park E)))
  | [], F => by simp [sweep, park, pairEnds]
  | .slice x :: E, F => by simp [sweep, park, sweep_append E F]
  | .mark m :: E, F => by
    simp [sweep, park, sweep_append E F, pairEnds_append, pairEnds, Function.comp_def,
      Slice.whisker_whisker]

/-- `E'` refines `E`: some of the fingers of `E'`, after a braid that the maxima absorb, are those
of `E`, and the others may be closed. -/
def Refines (s t : List (TangleEnd Unit)) (E E' : List Item) : Prop :=
  IsItemsPath s E t ∧ IsItemsPath s E' t ∧ ∃ (Q : List (TangleEnd Unit)) (h : Word),
    Absorbed (park E') (park E ++ Q) h ∧
      PlainIsotopic s (t ++ pairEnds (park E))
        (sweep E' ++ (h.map (Slice.whisker · t []) ++
          (pairCaps Q).map (Slice.whisker · (t ++ pairEnds (park E)) [])))
        (sweep E)

variable {E E' E'' F : List Item}

theorem Refines.refl (hE : IsItemsPath s E t) : Refines s t E E :=
  ⟨hE, hE, [], [], by simpa using Absorbed.refl (park E),
    by simpa [pairCaps] using PlainIsotopic.refl hE.isPath_sweep⟩

/-- Words without marks that are isotopic refine one another. -/
theorem Refines.of_plainIsotopic (hE : IsItemsPath s E t) (hE' : IsItemsPath s E' t)
    (hp : park E' = park E)
    (e : PlainIsotopic s (t ++ pairEnds (park E)) (sweep E') (sweep E)) : Refines s t E E' :=
  ⟨hE, hE', [], [], by simpa [hp] using Absorbed.refl (park E),
    by simpa [pairCaps] using e⟩

theorem Refines.trans (h₁ : Refines s t E E') (h₂ : Refines s t E' E'') : Refines s t E E'' := by
  obtain ⟨hE, hE', Q, g, hg, eg⟩ := h₁
  obtain ⟨-, hE'', Q', h, hh, eh⟩ := h₂
  refine ⟨hE, hE'', Q ++ Q', h ++ g.map (Slice.whisker · [] (pairEnds Q')),
    by simpa using hh.trans (hg.append_right Q'), ?_⟩
  have pg := hg.1.isPath
  rw [pairEnds_append] at pg
  have c := (wordIsotopic_comm pg (isPath_pairCaps Q') []).plain.whisker t []
  have ps := hE''.isPath_sweep
  have ph := hh.1.isPath.whisker t []
  have pq := (isPath_pairCaps Q).whisker (t ++ pairEnds (park E)) []
  simp only [pairEnds_append, List.nil_append, List.append_nil, List.map_append, List.map_map,
    Function.comp_def, Slice.whisker_whisker, List.append_assoc] at c ph pq
  have h₁ := (((PlainIsotopic.refl ps).append (.refl ph)).append c).append (.refl pq)
  have pg' : IsPath (t ++ pairEnds (park E')) (g.map (Slice.whisker · t []))
      (t ++ (pairEnds (park E) ++ pairEnds Q)) := by
    simpa [pairEnds_append] using hg.1.isPath.whisker t []
  have h₂ := (eh.append (.refl pg')).append (.refl pq)
  simp only [pairCaps_append, List.append_nil, List.map_append,
    List.map_map, Function.comp_def, Slice.whisker_whisker, List.append_assoc] at h₁ h₂ eg ⊢
  exact h₁.trans (h₂.trans eg)

/-- Refinement is symmetric when no finger is closed. -/
theorem Refines.symm_of_absorbed (hE : IsItemsPath s E t) (hE' : IsItemsPath s E' t) (h : Word)
    (ha : Absorbed (park E') (park E) h)
    (e : PlainIsotopic s (t ++ pairEnds (park E)) (sweep E' ++ h.map (Slice.whisker · t []))
      (sweep E)) :
    Refines s t E E' ∧ Refines s t E' E := by
  refine ⟨⟨hE, hE', [], h, by simpa using ha, by simpa [pairCaps] using e⟩, ?_⟩
  obtain ⟨g, hg, hhg, -⟩ := ha.exists_inverse
  refine ⟨hE', hE, [], g, by simpa using hg, ?_⟩
  have h₁ := e.symm.append (.refl (by simpa using hg.1.isPath.whisker t []))
  have h₂ := (PlainIsotopic.refl hE'.isPath_sweep).append
    ((hhg.whisker t []).cast (s' := t ++ pairEnds (park E')) (t' := t ++ pairEnds (park E'))
      (by simp) (by simp))
  simp only [List.map_append, List.map_nil, List.append_nil, List.append_assoc, pairCaps] at h₁ h₂ ⊢
  exact h₁.trans h₂

/-- Refinement may be followed by further items. -/
theorem Refines.append_right (hr : Refines s t E E') (hF : IsItemsPath t F u) :
    Refines s u (E ++ F) (E' ++ F) := by
  obtain ⟨hE, hE', Q, h, hh, e⟩ := hr
  refine ⟨hE.append hF, hE'.append hF, Q, h.map (Slice.whisker · (pairEnds (park F)) []),
    by simpa [park_append] using hh.append_left (park F), ?_⟩
  have pk : IsPath (pairEnds (park E')) (h ++ (pairCaps Q).map
      (Slice.whisker · (pairEnds (park E)) [])) (pairEnds (park E)) := by
    refine hh.1.isPath.append ?_
    simpa [pairEnds_append] using (isPath_pairCaps Q).whisker (pairEnds (park E)) []
  have c := ((wordIsotopic_comm hF.isPath_sweep pk []).plain.cast
    (s' := t ++ pairEnds (park E')) (t' := u ++ pairEnds (park F ++ park E)) (by simp)
    (by simp [pairEnds_append]))
  have h₁ := (PlainIsotopic.refl hE'.isPath_sweep).append c
  have pF : IsPath (t ++ pairEnds (park E))
      ((sweep F).map (Slice.whisker · [] (pairEnds (park E))))
      (u ++ pairEnds (park F ++ park E)) := by
    simpa [pairEnds_append] using hF.isPath_sweep.whisker [] (pairEnds (park E))
  have h₂ := e.append (.refl pF)
  simp only [sweep_append, park_append, pairEnds_append, List.nil_append, List.append_nil,
    List.map_append, List.map_map, Function.comp_def, Slice.whisker_whisker,
    List.append_assoc] at h₁ h₂ ⊢
  exact h₁.trans h₂

/-- Refinement may be preceded by further items. -/
theorem Refines.append_left (hr : Refines s t E E') {u : List (TangleEnd Unit)}
    (hF : IsItemsPath u F s) :
    Refines u t (F ++ E) (F ++ E') := by
  obtain ⟨hE, hE', Q, h, hh, e⟩ := hr
  have hswap := (absorbed_braidWord true Q (park F)).append_left (park E)
  refine ⟨hF.append hE, hF.append hE', Q,
    h.map (Slice.whisker · [] (pairEnds (park F))) ++
      (braidWord true (pairEnds Q) (pairEnds (park F))).map
        (Slice.whisker · (pairEnds (park E)) []),
    by simpa [park_append] using (hh.append_right (park F)).trans (by simpa using hswap), ?_⟩
  have n := ((wordIsotopic_braidWord_natural_left true (pairEnds (park F))
    (isPath_pairCaps Q)).symm.plain).whisker (t ++ pairEnds (park E)) []
  have ph : IsPath (t ++ pairEnds (park E')) (h.map (Slice.whisker · t []))
      (t ++ (pairEnds (park E) ++ pairEnds Q)) := by
    simpa [pairEnds_append] using hh.1.isPath.whisker t []
  have h₁ := ((PlainIsotopic.refl hE'.isPath_sweep).append (.refl ph)).whisker []
    (pairEnds (park F)) |>.append (n.cast (by simp) rfl)
  have h₂ := (e.whisker [] (pairEnds (park F))).cast
    (s' := s ++ pairEnds (park F))
    (t' := t ++ (pairEnds (park E) ++ pairEnds (park F))) (by simp) (by simp)
  simp only [sweep_append, park_append, pairEnds_append, braidWord_nil_left, List.nil_append,
    List.append_nil, List.map_append, List.map_map, Function.comp_def, Slice.whisker_whisker,
    List.append_assoc] at h₁ h₂ ⊢
  have h₃ := (PlainIsotopic.refl hF.isPath_sweep).append
    (((h₁.cast (s' := s ++ pairEnds (park F))
      (t' := t ++ (pairEnds (park E) ++ pairEnds (park F))) (by simp) (by simp))).trans h₂)
  simpa [List.append_assoc] using h₃

/-- Closing all fingers gives back the word. -/
theorem plainIsotopic_close {E : List Item} : ∀ {s : List (TangleEnd Unit)}, IsItemsPath s E t →
    PlainIsotopic s t (sweep E ++ (pairCaps (park E)).map (Slice.whisker · t [])) (erase E) := by
  induction E with
  | nil => intro s h; obtain rfl : s = t := h; exact .refl rfl
  | cons i E ih =>
    intro s h
    cases i with
    | slice x => exact (PlainIsotopic.refl (s := s) (w := [x]) ⟨h.1, rfl⟩).append (ih h.2)
    | mark m =>
      obtain ⟨rfl, h⟩ := h
      obtain ⟨l, a, r⟩ := m
      have pc : IsPath (Coupon := NoCoupon Unit) [a.flip, a] [⟨[], .cap a.flip, []⟩] [] := by
        simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      -- the maximum over the finger comes down first
      have c := ((wordIsotopic_comm h.isPath_sweep pc []).plain).cast
        (s' := (l ++ a :: r) ++ [a.flip, a]) (t' := t ++ pairEnds (park E)) (by simp) (by simp)
      have n := (((wordIsotopic_braidWord_natural_left true r pc).symm.plain).whisker (l ++ [a])
        []).cast (s' := l ++ a :: a.flip :: a :: r) (t' := l ++ a :: r) (by simp) (by simp)
      have z := (((WordIsotopic.of_move (s := [a]) (t := [a])
        (Or.inl (Move.zigzagRight (Coupon := NoCoupon Unit) a))
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]) rfl
        ).whisker l r).plain).cast (s' := l ++ a :: r) (t' := l ++ a :: r) (by simp) (by simp)
      have pcaps : IsPath (t ++ pairEnds (park E))
          ((pairCaps (park E)).map (Slice.whisker · t [])) t := by
        simpa using (isPath_pairCaps (park E)).whisker t []
      have pcup : IsPath (Coupon := NoCoupon Unit) (l ++ a :: r) [⟨l, .cup a, a :: r⟩]
          (l ++ a :: a.flip :: a :: r) := by
        simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      have h₁ := ((PlainIsotopic.refl (isPath_finger ⟨l, a, r⟩)).append c).append (.refl pcaps)
      have h₂ := ((PlainIsotopic.refl pcup).append n).append (ih h)
      have h₃ := z.append (.refl h.isPath_erase)
      simp only [sweep, park, erase, finger, pairCaps, pairCaps_append, braidWord_nil_left,
        List.map_cons, List.map_nil, List.map_append, Slice.whisker, List.nil_append,
        List.append_nil, List.cons_append, List.append_assoc, List.map_id'] at h₁ h₂ h₃ ⊢
      exact h₁.trans (h₂.trans h₃)

/-- A mark with further ends on both sides of its line. -/
def Mark.whisker (m : Mark) (l r : List (TangleEnd Unit)) : Mark :=
  ⟨l ++ m.left, m.point, m.right ++ r⟩

/-- An item with further vertical strands on both sides. -/
def Item.whisker : Item → List (TangleEnd Unit) → List (TangleEnd Unit) → Item
  | .slice x, l, r => .slice (x.whisker l r)
  | .mark m, l, r => .mark (m.whisker l r)

@[simp]
theorem Item.whisker_slice (x : Slice Unit (NoCoupon Unit)) (l r : List (TangleEnd Unit)) :
    (Item.slice x).whisker l r = .slice (x.whisker l r) := rfl

@[simp]
theorem Item.whisker_mark (m : Mark) (l r : List (TangleEnd Unit)) :
    (Item.mark m).whisker l r = .mark (m.whisker l r) := rfl

theorem isItemsPath_whisker {E : List Item} (l r : List (TangleEnd Unit)) :
    ∀ {s : List (TangleEnd Unit)},
      IsItemsPath s E t →
        IsItemsPath (l ++ (s ++ r)) (E.map (Item.whisker · l r)) (l ++ (t ++ r)) := by
  induction E with
  | nil => intro s h; exact congrArg (fun u => l ++ (u ++ r)) h
  | cons i E ih =>
    intro s h
    cases i with
    | slice x => exact ⟨by rw [Slice.src_whisker, h.1], by simpa [Slice.tgt_whisker] using ih h.2⟩
    | mark m => exact ⟨by simp [Mark.whisker, ← h.1], ih h.2⟩

theorem park_whisker (l r : List (TangleEnd Unit)) :
    ∀ E : List Item, park (E.map (Item.whisker · l r)) = park E
  | [] => rfl
  | .slice _ :: E => park_whisker l r E
  | .mark m :: E => by simp [park, Mark.whisker, park_whisker l r E]

theorem erase_whisker (l r : List (TangleEnd Unit)) :
    ∀ E : List Item, erase (E.map (Item.whisker · l r)) = (erase E).map (Slice.whisker · l r)
  | [] => rfl
  | .slice x :: E => by simp [erase, erase_whisker l r E]
  | .mark m :: E => by simp [erase, erase_whisker l r E]

/-- On a whiskered word all fingers pass over the new ends on the right. -/
theorem plainIsotopic_sweep_whisker {E : List Item} (l r : List (TangleEnd Unit)) :
    ∀ {s : List (TangleEnd Unit)},
    IsItemsPath s E t → PlainIsotopic (l ++ (s ++ r)) ((l ++ (t ++ r)) ++ pairEnds (park E))
      (sweep (E.map (Item.whisker · l r)))
      ((sweep E).map (Slice.whisker · l r) ++
        (braidWord true (pairEnds (park E)) r).map (Slice.whisker · (l ++ t) [])) := by
  induction E with
  | nil =>
    intro s h
    obtain rfl : s = t := h
    simpa [sweep, park, pairEnds] using
      PlainIsotopic.refl (w := []) (rfl : IsPath (l ++ (s ++ r)) [] _)
  | cons i E ih =>
    intro s h
    cases i with
    | slice x =>
      obtain ⟨rfl, h⟩ := h
      simpa [sweep, park] using (PlainIsotopic.refl (s := l ++ (x.src ++ r))
        (w := [x.whisker l r]) ⟨by simp [Slice.src_whisker], rfl⟩).append
          ((ih h).cast (by simp [Slice.tgt_whisker]) rfl)
    | mark m =>
      obtain ⟨rfl, h⟩ := h
      obtain ⟨ml, a, mr⟩ := m
      have bk := (((wordIsotopic_braidWord_append_right (Coupon := NoCoupon Unit) true
        [a.flip, a] mr r).plain).whisker (l ++ ml ++ [a]) []).cast
        (s' := l ++ (ml ++ a :: a.flip :: a :: (mr ++ r)))
        (t' := (l ++ ((ml ++ a :: mr) ++ r)) ++ [a.flip, a]) (by simp) (by simp)
      have pcup : IsPath (Coupon := NoCoupon Unit) (l ++ ((ml ++ a :: mr) ++ r))
          [⟨l ++ ml, .cup a, a :: (mr ++ r)⟩] (l ++ (ml ++ a :: a.flip :: a :: (mr ++ r))) := by
        simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      have pA := isPath_braidWord (Coupon := NoCoupon Unit) true [a.flip, a] r
      have c := ((wordIsotopic_comm h.isPath_sweep pA []).symm.plain.whisker l []).cast
        (s' := l ++ ((ml ++ a :: mr) ++ ([a.flip, a] ++ r)))
        (t' := l ++ (t ++ (pairEnds (park E) ++ (r ++ [a.flip, a])))) (by simp) (by simp)
      have pin : IsPath (l ++ (ml ++ a :: a.flip :: a :: (mr ++ r)))
          (((braidWord (Coupon := NoCoupon Unit) true [a.flip, a] mr).map
            (Slice.whisker · [] r)).map
            (Slice.whisker · (l ++ ml ++ [a]) []))
          (l ++ ((ml ++ a :: mr) ++ ([a.flip, a] ++ r))) := by
        simpa [Function.comp_def, Slice.whisker_whisker] using
          (isPath_braidWord (Coupon := NoCoupon Unit) true [a.flip, a] mr).whisker
            (l ++ ml ++ [a]) r
      have pout : IsPath (l ++ (t ++ (pairEnds (park E) ++ (r ++ [a.flip, a]))))
          ((braidWord (Coupon := NoCoupon Unit) true (pairEnds (park E)) r).map
            (Slice.whisker · (l ++ t) [a.flip, a]))
          (l ++ (t ++ r) ++ pairEnds (park E) ++ [a.flip, a]) := by
        simpa using (isPath_braidWord (Coupon := NoCoupon Unit) true (pairEnds (park E)) r).whisker
          (l ++ t) [a.flip, a]
      have i₁ := ((ih h).whisker [] [a.flip, a]).cast
        (s' := (l ++ ((ml ++ a :: mr) ++ r)) ++ [a.flip, a])
        (t' := (l ++ (t ++ r)) ++ pairEnds (park E) ++ [a.flip, a]) (by simp) (by simp)
      have h₁ := ((PlainIsotopic.refl (isPath_finger ⟨l ++ ml, a, mr ++ r⟩)).cast
        (s' := l ++ ((ml ++ a :: mr) ++ r))
        (t' := (l ++ ((ml ++ a :: mr) ++ r)) ++ [a.flip, a]) (by simp) (by simp)).append i₁
      have ptail : IsPath ((l ++ ((ml ++ a :: mr) ++ r)) ++ [a.flip, a])
          (((sweep E).map (Slice.whisker · l r) ++
            (braidWord true (pairEnds (park E)) r).map (Slice.whisker · (l ++ t) [])).map
              (Slice.whisker · [] [a.flip, a]))
          ((l ++ (t ++ r)) ++ pairEnds (park E) ++ [a.flip, a]) := i₁.2.1
      have h₂ := ((PlainIsotopic.refl pcup).append bk).append (.refl ptail)
      have h₃ := (((PlainIsotopic.refl pcup).append (.refl pin)).append c).append (.refl pout)
      simp only [sweep, park, Item.whisker_mark, Mark.whisker, finger, pairEnds, pairEnds_append,
        braidWord_append_left, List.map_cons, List.map_append, List.map_map,
        Function.comp_def, Slice.whisker, List.nil_append, List.append_nil,
        List.cons_append, List.append_assoc] at h₁ h₂ h₃ ⊢
      exact h₁.trans (h₂.trans h₃)

/-- Refinement passes to whiskered words. -/
theorem Refines.whisker (hr : Refines s t E E') (l r : List (TangleEnd Unit)) :
    Refines (l ++ (s ++ r)) (l ++ (t ++ r)) (E.map (Item.whisker · l r))
      (E'.map (Item.whisker · l r)) := by
  obtain ⟨hE, hE', Q, h, hh, e⟩ := hr
  refine ⟨isItemsPath_whisker l r hE, isItemsPath_whisker l r hE', Q, h, by
    simpa [park_whisker] using hh, ?_⟩
  have pk : IsPath (pairEnds (park E')) (h ++ (pairCaps Q).map
      (Slice.whisker · (pairEnds (park E)) [])) (pairEnds (park E)) := by
    refine hh.1.isPath.append ?_
    simpa [pairEnds_append] using (isPath_pairCaps Q).whisker (pairEnds (park E)) []
  have n := ((wordIsotopic_braidWord_natural_left true r pk).symm.plain.whisker (l ++ t) []).cast
    (s' := l ++ (t ++ (pairEnds (park E') ++ r))) (t' := l ++ (t ++ r) ++ pairEnds (park E))
    (by simp) (by simp)
  have pk' : IsPath ((l ++ (t ++ r)) ++ pairEnds (park E'))
      ((h ++ (pairCaps Q).map (Slice.whisker · (pairEnds (park E)) [])).map
        (Slice.whisker · (l ++ (t ++ r)) [])) ((l ++ (t ++ r)) ++ pairEnds (park E)) := by
    simpa using pk.whisker (l ++ (t ++ r)) []
  have pE' : IsPath (l ++ (s ++ r)) ((sweep E').map (Slice.whisker · l r))
      (l ++ (t ++ (pairEnds (park E') ++ r))) := by simpa using hE'.isPath_sweep.whisker l r
  have pout : IsPath (l ++ (t ++ (pairEnds (park E) ++ r)))
      ((braidWord (Coupon := NoCoupon Unit) true (pairEnds (park E)) r).map
        (Slice.whisker · (l ++ t) []))
      (l ++ (t ++ r) ++ pairEnds (park E)) := by
    simpa using (isPath_braidWord (Coupon := NoCoupon Unit) true (pairEnds (park E)) r).whisker
      (l ++ t) []
  have h₁ := (plainIsotopic_sweep_whisker l r hE').append (.refl pk')
  have h₂ := (PlainIsotopic.refl pE').append n
  have h₃ := ((e.whisker l r).cast (s' := l ++ (s ++ r))
    (t' := l ++ (t ++ (pairEnds (park E) ++ r))) rfl (by simp)).append (.refl pout)
  have h₄ := (plainIsotopic_sweep_whisker l r hE).symm
  simp only [park_whisker, List.map_append, List.map_map, Function.comp_def,
    Slice.whisker_whisker, List.nil_append, List.append_nil, List.append_assoc] at h₁ h₂ h₃ h₄ ⊢
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- Refinement inside further items. -/
theorem Refines.replace {s' t' : List (TangleEnd Unit)} {A B : List Item} (hA : IsItemsPath s' A s)
    (hr : Refines s t E E') (hB : IsItemsPath t B t') :
    Refines s' t' (A ++ (E ++ B)) (A ++ (E' ++ B)) :=
  (hr.append_right hB).append_left hA

end Marked

end Canon.SlicedTangle
