import Canon.Other.Proofs.Lemmas.Knot.Tangle.DiagramGenerators
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MoveColours
import Canon.Other.Proofs.Lemmas.Knot.Tangle.WordIsotopy
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RenormalizedInvariant

/-!
# Closed words with one minimum of each of some colours at the bottom

A closed word is cut at any of its colours.  Each of some other colours gets a minimum in the cut
word, which is moved down to the bottom line, to the left of the others.

## Main results

* `Lyubashenko.Bichrome.exists_closeUp_equivalent`: a closed word is cut at a colour.
* `Lyubashenko.Bichrome.exists_pairCups_below`: minima of given colours are moved to the bottom.
* `Lyubashenko.Bichrome.exists_pairCups_below_of_occurs`: colours are opened at the bottom.
* `Lyubashenko.Bichrome.exists_cutWord`: both together.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle

noncomputable section

namespace Lyubashenko.Bichrome

universe w v

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A closed word is cut at an upward strand of one of its lines. -/
theorem exists_closeUp_equivalent_of_split (d : SlicedTangle κ Coupon [] []) {c : κ}
    {l r : List (TangleEnd κ)} {p q : List (Slice κ Coupon)}
    (hp : IsPath [] p (l ++ ([(c, true)] ++ r))) (hq : IsPath (l ++ ([(c, true)] ++ r)) q [])
    (e : d.slices = p ++ q) :
    ∃ T : SlicedTangle κ Coupon [(c, true)] [(c, true)], Equivalent T.closeUp d := by
  let A : DiagramCategory κ Coupon := ⟨[(c, true)]⟩
  let L : DiagramCategory κ Coupon := ⟨l⟩
  let R : DiagramCategory κ Coupon := ⟨r⟩
  let f : 𝟙_ (DiagramCategory κ Coupon) ⟶ L ⊗ (A ⊗ R) := DiagramCategory.homMk ⟨p, hp⟩
  let g : L ⊗ (A ⊗ R) ⟶ 𝟙_ (DiagramCategory κ Coupon) := DiagramCategory.homMk ⟨q, hq⟩
  have htr : DiagramCategory.homMk (X := 𝟙_ _) (Y := 𝟙_ _) d =
      catTrace (rightPartialTrace R (leftPartialTrace L (g ≫ f))) := by
    rw [← catTrace_tensor_eq, IsSpherical.trace_eq, ← rightCatTrace_tensor_eq,
      ← IsSpherical.trace_eq, catTrace_comp_comm]
    refine Eq.trans ?_ (catTrace_unit (f ≫ g)).symm
    exact DiagramCategory.homMk_eq_of_slices e
  generalize rightPartialTrace R (leftPartialTrace L (g ≫ f)) = h at htr
  induction h using DiagramCategory.hom_ind with | h T => ?_
  refine ⟨T, Quotient.exact (Eq.trans ?_ htr.symm)⟩
  have hη := DiagramCategory.generatorHom_cup_up (Coupon := Coupon) c
  have hε := DiagramCategory.generatorHom_cap_up (Coupon := Coupon) c
  rw [catTrace, leftQuantumTrace, comp_whiskerRight, Category.assoc]
  change _ = η_ A Aᘁ ≫ DiagramCategory.homMk T ▷ Aᘁ ≫ pivotalEvaluation A
  rw [pivotalEvaluation_eq_leftEvaluation]
  erw [← hη, ← hε]
  rfl

/-- **A closed word is cut at any of its colours.** -/
theorem exists_closeUp_equivalent (d : SlicedTangle κ Coupon [] []) {c : κ}
    (h : ∃ x ∈ d.slices, ∃ a ∈ x.src ++ x.tgt, a.1 = c) :
    ∃ T : SlicedTangle κ Coupon [(c, true)] [(c, true)], Equivalent T.closeUp d := by
  obtain ⟨x, hx, a, ha, rfl⟩ := h
  obtain ⟨p, q, e⟩ := List.append_of_mem hx
  obtain ⟨u, hp, hxs, hq⟩ := isPath_append_iff.1 (e ▸ d.isPath : IsPath [] (p ++ x :: q) [])
  obtain ⟨p, q, l, r, hp, hq, e⟩ : ∃ (p q : List (Slice κ Coupon)) (l r : List (TangleEnd κ)),
      IsPath [] p (l ++ ([a] ++ r)) ∧ IsPath (l ++ ([a] ++ r)) q [] ∧ d.slices = p ++ q := by
    rcases List.mem_append.1 ha with ha | ha <;> obtain ⟨l, r, el⟩ := List.append_of_mem ha
    · exact ⟨p, x :: q, l, r, by rw [List.singleton_append, ← el, hxs]; exact hp,
        ⟨by simp [el], hq⟩, e⟩
    · exact ⟨p ++ [x], q, l, r, hp.append ⟨hxs, by simp [IsPath, el]⟩,
        by rw [List.singleton_append, ← el]; exact hq, by simp [e]⟩
  obtain ⟨c, o⟩ := a
  cases o
  · -- turn the direction by a zigzag
    let b : TangleEnd κ := (c, false)
    let z : List (Slice κ Coupon) := [⟨[b], .cup b.flip, []⟩, ⟨[], .cap b, [b]⟩]
    have hz := ((WordIsotopic.of_move (s := [b]) (t := [b]) (Or.inl (Move.zigzagLeft b))
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (rfl : IsPath [b] ([] : List (Slice κ Coupon)) [b])).whisker l r).appendLeft hp
        |>.appendRight hq
    obtain ⟨hd', hd, equiv⟩ := hz
    have hd_eq : d = ⟨_, hd⟩ := SlicedTangle.ext (by simpa using e)
    obtain ⟨T, hT⟩ := exists_closeUp_equivalent_of_split ⟨_, hd'⟩ (c := c) (l := l ++ [b])
      (r := b :: r)
      (p := p ++ [(⟨[b], .cup b.flip, []⟩ : Slice κ Coupon).whisker l r])
      (q := (⟨[], .cap b, [b]⟩ : Slice κ Coupon).whisker l r :: q)
      (hp.append ⟨by simp [Slice.src, Slice.whisker, Generator.src, b],
        by simp [IsPath, Slice.tgt, Slice.whisker, Generator.tgt, TangleEnd.flip, b]⟩)
      ⟨by simp [Slice.src, Slice.whisker, Generator.src, TangleEnd.flip, b],
        by simpa [Slice.tgt, Slice.whisker, Generator.tgt, b] using hq⟩
      (by simp [b])
    exact ⟨T, hd_eq ▸ hT.trans _ _ _ equiv⟩
  · exact exists_closeUp_equivalent_of_split d hp hq e

/-- The colour `c` is on one of the lines above the slices of the word. -/
def Occurs (c : κ) (W : List (Slice κ Coupon)) : Prop :=
  ∃ x ∈ W, ∃ a ∈ x.tgt, a.1 = c

theorem occurs_append {c : κ} {u W : List (Slice κ Coupon)} :
    Occurs c (u ++ W) ↔ Occurs c u ∨ Occurs c W := by
  simp only [Occurs, List.mem_append, or_and_right, exists_or]

/-- An end on the last line of a path is on its first line or above one of its slices. -/
theorem mem_or_occurs_of_mem {s t : List (TangleEnd κ)} {W : List (Slice κ Coupon)}
    (h : IsPath s W t) {a : TangleEnd κ} (ha : a ∈ t) : a ∈ s ∨ Occurs a.1 W := by
  rcases h.eq_or_exists_tgt with rfl | ⟨x, hx, rfl⟩
  exacts [Or.inl ha, Or.inr ⟨x, hx, a, ha, rfl⟩]

/-- An end of a slice of a closed word is above one of its slices. -/
theorem occurs_of_mem {W : List (Slice κ Coupon)} (h : IsPath [] W []) {x : Slice κ Coupon}
    (hx : x ∈ W) {a : TangleEnd κ} (ha : a ∈ x.src ++ x.tgt) : Occurs a.1 W := by
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
    obtain ⟨u, hp, hxs, -⟩ := isPath_append_iff.1 h
    rw [hxs] at ha
    rcases mem_or_occurs_of_mem hp ha with h' | h'
    · simp at h'
    · exact occurs_append.2 (Or.inl h')
  · exact ⟨x, hx, a, ha, rfl⟩

/-- A path of a word with strands on both sides is one of the word with strands on both
sides. -/
theorem exists_isPath_of_map_whisker : ∀ {W : List (Slice κ Coupon)}, W ≠ [] →
    ∀ {l r S T : List (TangleEnd κ)}, IsPath S (W.map (Slice.whisker · l r)) T →
      ∃ s t, IsPath s W t ∧ S = l ++ (s ++ r) ∧ T = l ++ (t ++ r)
  | [], h, _, _, _, _, _ => absurd rfl h
  | [x], _, l, r, S, T, h =>
    ⟨x.src, x.tgt, ⟨rfl, rfl⟩, by rw [← h.1, Slice.src_whisker],
      (show (x.whisker l r).tgt = T from h.2).symm.trans (Slice.tgt_whisker x l r)⟩
  | x :: y :: W, _, l, r, S, T, h => by
    obtain ⟨s, t, hp, hs, hT⟩ := exists_isPath_of_map_whisker (List.cons_ne_nil y W) h.2
    rw [Slice.tgt_whisker] at hs
    obtain rfl : x.tgt = s := List.append_cancel_right (List.append_cancel_left hs)
    exact ⟨x.src, t, ⟨rfl, hp⟩, by rw [← h.1, Slice.src_whisker], hT⟩

/-- Equivalent closed words have the same colours. -/
theorem occurs_iff_of_equivalent {d d' : SlicedTangle κ Coupon [] []} (h : Equivalent d d')
    (c : κ) : Occurs c d.slices ↔ Occurs c d'.slices := by
  induction h with
  | rel d d' h =>
    obtain ⟨b, a, u, u', l, r, hm, hd, hd'⟩ := h
    have p : IsPath [] (b ++ (u.map (Slice.whisker · l r) ++ a)) [] := hd ▸ d.isPath
    have p' : IsPath [] (b ++ (u'.map (Slice.whisker · l r) ++ a)) [] := hd' ▸ d'.isPath
    obtain ⟨S, hb, hua⟩ := isPath_append_iff.1 p
    obtain ⟨T, huT, ha⟩ := isPath_append_iff.1 hua
    obtain ⟨S', hb', hua'⟩ := isPath_append_iff.1 p'
    obtain ⟨T', huT', ha'⟩ := isPath_append_iff.1 hua'
    obtain rfl := hb.tgt_unique hb'
    obtain rfl : T = T' := by
      cases a with
      | nil => exact (ha : T = []).trans (ha' : T' = []).symm
      | cons y a => exact ha.1.symm.trans ha'.1
    have hu : u ≠ [] := by
      rcases hm with hm | ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
      · cases hm <;> simp
      · simp
      · simp
    obtain ⟨s, t, hp, hS, hT⟩ := exists_isPath_of_map_whisker hu huT
    have hc := coloursFrom_of_isotopyMove hm hp
    -- a colour of a middle is on one of the two lines round it
    have key : ∀ {v : List (Slice κ Coupon)}, v ⊆ u ++ u' →
        Occurs c (v.map (Slice.whisker · l r)) → ∃ e ∈ S ++ T, e.1 = c := by
      rintro v hv ⟨x, hx, e, he, rfl⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      simp only [Slice.tgt_whisker, List.mem_append] at he
      rcases he with he | he | he
      · exact ⟨e, by simp [hS, he], rfl⟩
      · obtain ⟨e', he', e''⟩ := List.mem_map.1 (hc y (hv hy) e he)
        refine ⟨e', ?_, e''⟩
        rcases List.mem_append.1 he' with h' | h'
        · simp [hS, h']
        · simp [hT, h']
      · exact ⟨e, by simp [hS, he], rfl⟩
    have lines : ∀ {v : List (Slice κ Coupon)}, IsPath S v T →
        (∃ e ∈ S ++ T, e.1 = c) → Occurs c (b ++ (v ++ a)) := by
      rintro v hv ⟨e, he, rfl⟩
      rw [← List.append_assoc]
      refine occurs_append.2 (Or.inl ?_)
      rcases List.mem_append.1 he with he | he
      · exact occurs_append.2 (Or.inl ((mem_or_occurs_of_mem hb he).resolve_left (by simp)))
      · exact (mem_or_occurs_of_mem (hb.append hv) he).resolve_left (by simp)
    rw [hd, hd']
    constructor <;> intro ho <;> rcases occurs_append.1 ho with ho | ho
    · exact occurs_append.2 (Or.inl ho)
    · rcases occurs_append.1 ho with ho | ho
      · exact lines huT' (key (by simp) ho)
      · exact occurs_append.2 (Or.inr (occurs_append.2 (Or.inr ho)))
    · exact occurs_append.2 (Or.inl ho)
    · rcases occurs_append.1 ho with ho | ho
      · exact lines huT (key (by simp) ho)
      · exact occurs_append.2 (Or.inr (occurs_append.2 (Or.inr ho)))
  | refl d => rfl
  | symm d d' _ ih => exact ih.symm
  | trans d d' d'' _ _ ih ih' => exact ih.trans ih'

/-- The colours on the lines of a word get minima by zigzags. -/
theorem exists_cups_of_occurs : ∀ (cs : List κ) {s t : List (TangleEnd κ)}
    {W : List (Slice κ Coupon)}, IsPath s W t → (∀ c ∈ cs, Occurs c W) →
    ∃ W' : List (Slice κ Coupon), W ⊆ W' ∧ WordIsotopic s t W' W ∧
      ∀ c ∈ cs, ∃ x ∈ W', ∃ o, x.gen = .cup (c, o)
  | [], _, _, W, hW, _ => ⟨W, List.Subset.refl W, .refl hW, by simp⟩
  | c :: cs, s, t, W, hW, h => by
    obtain ⟨W₁, hsub, e₁, h₁⟩ :=
      exists_cups_of_occurs cs hW fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨x, hx, a, ha, rfl⟩ := h c List.mem_cons_self
    obtain ⟨p, q, rfl⟩ := List.append_of_mem (hsub hx)
    obtain ⟨l, r, e⟩ := List.append_of_mem ha
    obtain ⟨u, hp, rfl, hq⟩ := isPath_append_iff.1 e₁.isPath_left
    let z : List (Slice κ Coupon) := [⟨[a], .cup a.flip, []⟩, ⟨[], .cap a, [a]⟩]
    have hz : WordIsotopic [a] [a] z [] := .of_move (Or.inl (Move.zigzagLeft a))
      (by simp [z, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl
    have hx : IsPath x.src [x] x.tgt := ⟨rfl, rfl⟩
    have hz' := (((hz.whisker l r).cast (s' := x.tgt) (t' := x.tgt) (by simp [e])
      (by simp [e])).appendLeft (hp.append hx)).appendRight hq
    refine ⟨_, fun y hy => ?_, hz'.trans (by simpa using e₁), fun b hb => ?_⟩
    · have := hsub hy
      simp only [List.mem_append, List.mem_cons] at this ⊢
      tauto
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨_, List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem List.mem_cons_self)), _, rfl⟩
      · obtain ⟨y, hy, o, ho⟩ := h₁ b hb
        refine ⟨y, ?_, o, ho⟩
        simp only [List.mem_append, List.mem_cons] at hy ⊢
        tauto

/-- The ends of one pair for each of the colours, each directed down and up. -/
def redPairs : List κ → List (TangleEnd κ)
  | [] => []
  | c :: cs => (c, false) :: (c, true) :: redPairs cs

/-- The minima that make the pairs to the left of a line, the last pair first. -/
def pairCups : List κ → List (TangleEnd κ) → List (Slice κ Coupon)
  | [], _ => []
  | c :: cs, s => pairCups cs s ++ [⟨[], .cup (c, false), redPairs cs ++ s⟩]

theorem isPath_pairCups : ∀ (cs : List κ) (s : List (TangleEnd κ)),
    IsPath (Coupon := Coupon) s (pairCups cs s) (redPairs cs ++ s)
  | [], _ => rfl
  | c :: cs, s => (isPath_pairCups cs s).append
    ⟨by simp [Slice.src, Generator.src], by
      simp [IsPath, Slice.tgt, Generator.tgt, redPairs, TangleEnd.flip]⟩

/-- A minimum of one direction is one of the other followed by a word. -/
theorem exists_turn_cup (c : κ) (o : Bool) : ∃ u : List (Slice κ Coupon),
    IsPath [(c, false), (c, true)] u [(c, o), (c, !o)] ∧
      WordIsotopic [] [(c, o), (c, !o)] (⟨[], .cup (c, false), []⟩ :: u)
        [⟨[], .cup (c, o), []⟩] := by
  cases o
  · exact ⟨[], rfl, .refl ⟨rfl, rfl⟩⟩
  let A : DiagramCategory κ Coupon := ⟨[(c, true)]⟩
  have e : η_ A Aᘁ = Canon.RibbonCategory.leftCoevaluation A ≫
      (Aᘁ ◁ (Canon.RibbonCategory.twist A).inv ≫ (β_ A Aᘁ).inv) := by
    simp only [Canon.RibbonCategory.leftCoevaluation, Category.assoc,
      MonoidalCategory.whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]
  generalize (Aᘁ ◁ (Canon.RibbonCategory.twist A).inv ≫ (β_ A Aᘁ).inv) = g at e
  induction g using DiagramCategory.hom_ind with | h T => ?_
  rw [← DiagramCategory.generatorHom_cup_down, ← DiagramCategory.generatorHom_cup_up] at e
  exact ⟨T.slices, T.isPath, ⟨rfl, T.isPath⟩, ⟨rfl, rfl⟩, Quotient.exact e.symm⟩

/-- **A minimum of a colour is moved to the bottom**, to the left of everything, and the minima
of the other colours stay. -/
theorem exists_cup_below {s t : List (TangleEnd κ)} {W : List (Slice κ Coupon)}
    (hW : IsPath s W t) {c : κ} (h : ∃ x ∈ W, ∃ o, x.gen = .cup (c, o)) :
    ∃ W' : List (Slice κ Coupon), IsPath ((c, false) :: (c, true) :: s) W' t ∧
      WordIsotopic s t (⟨[], .cup (c, false), s⟩ :: W') W ∧
      ∀ b, b ≠ c → (∃ x ∈ W, ∃ o, x.gen = .cup (b, o)) →
        ∃ x ∈ W', ∃ o, x.gen = .cup (b, o) := by
  obtain ⟨⟨l, g, r⟩, hx, o, hg⟩ := h
  obtain rfl : g = .cup (c, o) := hg
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
  obtain ⟨m, hp, hxs, hq⟩ := isPath_append_iff.1 hW
  obtain rfl : l ++ r = m := by simpa [Slice.src, Generator.src] using hxs
  let a : TangleEnd κ := (c, o)
  let P : List (TangleEnd κ) := [a, a.flip]
  have hq' : IsPath (l ++ (P ++ r)) q t := by
    simpa [Slice.tgt, Generator.tgt, P, a] using hq
  obtain ⟨u, hu, hturn⟩ := exists_turn_cup (Coupon := Coupon) c o
  have hcup : IsPath ([] : List (TangleEnd κ)) [(⟨[], .cup a, []⟩ : Slice κ Coupon)] P :=
    ⟨rfl, rfl⟩
  -- the minimum passes the strands on its left
  have h₁ := (wordIsotopic_braidWord_natural_left true l hcup).whisker [] r
  -- and the slices below it
  have h₂ := wordIsotopic_comm hcup hp []
  have hbr : IsPath (P ++ (l ++ r))
      ((braidWord (Coupon := Coupon) true P l).map (Slice.whisker · [] r)) (l ++ (P ++ r)) := by
    simpa using (isPath_braidWord (Coupon := Coupon) true P l).whisker [] r
  have hpP : IsPath (P ++ s) (p.map (Slice.whisker · P [])) (P ++ (l ++ r)) := by
    simpa using hp.whisker P []
  have h₃ := ((hturn.whisker [] s).cast (s' := s) (t' := P ++ s) (by simp)
    (by simp [P, a, TangleEnd.flip])).appendRight (hpP.append (hbr.append hq'))
  simp only [List.nil_append, List.append_nil, map_whisker_nil] at h₂
  simp only [P, a, List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
    List.append_assoc, List.cons_append, braidWord_nil_left] at h₁ h₂ h₃
  refine ⟨u.map (Slice.whisker · [] s) ++ (p.map (Slice.whisker · P []) ++
    ((braidWord true P l).map (Slice.whisker · [] r) ++ q)), ?_, ?_, ?_⟩
  · refine IsPath.append (t := P ++ s) ?_ (hpP.append (hbr.append hq'))
    simpa [P, a, TangleEnd.flip] using hu.whisker [] s
  · have h₄ := (h₁.cast (s' := l ++ r) (t' := l ++ (P ++ r)) (by simp)
      (by simp [P, a])).appendLeft hp |>.appendRight hq'
    have h₅ := (h₂.cast (s' := s) (t' := P ++ (l ++ r)) (by simp) (by simp [P, a])).appendRight
      (hbr.append hq')
    simp only [P, a, Slice.whisker, List.append_nil, List.nil_append, List.append_assoc,
      List.cons_append] at h₄ h₅ ⊢
    exact h₃.trans (h₅.trans h₄)
  · rintro b hb ⟨x, hx, o', hx'⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hx)), o', hx'⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact absurd (by simpa [eq_comm] using hx' : c = b ∧ o = o').1.symm hb
    · exact ⟨x, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hx)),
        o', hx'⟩

/-- **Minima of given colours are moved to the bottom**, one for each colour. -/
theorem exists_pairCups_below : ∀ (cs : List κ), cs.Nodup →
    ∀ {s t : List (TangleEnd κ)} {W : List (Slice κ Coupon)}, IsPath s W t →
      (∀ c ∈ cs, ∃ x ∈ W, ∃ o, x.gen = .cup (c, o)) →
      ∃ W' : List (Slice κ Coupon), IsPath (redPairs cs ++ s) W' t ∧
        WordIsotopic s t (pairCups cs s ++ W') W ∧
        ∀ b, b ∉ cs → (∃ x ∈ W, ∃ o, x.gen = .cup (b, o)) →
          ∃ x ∈ W', ∃ o, x.gen = .cup (b, o)
  | [], _, _, _, W, hW, _ => ⟨W, hW, .refl hW, fun _ _ h => h⟩
  | c :: cs, hnd, s, t, W, hW, h => by
    obtain ⟨hc, hnd⟩ := List.nodup_cons.1 hnd
    obtain ⟨W₁, hW₁, e₁, hk₁⟩ :=
      exists_pairCups_below cs hnd hW fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨W₂, hW₂, e₂, hk₂⟩ := exists_cup_below hW₁ (hk₁ c hc (h c List.mem_cons_self))
    refine ⟨W₂, hW₂, ?_, fun b hb hx => hk₂ b (fun e => hb (e ▸ List.mem_cons_self))
      (hk₁ b (fun e => hb (List.mem_cons_of_mem _ e)) hx)⟩
    refine WordIsotopic.trans ?_ e₁
    simpa [pairCups] using e₂.appendLeft (isPath_pairCups cs s)

/-- **Given colours are opened at the bottom**: one minimum of each, from a zigzag if necessary. -/
theorem exists_pairCups_below_of_occurs (cs : List κ) (hnd : cs.Nodup) {s t : List (TangleEnd κ)}
    {W : List (Slice κ Coupon)} (hW : IsPath s W t) (h : ∀ c ∈ cs, Occurs c W) :
    ∃ W' : List (Slice κ Coupon), IsPath (redPairs cs ++ s) W' t ∧
      WordIsotopic s t (pairCups cs s ++ W') W := by
  obtain ⟨W₁, -, e₁, h₁⟩ := exists_cups_of_occurs cs hW h
  obtain ⟨W₂, hW₂, e₂, -⟩ := exists_pairCups_below cs hnd e₁.isPath_left h₁
  exact ⟨W₂, hW₂, e₂.trans e₁⟩

/-- **The cut word.** A closed word with the colour `c₀` and the colours `cs` on it is the closure
at `c₀` of the minima of the colours `cs` followed by a word. -/
theorem exists_cutWord (d : SlicedTangle κ Coupon [] []) {c₀ : κ} (cs : List κ) (hnd : cs.Nodup)
    (hc₀ : c₀ ∉ cs) (h₀ : Occurs c₀ d.slices) (h : ∀ c ∈ cs, Occurs c d.slices) :
    ∃ (W : List (Slice κ Coupon)) (hW : IsPath (redPairs cs ++ [(c₀, true)]) W [(c₀, true)]),
      Equivalent (SlicedTangle.closeUp
        ⟨pairCups cs [(c₀, true)] ++ W, (isPath_pairCups cs _).append hW⟩) d := by
  obtain ⟨x, hx, a, ha, rfl⟩ := h₀
  obtain ⟨T, hT⟩ := exists_closeUp_equivalent d
    ⟨x, hx, a, List.mem_append_right _ ha, rfl⟩
  obtain ⟨W, hW, e⟩ := exists_pairCups_below_of_occurs cs hnd T.isPath fun c hc => by
    obtain ⟨y, hy, b, hb, rfl⟩ := (occurs_iff_of_equivalent hT c).2 (h c hc)
    simp only [SlicedTangle.closeUp, SlicedTangle.comp, SlicedTangle.whiskerRight, ofGenerator,
      List.mem_append, List.mem_singleton, List.mem_map] at hy
    rcases hy with rfl | ⟨y, hy, rfl⟩ | rfl
    · exact absurd hc (by
        simp [Slice.tgt, Generator.tgt] at hb
        rcases hb with rfl | rfl <;> simpa [TangleEnd.flip] using hc₀)
    · simp only [Slice.tgt_whisker, List.nil_append, List.mem_append,
        List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact ⟨y, hy, b, hb, rfl⟩
      · exact absurd hc (by simpa [TangleEnd.flip] using hc₀)
    · simp [Slice.tgt, Generator.tgt] at hb
  refine ⟨W, hW, Relation.EqvGen.trans _ _ _ ?_ hT⟩
  obtain ⟨p₁, p₂, e'⟩ := ((e.whisker [] [TangleEnd.flip (a.1, true)]).appendLeft
    (u := []) (v := [⟨[], .cup (a.1, true), []⟩]) ⟨rfl, rfl⟩).appendRight
      (u := []) (v := [⟨[], .cap (a.1, true), []⟩]) ⟨rfl, rfl⟩
  refine cast (congrArg₂ Equivalent (SlicedTangle.ext ?_) (SlicedTangle.ext ?_)) e' <;>
    simp [SlicedTangle.closeUp, SlicedTangle.comp, SlicedTangle.whiskerRight, ofGenerator]

end Lyubashenko.Bichrome

end
