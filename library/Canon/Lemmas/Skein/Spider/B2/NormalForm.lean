/-
Normal forms of B2 webs from the empty word.
-/
import Canon.Lemmas.Skein.Spider.B2.Closure

/-!
# Normal forms

A web from the empty word is a grown web followed by merges that make some of its double ends, or
it has an elliptic picture.  A fork on an uncrossed double chord turns it into two nested single
chords with a merge at the other end.

* `Skein.B2.Letter`, `Skein.B2.split`, `Skein.B2.mergeAll`: the merged ends.
* `Skein.B2.Normal`: the normal forms.
* `Skein.B2.normal_of_run`: every web has one.
-/

namespace Skein.B2

open PlanarWebSignature Strand

/-- An end of a normal form: single, double, or a double one made by a merge. -/
inductive Letter where
  /-- A single end. -/
  | single
  /-- A double end of a double chord. -/
  | bare
  /-- A double end at a vertex. -/
  | pair
deriving DecidableEq

/-- The strand of an end. -/
def Letter.colour : Letter → Strand
  | .single => Strand.single
  | _ => Strand.double

/-- The word of the grown web under an end. -/
def Letter.word : Letter → List Strand
  | .single => [Strand.single]
  | .bare => [Strand.double]
  | .pair => [Strand.single, Strand.single]

/-- The word of ends. -/
abbrev colours (ls : List Letter) : List Strand :=
  ls.map Letter.colour

/-- The word under the merges. -/
def split : List Letter → List Strand
  | [] => []
  | e :: ls => e.word ++ split ls

/-- The merges of the ends. -/
def mergeAll : List Letter → Slices
  | [] => []
  | .pair :: ls => mergeOp 0 ++ shift 1 (mergeAll ls)
  | _ :: ls => shift 1 (mergeAll ls)

/-- The word under a concatenation of ends. -/
@[simp] theorem split_append (a b : List Letter) : split (a ++ b) = split a ++ split b := by
  induction a with
  | nil => rfl
  | cons e a ih => simp [split, ih]

/-- The merges of a concatenation of ends. -/
theorem mergeAll_append (a b : List Letter) :
    mergeAll (a ++ b) = mergeAll a ++ shift a.length (mergeAll b) := by
  induction a with
  | nil => simp [mergeAll]
  | cons e a ih => cases e <;> simp [mergeAll, ih, shift_append, shift_shift, Nat.add_comm 1]

/-- The merges lead from the split word to the word of ends. -/
theorem runs_mergeAll : ∀ ls : List Letter,
    run (S := extendedSignature) (split ls) (mergeAll ls) = some (colours ls)
  | [] => rfl
  | e :: ls => by
    have h := runs_shift (runs_mergeAll ls) [e.colour] []
    cases e
    · simpa [split, mergeAll, Letter.word, Letter.colour] using h
    · simpa [split, mergeAll, Letter.word, Letter.colour] using h
    · have hm : run (S := extendedSignature) (split (Letter.pair :: ls)) (mergeOp 0) =
          some ([double] ++ split ls) := by
        simpa [split, Letter.word] using runs_shift runs_mergeOp [] (split ls)
      rw [mergeAll, runs_append (S := extendedSignature), hm]
      simpa [Letter.colour] using h

variable {a b b' c : List Letter} {o o' : Slices}

/-- A change at the top of some ends is the same change under the other merges. -/
theorem iso_mergeAll (hr : run (S := extendedSignature) (colours b) o = some (colours b'))
    (hr' : run (S := extendedSignature) (split b) o' = some (split b'))
    (h : SliceIso (S := extendedSignature) (split b) (mergeAll b ++ o) (o' ++ mergeAll b')) :
    SliceIso (split (a ++ b ++ c)) (mergeAll (a ++ b ++ c) ++ shift a.length o)
      (shift (split a).length o' ++ mergeAll (a ++ b' ++ c)) := by
  have e₁ : SliceIso (split b ++ split c) (mergeAll (b ++ c) ++ o)
      (o' ++ mergeAll (b' ++ c)) := by
    have ex := (SliceIso.exchange_list hr (runs_mergeAll c)).symm.append_left
      (p := mergeAll b) (w := split b ++ split c)
      (by simpa using runs_shift (runs_mergeAll b) [] (split c))
    simp only [mergeAll_append, List.length_map] at ex ⊢
    have hl := (h.shift [] (split c)).append_right (shift b'.length (mergeAll c))
    simp only [List.nil_append, List.length_nil, shift_zero, List.append_assoc] at hl ex ⊢
    exact ex.trans hl
  have hbc : run (split b ++ split c) o' = some (split b' ++ split c) := by
    simpa using runs_shift hr' [] (split c)
  have e₂ := ((e₁.shift (colours a) []).append_left (p := mergeAll a)
    (w := split a ++ (split b ++ split c))
    (by simpa using runs_shift (runs_mergeAll a) [] (split b ++ split c)))
  have e₃ := (SliceIso.exchange_list (runs_mergeAll a) hbc).append_right
    (shift a.length (mergeAll (b' ++ c)))
  simp only [List.append_assoc, split_append, mergeAll_append, List.length_map, shift_append]
    at e₂ e₃ ⊢
  simp only [shift_shift] at e₂ e₃ ⊢
  exact e₂.trans e₃

/-- A picture at the top of some ends is a picture of all. -/
theorem isRed_mergeAll (hr : run (S := extendedSignature) (colours b) o = some (colours b'))
    (h : IsRed (split b) (mergeAll b ++ o)) :
    IsRed (split (a ++ b ++ c)) (mergeAll (a ++ b ++ c) ++ shift a.length o) := by
  have ex := (SliceIso.exchange_list hr (runs_mergeAll c)).symm.append_left
    (p := mergeAll b) (w := split b ++ split c)
    (by simpa using runs_shift (runs_mergeAll b) [] (split c))
  have h₁ := (h.shift [] (split c)).append_right (shift b'.length (mergeAll c))
  have h₂ : IsRed (split b ++ split c) (mergeAll (b ++ c) ++ o) := by
    refine IsRed.of_iso (l' := mergeAll b ++ o ++ shift b'.length (mergeAll c)) ?_ ?_
    · simpa using h₁
    · simpa [mergeAll_append] using ex
  have h₃ := (h₂.shift (colours a) []).append_left (m := mergeAll a)
    (v := split a ++ (split b ++ split c))
    (by simpa using runs_shift (runs_mergeAll a) [] (split b ++ split c))
  simpa [mergeAll_append, shift_append, shift_shift] using h₃

/-- A merge under the ends makes a double end. -/
theorem iso_merge_letter :
    SliceIso (split (a ++ [Letter.pair] ++ c))
      (mergeOp (split a).length ++ mergeAll (a ++ [Letter.bare] ++ c))
      (mergeAll (a ++ [Letter.pair] ++ c)) := by
  have hm : run (S := extendedSignature) (split ([Letter.pair] ++ c)) (mergeOp 0) =
      some (split ([Letter.bare] ++ c)) := by
    simpa [split, Letter.word] using runs_shift runs_mergeOp [] (split c)
  have e := (SliceIso.exchange_list (runs_mergeAll a) hm).symm.append_right
    (shift a.length (mergeAll ([Letter.bare] ++ c)))
  simpa [mergeAll_append, mergeAll, shift_append, shift_shift, shift_joinOp, List.length_map]
    using e

/-- An elliptic picture or a normal form. -/
def Normal (x : List Strand) (l : Slices) : Prop :=
  IsRed [] l ∨ ∃ ls f l', colours ls = x ∧ Built (split ls) f l' ∧
    SliceIso [] l (l' ++ mergeAll ls)

/-- A cup on a double strand that is forked: two nested cups and a merge. -/
theorem Built.fork_band {A m C : List Strand} {f : ℕ → ℕ} {l : Slices}
    (h : Built (A ++ [double] ++ m ++ [double] ++ C) f l)
    (hf : f A.length = A.length + 1 + m.length) :
    (IsRed [] (l ++ forkOp A.length) ∨ ∃ g l', Built (A ++ [single, single] ++ m ++
        [single, single] ++ C) g l' ∧
      SliceIso (S := extendedSignature) [] (l ++ forkOp A.length)
        (l' ++ mergeOp (A.length + 2 + m.length))) ∧
    (IsRed [] (l ++ forkOp (A.length + 1 + m.length)) ∨ ∃ g l', Built (A ++ [single, single] ++
        m ++ [single, single] ++ C) g l' ∧
      SliceIso (S := extendedSignature) [] (l ++ forkOp (A.length + 1 + m.length))
        (l' ++ mergeOp A.length)) := by
  induction hn : l.length using Nat.strong_induction_on generalizing A m C f l with | _ n ih => ?_
  subst hn
  have hg := h.good
  have hk : (A ++ [double] ++ m ++ [double] ++ C)[A.length]? = some double := by simp
  by_cases hm : m = []
  · subst hm
    have hf' : f A.length = A.length + 1 := by simpa using hf
    obtain ⟨l₁, hl₁, hiso, -⟩ := h.exists_iso_of_peel (Peel.cup hf' hk)
    rw [show delWord A.length (A ++ [double] ++ [] ++ [double] ++ C) = A ++ C by
      simpa using delWord_append A C double double] at hl₁
    have h' : Built ((A ++ [single]) ++ ([single] ++ C)) (ins A.length (del A.length f))
        (l₁ ++ [(A.length, .cup single)]) := by simpa using hl₁.cup single
    have hb := h'.cup single
    have e₁ := (cup_fork_left.shift A C).append_left (p := l₁) (by simpa using hl₁.runs_eq)
    have e₂ := (cup_fork_right.shift A C).append_left (p := l₁) (by simpa using hl₁.runs_eq)
    refine ⟨.inr ⟨_, _, by simpa using hb, (hiso.append_right _).trans ?_⟩,
      .inr ⟨_, _, by simpa using hb, (hiso.append_right _).trans ?_⟩⟩
    · simpa [shift, joinOp, forkOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using e₁
    · simpa [shift, joinOp, forkOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using e₂
  -- A reduction between the ends is undone after the fork.
  have hm' : 0 < m.length := List.length_pos_iff.2 hm
  obtain ⟨k, h₁, h₂, hstep⟩ : ∃ k, A.length < k ∧ k + 1 < f A.length ∧
      (f k = k + 1 ∨ Crosses f k (k + 1)) := by
    rcases hg.exists_step_inside (i := A.length) (by omega) with h' | hall
    · exact h'
    · exact absurd (hall (A.length + 1) (by omega) (by omega)) (hg.double _ _ hk)
  rw [hf] at h₂
  obtain ⟨w₁, f₁, q, hp⟩ := hg.exists_peel hstep
  obtain ⟨l₁, hl₁, hiso, hlen⟩ := h.exists_iso_of_peel hp
  obtain ⟨u, v, a, d, q₀, hu, hw, -, -, -, -⟩ := hp.exists_pair hg
  obtain ⟨m₁, m₂, rfl, hm₁⟩ : ∃ m₁ m₂, m = m₁ ++ [d, d] ++ m₂ ∧
      A.length + 1 + m₁.length = k := by
    refine ⟨m.take (k - (A.length + 1)), m.drop (k - (A.length + 1) + 2), ?_, by simp; omega⟩
    have get : ∀ e, e < 2 → m[k - (A.length + 1) + e]? = some d := fun e he => by
      have h0 : (A ++ [double] ++ m ++ [double] ++ C)[k + e]? = some d := by
        rw [hw, List.getElem?_append_left (by simp; omega),
          List.getElem?_append_right (by omega)]
        subst hu
        match e, he with
        | 0, _ => simp
        | 1, _ => simp
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by simp; omega)] at h0
      rwa [show k + e - (A ++ [double]).length = k - (A.length + 1) + e by simp; omega] at h0
    exact eq_take_append_pair (by simpa using get 0 (by omega)) (get 1 (by omega))
  clear hu hw u v a q₀
  subst hm₁
  obtain ⟨a, q₀, rfl, hr, rfl, hkind⟩ := hp.exists_local hg (u := A ++ [double] ++ m₁)
    (v := m₂ ++ [double] ++ C) (c := d) (by simp) (by simp; omega)
  have hkind' : a = [] ∧ q₀ = [(0, .cup d)] ∨ a = [d, d] ∧ d = single ∧ q₀ = crossOp 0 :=
    hkind.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1, h.2.2.1⟩
  have hf₁ : f₁ A.length = A.length + 1 + (m₁ ++ a ++ m₂).length := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hf h₁ h₂ ⊢
    rcases hkind with ⟨rfl, -, -, rfl⟩ | ⟨rfl, -, -, -, rfl⟩
    · simp only [del, lift, if_pos h₁, hf, List.length_nil]
      unfold sink; split_ifs <;> omega
    · simp only [conjFlip, flip_of_ne (show A.length ≠ A.length + 1 + m₁.length by omega)
        (show A.length ≠ A.length + 1 + m₁.length + 1 by omega), hf, List.length_cons,
        List.length_nil]
      unfold flip; split_ifs <;> omega
  have hl₁' : Built (A ++ [double] ++ (m₁ ++ a ++ m₂) ++ [double] ++ C) f₁ l₁ := by
    simpa using hl₁
  have hpos : 0 < q₀.length := by simpa [shift] using hp.length_pos
  obtain ⟨IH₁, IH₂⟩ := ih l₁.length (by simp [shift] at hlen; omega) hl₁' hf₁ rfl
  have hfork : run (S := extendedSignature) [double] (forkOp 0) = some [single, single] := by
    decide
  -- The reduction comes back after the band.
  have back : ∀ {g : ℕ → ℕ} {l₂ : Slices},
      Built (A ++ [single, single] ++ (m₁ ++ a ++ m₂) ++ [single, single] ++ C) g l₂ →
      IsRed [] (l₂ ++ shift (A.length + 2 + m₁.length) q₀) ∨ ∃ g' l₃,
        Built (A ++ [single, single] ++ (m₁ ++ [d, d] ++ m₂) ++ [single, single] ++ C) g' l₃ ∧
        SliceIso (S := extendedSignature) [] (l₂ ++ shift (A.length + 2 + m₁.length) q₀) l₃ := by
    intro g l₂ hb
    have hb' : Built ((A ++ [single, single] ++ m₁) ++ a ++ (m₂ ++ [single, single] ++ C)) g l₂ :=
      by simpa using hb
    rw [show A.length + 2 + m₁.length = (A ++ [single, single] ++ m₁).length by
      simp; omega]
    rcases hb'.restore hkind' with hR | ⟨g', l₃, hb₃, hi, -⟩
    · exact .inl hR
    · exact .inr ⟨g', l₃, by simpa using hb₃, hi⟩
  constructor
  · have e₁ := (SliceIso.exchange_apart A m₁ (m₂ ++ [double] ++ C) hfork hr).symm.append_left
      (p := l₁) (by simpa using hl₁.runs_eq)
    rcases IH₁ with hR | ⟨g, l₂, hb, hi₂⟩
    · refine .inl (IsRed.of_iso (hR.append_right (shift (A.length + 2 + m₁.length) q₀)) ?_)
      refine (hiso.append_right _).trans ?_
      simpa [shift_forkOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using e₁
    · have e₂ := (SliceIso.exchange_apart (A ++ [single, single] ++ m₁) m₂ C hr
        runs_mergeOp).symm.append_left (p := l₂) (by simpa using hb.runs_eq)
      have hi : SliceIso (S := extendedSignature) [] (l ++ forkOp A.length)
          (l₂ ++ shift (A.length + 2 + m₁.length) q₀ ++
            mergeOp (A.length + 2 + (m₁ ++ [d, d] ++ m₂).length)) := by
        refine (hiso.append_right _).trans (SliceIso.trans ?_
          ((hi₂.append_right (shift (A.length + 2 + m₁.length) q₀)).trans ?_))
        · simpa [shift_forkOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using e₁
        · simpa [shift_joinOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using e₂
      rcases back hb with hR | ⟨g', l₃, hb₃, hi₃⟩
      · exact .inl ((hR.append_right _).of_iso hi)
      · exact .inr ⟨g', l₃, hb₃, hi.trans (hi₃.append_right _)⟩
  · have e₁ := (SliceIso.exchange_apart (A ++ [double] ++ m₁) m₂ C hr hfork).append_left
      (p := l₁) (by simpa using hl₁.runs_eq)
    rcases IH₂ with hR | ⟨g, l₂, hb, hi₂⟩
    · refine .inl (IsRed.of_iso (hR.append_right (shift (A.length + 1 + m₁.length) q₀)) ?_)
      refine (hiso.append_right _).trans ?_
      simpa [shift_forkOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using e₁
    · have e₂ := (SliceIso.exchange_apart A m₁ (m₂ ++ [single, single] ++ C) runs_mergeOp
        hr).append_left (p := l₂) (by simpa using hb.runs_eq)
      have hi : SliceIso (S := extendedSignature) []
          (l ++ forkOp (A.length + 1 + (m₁ ++ [d, d] ++ m₂).length))
          (l₂ ++ shift (A.length + 2 + m₁.length) q₀ ++ mergeOp A.length) := by
        refine (hiso.append_right _).trans (SliceIso.trans ?_
          ((hi₂.append_right (shift (A.length + 1 + m₁.length) q₀)).trans ?_))
        · simpa [shift_forkOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using e₁
        · simpa [shift_joinOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using e₂
      rcases back hb with hR | ⟨g', l₃, hb₃, hi₃⟩
      · exact .inl ((hR.append_right _).of_iso hi)
      · exact .inr ⟨g', l₃, hb₃, hi.trans (hi₃.append_right _)⟩

/-- A word of ends with a double strand under it has a double end there. -/
theorem exists_bare_of_split : ∀ {ls : List Letter} {A C : List Strand},
    split ls = A ++ [double] ++ C →
      ∃ a c, ls = a ++ [Letter.bare] ++ c ∧ split a = A ∧ split c = C
  | [], A, C, h => by simp [split] at h
  | e :: ls, A, C, h => by
    have step : ∀ {A' : List Strand}, A = e.word ++ A' → split ls = A' ++ [double] ++ C →
        ∃ a c, e :: ls = a ++ [Letter.bare] ++ c ∧ split a = A ∧ split c = C := fun hA h' => by
      obtain ⟨a, c, rfl, ha, hc⟩ := exists_bare_of_split h'
      exact ⟨e :: a, c, rfl, by simp [split, ha, hA], hc⟩
    cases e
    · rcases A with _ | ⟨x, A⟩ <;> simp [split, Letter.word] at h
      exact step (A' := A) (by simp [Letter.word, h.1]) (by simp [h.2])
    · rcases A with _ | ⟨x, A⟩ <;> simp [split, Letter.word] at h
      · exact ⟨[], ls, rfl, rfl, h⟩
      · exact step (A' := A) (by simp [Letter.word, h.1]) (by simp [h.2])
    · rcases A with _ | ⟨x, _ | ⟨y, A⟩⟩ <;> simp [split, Letter.word] at h
      exact step (A' := A) (by simp [Letter.word, h.1, h.2.1]) (by simp [h.2.2])

/-- A normal form of sums of positions. -/
private theorem add_one_two (n : ℕ) : 1 + (2 + n) = 3 + n := by omega

/-- A cap on ends, given as a change under the merges. -/
theorem normal_cap {ls : List Letter} {f : ℕ → ℕ} {l l' : Slices} {a b c : List Letter} {k : Strand}
    (hls : ls = a ++ b ++ c) (hb : colours b = [k, k]) (h : Built (split ls) f l')
    (hi : SliceIso [] l (l' ++ mergeAll ls)) :
    Normal (colours a ++ colours c) (l ++ [(a.length, .cap k)]) := by
  subst hls
  have hrun : run (S := extendedSignature) (colours b) [(0, .cap k)] =
      some (colours ([] : List Letter)) := by
    rw [hb]; cases k <;> decide
  have hshift : shift a.length [(0, Piece.cap k)] = ([(a.length, .cap k)] : Slices) := by
    simp [shift]
  have top : SliceIso (S := extendedSignature) [] (l ++ [(a.length, .cap k)])
      (l' ++ (mergeAll (a ++ b ++ c) ++ shift a.length [(0, .cap k)])) := by
    rw [hshift]
    simpa using hi.append_right [(a.length, Piece.cap k)]
  obtain ⟨e₀, e₁, rfl, h₀, h₁⟩ : ∃ e₀ e₁, b = [e₀, e₁] ∧ e₀.colour = k ∧ e₁.colour = k := by
    rcases b with _ | ⟨e₀, _ | ⟨e₁, _ | ⟨e₂, b⟩⟩⟩ <;> simp_all
  -- A cap directly on the grown web.
  have direct : ∀ {j : Strand}, (e₀.word = [j] ∧ e₁.word = [j] ∧ mergeAll [e₀, e₁] = [] ∧ j = k) →
      Normal (colours a ++ colours c) (l ++ [(a.length, .cap k)]) := by
    rintro j ⟨w₀, w₁, hm, rfl⟩
    have e := iso_mergeAll (a := a) (c := c) (o := [(0, .cap j)]) (o' := [(0, .cap j)])
      (b := [e₀, e₁]) (b' := []) hrun (by simp [split, w₀, w₁]; cases j <;> decide)
      (by simpa [hm, mergeAll] using SliceIso.refl (S := extendedSignature) _ _)
    have top' := top.trans (e.append_left h.runs_eq)
    have hb' : Built (split a ++ [j, j] ++ split c) f l' := by
      simpa [split, w₀, w₁] using h
    rcases hb'.cap_closure with hR | ⟨g, l₂, hb₂, hi₂, -⟩
    · refine .inl ((hR.append_right (mergeAll (a ++ [] ++ c))).of_iso ?_)
      simpa [shift] using top'
    · refine .inr ⟨a ++ c, g, l₂, by simp, by simpa using hb₂, top'.trans ?_⟩
      simpa [shift] using hi₂.append_right (mergeAll (a ++ c))
  -- A double end at a vertex capped with a double end of a chord.
  have caps : run (S := extendedSignature) [single, single, single, single]
      [(1, .cap single), (0, .cap single)] = some [] := by decide
  have band : ∀ {g : ℕ → ℕ} {l₂ : Slices} {A' C' : List Letter},
      (∃ A m C : List Strand, Built (A ++ [single, single, single, single] ++ m ++
          [single, single] ++ C) g l₂ ∧ split A' = A ++ m ∧ split C' = C ∧
        SliceIso (S := extendedSignature) [] (l ++ [(a.length, .cap k)])
          (l₂ ++ mergeOp (A.length + 4 + m.length) ++
          [(A.length + 1, .cap single), (A.length, .cap single)] ++
            mergeAll (A' ++ [Letter.bare] ++ C'))) ∨
      (∃ A m C : List Strand, Built (A ++ [single, single] ++ m ++
          [single, single, single, single] ++ C) g l₂ ∧ split A' = A ∧ split C' = m ++ C ∧
        SliceIso (S := extendedSignature) [] (l ++ [(a.length, .cap k)]) (l₂ ++ mergeOp A.length ++
          [(A.length + 2 + m.length, .cap single), (A.length + 1 + m.length, .cap single)] ++
            mergeAll (A' ++ [Letter.bare] ++ C'))) →
      colours (A' ++ [Letter.bare] ++ C') = colours a ++ colours c →
      Normal (colours a ++ colours c) (l ++ [(a.length, .cap k)]) := by
    intro g l₂ A' C' hcase hcol
    have hcol' : colours (A' ++ [Letter.pair] ++ C') = colours a ++ colours c := by
      rw [← hcol]; simp [Letter.colour]
    -- Two caps and then the merge.
    have finish : ∀ {P Q : List Strand} {l₃ : Slices},
        Built (P ++ [single, single, single, single] ++ Q) g l₃ →
        P ++ Q = split (A' ++ [Letter.pair] ++ C') →
        SliceIso (S := extendedSignature) [] (l ++ [(a.length, .cap k)])
          (l₃ ++ [(P.length + 1, .cap single)] ++
          [(P.length, .cap single)] ++ mergeAll (A' ++ [Letter.pair] ++ C')) →
        Normal (colours a ++ colours c) (l ++ [(a.length, .cap k)]) := by
      intro P Q l₃ hb hPQ hiso
      have hb₁ : Built ((P ++ [single]) ++ [single, single] ++ ([single] ++ Q)) g l₃ := by
        simpa using hb
      rcases hb₁.cap_closure with hR | ⟨g₁, m₁, hm₁, hi₁, -⟩
      · refine .inl (IsRed.of_iso ((hR.append_right [(P.length, .cap single)]).append_right
          (mergeAll (A' ++ [Letter.pair] ++ C'))) ?_)
        simpa using hiso
      · have hb₂ : Built (P ++ [single, single] ++ Q) g₁ m₁ := by simpa using hm₁
        have hi₁' : SliceIso (S := extendedSignature) [] (l₃ ++ [(P.length + 1, .cap single)]) m₁ :=
          by simpa using hi₁
        have hiso' := hiso.trans (((hi₁'.append_right [(P.length, .cap single)])).append_right _)
        rcases hb₂.cap_closure with hR | ⟨g₂, m₂, hm₂, hi₂, -⟩
        · exact .inl ((hR.append_right _).of_iso hiso')
        · refine .inr ⟨_, g₂, m₂, hcol', hPQ ▸ hm₂, hiso'.trans ?_⟩
          simpa using hi₂.append_right (mergeAll (A' ++ [Letter.pair] ++ C'))
    have hml := iso_merge_letter (a := A') (c := C')
    rcases hcase with ⟨A, m, C, hb, hA, hC, hiso⟩ | ⟨A, m, C, hb, hA, hC, hiso⟩
    · have e := (SliceIso.exchange_apart A m C caps runs_mergeOp).append_left (p := l₂)
        (by simpa using hb.runs_eq)
      have hr₂ : run (S := extendedSignature) [] (l₂ ++ [(A.length + 1, .cap single),
          (A.length, .cap single)]) = some (split (A' ++ [Letter.pair] ++ C')) := by
        rw [runs_append (S := extendedSignature), hb.runs_eq]
        have := runs_shift caps A (m ++ [single, single] ++ C)
        simpa [shift, split, Letter.word, hA, hC] using this
      refine finish (P := A) (Q := m ++ [single, single] ++ C) (l₃ := l₂) (by simpa using hb)
        (by simp [split, Letter.word, hA, hC]) (hiso.trans ?_)
      have e' := (e.symm.append_right (mergeAll (A' ++ [Letter.bare] ++ C')))
      have hml' := hml.append_left hr₂
      simp only [shift_joinOp, Nat.add_zero, hA, List.length_append] at e' hml'
      simp [shift, Nat.add_comm, Nat.add_left_comm] at e' hml' ⊢
      exact e'.trans hml'
    · have e := (SliceIso.exchange_apart A m C runs_mergeOp caps).append_left (p := l₂)
        (by simpa using hb.runs_eq)
      have hr₂ : run (S := extendedSignature) [] (l₂ ++ [(A.length + 2 + m.length + 1, .cap single),
          (A.length + 2 + m.length, .cap single)]) =
            some (split (A' ++ [Letter.pair] ++ C')) := by
        rw [runs_append (S := extendedSignature), hb.runs_eq]
        have := runs_shift caps (A ++ [single, single] ++ m) C
        rw [show A.length + 2 + m.length = (A ++ [single, single] ++ m).length by simp; omega]
        simpa [shift, split, Letter.word, hA, hC] using this
      refine finish (P := A ++ [single, single] ++ m) (Q := C) (l₃ := l₂) (by simpa using hb)
        (by simp [split, Letter.word, hA, hC]) (hiso.trans ?_)
      have e' := (e.append_right (mergeAll (A' ++ [Letter.bare] ++ C')))
      have hml' := hml.append_left hr₂
      simp only [shift_joinOp, Nat.add_zero, hA] at e' hml'
      simp [shift, Nat.add_comm, Nat.add_left_comm] at e' hml' ⊢
      exact e'.trans hml'
  cases e₀ <;> cases e₁ <;> simp [Letter.colour] at h₀ h₁ <;> subst h₀ <;>
    first | (exact absurd h₁ (by decide)) | skip
  · exact direct ⟨rfl, rfl, rfl, rfl⟩
  · exact direct ⟨rfl, rfl, rfl, rfl⟩
  · -- a chord on the left, a vertex on the right
    have e := iso_mergeAll (a := a) (c := c) (o := [(0, .cap double)])
      (o' := forkOp 0 ++ [(1, .cap single), (0, .cap single)]) (b := [.bare, .pair]) (b' := [])
      hrun (by decide) (by
        simpa [mergeAll, split, Letter.word, shift_joinOp, shift_append] using merge_cap_left)
    have top' := top.trans (e.append_left h.runs_eq)
    have hb' : Built (split a ++ [double] ++ ([single, single] ++ split c)) f l' := by
      simpa [split, Letter.word] using h
    have hk : (split a ++ [double] ++ ([single, single] ++ split c))[(split a).length]? =
        some double := by simp
    have hk' := hb'.good.getElem?_apply hk
    have hne := hb'.good.matching.ne (split a).length (by simp)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨A, m, hA, hAl⟩ : ∃ A m, split a = A ++ [double] ++ m ∧
          A.length = f (split a).length := by
        have hk'' : (split a)[f (split a).length]? = some double := by
          rwa [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_left (by omega)] at hk'
        obtain ⟨hlt', hget⟩ := List.getElem?_eq_some_iff.1 hk''
        refine ⟨(split a).take (f (split a).length), (split a).drop (f (split a).length + 1),
          ?_, by simp; omega⟩
        conv_lhs => rw [← List.take_append_drop (f (split a).length) (split a),
          List.drop_eq_getElem_cons hlt', hget]
        simp
      obtain ⟨A', m', ha, hA', hm'⟩ := exists_bare_of_split hA
      have hb'' : Built (A ++ [double] ++ m ++ [double] ++ ([single, single] ++ split c)) f l' := by
        simpa [hA] using hb'
      have hfA : f A.length = A.length + 1 + m.length := by
        have := congrArg f hAl
        rw [hb'.good.matching.invol] at this
        rw [this, hA]
        simp; omega
      rcases (hb''.fork_band hfA).2 with hR | ⟨g, l₂, hb₂, hi₂⟩
      · refine .inl ((hR.append_right
          ([((split a).length + 1, .cap single), ((split a).length, .cap single)] ++
            mergeAll (a ++ c))).of_iso ?_)
        simpa [shift, forkOp, hA, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
          add_one_two] using top'
      · refine band (g := g) (l₂ := l₂) (A' := A') (C' := m' ++ c)
          (.inr ⟨A, m, split c, by simpa using hb₂, hA', by simp [hm'], ?_⟩) (by simp [ha])
        rw [show A' ++ [Letter.bare] ++ (m' ++ c) = a ++ c by simp [ha]]
        refine top'.trans (SliceIso.trans ?_ (hi₂.append_right _ |>.append_right _))
        simpa [shift, forkOp, hA, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
          add_one_two] using
          SliceIso.refl (S := extendedSignature) _ _
    · obtain ⟨m, C, hC, hml⟩ : ∃ m C, split c = m ++ [double] ++ C ∧
          (split a).length + 3 + m.length = f (split a).length := by
        have h3 : (split a).length + 3 ≤ f (split a).length := by
          by_contra hc
          rcases (show f (split a).length = (split a).length + 1 ∨
              f (split a).length = (split a).length + 2 by omega) with e | e <;>
            simp [e] at hk'
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h3
        have hk'' : (split c)[d]? = some double := by
          rw [hd, List.getElem?_append_right (by simp; omega)] at hk'
          rwa [List.getElem?_append_right (by simp; omega),
            show (split a).length + 3 + d - (split a ++ [double]).length -
              [single, single].length = d by simp; omega] at hk'
        obtain ⟨hlt', hget⟩ := List.getElem?_eq_some_iff.1 hk''
        refine ⟨(split c).take d, (split c).drop (d + 1), ?_, by simp; omega⟩
        conv_lhs => rw [← List.take_append_drop d (split c), List.drop_eq_getElem_cons hlt', hget]
        simp
      obtain ⟨m', C', hc, hm', hC'⟩ := exists_bare_of_split hC
      have hb'' : Built (split a ++ [double] ++ ([single, single] ++ m) ++ [double] ++ C) f l' := by
        simpa [hC] using hb'
      have hpos : (split a).length + 4 + m.length =
          (split a).length + 2 + ([single, single] ++ m).length := by simp; omega
      have hfA : f (split a).length = (split a).length + 1 + ([single, single] ++ m).length := by
        simp; omega
      rcases (hb''.fork_band hfA).1 with hR | ⟨g, l₂, hb₂, hi₂⟩
      · refine .inl ((hR.append_right
          ([((split a).length + 1, .cap single), ((split a).length, .cap single)] ++
            mergeAll (a ++ c))).of_iso ?_)
        simpa [shift, forkOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
          add_one_two] using top'
      · refine band (g := g) (l₂ := l₂) (A' := a ++ m') (C' := C')
          (.inl ⟨split a, m, C, by simpa using hb₂, by simp [hm'], hC', ?_⟩) (by simp [hc])
        rw [show (split a).length + 4 + m.length = _ from hpos]
        rw [show a ++ m' ++ [Letter.bare] ++ C' = a ++ c by simp [hc]]
        refine top'.trans (SliceIso.trans ?_ (hi₂.append_right _ |>.append_right _))
        simpa [shift, forkOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
          add_one_two] using
          SliceIso.refl (S := extendedSignature) _ _
  · -- a vertex on the left, a chord on the right
    have e := iso_mergeAll (a := a) (c := c) (o := [(0, .cap double)])
      (o' := forkOp 2 ++ [(1, .cap single), (0, .cap single)]) (b := [.pair, .bare]) (b' := [])
      hrun (by decide) (by simpa [mergeAll, split, Letter.word] using merge_cap_right)
    have top' := top.trans (e.append_left h.runs_eq)
    have hb' : Built (split a ++ [single, single] ++ [double] ++ split c) f l' := by
      simpa [split, Letter.word] using h
    have hk : (split a ++ [single, single] ++ [double] ++ split c)[(split a).length + 2]? =
        some double := by simp
    have hk' := hb'.good.getElem?_apply hk
    have hne := hb'.good.matching.ne ((split a).length + 2) (by simp)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨A, m, hA, hAl⟩ : ∃ A m, split a = A ++ [double] ++ m ∧
          A.length = f ((split a).length + 2) := by
        have h3 : f ((split a).length + 2) < (split a).length := by
          by_contra hc
          rcases (show f ((split a).length + 2) = (split a).length ∨
              f ((split a).length + 2) = (split a).length + 1 by omega) with e | e <;>
            simp [e] at hk'
        have hk'' : (split a)[f ((split a).length + 2)]? = some double := by
          rwa [List.getElem?_append_left (by simp; omega), List.getElem?_append_left
            (by simp; omega), List.getElem?_append_left h3] at hk'
        obtain ⟨hlt', hget⟩ := List.getElem?_eq_some_iff.1 hk''
        refine ⟨(split a).take (f ((split a).length + 2)),
          (split a).drop (f ((split a).length + 2) + 1), ?_, by simp; omega⟩
        conv_lhs => rw [← List.take_append_drop (f ((split a).length + 2)) (split a),
          List.drop_eq_getElem_cons hlt', hget]
        simp
      obtain ⟨A', m', ha, hA', hm'⟩ := exists_bare_of_split hA
      have hb'' : Built (A ++ [double] ++ (m ++ [single, single]) ++ [double] ++ split c) f l' := by
        simpa [hA] using hb'
      have hfA : f A.length = A.length + 1 + (m ++ [single, single]).length := by
        have := congrArg f hAl
        rw [hb'.good.matching.invol] at this
        rw [this, hA]
        simp; omega
      rcases (hb''.fork_band hfA).2 with hR | ⟨g, l₂, hb₂, hi₂⟩
      · refine .inl ((hR.append_right
          ([((split a).length + 1, .cap single), ((split a).length, .cap single)] ++
            mergeAll (a ++ c))).of_iso ?_)
        simpa [shift, forkOp, hA, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
          add_one_two] using top'
      · refine band (g := g) (l₂ := l₂) (A' := A') (C' := m' ++ c)
          (.inr ⟨A, m, split c, by simpa using hb₂, hA', by simp [hm'], ?_⟩) (by simp [ha])
        rw [show A' ++ [Letter.bare] ++ (m' ++ c) = a ++ c by simp [ha]]
        refine top'.trans (SliceIso.trans ?_ (hi₂.append_right _ |>.append_right _))
        simpa [shift, forkOp, hA, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
          add_one_two] using
          SliceIso.refl (S := extendedSignature) _ _
    · obtain ⟨m, C, hC, hml⟩ : ∃ m C, split c = m ++ [double] ++ C ∧
          (split a).length + 3 + m.length = f ((split a).length + 2) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
          (show (split a).length + 3 ≤ f ((split a).length + 2) by omega)
        have hk'' : (split c)[d]? = some double := by
          rw [hd, List.getElem?_append_right (by simp)] at hk'
          rwa [show (split a).length + 3 + d - (split a ++ [single, single] ++ [double]).length
            = d by simp] at hk'
        obtain ⟨hlt', hget⟩ := List.getElem?_eq_some_iff.1 hk''
        refine ⟨(split c).take d, (split c).drop (d + 1), ?_, by simp; omega⟩
        conv_lhs => rw [← List.take_append_drop d (split c), List.drop_eq_getElem_cons hlt', hget]
        simp
      obtain ⟨m', C', hc, hm', hC'⟩ := exists_bare_of_split hC
      have hb'' : Built ((split a ++ [single, single]) ++ [double] ++ m ++ [double] ++ C) f l' := by
        simpa [hC] using hb'
      have hpos : (split a).length + 4 + m.length =
          (split a ++ [single, single]).length + 2 + m.length := by simp
      have hfA : f (split a ++ [single, single]).length =
          (split a ++ [single, single]).length + 1 + m.length := by
        simp; omega
      rcases (hb''.fork_band hfA).1 with hR | ⟨g, l₂, hb₂, hi₂⟩
      · refine .inl ((hR.append_right
          ([((split a).length + 1, .cap single), ((split a).length, .cap single)] ++
            mergeAll (a ++ c))).of_iso ?_)
        simpa [shift, forkOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
          add_one_two] using top'
      · refine band (g := g) (l₂ := l₂) (A' := a ++ m') (C' := C')
          (.inl ⟨split a, m, C, by simpa using hb₂, by simp [hm'], hC', ?_⟩) (by simp [hc])
        rw [show (split a).length + 4 + m.length = _ from hpos]
        rw [show a ++ m' ++ [Letter.bare] ++ C' = a ++ c by simp [hc]]
        refine top'.trans (SliceIso.trans ?_ (hi₂.append_right _ |>.append_right _))
        simpa [shift, forkOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
          add_one_two] using
          SliceIso.refl (S := extendedSignature) _ _
  · -- two vertices
    have hH : IsRed (split [Letter.pair, Letter.pair])
        (mergeAll [Letter.pair, Letter.pair] ++ [(0, .cap double)]) := by
      refine isRed_merge_cap.of_iso ?_
      have e := (SliceIso.exchange_list runs_mergeOp runs_mergeOp).append_right
        [(0, Piece.cap double)]
      simpa [mergeAll, split, Letter.word, shift_joinOp, shift_append] using e
    exact .inl (((isRed_mergeAll (a := a) (c := c) hrun hH).append_left h.runs_eq).of_iso top)

/-- Every web from the empty word has a normal form or an elliptic picture. -/
theorem normal_of_run {x : List Strand} {l : Slices}
    (h : run (S := extendedSignature) [] l = some x) : Normal x l := by
  induction l using List.reverseRecOn generalizing x with
  | nil =>
    obtain rfl := Option.some.inj h
    exact .inr ⟨[], id, [], rfl, .nil, .refl _ _⟩
  | append_singleton l s ih =>
    rw [runs_append (S := extendedSignature)] at h
    obtain ⟨y, hy, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨i, p⟩ := s
    obtain ⟨z, hz, he⟩ := Option.bind_eq_some_iff.1 hs
    obtain rfl := Option.some.inj he
    obtain ⟨u, v, rfl, rfl, rfl⟩ := exists_of_step hz
    rcases ih hy with hR | ⟨ls, f, l', hls, hb, hi⟩
    · exact .inl (hR.append_right _)
    obtain ⟨ab, c, rfl, hab, rfl⟩ := List.map_eq_append_iff.1 hls
    obtain ⟨a, b, rfl, rfl, hbp⟩ := List.map_eq_append_iff.1 hab
    have hlen : (List.map Letter.colour a).length = a.length := List.length_map ..
    rw [hlen]
    -- New ends from a change on the empty word.
    have source : ∀ {b' : List Letter} {o' : Slices}, p.dom = [] → colours b' = p.cod →
        run (S := extendedSignature) [] o' = some (split b') →
        SliceIso (S := extendedSignature) [] [(0, p)] (o' ++ mergeAll b') →
        (Built (split a ++ split c) f l' → Reduces (split a ++ split b' ++ split c)
          (l' ++ shift (split a).length o') (l'.length + o'.length)) →
        Normal (colours a ++ p.cod ++ colours c) (l ++ [(a.length, p)]) := by
      intro b' o' hdom hcod hro hiso hred
      obtain rfl : b = [] := by simpa [hdom] using hbp
      have e := iso_mergeAll (a := a) (b := []) (b' := b') (c := c) (o := [(0, p)]) (o' := o')
        (by simpa [runs_cons, step, hdom] using hcod.symm) hro
        (by simpa [mergeAll, split] using hiso)
      have top : SliceIso (S := extendedSignature) [] (l ++ [(a.length, p)])
          (l' ++ shift (split a).length o' ++ mergeAll (a ++ b' ++ c)) := by
        refine (hi.append_right _).trans ?_
        simpa [shift] using e.append_left hb.runs_eq
      rcases hred (by simpa using hb) with hR | ⟨g, l₂, hb₂, hi₂, -⟩
      · exact .inl ((hR.append_right _).of_iso top)
      · exact .inr ⟨_, g, l₂, by simp [hcod], by simpa using hb₂,
          top.trans (hi₂.append_right _)⟩
    have twoCups : ∀ {b' : List Letter} {i j : ℕ},
        split b' = [single, single, single, single] → (i = 0 ∧ (j = 1 ∨ j = 2)) →
        Built (split a ++ split c) f l' → Reduces (split a ++ split b' ++ split c)
          (l' ++ shift (split a).length [(i, .cup single), (j, .cup single)]) (l'.length + 2) := by
      rintro b' i j hb' ⟨rfl, hj⟩ hbu
      refine .inr ?_
      rw [hb']
      rcases hj with rfl | rfl
      · have hb₁ : Built ((split a ++ [single]) ++ ([single] ++ split c)) (ins (split a).length f)
            (l' ++ [((split a).length, .cup single)]) := by simpa using hbu.cup single
        exact ⟨_, _, by simpa using hb₁.cup single,
          by simpa [shift] using SliceIso.refl (S := extendedSignature) _ _,
          by simp⟩
      · have hb₁ := hbu.cup single
        exact ⟨_, _, by simpa using hb₁.cup single,
          by simpa [shift] using SliceIso.refl (S := extendedSignature) _ _,
          by simp⟩
    rcases p with k | k | v
    · refine source (b' := cond k [Letter.bare, Letter.bare] [Letter.single, Letter.single])
        (o' := [(0, .cup k)]) rfl (by cases k <;> rfl) (by cases k <;> decide)
        (by cases k <;> simpa [mergeAll] using SliceIso.refl (S := extendedSignature) _ _)
        fun hbu => ?_
      refine .inr ⟨ins (split a).length f, _, ?_,
        by simpa [shift] using SliceIso.refl (S := extendedSignature) _ _, by simp⟩
      cases k <;> simpa [split, Letter.word] using hbu.cup _
    · simpa [Piece.cod] using normal_cap rfl hbp hb hi
    · rcases v with _ | i
      · refine source (b' := [.single, .single, .single, .single])
          (o' := [(0, .cup single), (2, .cup single)] ++ crossOp 1) rfl rfl (by decide)
          (by simpa [mergeAll] using vertex_none) fun hbu => ?_
        have hb₁ := hbu.cup single
        have hb₂ := hb₁.cup single
        have h₃ := hb₂.cross_closure (i := (split a).length + 1) (by simp)
          (by simp [Nat.add_assoc])
        simpa [shift, joinOp, split, Letter.word, Nat.add_assoc] using h₃
      · fin_cases i
        · exact source (b' := [.single, .single, .pair])
            (o' := [(0, .cup single), (1, .cup single)]) rfl rfl (by decide)
            (by simpa [mergeAll, shift_joinOp, shift_shift] using vertex_zero)
            (twoCups rfl ⟨rfl, .inl rfl⟩)
        · exact source (b' := [.single, .pair, .single])
            (o' := [(0, .cup single), (2, .cup single)]) rfl rfl (by decide)
            (by simpa [mergeAll, shift_joinOp, shift_shift] using vertex_one)
            (twoCups rfl ⟨rfl, .inr rfl⟩)
        · exact source (b' := [.pair, .single, .single])
            (o' := [(0, .cup single), (1, .cup single)]) rfl rfl (by decide)
            (by simpa [mergeAll, shift_joinOp, shift_shift] using vertex_two)
            (twoCups rfl ⟨rfl, .inl rfl⟩)

end Skein.B2
