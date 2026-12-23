/-
The induction step for pieces on grown A2 webs.
-/
import Canon.Lemmas.Skein.Spider.A2.Extend

/-!
# The induction step

A cap, a join or an H-shaped piece on a grown web is moved below the last reduction of the path if
the two do not meet. The total number of vertices or the number of ends then drops.

## Main definitions

* `Skein.A2Layers.Piece`: the three pieces with two lower ends.
* `Skein.A2Layers.ClosedBelow`: all smaller grown webs with a piece are good.

## Main results

* `Skein.A2Layers.Grow.good_disjoint_left`, `Skein.A2Layers.Grow.good_disjoint_right`: a piece
  away from a reduction.
-/

noncomputable section

namespace Skein.A2Layers

/-- The pieces with two lower ends. -/
inductive Piece : List Bool → List Layer → Prop
  | cap (x : Bool) : Piece [x, !x] [(0, .cap x)]
  | join (x : Bool) : Piece [x, x] (join 0 x)
  | hPiece (x : Bool) : Piece [!x, x] (hPiece 0 x)

/-- A piece fits and keeps the number of ends only if it is H-shaped. -/
theorem Piece.exists_cod {d : List Bool} {P : List Layer} (h : Piece d P) :
    ∃ d', exec d P = some d' ∧
      (d'.length < d.length ∨ ∃ x, d = [!x, x] ∧ d' = [x, !x] ∧ P = A2Layers.hPiece 0 x) := by
  cases h with
  | cap x => exact ⟨[], by cases x <;> rfl, .inl (by simp)⟩
  | join x => exact ⟨[!x], by cases x <;> rfl, .inl (by simp)⟩
  | hPiece x => exact ⟨[x, !x], by cases x <;> rfl, .inr ⟨x, rfl, rfl, rfl⟩⟩

/-- A piece has two lower ends. -/
theorem Piece.length_eq {d : List Bool} {P : List Layer} (h : Piece d P) : d.length = 2 := by
  cases h <;> rfl

/-- All grown webs with a piece that are smaller than given bounds are good. -/
def ClosedBelow (V n : ℕ) : Prop :=
  ∀ (a σ c : List End) (g : List Layer) (d : List Bool) (P : List Layer),
    Grow (a ++ σ ++ c) g → Piece d P → letters σ = d →
      (vertices g + vertices P < V ∨
        (vertices g + vertices P = V ∧ (a ++ σ ++ c).length < n)) →
      Good (g ++ shift a.length P)

/-- The size of a reduction. -/
theorem Rule.vertices_or {pre out : List End} {p : List Layer} (h : Rule pre out p) :
    pre.length ≤ out.length ∧ (0 < vertices p ∨ pre.length < out.length) := by
  cases h <;> simp

/-- A reduction read backwards, or a smaller piece, on a grown web. -/
theorem Grow.good_extend {V n : ℕ} (H : ClosedBelow V n) {pre out σ u v : List End}
    {p g : List Layer} (hr : Rule pre out p) (hg : Grow (u ++ σ ++ v) g)
    (hl : letters σ = letters pre)
    (hs : σ = pre ∨ (vertices g + vertices p ≤ V ∧ (u ++ σ ++ v).length < n)) :
    Good (g ++ A2Layers.shift u.length p) := by
  rcases hs with rfl | ⟨hV, hn⟩
  · exact (hg.extend hr).good
  · cases hr with
    | fork x a b c =>
      obtain ⟨⟨y, j⟩, rfl⟩ : ∃ e, σ = [e] :=
        List.length_eq_one_iff.1 (by simpa using congrArg List.length hl)
      obtain rfl : y = !x := by simpa using hl
      obtain ⟨a', b', hr⟩ := exists_rule_fork x j
      exact (hg.extend hr).good
    | cup x =>
      obtain rfl : σ = [] := by simpa using hl
      exact (hg.extend (Rule.cup x)).good
    | hPiece x a b a' b' =>
      refine H u σ v g [!x, x] _ hg (Piece.hPiece x) (by simpa using hl) ?_
      rcases hV.lt_or_eq with h | h
      · exact .inl h
      · exact .inr ⟨h, hn⟩

/-- A piece to the right of a reduction moves below it. -/
theorem Grow.good_disjoint_left {a out pre m σ v : List End} {p g : List Layer} {d : List Bool}
    {P : List Layer} (hg : Grow (a ++ out ++ (m ++ σ ++ v)) g) (hr : Rule pre out p)
    (hP : Piece d P) (hσ : letters σ = d)
    (H : ClosedBelow (vertices g + vertices P) (a ++ out ++ (m ++ σ ++ v)).length) :
    Good (g ++ A2Layers.shift (a ++ out ++ m).length P) := by
  obtain ⟨d', hd', hc⟩ := hP.exists_cod
  obtain ⟨g₀, hg₀, hi⟩ := hg.exists_split hr
  obtain ⟨hlen, hsmall⟩ := hr.vertices_or
  have hV : vertices g = vertices g₀ + vertices p := by simpa using hi.vertices_eq
  have hm : exec (letters (m ++ σ)) (A2Layers.shift m.length P) = some (letters m ++ d') := by
    simpa [letters, hσ] using exec_shift hd' (letters m) []
  have hx : Iso (letters (pre ++ (m ++ σ))) (p ++ A2Layers.shift (out.length + m.length) P)
      (A2Layers.shift (pre.length + m.length) P ++ p) := by
    simpa [letters, shift_shift] using Iso.exchange_list hr.exec_eq hm
  have hi₂ : Iso [] (g ++ A2Layers.shift (a ++ out ++ m).length P)
      (g₀ ++ A2Layers.shift (a ++ pre ++ m).length P ++ A2Layers.shift a.length p) := by
    have h₁ := Grow.iso_local (a := a) (σ := pre ++ (m ++ σ)) (c := v) (g := g₀)
      (by simpa [List.append_assoc] using hg₀) hx
    refine (hi.append_right _).trans ?_
    simpa [shift_append, shift_shift, List.append_assoc, Nat.add_assoc] using h₁
  refine Good.of_iso ?_ hi₂
  have hsz : (a ++ pre ++ m ++ σ ++ v).length ≤ (a ++ out ++ (m ++ σ ++ v)).length := by
    simp only [List.length_append]; omega
  have h₀ : Good (g₀ ++ A2Layers.shift (a ++ pre ++ m).length P) := by
    refine H (a ++ pre ++ m) σ v g₀ d P (by simpa [List.append_assoc] using hg₀) hP hσ ?_
    rcases hsmall with h | h
    · exact .inl (by omega)
    · rcases Nat.eq_zero_or_pos (vertices p) with h' | h'
      · exact .inr ⟨by omega, by simp only [List.length_append]; omega⟩
      · exact .inl (by omega)
  rw [show a.length = (letters a).length by simp]
  refine h₀.append (d := letters pre) (c := letters m ++ d' ++ letters v) ?_ ?_
  · rw [exec_append, hg₀.exec_eq, Option.bind_some]
    simpa [letters, hσ, List.append_assoc] using
      exec_shift hd' (letters (a ++ pre ++ m)) (letters v)
  · intro u' σ' v' g' hg' hu hσ' hv' hVg hig
    refine Grow.good_extend H hr hg' hσ' ?_
    rcases hc with hc | ⟨x, rfl, rfl, rfl⟩
    · refine .inr ⟨?_, ?_⟩
      · simp only [hVg, vertices_append, vertices_shift]; omega
      · have h₁ : u'.length = a.length := by simpa using congrArg List.length hu
        have h₂ : σ'.length = pre.length := by simpa using congrArg List.length hσ'
        have h₃ := congrArg List.length hv'
        have h₄ : σ.length = d.length := by simpa using congrArg List.length hσ
        simp only [List.length_map, List.length_append] at h₃ ⊢
        omega
    · obtain ⟨m', σ'', v'', rfl, hm', hσ'', hv''⟩ := exists_of_letters_eq hv'
      obtain ⟨⟨y, c⟩, ⟨z, e⟩, rfl⟩ : ∃ e f, σ = [e, f] :=
        List.length_eq_two.1 (by simpa using congrArg List.length hσ)
      obtain ⟨rfl, rfl⟩ : y = (!x) ∧ z = x := by simpa using hσ
      obtain ⟨h₁, -⟩ := Grow.eq_outside_hPiece (u := a ++ pre ++ m) (v := v)
        (u' := u' ++ σ' ++ m') (σ' := σ'') (v' := v'') (c := c) (d := e) (g := g₀) (g' := g')
        (by simpa [List.append_assoc] using hg₀) (by simpa [List.append_assoc] using hg')
        (by simp [letters, hu, hσ', hm']) (by simpa using congrArg List.length hσ'')
        hv''.symm hig
      have hl₁ : a.length = u'.length := by simpa using congrArg List.length hu.symm
      have hl₂ : pre.length = σ'.length := by simpa using congrArg List.length hσ'.symm
      simp only [List.append_assoc] at h₁
      exact .inl (List.append_inj_left (List.append_inj_right h₁ hl₁) hl₂).symm

/-- A piece to the left of a reduction moves below it. -/
theorem Grow.good_disjoint_right {u σ m out pre c : List End} {p g : List Layer} {d : List Bool}
    {P : List Layer} (hg : Grow ((u ++ σ ++ m) ++ out ++ c) g) (hr : Rule pre out p)
    (hP : Piece d P) (hσ : letters σ = d)
    (H : ClosedBelow (vertices g + vertices P) ((u ++ σ ++ m) ++ out ++ c).length) :
    Good (g ++ A2Layers.shift u.length P) := by
  obtain ⟨d', hd', hc⟩ := hP.exists_cod
  obtain ⟨g₀, hg₀, hi⟩ := hg.exists_split hr
  obtain ⟨hlen, hsmall⟩ := hr.vertices_or
  have hV : vertices g = vertices g₀ + vertices p := by simpa using hi.vertices_eq
  have hm : exec (letters (m ++ pre)) (A2Layers.shift m.length p) =
      some (letters m ++ letters out) := by
    simpa [letters] using exec_shift hr.exec_eq (letters m) []
  have hx : Iso (letters (σ ++ (m ++ pre))) (A2Layers.shift (σ.length + m.length) p ++ P)
      (P ++ A2Layers.shift (d'.length + m.length) p) := by
    have h : σ.length = d.length := by simpa using congrArg List.length hσ
    simpa [letters, shift_shift, hσ, h] using (Iso.exchange_list hd' hm).symm
  have hi₂ : Iso [] (g ++ A2Layers.shift u.length P)
      (g₀ ++ A2Layers.shift u.length P ++
        A2Layers.shift (letters u ++ d' ++ letters m).length p) := by
    have h₁ := Grow.iso_local (a := u) (σ := σ ++ (m ++ pre)) (c := c) (g := g₀)
      (by simpa [List.append_assoc] using hg₀) hx
    refine (hi.append_right _).trans ?_
    simpa [shift_append, shift_shift, List.append_assoc, Nat.add_assoc] using h₁
  refine Good.of_iso ?_ hi₂
  have h₀ : Good (g₀ ++ A2Layers.shift u.length P) := by
    refine H u σ (m ++ pre ++ c) g₀ d P (by simpa [List.append_assoc] using hg₀) hP hσ ?_
    rcases hsmall with h | h
    · exact .inl (by omega)
    · rcases Nat.eq_zero_or_pos (vertices p) with h' | h'
      · exact .inr ⟨by omega, by simp only [List.length_append]; omega⟩
      · exact .inl (by omega)
  refine h₀.append (d := letters pre) (c := letters c) ?_ ?_
  · rw [exec_append, hg₀.exec_eq, Option.bind_some]
    simpa [letters, hσ, List.append_assoc] using
      exec_shift hd' (letters u) (letters (m ++ pre ++ c))
  · intro u' σ' v' g' hg' hu hσ' hv' hVg hig
    refine Grow.good_extend H hr hg' hσ' ?_
    rcases hc with hc | ⟨x, rfl, rfl, rfl⟩
    · refine .inr ⟨?_, ?_⟩
      · simp only [hVg, vertices_append, vertices_shift]; omega
      · have h₂ : σ'.length = pre.length := by simpa using congrArg List.length hσ'
        have h₃ : v'.length = c.length := by simpa using congrArg List.length hv'
        have h₄ : σ.length = d.length := by simpa using congrArg List.length hσ
        have h₅ := congrArg List.length hu
        simp only [List.length_map, List.length_append] at h₅ ⊢
        omega
    · obtain ⟨u'', σ'', m', rfl, hu'', hσ'', hm'⟩ := exists_of_letters_eq hu
      obtain ⟨⟨y, i⟩, ⟨z, j⟩, rfl⟩ : ∃ e f, σ = [e, f] :=
        List.length_eq_two.1 (by simpa using congrArg List.length hσ)
      obtain ⟨rfl, rfl⟩ : y = (!x) ∧ z = x := by simpa using hσ
      obtain ⟨-, h₁⟩ := Grow.eq_outside_hPiece (u := u) (v := m ++ pre ++ c)
        (u' := u'') (σ' := σ'') (v' := m' ++ σ' ++ v') (c := i) (d := j) (g := g₀) (g' := g')
        (by simpa [List.append_assoc] using hg₀) (by simpa [List.append_assoc] using hg')
        hu''.symm (by simpa using congrArg List.length hσ'')
        (by simp [letters, hv', hσ', hm']) hig
      have hl₁ : m.length = m'.length := by simpa using congrArg List.length hm'.symm
      have hl₂ : pre.length = σ'.length := by simpa using congrArg List.length hσ'.symm
      simp only [List.append_assoc] at h₁
      exact .inl (List.append_inj_left (List.append_inj_right h₁ hl₁) hl₂).symm

end Skein.A2Layers
