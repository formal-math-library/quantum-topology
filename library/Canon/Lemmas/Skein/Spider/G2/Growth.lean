/-
The growth of layered G2 webs from weight paths.
-/
import Canon.Lemmas.Skein.Spider.G2.Features
import Canon.Lemmas.Skein.Spider.G2.Paths

/-!
# Growth of webs

A path that returns to zero is reduced step by step to the empty path.  Undoing the steps gives
a list of layers, the grown web of the path.  Its isotopy class does not depend on the choice of
the steps: two steps on disjoint pairs commute, and two steps that share a state meet again
after one more step on each side.

## Main definitions

* `Skein.G2Layers.piece`: the arc, fork or H-shaped piece on given many strands.
* `Skein.G2Layers.Step`: one reduction inside a path.
* `Skein.G2Layers.Grow`: the grown webs of a path.

## Main results

* `Skein.G2Layers.exists_grow`: every returning path has a grown web.
* `Skein.G2Layers.Grow.iso`: the grown web is unique up to isotopy.
* `Skein.G2Layers.Grow.exists_split`: it grows by every possible last step.
* `Skein.G2Layers.Grow.extend`: a reduction read backwards.
-/

namespace Skein.G2Layers

open PlanarWebSignature
open G2 (Label Fits fits_append)

attribute [local simp] shift_shift

/-- The piece on `k` strands that has two upper ends: an arc, a fork or an H-shaped piece. -/
def piece : ℕ → List Layer
  | 0 => [(0, .cup ())]
  | 1 => fork 0
  | _ => hPiece 0

/-- The piece of a reduction fits. -/
theorem exec_piece {e f : Label} {l : List Label} (h : pre e f = some l) :
    exec l.length (piece l.length) = some 2 := by
  have := length_pre h
  match hl : l.length, this with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

/-- The vertices of a piece. -/
theorem vertices_piece {e f : Label} {l : List Label} (h : pre e f = some l) :
    vertices (piece l.length) = l.length := by
  have := length_pre h
  match hl : l.length, this with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

/-- One reduction inside a path, from the second path to the first. -/
inductive Step : List Label → List Label → List Layer → Prop
  | mk (a c : List Label) {e f : Label} {l : List Label} (h : pre e f = some l) :
      Step (a ++ l ++ c) (a ++ [e, f] ++ c) (shift a.length (piece l.length))

/-- A reduction stays one inside a longer path. -/
theorem Step.context {ρ σ : List Label} {q : List Layer} (h : Step ρ σ q) (u v : List Label) :
    Step (u ++ ρ ++ v) (u ++ σ ++ v) (shift u.length q) := by
  cases h with
  | mk a c h => simpa [shift_shift] using Step.mk (u ++ a) (c ++ v) h

/-- The layers of a reduction fit. -/
theorem Step.exec_eq {ρ σ : List Label} {q : List Layer} (h : Step ρ σ q) :
    exec ρ.length q = some σ.length := by
  cases h with
  | mk a c h =>
    simpa [Nat.add_assoc, Nat.add_comm 2] using exec_shift (exec_piece h) a.length c.length

/-- A path is a path before a reduction exactly if it is one after it. -/
theorem Step.fits {ρ σ : List Label} {q : List Layer} (h : Step ρ σ q) :
    Fits 0 ρ 0 ↔ Fits 0 σ 0 := by
  cases h with
  | mk a c h =>
    simp only [fits_append]
    constructor <;> rintro ⟨m, ⟨n, ha, hl⟩, hc⟩
    · exact ⟨m, ⟨n, ha, (fits_pre h (ha.nonneg le_rfl)).1 hl⟩, hc⟩
    · exact ⟨m, ⟨n, ha, (fits_pre h (ha.nonneg le_rfl)).2 hl⟩, hc⟩

/-- A reduction makes a path smaller. -/
theorem Step.smaller {ρ σ : List Label} {q : List Layer} (h : Step ρ σ q) :
    ρ.length < σ.length ∨ (ρ.length = σ.length ∧ moment ρ < moment σ) := by
  cases h with
  | mk a c h =>
    rcases (length_pre h).lt_or_eq with h₁ | h₁
    · exact .inl (by simp; omega)
    · exact .inr ⟨by simp [h₁]; omega, moment_pre_lt h h₁ a c⟩

/-- The grown webs of a path. -/
inductive Grow : List Label → List Layer → Prop
  | nil : Grow [] []
  | step {ρ σ : List Label} {g q : List Layer} : Grow ρ g → Step ρ σ q → Grow σ (g ++ q)

/-- The states of a grown web are a path. -/
theorem Grow.fits {π : List Label} {g : List Layer} (h : Grow π g) : Fits 0 π 0 := by
  induction h with
  | nil => rfl
  | step _ hs ih => exact hs.fits.1 ih

/-- The grown web has one end for each state. -/
theorem Grow.exec_eq {π : List Label} {g : List Layer} (h : Grow π g) :
    exec 0 g = some π.length := by
  induction h with
  | nil => rfl
  | step _ hs ih => exact exec_append_some ih hs.exec_eq

/-- The empty path grows the empty web only. -/
theorem Grow.eq_nil {g : List Layer} (h : Grow [] g) : g = [] := by
  generalize hπ : ([] : List Label) = π at h
  cases h with
  | nil => rfl
  | step _ hs =>
    cases hs with
    | mk a c h => simp at hπ

/-- Every returning path has a grown web. -/
theorem exists_grow (π : List Label) (hf : Fits 0 π 0) : ∃ g, Grow π g := by
  by_cases hπ : π = []
  · exact ⟨[], hπ ▸ .nil⟩
  · obtain ⟨a, e, f, c, l, he, h⟩ := exists_pre hπ hf
    have hs : Step (a ++ l ++ c) π (shift a.length (piece l.length)) := by
      rw [he, show a ++ e :: f :: c = a ++ [e, f] ++ c by simp]
      exact Step.mk a c h
    have hm := hs.smaller
    obtain ⟨g, hg⟩ := exists_grow _ (hs.fits.2 hf)
    exact ⟨_, hg.step hs⟩
termination_by (π.length, moment π)
decreasing_by
  rcases hm with h₁ | ⟨h₁, h₂⟩
  · exact Prod.Lex.left _ _ h₁
  · exact h₁ ▸ Prod.Lex.right _ h₂

/-- Two reductions that share a state: the pair left over by each of them reduces again. -/
theorem pre_pre {e f o : Label} {l m : List Label} (h : pre e f = some l)
    (h' : pre f o = some m) :
    ∃ b c, l = l.dropLast ++ [b] ∧ m = c :: m.tail ∧
      pre b o = some m.tail ∧ pre e c = some l.dropLast := by
  fin_cases e <;> fin_cases f <;> simp [pre] at h <;> subst h <;>
    fin_cases o <;> simp [pre] at h' <;> subst h' <;> exact ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- Two reductions that share a state meet again after one more step on each side. -/
theorem overlap {e f o : Label} {l m : List Label} (h : pre e f = some l)
    (h' : pre f o = some m) :
    ∃ ρ q q', Step ρ (l ++ [o]) q ∧ Step ρ (e :: m) q' ∧
      Iso ρ.length (q ++ piece l.length) (q' ++ shift 1 (piece m.length)) := by
  have hl := length_pre h
  have hm := length_pre h'
  obtain ⟨b, c, el, em, h₁, h₂⟩ := pre_pre h h'
  match l, hl, m, hm with
  | [], _, _, _ => simp at el
  | _, _, [], _ => simp at em
  | [b'], _, [c'], _ =>
    obtain rfl : b' = b := by simpa using el
    obtain rfl : c' = c := by simpa using em
    refine ⟨[], piece 0, piece 0, ?_, ?_, ?_⟩
    · simpa using Step.mk [] [] h₁
    · simpa using Step.mk [] [] h₂
    · simpa [piece, shift_fork] using cup_fork
  | [b'], _, [c', d], _ =>
    obtain rfl : b' = b := by simpa using el
    obtain rfl : c' = c := by simpa using em
    refine ⟨[d], piece 1, piece 0, ?_, ?_, ?_⟩
    · simpa using Step.mk [] [] h₁
    · simpa using Step.mk [] [d] h₂
    · simpa [piece, shift_hPiece] using cup_hPiece_left.symm
  | [a, b'], _, [c'], _ =>
    obtain rfl : b' = b := by simpa using el
    obtain rfl : c' = c := by simpa using em
    refine ⟨[a], shift 1 (piece 0), piece 1, ?_, ?_, ?_⟩
    · simpa using Step.mk [a] [] h₁
    · simpa using Step.mk [] [] h₂
    · simpa [piece, shift, shift_fork, fork] using cup_hPiece_right
  | [a, b'], _, [c', d], _ =>
    obtain rfl : b' = b := by simpa using el
    obtain rfl : c' = c := by simpa using em
    refine ⟨[a, d], shift 1 (piece 1), piece 1, ?_, ?_, ?_⟩
    · simpa using Step.mk [a] [] h₁
    · simpa using Step.mk [] [d] h₂
    · simpa [piece, shift_fork, shift_hPiece] using fork_hPiece

/-- Two reductions of one path meet again. -/
theorem Step.join {σ π₁ π₂ : List Label} {q₁ q₂ : List Layer} (s₁ : Step π₁ σ q₁)
    (s₂ : Step π₂ σ q₂) :
    (π₁ = π₂ ∧ q₁ = q₂) ∨ ∃ ρ r₁ r₂, Step ρ π₁ r₁ ∧ Step ρ π₂ r₂ ∧
      Iso ρ.length (r₁ ++ q₁) (r₂ ++ q₂) := by
  generalize hσ : σ = σ' at s₂
  cases s₁ with
  | @mk u₁ v₁ e f l₁ k₁ =>
  cases s₂ with
  | @mk u₂ v₂ e' f' l₂ k₂ =>
  wlog hle : u₁.length ≤ u₂.length generalizing u₁ v₁ e f l₁ u₂ v₂ e' f' l₂
  · rcases this u₂ v₂ k₂ u₁ v₁ k₁ hσ.symm (by omega) with
      ⟨hπ, hq⟩ | ⟨ρ, r₁, r₂, s₁, s₂, hi⟩
    · exact .inl ⟨hπ.symm, hq.symm⟩
    · exact .inr ⟨ρ, r₂, r₁, s₂, s₁, hi.symm⟩
  simp only [List.append_assoc] at hσ
  obtain ⟨d, rfl⟩ : ∃ d, u₂ = u₁ ++ d := by
    have := congrArg (List.take u₁.length) hσ
    rw [List.take_left, List.take_append_of_le_length hle] at this
    exact ⟨u₂.drop u₁.length, by
      conv_lhs => rw [← List.take_append_drop u₁.length u₂, ← this]⟩
  rw [List.append_assoc, List.append_cancel_left_eq] at hσ
  obtain _ | ⟨d₀, _ | ⟨d₁, d⟩⟩ := d
  · obtain ⟨rfl, rfl, rfl⟩ : e = e' ∧ f = f' ∧ v₁ = v₂ := by simpa using hσ
    obtain rfl : l₁ = l₂ := Option.some.inj (k₁.symm.trans k₂)
    exact .inl ⟨by simp, by simp⟩
  · obtain ⟨rfl, rfl, rfl⟩ : e = d₀ ∧ f = e' ∧ v₁ = f' :: v₂ := by simpa using hσ
    obtain ⟨ρ, q, q', s, s', hi⟩ := overlap k₁ k₂
    refine .inr ⟨u₁ ++ ρ ++ v₂, shift u₁.length q, shift u₁.length q', ?_, ?_, ?_⟩
    · simpa using s.context u₁ v₂
    · simpa using s'.context u₁ v₂
    · simpa [shift_append, Nat.add_assoc] using hi.shift u₁.length v₂.length
  · obtain ⟨rfl, rfl, rfl⟩ : e = d₀ ∧ f = d₁ ∧ v₁ = d ++ e' :: f' :: v₂ := by simpa using hσ
    refine .inr ⟨u₁ ++ l₁ ++ d ++ l₂ ++ v₂, shift (u₁ ++ l₁ ++ d).length (piece l₂.length),
      shift u₁.length (piece l₁.length), ?_, ?_, ?_⟩
    · simpa [List.append_assoc] using Step.mk (u₁ ++ l₁ ++ d) v₂ k₂
    · simpa [List.append_assoc] using Step.mk u₁ (d ++ l₂ ++ v₂) k₁
    · have hb := exec_shift (exec_piece k₂) d.length 0
      have hi := (Iso.exchange_list (exec_piece k₁) hb).shift u₁.length v₂.length
      simpa [shift_append, Nat.add_assoc, Nat.add_comm 2] using hi.symm

/-- The grown web of a path is unique up to isotopy. -/
theorem Grow.iso {π : List Label} {g g' : List Layer} (h : Grow π g) (h' : Grow π g') :
    Iso 0 g g' := by
  by_cases hπ : π = []
  · subst hπ
    rw [h.eq_nil, h'.eq_nil]
    exact .refl _ _
  · cases h with
    | nil => exact absurd rfl hπ
    | @step π₁ _ l₁ q₁ g₁ s₁ =>
      cases h' with
      | nil => exact absurd rfl hπ
      | @step π₂ _ l₂ q₂ g₂ s₂ =>
        have hm₁ := s₁.smaller
        rcases s₁.join s₂ with ⟨rfl, rfl⟩ | ⟨ρ, r₁, r₂, t₁, t₂, hi⟩
        · exact (Grow.iso g₁ g₂).append_right q₁
        · have hm₂ := s₂.smaller
          obtain ⟨l₀, g₀⟩ := exists_grow ρ (t₁.fits.2 g₁.fits)
          have i₁ := (Grow.iso g₁ (g₀.step t₁)).append_right q₁
          have i₂ := (Grow.iso g₂ (g₀.step t₂)).append_right q₂
          have i₀ := hi.append_left g₀.exec_eq
          simp only [← List.append_assoc] at i₀
          exact i₁.trans (i₀.trans i₂.symm)
termination_by (π.length, moment π)
decreasing_by
  all_goals
    first
      | (rcases hm₁ with h₁ | ⟨h₁, h₂⟩
         · exact Prod.Lex.left _ _ h₁
         · exact h₁ ▸ Prod.Lex.right _ h₂)
      | (rcases hm₂ with h₁ | ⟨h₁, h₂⟩
         · exact Prod.Lex.left _ _ h₁
         · exact h₁ ▸ Prod.Lex.right _ h₂)

/-- A path with a reduction ends its growth with it. -/
theorem Grow.exists_split {a c : List Label} {e f : Label} {l : List Label} {g : List Layer}
    (h : Grow (a ++ [e, f] ++ c) g) (hp : pre e f = some l) :
    ∃ g₀, Grow (a ++ l ++ c) g₀ ∧
      Iso 0 g (g₀ ++ PlanarWebSignature.shift a.length (piece l.length)) := by
  have hs := Step.mk a c hp
  obtain ⟨g₀, g₁⟩ := exists_grow _ (hs.fits.2 h.fits)
  exact ⟨g₀, g₁, h.iso (g₁.step hs)⟩

/-- A reduction read backwards extends a grown web. -/
theorem Grow.extend {a c : List Label} {e f : Label} {l : List Label} {g : List Layer}
    (h : Grow (a ++ l ++ c) g) (hp : pre e f = some l) :
    Grow (a ++ [e, f] ++ c) (g ++ PlanarWebSignature.shift a.length (piece l.length)) :=
  h.step (Step.mk a c hp)

/-- Every state has a fork. -/
theorem exists_pre_singleton : ∀ b : Label, ∃ e f, pre e f = some [b] := by
  decide

end Skein.G2Layers
