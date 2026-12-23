/-
The signed Gauss code with all crossings of a closed word with named letters.
-/
import Canon.Lemmas.Virtual.Word.Block

/-!
# Neighbouring letters of a closed word

Two named letters of a word that follow each other on a strand, no virtual letter between them,
follow each other in the signed Gauss code of the closure in which the virtual crossings are kept.

## Main results

* `Virtual.NamedWord.nxt_closedCode_of_lt`, `Virtual.NamedWord.nxt_closedCode_of_le`: the next
  letter further down, and the next letter around the closure.
-/

open Equiv Diagram Reidemeister Braid SharedLemmas.CodeRealisation

namespace Virtual.NamedWord

variable {C : Type*} {s : C → Bool} {L : List (ℕ × Option C)} {n : ℕ}
  {hL : ∀ a ∈ L, a.1 + 1 < n}

/-- In the Gauss code with all crossings a strand that leaves a named letter at the position `q`
next meets the next letter that crosses there. -/
theorem nxt_closedCode (l : ℕ) {x y : Fin (letters s L hL).length} {c c' : C} {i i' q : ℕ}
    (hx : L[x.val]'(lt_length x) = (i, some c)) (hy : L[y.val]'(lt_length y) = (i', some c'))
    (hq : q = i ∨ q = i + 1) (h : IsCyclicNext (Touches (letters s L hL) q) x y) :
    (closedCode (letters s L hL) (isVirtual s L hL) (sign_of_isVirtual s L hL) l).nxt
        (x, if q = i then s c else !s c) = (y, if q = i' then !s c' else s c') := by
  have hlt := hL _ (List.getElem_mem (lt_length x))
  rw [hx] at hlt
  have hqn : q < n := by
    change i + 1 < n at hlt
    omega
  have hdep : departure (hn := hL) (s := s) (x, if q = i then s c else !s c) = ⟨q, hqn⟩ := by
    refine Fin.ext ((val_departure _).trans ?_)
    simp only [hx, Option.elim_some]
    rcases hq with hq | hq
    · rw [if_pos hq, if_pos rfl]
      exact hq.symm
    · rw [if_neg (show ¬ q = i by omega), if_neg (by simp)]
      exact hq.symm
  refine (nxt_closedPicture (w := letters s L hL) _ (k := y) hdep h).trans (Prod.ext rfl ?_)
  show (if q = ((letters s L hL).get y).1.val then _ else _) = _
  rw [get_letters_fst, get_letters_snd, hy]
  rfl

/-- The next letter further down. -/
theorem nxt_closedCode_of_lt (l : ℕ) {x y : Fin (letters s L hL).length} {c c' : C} {i i' q : ℕ}
    (hx : L[x.val]'(lt_length x) = (i, some c)) (hy : L[y.val]'(lt_length y) = (i', some c'))
    (hq : q = i ∨ q = i + 1) (hq' : q = i' ∨ q = i' + 1) (hlt : x.val < y.val)
    (h : ∀ (m : ℕ) (hm : m < L.length), x.val < m → m < y.val → ¬ (q = L[m].1 ∨ q = L[m].1 + 1)) :
    (closedCode (letters s L hL) (isVirtual s L hL) (sign_of_isVirtual s L hL) l).nxt
        (x, if q = i then s c else !s c) = (y, if q = i' then !s c' else s c') :=
  nxt_closedCode l hx hy hq ⟨touches_letters_iff.2 (by rw [hy]; exact hq'), Or.inl
    ⟨Fin.lt_def.2 hlt, fun m h1 h2 => touches_letters_iff.not.2
      (h m.val (lt_length m) (Fin.lt_def.1 h1) (Fin.lt_def.1 h2))⟩⟩

/-- The next letter around the closure. -/
theorem nxt_closedCode_of_le (l : ℕ) {x y : Fin (letters s L hL).length} {c c' : C} {i i' q : ℕ}
    (hx : L[x.val]'(lt_length x) = (i, some c)) (hy : L[y.val]'(lt_length y) = (i', some c'))
    (hq : q = i ∨ q = i + 1) (hq' : q = i' ∨ q = i' + 1) (hle : y.val ≤ x.val)
    (h : ∀ (m : ℕ) (hm : m < L.length), x.val < m ∨ m < y.val → ¬ (q = L[m].1 ∨ q = L[m].1 + 1)) :
    (closedCode (letters s L hL) (isVirtual s L hL) (sign_of_isVirtual s L hL) l).nxt
        (x, if q = i then s c else !s c) = (y, if q = i' then !s c' else s c') :=
  nxt_closedCode l hx hy hq ⟨touches_letters_iff.2 (by rw [hy]; exact hq'), Or.inr
    ⟨Fin.le_def.2 hle, fun m h1 => touches_letters_iff.not.2
      (h m.val (lt_length m) (Or.inl (Fin.lt_def.1 h1))), fun m h1 => touches_letters_iff.not.2
      (h m.val (lt_length m) (Or.inr (Fin.lt_def.1 h1)))⟩⟩

/-- The letters of a word that begins with a block. -/
theorem getElem_of_val_eq {B M : List (ℕ × Option C)} {k j : ℕ} (hk : k < (B ++ M).length)
    (h : k = j) (hj : j < B.length) : (B ++ M)[k] = B[j] := by
  subst h
  exact List.getElem_append_left hj

end Virtual.NamedWord
