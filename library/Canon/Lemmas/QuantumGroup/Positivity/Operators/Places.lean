import Canon.Lemmas.QuantumGroup.Positivity.Operators.Juxtaposition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# The places of the levels in a word

The `r`-th letter `i` of a word stands at a place, so a word of weight `ν` is a bijection of the
variables with the places, increasing on every vertex.  A level lies below the staircase exactly
when its place is the earlier one.

* `QuantumGroup.PositivityRoute.letter`: the letter at a place.
* `QuantumGroup.PositivityRoute.place`: the place of a variable.
* `QuantumGroup.PositivityRoute.lt_stair_iff`: the staircase in terms of places.
-/

namespace QuantumGroup

namespace PositivityRoute

variable {I : Type} [LinearOrder I]

/-- The places of the letter `i` in a word, in increasing order. -/
def letterPlaces (w : List I) (i : I) : List ℕ :=
  (w.zipIdx.filter (fun p => p.1 == i)).map Prod.snd

theorem pairwise_letterPlaces (w : List I) (i : I) : (letterPlaces w i).Pairwise (· < ·) := by
  refine List.Pairwise.sublist ((List.filter_sublist).map Prod.snd) ?_
  rw [List.zipIdx_map_snd]
  exact List.pairwise_lt_range'

theorem getElem?_of_mem_letterPlaces {w : List I} {i : I} {m : ℕ} (h : m ∈ letterPlaces w i) :
    w[m]? = some i := by
  obtain ⟨⟨a, b⟩, hp, rfl⟩ := List.mem_map.1 h
  rw [List.mem_filter, List.mem_zipIdx_iff_getElem?] at hp
  rw [hp.1]
  simpa using hp.2

theorem lt_length_of_mem_letterPlaces {w : List I} {i : I} {m : ℕ} (h : m ∈ letterPlaces w i) :
    m < w.length :=
  (List.getElem?_eq_some_iff.1 (getElem?_of_mem_letterPlaces h)).1

theorem length_letterPlaces (w : List I) (i : I) : (letterPlaces w i).length = w.count i :=
  length_positions w i

/-- The `s`-th letter `k` stands before `m` exactly when `s` is below the number of letters `k`
before `m`. -/
theorem lt_count_take_iff (w : List I) (k : I) {s : ℕ} (hs : s < (letterPlaces w k).length)
    {m : ℕ} (hm : m ≤ w.length) :
    s < (w.take m).count k ↔ (letterPlaces w k)[s] < m := by
  have he : letterPlaces w k = letterPlaces (w.take m) k ++
      (letterPlaces (w.drop m) k).map ((w.take m).length + ·) := by
    conv_lhs => rw [← List.take_append_drop m w]
    exact positions_append _ _ k
  have hl := length_letterPlaces (w.take m) k
  rw [List.getElem_of_eq he]
  by_cases h : s < (w.take m).count k
  · rw [List.getElem_append_left (by omega)]
    have := lt_length_of_mem_letterPlaces (List.getElem_mem (l := letterPlaces (w.take m) k)
      (n := s) (by omega))
    rw [List.length_take] at this
    exact iff_of_true h (by omega)
  · rw [List.getElem_append_right (by omega), List.getElem_map]
    have := List.length_take (l := w) (i := m)
    exact iff_of_false h (by omega)

variable [Fintype I] {ν : I → ℕ}

/-- A word of weight `ν` has `∑ ν` letters. -/
theorem length_word (w : Word ν) : w.1.length = ∑ i, ν i := by
  rw [← List.sum_toFinset_count_eq_length w.1, Finset.sum_subset (Finset.subset_univ _)]
  · exact Finset.sum_congr rfl fun i _ => w.2 i
  · intro i _ hi
    exact List.count_eq_zero.2 fun h => hi (List.mem_toFinset.2 h)

/-- The letter of a word at a place. -/
def letter (w : Word ν) (a : Fin (∑ i, ν i)) : I :=
  w.1[(a : ℕ)]'(by rw [length_word]; exact a.2)

theorem ofFn_letter (w : Word ν) : List.ofFn (letter w) = w.1 :=
  List.ext_getElem (by rw [List.length_ofFn, length_word]) fun _ _ _ => by
    rw [List.getElem_ofFn]; rfl

omit [Fintype I] in
theorem level_lt_length_letterPlaces (w : Word ν) (v : Var ν) :
    (v.2 : ℕ) < (letterPlaces w.1 v.1).length := by
  rw [length_letterPlaces, w.2]
  exact v.2.2

/-- The place of a variable in a word. -/
def place (w : Word ν) (v : Var ν) : Fin (∑ i, ν i) :=
  ⟨(letterPlaces w.1 v.1)[(v.2 : ℕ)]'(level_lt_length_letterPlaces w v), length_word w ▸
    lt_length_of_mem_letterPlaces (List.getElem_mem _)⟩

theorem letter_place (w : Word ν) (v : Var ν) : letter w (place w v) = v.1 :=
  (List.getElem?_eq_some_iff.1 (getElem?_of_mem_letterPlaces
    (List.getElem_mem (level_lt_length_letterPlaces w v)))).2

theorem place_lt_place (w : Word ν) {i : I} {r r' : Fin (ν i)} (h : r < r') :
    place w ⟨i, r⟩ < place w ⟨i, r'⟩ :=
  List.pairwise_iff_getElem.1 (pairwise_letterPlaces w.1 i) _ _ _ _ h

theorem place_injective (w : Word ν) : Function.Injective (place w) := by
  rintro ⟨i, r⟩ ⟨i', r'⟩ h
  obtain rfl : i = i' := by
    have := congrArg (letter w) h
    rwa [letter_place, letter_place] at this
  rcases lt_trichotomy r r' with hr | rfl | hr
  · exact absurd h (place_lt_place w hr).ne
  · rfl
  · exact absurd h (place_lt_place w hr).ne'

theorem place_bijective (w : Word ν) : Function.Bijective (place w) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨place_injective w, by rw [Fintype.card_sigma]; simp⟩

/-- A level is below the staircase exactly when it stands before. -/
theorem lt_stair_iff (w : Word ν) (i k : I) (r : Fin (ν i)) (s : Fin (ν k)) :
    (s : ℕ) < stair w.1 i k r ↔ place w ⟨k, s⟩ < place w ⟨i, r⟩ := by
  have hs := level_lt_length_letterPlaces w ⟨k, s⟩
  have hr := level_lt_length_letterPlaces w ⟨i, r⟩
  rw [stair, getElem!_pos _ (r : ℕ) hr]
  exact lt_count_take_iff w.1 k hs (lt_length_of_mem_letterPlaces (List.getElem_mem hr)).le

end PositivityRoute

end QuantumGroup
