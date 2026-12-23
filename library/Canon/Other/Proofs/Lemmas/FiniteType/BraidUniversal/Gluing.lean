import Canon.Other.Proofs.FiniteType.DrinfeldKohno
import Canon.Other.Proofs.FiniteType.UnframedCircleAlgebra
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.Data.List.FinRange

/-!
# Closing horizontal chord diagrams into a circle

A loop passes once through each of `m` vertical strands, downwards or upwards. A word of
horizontal chords on the strands, read from the top, then becomes a chord diagram on the circle:
along a strand that the loop passes downwards the ends follow the word, along one passed upwards
they follow it backwards, and every end on an upward strand costs a sign. This respects the
relations of horizontal chords, so it is a linear map from the algebra of horizontal chord
diagrams to the algebra of chord diagrams on the circle.

## Main definitions

* `Canon.FiniteType.StrandLoop`: the loops.
* `Canon.FiniteType.StrandLoop.glue`: the linear map from horizontal chords to the circle.
-/

noncomputable section

namespace Canon.FiniteType

/-- A loop through `m` vertical strands: the order in which it passes them and the direction on
each. -/
@[ext]
structure StrandLoop (m : ℕ) where
  /-- The strands in the order in which the loop passes them. -/
  strands : List (Fin m)
  /-- No strand is passed twice. -/
  nodup : strands.Nodup
  /-- Every strand is passed. -/
  mem : ∀ i, i ∈ strands
  /-- Whether the loop runs up the strand. -/
  isUp : Fin m → Bool

namespace StrandLoop

variable {R : Type*} [CommRing R] {m : ℕ} (L : StrandLoop m) {α β : Type*}

/-- The names of the chords of a labelled word that end on a strand, from the top. -/
def ends (u : List (α × (Fin m × Fin m))) (s : Fin m) : List α :=
  (u.filter fun x => decide (x.2.1 = s ∨ x.2.2 = s)).map Prod.fst

/-- The ends of a concatenation. -/
theorem ends_append (u v : List (α × (Fin m × Fin m))) (s : Fin m) :
    ends (u ++ v) s = ends u s ++ ends v s := by
  simp [ends]

/-- An end bears a name of the word. -/
theorem mem_ends {u : List (α × (Fin m × Fin m))} {s : Fin m} {a : α} (h : a ∈ ends u s) :
    a ∈ u.map Prod.fst := by
  simp only [ends, List.mem_map, List.mem_filter] at h ⊢
  obtain ⟨x, ⟨hx, -⟩, rfl⟩ := h
  exact ⟨x, hx, rfl⟩

/-- Renaming the letters renames the ends. -/
theorem ends_map (f : α → β) (u : List (α × (Fin m × Fin m))) (s : Fin m) :
    ends (u.map fun x => (f x.1, x.2)) s = (ends u s).map f := by
  simp [ends, List.filter_map, Function.comp_def]

/-- A list of ends in the direction of the loop on the strand `s`. -/
def orient (s : Fin m) (l : List α) : List α := if L.isUp s then l.reverse else l

/-- Orienting commutes with renaming. -/
theorem orient_map (f : α → β) (s : Fin m) (l : List α) :
    L.orient s (l.map f) = (L.orient s l).map f := by
  unfold orient
  split_ifs <;> simp

/-- The names met along the loop. -/
def reading (u : List (α × (Fin m × Fin m))) : List α :=
  L.strands.flatMap fun s => L.orient s (ends u s)

/-- Renaming the letters renames the reading. -/
theorem reading_map (f : α → β) (u : List (α × (Fin m × Fin m))) :
    L.reading (u.map fun x => (f x.1, x.2)) = (L.reading u).map f := by
  simp [reading, ends_map, orient_map, List.map_flatMap]

/-- The sign of the ends on a strand: `-1` where the loop runs up. -/
def endSign (s : Fin m) : ℤ := if L.isUp s then -1 else 1

/-- The square of the sign of an end is one. -/
theorem endSign_mul_self (s : Fin m) : L.endSign s * L.endSign s = 1 := by
  unfold endSign
  split_ifs <;> simp

/-- The sign of a word: the product of the signs of all its ends. -/
def wordSign (u : List (Fin m × Fin m)) : ℤ :=
  (u.map fun p => L.endSign p.1 * L.endSign p.2).prod

/-- The sign of a concatenation. -/
theorem wordSign_append (u v : List (Fin m × Fin m)) :
    L.wordSign (u ++ v) = L.wordSign u * L.wordSign v := by
  simp [wordSign]

/-- The part of order `k` of the algebra of circle diagrams, got from framed diagrams. -/
def toCircle (k : ℕ) : FramedChordSpace R Skeleton.circle k →ₗ[R] UnframedCircleSum R :=
  DirectSum.lof R ℕ (fun k => ChordSpace R Skeleton.circle k) k ∘ₗ ChordSpace.ofFramed R

/-- The circle diagram of a labelled word, with its sign; zero if a chord has both ends on one
strand. -/
def labelledValue [DecidableEq α] [Fintype α] (k : ℕ) (u : List (α × (Fin m × Fin m))) :
    UnframedCircleSum R :=
  if ∀ x ∈ u, x.2.1 ≠ x.2.2 then
    L.wordSign (u.map Prod.snd) • toCircle k (ChordWord.classOf R k fun _ => L.reading u)
  else 0

/-- A word with its letters named by their places. -/
def label (u : List (Fin m × Fin m)) : List (Fin u.length × (Fin m × Fin m)) :=
  (List.finRange u.length).map fun q => (q, u.get q)

/-- Forgetting the places gives the word back. -/
theorem map_snd_label (u : List (Fin m × Fin m)) : (label u).map Prod.snd = u := by
  rw [label, List.map_map, ← List.ofFn_eq_map]
  exact List.ofFn_get u

/-- The value of the loop on a word of chords. -/
def wordValue (u : List (Fin m × Fin m)) : UnframedCircleSum R :=
  L.labelledValue u.length (label u)

/-- Any naming of the letters of a word computes its value. -/
theorem labelledValue_eq [DecidableEq α] [Fintype α] (u : List (α × (Fin m × Fin m)))
    (hu : (u.map Prod.fst).Nodup) (hmem : ∀ a, a ∈ u.map Prod.fst) {k : ℕ}
    (hk : Fintype.card α = k) :
    L.labelledValue (R := R) k u = L.wordValue (u.map Prod.snd) := by
  have hlen : k = (u.map Prod.snd).length := by
    rw [← hk, List.length_map, ← List.length_map (f := Prod.fst) (as := u),
      ← List.toFinset_card_of_nodup hu, ← Finset.card_univ]
    exact congrArg _ (Finset.eq_univ_iff_forall.2 fun a => List.mem_toFinset.2 (hmem a)).symm
  subst hlen
  let f : Fin (u.map Prod.snd).length → α := fun q => (u.get (q.cast (by simp))).1
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_surjective_and_card f).2 ⟨fun a => ?_, by simp [hk]⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hmem a)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨⟨i, by simpa using hi⟩, rfl⟩
  have hu' : (label (u.map Prod.snd)).map (fun x => (f x.1, x.2)) = u := by
    refine List.ext_getElem (by simp [label]) fun i h₁ h₂ => ?_
    simp [label, f]
  have hchord : (∀ x ∈ u, x.2.1 ≠ x.2.2) ↔
      ∀ x ∈ label (u.map Prod.snd), x.2.1 ≠ x.2.2 := by
    conv_lhs => rw [← hu']
    simp only [List.forall_mem_map]
  unfold wordValue labelledValue
  rw [map_snd_label]
  refine if_congr hchord ?_ rfl
  refine congrArg _ (congrArg _ (Eq.symm ?_))
  refine ChordWord.classOf_congr (Equiv.ofBijective f hf) fun c => .of_eq ?_
  rw [Equiv.coe_ofBijective, ← reading_map, hu']

end StrandLoop

end Canon.FiniteType

end
