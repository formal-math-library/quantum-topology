/-
The names and the directions of the components of a framed link diagram can be changed.
-/
import Canon.Lemmas.RefinedNotions.Satellite.CodeNumbering
import Canon.Lemmas.RefinedNotions.Satellite.Relabel

/-!
# Relabelled diagrams

The same drawing with other names and directions of its components: a pair of components of which
one is reversed has the opposite linking number.

## Main results

* `RefinedNotions.linkingNumber_relabel`: **the linking numbers of a relabelled diagram**.
* `RefinedNotions.lineName_relabel`: the names of its strands.
-/

open Diagram Diagram.Layered FoamCat BarNatan

namespace RefinedNotions

variable {n r : ℕ}

/-- A relabelled layer has the same drawing. -/
theorem ofLayer_relabelLayer (σ : Fin n ≃ Fin r) (ε : Fin n → Bool) (l : TangleLayer n) :
    PlanarPiece.ofLayer (relabelLayer σ ε l) = PlanarPiece.ofLayer l := by
  obtain ⟨u, p, v⟩ := l
  rcases p with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals simp [relabelLayer, PlanarPiece.ofLayer, Piece.cap, Piece.cup, Piece.cross]

/-- The sign of a crossing between relabelled strands. -/
theorem crossingSign_relabelStrand (σ : Fin n ≃ Fin r) (ε : Fin n → Bool) {x y : TangleStrand n}
    {i j : Fin n} (hx : x.1 = some i) (hy : y.1 = some j) (o : Bool) :
    crossingSign (relabelStrand σ ε x) (relabelStrand σ ε y) o =
      (if ε i = ε j then 1 else -1) * crossingSign x y o := by
  obtain ⟨x, a⟩ := x
  obtain ⟨y, b⟩ := y
  subst hx hy
  have h : ∀ a b e f : Bool, (if (a ^^ e) = (b ^^ f) then (1 : ℤ) else -1) =
      (if e = f then 1 else -1) * if a = b then 1 else -1 := by decide
  rw [crossingSign, crossingSign, mul_left_comm]
  exact congrArg _ (h a b (ε i) (ε j))

/-- The signs of the crossings of two relabelled components. -/
theorem crossingSum_relabelLayer (σ : Fin n ≃ Fin r) (ε : Fin n → Bool) (i j : Fin n)
    (ls : List (TangleLayer n)) :
    crossingSum (fun a b => a = some (σ i) ∧ b = some (σ j)) (ls.map (relabelLayer σ ε)) =
      (if ε i = ε j then 1 else -1) * crossingSum (fun a b => a = some i ∧ b = some j) ls := by
  induction ls with
  | nil => simp [crossingSum]
  | cons l ls ih =>
    have h : ∀ k (P : Option (Fin k) → Option (Fin k) → Prop) [DecidableRel P] (l : TangleLayer k)
        (ls : List (TangleLayer k)),
          crossingSum P (l :: ls) = crossingSum P [l] + crossingSum P ls :=
      fun k P _ l ls => by simp [crossingSum]
    rw [List.map_cons, h, h _ _ l, ih, mul_add]
    congr 1
    obtain ⟨u, p, v⟩ := l
    rcases p with f | x | x | ⟨x, y, o⟩
    · exact f.elim
    · simp [crossingSum, relabelLayer, Piece.cap]
    · simp [crossingSum, relabelLayer, Piece.cup]
    · have hs : ∀ (z : TangleStrand n) k, (relabelStrand σ ε z).1 = some (σ k) ↔ z.1 = some k :=
        fun z k => by
          obtain ⟨_ | z, a⟩ := z <;> simp [relabelStrand]
      simp only [crossingSum, relabelLayer, Piece.cross, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, hs]
      split_ifs with h1 h2 h2
      · rw [crossingSign_relabelStrand σ ε h1.1 h1.2, if_pos h2]
      · rw [crossingSign_relabelStrand σ ε h1.1 h1.2, if_neg h2]
      · simp
      · simp

/-- **The linking numbers of a relabelled diagram.** -/
theorem linkingNumber_relabel (σ : Fin n ≃ Fin r) (ε : Fin n → Bool) {T : FramedTangle n [] []}
    {T' : FramedTangle r [] []} (h : T'.layers = T.layers.map (relabelLayer σ ε)) (i j : Fin n) :
    T'.linkingNumber (σ i) (σ j) = (if ε i = ε j then 1 else -1) * T.linkingNumber i j := by
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  rw [two_mul_linkingNumber_eq, h, crossingSum_relabelLayer, crossingSum_relabelLayer,
    mul_left_comm, two_mul_linkingNumber_eq, mul_add]
  simp only [eq_comm (a := ε j)]

/-- **The names of the strands of a relabelled diagram.** -/
theorem lineName_relabel (σ : Fin n ≃ Fin r) (ε : Fin n → Bool) (ls : List (TangleLayer n))
    (j a : ℕ) : lineName [] (ls.map (relabelLayer σ ε)) j a = (lineName [] ls j a).map σ := by
  have h : ∀ k, regionWord [] (ls.map (relabelLayer σ ε)) k =
      (regionWord [] ls k).map (relabelStrand σ ε) := fun k => by
    rcases k with - | k
    · rfl
    · rw [regionWord, regionWord, List.getElem?_map]
      rcases ls[k]? with - | l
      · rfl
      · exact (ends_relabelLayer σ ε l).2
  rw [lineName, lineName, h, List.length_map, rowName, rowName, List.getElem?_map]
  rcases (regionWord [] ls (ls.length - j))[a]? <;> rfl

end RefinedNotions
