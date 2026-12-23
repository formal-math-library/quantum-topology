/-
Reading partial gluings and coordinate vectors from lists of numbers.
-/
import Canon.Lemmas.Complexity.PolyTime.ListSize
import Canon.Lemmas.Complexity.PolyTime.RawCircuit
import Canon.Lemmas.Complexity.PolyTime.Orbits
import Canon.Topology.PiecewiseLinear.PartialGluing

/-!
# Gluing data with coordinates, read from a list

A list of numbers begins with the number `n` of tetrahedra, the entries of their `4 n` faces
follow (one number for a free face and seven for a glued one), and the rest lists coordinates.
The entries are cut off one after the other in polynomial time.

## Main results

* `NormalSurfaces.readInput_cons`: the entries and the coordinates are read back.
* `NormalSurfaces.faceData_eq`: the data of one face in the entries.
* `NormalSurfaces.polyTime_readInput`: the reader is computed in polynomial time.
-/

namespace NormalSurfaces

open Complexity Complexity.PCode

/-- Cut off the entry of one face: one number if it begins with `0`, and seven otherwise. -/
def readStep (s : List (List ℕ) × List ℕ) : List (List ℕ) × List ℕ :=
  bif decide (s.2.head?.getD 0 = 0) then (s.1 ++ [s.2.take 1], s.2.drop 1)
  else (s.1 ++ [s.2.take 7], s.2.drop 7)

/-- The entries of the faces and the numbers after them. -/
def readInput (L : List ℕ) : List (List ℕ) × List ℕ :=
  readStep^[4 * min (L.head?.getD 0) L.length] ([], L.tail)

/-- Whether the face `a` of the tetrahedron `t` is glued, the partner tetrahedron, the partner
face and the images of the four corners, by position `0`, `1`, `2` and `3 + b`. -/
def faceData (E : List (List ℕ)) (t a i : ℕ) : ℕ := (E.getD (4 * t + a) []).getD i 0

/-- Reading a word of entries gives the entries. -/
theorem readStep_iterate {n : ℕ} (l : List (Option ((Fin n × Fin 4) × Equiv.Perm (Fin 4))))
    (acc : List (List ℕ)) (C : List ℕ) :
    readStep^[l.length] (acc, l.flatMap PartialGluing.faceEntry ++ C) =
      (acc ++ l.map PartialGluing.faceEntry, C) := by
  induction l generalizing acc with
  | nil => simp
  | cons e l ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc]
    have h : readStep (acc, PartialGluing.faceEntry e ++
        (l.flatMap PartialGluing.faceEntry ++ C)) =
        (acc ++ [PartialGluing.faceEntry e], l.flatMap PartialGluing.faceEntry ++ C) := by
      rcases e with _ | ⟨g, σ⟩ <;> simp [readStep, PartialGluing.faceEntry]
    rw [h, ih, List.map_cons, List.append_assoc, List.singleton_append]

/-- The faces of the tetrahedra, in increasing order, with their fates. -/
def faceList {n : ℕ} (G : PartialGluing n) :
    List (Option ((Fin n × Fin 4) × Equiv.Perm (Fin 4))) :=
  (List.finRange n).flatMap fun t => (List.finRange 4).map fun a => G.pairing (t, a)

/-- The number of faces. -/
theorem length_faceList {n : ℕ} (G : PartialGluing n) : (faceList G).length = 4 * n := by
  simp [faceList, List.length_flatMap, mul_comm]

/-- The numbers of the faces, tetrahedron after tetrahedron, are the entries one after the
other. -/
theorem flatMap_faceList {n : ℕ} (G : PartialGluing n) :
    (faceList G).flatMap PartialGluing.faceEntry = (List.finRange n).flatMap fun t =>
      (List.finRange 4).flatMap fun a => PartialGluing.faceEntry (G.pairing (t, a)) := by
  simp [faceList, List.flatMap_assoc, List.flatMap_map]

/-- **The entries and the coordinates are read back.** -/
theorem readInput_cons {n : ℕ} (G : PartialGluing n) (C : List ℕ) :
    readInput ((n :: (List.finRange n).flatMap fun t =>
        (List.finRange 4).flatMap fun a => PartialGluing.faceEntry (G.pairing (t, a))) ++ C) =
      ((faceList G).map PartialGluing.faceEntry, C) := by
  rw [← flatMap_faceList, readInput, List.cons_append, List.head?_cons, Option.getD_some,
    List.tail_cons]
  have h : ∀ l : List (Option ((Fin n × Fin 4) × Equiv.Perm (Fin 4))),
      l.length ≤ (l.flatMap PartialGluing.faceEntry).length := fun l => by
    induction l with
    | nil => simp
    | cons e l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have : 1 ≤ (PartialGluing.faceEntry e).length := by
        rcases e with _ | e <;> simp [PartialGluing.faceEntry]
      omega
  have h' := h (faceList G)
  rw [length_faceList] at h'
  rw [min_eq_left (by rw [List.length_cons, List.length_append]; omega), ← length_faceList G,
    readStep_iterate, List.nil_append]

/-- **The data of one face.** -/
theorem faceData_eq {n : ℕ} (G : PartialGluing n) (t : Fin n) (a : Fin 4) (i : ℕ) :
    faceData ((faceList G).map PartialGluing.faceEntry) t a i =
      (PartialGluing.faceEntry (G.pairing (t, a))).getD i 0 := by
  have key : ∀ (L : List (Fin n)) (k : ℕ) (hk : k < L.length) (b : ℕ) (hb : b < 4),
      ((L.flatMap fun u => (List.finRange 4).map fun c => G.pairing (u, c)).map
        PartialGluing.faceEntry).getD (4 * k + b) [] =
        PartialGluing.faceEntry (G.pairing (L[k], ⟨b, hb⟩)) := by
    intro L
    induction L with
    | nil => intro k hk; simp at hk
    | cons u L ih =>
      intro k hk b hb
      rw [List.flatMap_cons, List.map_append]
      cases k with
      | zero =>
        rw [List.getD_append _ _ _ _ (by simpa using hb), List.getD_eq_getElem _ _ (by simpa)]
        simp
      | succ k =>
        rw [List.getD_append_right _ _ _ _ (by simp; omega)]
        simp only [List.length_map, List.length_finRange, List.getElem_cons_succ]
        rw [show 4 * (k + 1) + b - 4 = 4 * k + b by omega, ih k (by simpa using hk) b hb]
  rw [faceData, faceList, key _ t (by simp) a a.isLt]
  simp

/-- One step of the reader is computed in polynomial time. -/
theorem polyTime_readStep : PolyTime readStep := by
  have h₁ : PolyTime fun s : List (List ℕ) × List ℕ => s.1 := PolyTime.fst'
  have h₂ : PolyTime fun s : List (List ℕ) × List ℕ => s.2 := PolyTime.snd'
  exact PolyTime.bif ((h₂.head?.getD (polyTime_const 0)).natEq (polyTime_const 0))
    ((h₁.append ((PolyTime.take (polyTime_const _) h₂).cons (polyTime_const []))).prodMk
      (PolyTime.drop (polyTime_const _) h₂))
    ((h₁.append ((PolyTime.take (polyTime_const _) h₂).cons (polyTime_const []))).prodMk
      (PolyTime.drop (polyTime_const _) h₂))

/-- A step of the reader adds at most one separator to the size of the state. -/
theorem size_readStep_le (s : List (List ℕ) × List ℕ) : size (readStep s) ≤ size s + 1 := by
  obtain ⟨acc, l⟩ := s
  have h : ∀ k, size (acc ++ [l.take k], l.drop k) ≤ size (acc, l) + 1 := fun k => by
    simp only [size_prod, size_append, size_cons, size_nil]
    have h' : size (l.take k) + size (l.drop k) = size l := by
      rw [← size_append, List.take_append_drop]
    omega
  unfold readStep
  cases decide (l.head?.getD 0 = 0)
  · exact h 7
  · exact h 1

/-- **The reader is computed in polynomial time.** -/
theorem polyTime_readInput : PolyTime readInput := by
  have hm : PolyTime fun L : List ℕ => List.replicate (min (L.head?.getD 0) L.length) () :=
    PolyTime.unaryMin ((polyTime_id.head?).getD (polyTime_const 0)) polyTime_id.length
  have hn : PolyTime fun L : List ℕ =>
      List.replicate (4 * min (L.head?.getD 0) L.length) () :=
    ((hm.append hm).append (hm.append hm)).congr fun L => by
      rw [List.replicate_append_replicate, List.replicate_append_replicate]
      congr 1
      omega
  refine PolyTime.iterate (f := fun (_ : List ℕ) s => readStep s)
    (init := fun L : List ℕ => (([] : List (List ℕ)), L.tail))
    (polyTime_readStep.comp PolyTime.snd') ((polyTime_const _).prodMk polyTime_id.tail) hn
    (Polynomial.C 6 * Polynomial.X) fun L i hi => ?_
  have h : ∀ i s, size (readStep^[i] s) ≤ size s + i := fun i s => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (size_readStep_le _).trans (by omega)
  refine (h i _).trans ?_
  have h₁ : size L.tail ≤ size L := size_tail_le L
  have h₂ := length_le_size L
  have h₃ := min_le_right (L.head?.getD 0) L.length
  simp only [size_prod, size_nil, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

end NormalSurfaces
