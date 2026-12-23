/-
A cellulated solid torus with smooth boundary, and a closed curve on its surface.
-/
import Canon.Lemmas.CombinatorialMap.EdgeWord
import Canon.Lemmas.LatticeConjectures.PlaquetteCurvesExamples

/-!
# A solid torus with smooth boundary

The boundary of a solid torus is cut into six hexagons, and a meridian disc cuts the inside into one
ball. The hexagonal lattice on the torus has the hexagons `(i, j)` with `i` modulo two and `j`
modulo three, each with the two vertices `(i, j, 0)` and `(i, j, 1)`. The hexagons lie in the top
sheet, so that the outside is above, and the boundary of the meridian disc runs in the bottom sheet
in the direction of `i`.

Two closed curves run on the outside between the hexagons: a longitude, in the direction of `j`,
and a circle round one hexagon. The longitude does not cut the outside in two, the circle does.

## Main definitions

* `FurtherNotions.WalkerWang.SolidTorus.hexagons`: the lattice on the torus.
* `FurtherNotions.WalkerWang.SolidTorus.discs`: the curves of the six hexagons and the meridian disc.
* `FurtherNotions.WalkerWang.SolidTorus.discsAndCurve`: the same with one more curve, `none`.

## Main results

* `FurtherNotions.WalkerWang.SolidTorus.hasPassage`: every leg has a passage.
* `FurtherNotions.WalkerWang.SolidTorus.natCard_pieces`: two pieces are left beside the discs.
* `FurtherNotions.WalkerWang.SolidTorus.natCard_pieces_longitude`,
  `FurtherNotions.WalkerWang.SolidTorus.two_lt_natCard_pieces_circle`: the pieces beside the discs and
  the longitude or the circle.
-/

namespace FurtherNotions.WalkerWang.SolidTorus

open CombinatorialMapB LatticeConjectures

/-- The number of the vertex `(i, j, t)`. -/
abbrev vertexAt (i j t : ℕ) : ℕ := 2 * (3 * (i % 2) + j % 3) + t

/-- The `k`-th dart after `d` at the same vertex. -/
abbrev turn (k : ℕ) (d : Fin 36) : Fin 36 := Fin.ofNat 36 (3 * (d / 3) + (d + k) % 3)

/-- The other end of the edge of a dart. Three darts `3 v`, `3 v + 1`, `3 v + 2` are at the vertex
with number `v`. -/
abbrev otherEnd (d : Fin 36) : Fin 36 :=
  Fin.ofNat 36 (match (d : ℕ) % 6 with
    | 0 => 3 * vertexAt (d / 18) (d / 6 + 2) 1 + 1
    | 1 => 3 * vertexAt (d / 18) (d / 6) 1 + 2
    | 2 => 3 * vertexAt (d / 18 + 1) (d / 6) 1
    | 3 => 3 * vertexAt (d / 18 + 1) (d / 6) 0 + 2
    | 4 => 3 * vertexAt (d / 18) (d / 6 + 1) 0
    | _ => 3 * vertexAt (d / 18) (d / 6) 0 + 1)

/-- The edges are numbered by their ends at the vertices `(i, j, 0)`. -/
abbrev edgeOf (d : Fin 36) : Fin 18 :=
  let u : Fin 36 := if (d : ℕ) % 6 < 3 then d else otherEnd d
  Fin.ofNat 18 (3 * (u / 6) + u % 3)

/-- The hexagon to the left of a dart. -/
abbrev hexagonOf (d : Fin 36) : Fin 6 :=
  Fin.ofNat 6 (match (d : ℕ) % 6 with
    | 0 => vertexAt (d / 18 + 1) (d / 6) 0 / 2
    | 1 => vertexAt (d / 18) (d / 6 + 1) 0 / 2
    | 2 => vertexAt (d / 18) (d / 6) 0 / 2
    | 3 => vertexAt (d / 18 + 1) (d / 6 + 1) 0 / 2
    | 4 => vertexAt (d / 18) (d / 6 + 1) 0 / 2
    | _ => vertexAt (d / 18 + 1) (d / 6) 0 / 2)

/-- The hexagonal lattice on the torus with six hexagons. -/
def hexagons : CombinatorialMapB (Fin 36) (Fin 12) (Fin 18) (Fin 6) :=
  ofTables ⟨turn 1, turn 2, by decide +kernel, by decide +kernel⟩
    ⟨otherEnd, otherEnd, by decide +kernel, by decide +kernel⟩
    (fun d => Fin.ofNat 12 (d / 3)) edgeOf hexagonOf 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The edges of the boundary of the meridian disc, which passes the vertices `(i, 2, t)`. -/
abbrev IsMeridian (e : Fin 18) : Prop := 7 ≤ (e : ℕ) % 9

/-- The edges of one more curve: of the circle round the hexagon `0` or of the longitude, which
passes the vertices `(0, j, t)`. -/
abbrev IsExtra : Option Bool → Fin 18 → Prop
  | none, _ => False
  | some true, e => e ∈ ({0, 2, 7, 8, 9, 10} : Finset (Fin 18))
  | some false, e => e ∈ ({0, 1, 3, 4, 6, 7} : Finset (Fin 18))

/-- Whether an edge is one of the extra curve can be decided. -/
instance (k : Option Bool) (e : Fin 18) : Decidable (IsExtra k e) := by
  unfold IsExtra
  split <;> infer_instance

/-- The points on an edge: in the top sheet those of the two hexagons and that of the extra curve
between them, in the bottom sheet that of the meridian disc. -/
abbrev mid (k : Option Bool) (e : Fin 18) (top : Bool) : ℕ :=
  bif top then if IsExtra k e then 3 else 2 else if IsMeridian e then 1 else 0

/-- The dart and the number of the other end of the chord at a point. The last point of a leg in the
top sheet goes to the first point of the next leg, round the corner of a hexagon. -/
abbrev partnerIndex (k : Option Bool) (d : Fin 36) (top : Bool) (i : ℕ) : Fin 36 × ℕ :=
  bif top then
    if i + 1 = mid k (edgeOf d) true then (turn 1 d, 0)
    else if i = 0 then (turn 2 d, mid k (edgeOf (turn 2 d)) true - 1)
    else (if IsExtra k (edgeOf (turn 1 d)) then turn 1 d else turn 2 d, 1)
  else (if IsMeridian (edgeOf (turn 1 d)) then turn 1 d else turn 2 d, 0)

/-- The other end of each chord is a point of its side. -/
theorem partnerIndex_lt (k : Option Bool) : ∀ x : hexagons.SidePoint (mid k) fun _ => 0,
    (partnerIndex k x.1 x.2.2.1 x.2.2.2).2 <
      hexagons.sidePoints (mid k) (fun _ => 0) (partnerIndex k x.1 x.2.2.1 x.2.2.2).1 false
        x.2.2.1 := by
  revert k
  decide +kernel

/-- The other end of the chord at a point. -/
def partner (k : Option Bool) (x : hexagons.SidePoint (mid k) fun _ => 0) :
    hexagons.SidePoint (mid k) fun _ => 0 :=
  ⟨(partnerIndex k x.1 x.2.2.1 x.2.2.2).1, false, x.2.2.1, ⟨_, partnerIndex_lt k x⟩⟩

/-- Each point is the other end of the chord at its partner. -/
theorem partner_partner (k : Option Bool) : ∀ x, partner k (partner k x) = x := by
  revert k
  decide +kernel

/-- The darts at which the curves of the hexagons and of the meridian disc start. -/
abbrev startDart : Fin 7 → Fin 36 := ![2, 1, 7, 0, 3, 9, 13]

/-- The curves start at the last point of their dart. -/
def start (k : Option Bool) (p : Fin 7) : hexagons.SidePoint (mid k) fun _ => 0 :=
  ⟨startDart p, false, p < 6, ⟨mid k (edgeOf (startDart p)) (p < 6) - 1, by
    revert k p; decide +kernel⟩⟩

/-- The curves of the six hexagons and of the meridian disc, `6`. -/
def discs : hexagons.PlaquetteSystem (Fin 7) where
  trivalent := by decide +kernel
  mid := mid none
  corner := fun _ => 0
  chord := ⟨partner none, partner none, partner_partner none, partner_partner none⟩
  start := start none
  chord_chord := by decide +kernel
  chord_ne := by decide +kernel
  chord_vert := by decide +kernel
  chord_sheet := by decide +kernel
  noncrossing := by decide +kernel
  start_mid := by decide +kernel
  once := once_of_periodic _ _ 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  cover := cover_of_periodic _ _ 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The same curves and one more, `none`: the circle round the hexagon `0` or the longitude. -/
def discsAndCurve (circle : Bool) : hexagons.PlaquetteSystem (Option (Fin 7)) where
  trivalent := by decide +kernel
  mid := mid circle
  corner := fun _ => 0
  chord := ⟨partner circle, partner circle, partner_partner circle, partner_partner circle⟩
  start := fun p => p.elim
    ⟨bif circle then 2 else 5, false, true, ⟨1, by revert circle; decide +kernel⟩⟩ (start circle)
  chord_chord := by revert circle; decide +kernel
  chord_ne := by revert circle; decide +kernel
  chord_vert := by revert circle; decide +kernel
  chord_sheet := by revert circle; decide +kernel
  noncrossing := by revert circle; decide +kernel
  start_mid := by revert circle; decide +kernel
  once := once_of_periodic _ _ 12 (by decide +kernel) (by revert circle; decide +kernel)
    (by revert circle; decide +kernel)
  cover := cover_of_periodic _ _ 12 (by decide +kernel) (by revert circle; decide +kernel)
    (by revert circle; decide +kernel)

/-- The piece of a gap: the outside, `1`, between two curves in the top sheet, else the inside. -/
abbrev pieceOf (k : Option Bool) (d : Fin 36) (c top : Bool) (i : ℕ) : Fin 2 :=
  if c = false ∧ top = true ∧ 0 < i ∧ i < mid k (edgeOf d) true then 1 else 0

/-- Distances of the gaps from one in their piece, in the order of `rankOf`. -/
abbrev rank (k : Option Bool) : Fin 36 → List (List ℕ) :=
  bif k.isSome then
    ![[[0], [3, 0, 9, 3], [1], [2]], [[2], [3, 8, 1, 5], [3], [4]], [[2], [5, 1, 3], [1], [2]],
      [[5], [5, 6, 8], [6], [7]], [[5], [8, 7, 3, 6], [4], [5]], [[3], [6, 2, 7, 4], [4], [5]],
      [[6], [7, 4, 8, 9], [7], [8]], [[8], [9, 8, 5, 11], [9], [10]], [[8], [11, 5, 8], [7], [8]],
      [[9], [10, 6, 12], [10], [11]], [[11], [12, 7, 5, 12], [10], [11]],
      [[9], [12, 6, 7, 10], [10], [11]], [[12], [13, 4, 8, 13], [13], [14]],
      [[14, 4], [14, 9, 3, 5], [5], [6]], [[5, 14], [6, 4, 14], [13], [14]],
      [[15, 3], [15, 9, 4], [2], [3]], [[1], [4, 10, 1, 4], [2], [3]],
      [[3, 15], [4, 2, 10, 15], [16], [16]], [[8], [7, 5, 7], [7], [7]], [[6], [6, 4, 9], [7], [8]],
      [[6], [9, 5, 6], [7], [7]], [[3], [4, 2, 6], [4], [5]], [[5], [6, 3, 8], [6], [7]],
      [[5], [8, 3, 5], [4], [5]], [[6], [9, 4, 7], [7], [8]], [[8], [8, 5, 11], [9], [10]],
      [[8], [11, 5, 9], [7], [8]], [[9], [9, 6, 12], [10], [11]], [[11], [12, 7, 12], [10], [11]],
      [[9], [12, 6, 9], [10], [10]], [[12], [13, 8, 13], [13], [14]],
      [[14, 5], [14, 7, 6], [5], [6]], [[4, 14], [5, 8, 14], [13], [14]],
      [[15, 6], [15, 5, 7], [7], [8]], [[8], [8, 6, 8], [7], [8]],
      [[6, 15], [7, 6, 15], [16], [16]]]
  else
    ![[[0], [3, 0, 3], [1], [2]], [[2], [3, 1, 5], [3], [4]], [[2], [5, 1, 3], [1], [2]],
      [[5], [5, 3, 8], [6], [7]], [[5], [8, 3, 6], [4], [5]], [[3], [6, 2, 4], [4], [5]],
      [[6], [7, 4, 9], [7], [8]], [[8], [9, 5, 11], [9], [10]], [[8], [11, 5, 8], [7], [8]],
      [[9], [10, 6, 12], [10], [11]], [[11], [12, 5, 12], [10], [11]],
      [[9], [12, 6, 10], [10], [11]], [[12], [13, 4, 13], [13], [14]],
      [[14, 4], [14, 3, 5], [5], [6]], [[5, 14], [6, 4, 14], [13], [14]],
      [[15, 3], [15, 2, 4], [2], [3]], [[1], [4, 1, 4], [2], [3]],
      [[3, 15], [4, 2, 15], [16], [16]], [[8], [7, 5, 7], [7], [7]], [[6], [6, 4, 9], [7], [8]],
      [[6], [9, 4, 6], [7], [7]], [[3], [4, 2, 6], [4], [5]], [[5], [6, 3, 8], [6], [7]],
      [[5], [8, 3, 5], [4], [5]], [[6], [9, 4, 7], [7], [8]], [[8], [8, 5, 11], [9], [10]],
      [[8], [11, 5, 9], [7], [8]], [[9], [9, 6, 12], [10], [11]], [[11], [12, 5, 12], [10], [11]],
      [[9], [12, 6, 9], [10], [10]], [[12], [13, 4, 13], [13], [14]],
      [[14, 5], [14, 4, 6], [5], [6]], [[4, 14], [5, 3, 14], [13], [14]],
      [[15, 6], [15, 5, 7], [7], [8]], [[8], [8, 6, 8], [7], [8]],
      [[6, 15], [7, 5, 15], [16], [16]]]

set_option synthInstance.maxSize 4000 in
/-- The hexagons and the meridian disc leave the inside and the outside. -/
theorem natCard_pieces : Nat.card (Quot discs.AreAdjacent) = 2 :=
  natCard_quot_areAdjacent discs (fun g => pieceOf none g.1 g.2.1 g.2.2.1 g.2.2.2)
    ![⟨0, false, false, ⟨0, by decide +kernel⟩⟩, ⟨0, false, true, ⟨1, by decide +kernel⟩⟩]
    (fun g => rankOf (rank none) g.1 g.2.1 g.2.2.1 g.2.2.2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option synthInstance.maxSize 4000 in
/-- The longitude does not cut the outside in two. -/
theorem natCard_pieces_longitude : Nat.card (Quot (discsAndCurve false).AreAdjacent) = 2 :=
  natCard_quot_areAdjacent (discsAndCurve false)
    (fun g => pieceOf (some false) g.1 g.2.1 g.2.2.1 g.2.2.2)
    ![⟨0, false, false, ⟨0, by decide +kernel⟩⟩, ⟨0, false, true, ⟨1, by decide +kernel⟩⟩]
    (fun g => rankOf (rank (some false)) g.1 g.2.1 g.2.2.1 g.2.2.2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The pieces beside the circle: the third one, `2`, lies between the circle and its hexagon. -/
abbrev circlePiece (d : Fin 36) (c top : Bool) (i : ℕ) : Fin 3 :=
  if pieceOf (some true) d c top i = 0 then 0
  else if IsExtra (some true) (edgeOf d) ∧ i = if hexagonOf d = 0 then 2 else 1 then 2 else 1

/-- The circle cuts the outside in two. -/
theorem two_lt_natCard_pieces_circle : 2 < Nat.card (Quot (discsAndCurve true).AreAdjacent) := by
  let f (g : (discsAndCurve true).Gap) : Fin 3 := circlePiece g.1 g.2.1 g.2.2.1 g.2.2.2
  have hf : ∀ a b, (discsAndCurve true).AreAdjacent a b → f a = f b := by
    rintro a b (rfl | ⟨d, top, rfl, rfl⟩ | ⟨d, top, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · revert a
      decide +kernel
    · revert d top
      decide +kernel
    · revert d top
      decide +kernel
    · revert x
      decide +kernel
  have h : ∀ i : Fin 3, circlePiece 2 false true i = i := by decide +kernel
  have hs : Function.Surjective (Quot.lift f hf) := fun i =>
    ⟨Quot.mk _ ⟨2, false, true, ⟨i, by revert i; decide +kernel⟩⟩, h i⟩
  simpa [Nat.lt_iff_add_one_le] using Nat.card_le_card_of_surjective _ hs

/-- The first point of a leg in the top sheet. -/
abbrev firstPoint (d : Fin 36) : hexagons.SidePoint (mid none) fun _ => 0 :=
  ⟨d, false, true, ⟨0, by revert d; decide +kernel⟩⟩

/-- A hexagon goes from the first point of a leg to the leg before. -/
theorem partner_firstPoint_ne : ∀ d, (partner none (firstPoint d)).1 ≠ d := by
  decide +kernel

/-- Every leg has a passage. -/
theorem hasPassage (d : Fin 36) : (ofSystem discs).HasPassage d :=
  ⟨firstPoint d, 0, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k), rfl,
    partner_firstPoint_ne d⟩

end FurtherNotions.WalkerWang.SolidTorus
