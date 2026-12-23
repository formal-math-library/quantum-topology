/-
A cellulated solid torus with smooth boundary, as long as one likes, and a longitude on it.
-/
import Canon.Lemmas.CombinatorialMap.EdgeWord
import Canon.Lemmas.FockGoncharov.Cycles
import Canon.Lemmas.LatticeConjectures.PlaquetteCurvesExamples
import Mathlib.Data.ZMod.Basic

/-!
# Long solid tori

The boundary of a solid torus is cut into hexagons, in `n + 3` rows of two hexagons each, and a
meridian disc in every row cuts the inside into balls. A row has four vertices `(i, t)` with three
legs `(i, t, k)` each. The legs `0` and `1` of the vertices `(i, false)` lead to the vertices
`(i', true)` of the same row, and the legs `2` to those of the row before.

The curves of the hexagons lie in the top sheet, so that the outside is above, and those of the
discs in the bottom sheet. A longitude runs on the outside between the hexagons, from row to row:
strings of any length lie on it.

All that has to be checked concerns the points of one row and the numbers of rows between
neighbours. So it is settled by computation for all lengths at once.

## Main definitions

* `FurtherNotions.WalkerWang.LongTorus.hexagons`: the lattice on the torus.
* `FurtherNotions.WalkerWang.LongTorus.discs`: the curves of the hexagons and of the meridian discs.
* `FurtherNotions.WalkerWang.LongTorus.discsAndLongitude`: the same with one more curve, the longitude.

## Main results

* `FurtherNotions.WalkerWang.LongTorus.natCard_pieces`: the curves leave the outside and a ball in every
  row, with or without the longitude.
* `FurtherNotions.WalkerWang.LongTorus.iterate_longitudeStart`: the longitude goes from row to row.
-/

namespace FurtherNotions.WalkerWang.LongTorus

open CombinatorialMapB LatticeConjectures

/-! ### The lattice -/

/-- The legs `(i, t, k)` of one row: the legs `k` of the vertices `(i, t)`. -/
abbrev Leg : Type := Bool × Bool × Fin 3

/-- The `k`-th leg after `d` at the same vertex. -/
abbrev turn (k : Fin 3) (d : Leg) : Leg := (d.1, d.2.1, d.2.2 + k)

/-- The leg at the other end of an edge. -/
abbrev across (d : Leg) : Leg := (xor d.1 (d.2.2 = 1), !d.2.1, d.2.2)

/-- How many rows further the other end of an edge is. -/
abbrev shift (d : Leg) : ℤ := if d.2.2 = 2 then bif d.2.1 then 1 else -1 else 0

/-- The edge of a leg, named by its end with `t = false`. -/
abbrev edgeOf (d : Leg) : Bool × Fin 3 := (bif d.2.1 then (across d).1 else d.1, d.2.2)

/-- How many rows further that end is. -/
abbrev edgeShift (d : Leg) : ℤ := bif d.2.1 then shift d else 0

/-- The hexagon on the left of a leg. -/
abbrev hexagonOf (d : Leg) : Bool :=
  xor d.1 (bif d.2.1 then decide (d.2.2 ≠ 2) else decide (d.2.2 = 2))

/-- How many rows further that hexagon is. -/
abbrev hexagonShift (d : Leg) : ℤ :=
  if d.2.2 = 0 then bif d.2.1 then -1 else 0 else bif d.2.1 then 0 else -1

/-- The next leg of the hexagon on the left, with its row. -/
abbrev along (x : ℤ × Leg) : ℤ × Leg := (x.1 + shift x.2, turn 2 (across x.2))

variable (n : ℕ)

/-- The darts are the legs of all rows. -/
abbrev Dart : Type := ZMod (n + 3) × Leg

/-- The other end of an edge. -/
def flipDart (d : Dart n) : Dart n := (d.1 + shift d.2, across d.2)

/-- An edge has two ends. -/
theorem flipDart_flipDart (d : Dart n) : flipDart n (flipDart n d) = d := by
  obtain ⟨j, d⟩ := d
  have h : ∀ d : Leg, shift d + shift (across d) = 0 ∧ across (across d) = d := by decide
  refine Prod.ext ?_ (h d).2
  show j + (shift d : ZMod (n + 3)) + (shift (across d) : ZMod (n + 3)) = j
  rw [add_assoc, ← Int.cast_add, (h d).1, Int.cast_zero, add_zero]

/-- Two legs have the same edge if and only if they are its ends. -/
theorem edge_eq_iff (d d' : Dart n) :
    (d.1 + (edgeShift d.2 : ZMod (n + 3)), edgeOf d.2) = (d'.1 + ↑(edgeShift d'.2), edgeOf d'.2) ↔
      d' = d ∨ d' = flipDart n d := by
  obtain ⟨j, d⟩ := d
  obtain ⟨j', d'⟩ := d'
  constructor
  · intro h
    have h₁ : j + (edgeShift d : ZMod (n + 3)) = j' + (edgeShift d' : ZMod (n + 3)) :=
      congrArg Prod.fst h
    obtain rfl | ⟨rfl, h₂⟩ := (by decide : ∀ d d' : Leg, edgeOf d = edgeOf d' → d' = d ∨
      d' = across d ∧ edgeShift d' + shift d = edgeShift d) d d' (congrArg Prod.snd h)
    · exact Or.inl (Prod.ext (add_right_cancel h₁).symm rfl)
    · refine Or.inr (Prod.ext ?_ rfl)
      rw [← h₂, Int.cast_add, add_left_comm, add_comm j', add_right_inj] at h₁
      exact h₁.symm
  · rintro (h | h)
    · rw [h]
    · obtain ⟨h₁, rfl⟩ := Prod.mk.inj h
      subst h₁
      obtain ⟨h₂, h₃⟩ := (by decide : ∀ d : Leg, shift d + edgeShift (across d) = edgeShift d ∧
        edgeOf (across d) = edgeOf d) d
      refine Prod.ext ?_ h₃.symm
      show j + (edgeShift d : ZMod (n + 3)) = j + (shift d : ZMod (n + 3)) + _
      rw [← h₂, Int.cast_add, add_assoc]

/-- The hexagonal lattice on the torus with two hexagons in every row. -/
def hexagons : CombinatorialMapB (Dart n) (ZMod (n + 3) × Bool × Bool) (ZMod (n + 3) × Bool × Fin 3)
    (ZMod (n + 3) × Bool) :=
  ofTables
    ⟨Prod.map id (turn 1), Prod.map id (turn 2),
      fun d => Prod.ext rfl ((by decide : ∀ d, turn 2 (turn 1 d) = d) d.2),
      fun d => Prod.ext rfl ((by decide : ∀ d, turn 1 (turn 2 d) = d) d.2)⟩
    ⟨flipDart n, flipDart n, flipDart_flipDart n, flipDart_flipDart n⟩
    (fun d => (d.1, d.2.1, d.2.2.1)) (fun d => (d.1 + edgeShift d.2, edgeOf d.2))
    (fun d => (d.1 + hexagonShift d.2, hexagonOf d.2)) 6
    (flipDart_flipDart n)
    (fun d h => (by decide : ∀ d, across d ≠ d) d.2 (congrArg Prod.snd h))
    (fun v => ⟨(v.1, v.2.1, v.2.2, 0), rfl⟩)
    (fun e => ⟨(e.1, e.2.1, false, e.2.2), Prod.ext (by simp [edgeShift]) rfl⟩)
    (fun f => ⟨(f.1, f.2, false, 0), Prod.ext (by simp) (by simp [hexagonOf])⟩)
    (fun _ => rfl)
    (fun d d' h => by
      obtain ⟨j, d⟩ := d
      obtain ⟨j', d'⟩ := d'
      obtain rfl : j = j' := congrArg Prod.fst h
      obtain ⟨k, hk, hk'⟩ := (by decide : ∀ d d' : Leg, (d.1, d.2.1) = (d'.1, d'.2.1) →
        ∃ k < 6, (turn 1)^[k] d = d') d d' (congrArg Prod.snd h)
      refine ⟨k, hk, ?_⟩
      show (Prod.map id (turn 1))^[k] (j, d) = (j, d')
      rw [Prod.map_iterate, Prod.map_apply, hk', Function.iterate_id, id])
    (edge_eq_iff n)
    (fun d => by
      obtain ⟨j, d⟩ := d
      obtain ⟨h₂, h₃⟩ := (by decide : ∀ d : Leg, shift d + hexagonShift (turn 2 (across d)) =
        hexagonShift d ∧ hexagonOf (turn 2 (across d)) = hexagonOf d) d
      refine Prod.ext ?_ h₃
      show j + (shift d : ZMod (n + 3)) + _ = j + (hexagonShift d : ZMod (n + 3))
      rw [← h₂, Int.cast_add, add_assoc]
      rfl)
    (fun d d' h => by
      obtain ⟨j, d⟩ := d
      obtain ⟨j', d'⟩ := d'
      have h₁ : j + (hexagonShift d : ZMod (n + 3)) = j' + (hexagonShift d' : ZMod (n + 3)) :=
        congrArg Prod.fst h
      obtain ⟨k, hk, hk'⟩ := (by decide : ∀ d d' : Leg, hexagonOf d = hexagonOf d' → ∃ k < 6,
        along^[k] (0, d) = (hexagonShift d - hexagonShift d', d')) d d' (congrArg Prod.snd h)
      refine ⟨k, hk, ?_⟩
      have hs : Function.Semiconj (fun x : ℤ × Leg => (j + (x.1 : ZMod (n + 3)), x.2)) along
          fun x => Prod.map id (turn 2) (flipDart n x) :=
        fun x => Prod.ext (by simp [flipDart, add_assoc]) rfl
      have h₂ := hs.iterate_right k (0, d)
      rw [hk'] at h₂
      dsimp only at h₂
      rw [Int.cast_zero, add_zero] at h₂
      refine h₂.symm.trans (Prod.ext ?_ rfl)
      rw [Int.cast_sub, ← add_sub_assoc, h₁, add_sub_cancel_right])

/-- Three edges end at every vertex. -/
theorem isTrivalent_hexagons : (hexagons n).IsTrivalent := fun d =>
  ⟨Prod.ext rfl ((by decide : ∀ d, turn 1 (turn 1 (turn 1 d)) = d) d.2),
    fun h => (by decide : ∀ d, turn 1 d ≠ d) d.2 (congrArg Prod.snd h)⟩

variable {n}

/-- The outside is connected even when it is cut along the longitude: a function on the legs is
constant if it does not change along the boundary of a hexagon, nor from one end to the other of an
edge that the longitude does not run along. -/
theorem eq_of_invariant {X : Type} {f : Dart n → X}
    (hf : ∀ j d, (edgeOf d).1 = true ∨ d.2.2 = 1 → f (flipDart n (j, d)) = f (j, d))
    (ht : ∀ j d, f (flipDart n (j, turn 2 d)) = f (j, d)) (d : Dart n) :
    f d = f (0, true, false, 0) := by
  have h₁ (j : ZMod (n + 3)) (i t : Bool) (k : Fin 3) (h : i = true ∨ k = 2) :
      f (j, i, t, k) = f (j, i, t, k + 2) :=
    (ht j (i, t, k)).symm.trans (hf j _ (by revert i t k; decide))
  have h₂ (j : ZMod (n + 3)) (t : Bool) (k : Fin 3) : f (j, true, t, k) = f (j, true, t, 0) := by
    fin_cases k
    · rfl
    · exact h₁ j true t 1 (Or.inl rfl)
    · exact (h₁ j true t 2 (Or.inl rfl)).trans (h₁ j true t 1 (Or.inl rfl))
  have h₃ (j : ZMod (n + 3)) : f (j, true, true, 0) = f (j, true, false, 0) := by
    simpa [flipDart, across] using hf j (true, false, 0) (by decide)
  have h₄ (m : ℕ) : f (m, true, false, 0) = f (0, true, false, 0) := by
    induction m with
    | zero => rw [Nat.cast_zero]
    | succ m ih =>
      rw [← ih, ← h₃ m, ← h₂ m true 2, ← h₂ _ false 2, Nat.cast_succ]
      simpa [flipDart, across] using hf m (true, true, 2) (by decide)
  have h₅ (j : ZMod (n + 3)) (t : Bool) (k : Fin 3) :
      f (j, true, t, k) = f (0, true, false, 0) := by
    rw [h₂, ← h₄ j.val, ZMod.natCast_zmod_val]
    cases t
    · rfl
    · exact h₃ j
  have h₆ (j : ZMod (n + 3)) (t : Bool) : f (j, false, t, 1) = f (0, true, false, 0) := by
    rw [← hf j (false, t, 1) (Or.inr rfl)]
    exact h₅ _ _ _
  have h₇ (j : ZMod (n + 3)) (t : Bool) : f (j, false, t, 2) = f (0, true, false, 0) :=
    (h₁ j false t 2 (Or.inr rfl)).trans (h₆ j t)
  obtain ⟨j, _ | _, t, k⟩ := d
  · fin_cases k
    · exact (ht j (false, t, 0)).symm.trans (h₇ _ _)
    · exact h₆ j t
    · exact h₇ j t
  · exact h₅ j t k

/-- A path in the lattice gets at most one row further with every edge. -/
theorem exists_row_of_isPath {γ : List (Dart n)} {u w : ZMod (n + 3) × Bool × Bool}
    (h : (hexagons n).IsPath γ u w) : ∃ r : ℤ, |r| ≤ γ.length ∧ w.1 = u.1 + r := by
  induction γ generalizing u with
  | nil => exact ⟨0, by simp, by rw [show u = w from h, Int.cast_zero, add_zero]⟩
  | cons d γ ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨r, hr, hw⟩ := ih h
    refine ⟨shift d.2 + r, ?_, ?_⟩
    · have := (by decide : ∀ d : Leg, |shift d| ≤ 1) d.2
      have := abs_add_le (shift d.2) r
      rw [List.length_cons]
      omega
    · rw [hw, Int.cast_add, ← add_assoc]
      rfl

/-! ### The points and chords of one row

The value of `str` says whether the longitude is there. -/

/-- The points on an edge: in the top sheet those of the two hexagons and that of the longitude
between them, in the bottom sheet that of the disc. -/
abbrev pointsOn (str : Bool) (e : Bool × Fin 3) (top : Bool) : ℕ :=
  bif top then if str ∧ e.1 = false ∧ e.2 ≠ 1 then 3 else 2 else if e.2 = 2 then 0 else 1

/-- The points of one row. -/
abbrev Point (str : Bool) : Type :=
  Σ d : Leg, Σ c : Bool, Σ top : Bool, Fin (bif c then 0 else pointsOn str (edgeOf d) top)

/-- The leg and the number of the other end of the chord at a point. The last point of a leg in the
top sheet goes to the first point of the next leg, round the corner of a hexagon. -/
abbrev partnerIndex (str : Bool) (d : Leg) (top : Bool) (i : ℕ) : Leg × ℕ :=
  bif top then
    if i + 1 = pointsOn str (edgeOf d) true then (turn 1 d, 0)
    else if i = 0 then (turn 2 d, pointsOn str (edgeOf (turn 2 d)) true - 1)
    else (turn (if d.2.2 = 0 then 2 else 1) d, 1)
  else (turn (if d.2.2 = 0 then 1 else 2) d, 0)

/-- The other end of each chord is a point of its side. -/
theorem partnerIndex_lt (str : Bool) : ∀ x : Point str,
    (partnerIndex str x.1 x.2.2.1 x.2.2.2).2 <
      pointsOn str (edgeOf (partnerIndex str x.1 x.2.2.1 x.2.2.2).1) x.2.2.1 := by
  revert str
  decide +kernel

/-- The other end of the chord at a point. -/
def partner (str : Bool) (x : Point str) : Point str :=
  ⟨(partnerIndex str x.1 x.2.2.1 x.2.2.2).1, false, x.2.2.1, ⟨_, partnerIndex_lt str x⟩⟩

/-- A chord has two ends. -/
theorem partner_partner (str : Bool) : ∀ x, partner str (partner str x) = x := by
  revert str
  decide +kernel

/-- The number of legs passed on the way counterclockwise from one point to another. -/
def legs {str : Bool} (x y : Point str) : ℕ :=
  if x.1 = y.1 then if toLex (y.2.1, (y.2.2.2 : ℕ)) < toLex (x.2.1, (x.2.2.2 : ℕ)) then 3 else 0
  else if turn 1 x.1 = y.1 then 1 else 2

/-- The position of a point as seen from another one. -/
def arc {str : Bool} (x y : Point str) : ℕ ×ₗ (Bool ×ₗ ℕ) :=
  toLex (legs x y, toLex (y.2.1, (y.2.2.2 : ℕ)))

set_option synthInstance.maxSize 4000 in
/-- The chords of a hexagon do not cross. -/
theorem noncrossing_partner (str : Bool) : ∀ x z : Point str, (z.1.1, z.1.2.1) = (x.1.1, x.1.2.1) →
    z.2.2.1 = x.2.2.1 → z ≠ x → arc x z < arc x (partner str x) →
      arc x (partner str z) < arc x (partner str x) := by
  revert str
  decide +kernel

/-- The point of the next hexagon, its row left aside. -/
def join {str : Bool} : Point str → Point str
  | ⟨d, false, top, i⟩ => ⟨across d, false, top, Fin.cast (congrArg (fun e => pointsOn str e top)
      ((by decide : ∀ d, edgeOf d = edgeOf (across d)) d)) i.rev⟩
  | ⟨_, true, _, i⟩ => i.elim0

/-- The next point of a curve, with its row. -/
def step {str : Bool} (x : ℤ × Point str) : ℤ × Point str :=
  (x.1 + shift (partner str x.2).1, join (partner str x.2))

/-- The curve of a point: a hexagon, `0` or `1`, the disc, `2`, or the longitude, `none`. -/
def colour {str : Bool} (x : Point str) : Option (Fin 3) :=
  bif x.2.2.1 then
    if (x.2.2.2 : ℕ) + 1 = pointsOn str (edgeOf x.1) true then
      some (bif hexagonOf x.1 then 1 else 0)
    else if (x.2.2.2 : ℕ) = 0 then some (bif hexagonOf (turn 2 x.1) then 1 else 0) else none
  else some 2

/-- How many rows further the hexagon or the disc of a point is. -/
def rows {str : Bool} (x : Point str) : ℤ :=
  bif x.2.2.1 then
    if (x.2.2.2 : ℕ) + 1 = pointsOn str (edgeOf x.1) true then hexagonShift x.1
    else if (x.2.2.2 : ℕ) = 0 then hexagonShift (turn 2 x.1) else 0
  else 0

/-- Whether the curve of a point enters the vertex there. -/
def isEntry {str : Bool} (x : Point str) : Bool :=
  bif x.2.2.1 then
    decide ((x.2.2.2 : ℕ) + 1 = pointsOn str (edgeOf x.1) true ∨
      (x.2.2.2 : ℕ) ≠ 0 ∧ x.1.2.2 = bif x.1.2.1 then 0 else 2)
  else decide (x.1.2.2 = bif x.1.2.1 then 1 else 0)

/-- The points at which the curves of the hexagons and of the disc start. -/
def startPoint (str : Bool) (q : Fin 3) : Point str :=
  ⟨(q = 1, false, 0), false, q ≠ 2, ⟨pointsOn str (q = 1, 0) (q ≠ 2) - 1, by
    revert str q; decide +kernel⟩⟩

/-- The point at which the longitude starts. -/
def longitudeStart : Point true := ⟨(false, false, 2), false, true, ⟨1, by decide⟩⟩

/-- A chord belongs to one curve, which enters at one of its ends. -/
theorem colour_partner (str : Bool) : ∀ x : Point str, colour (partner str x) = colour x ∧
    rows (partner str x) = rows x ∧ isEntry (partner str x) = !isEntry x := by
  revert str
  decide +kernel

/-- A curve goes on as the same curve. -/
theorem colour_step (str : Bool) : ∀ x : Point str, colour (step (0, x)).2 = colour x ∧
    (colour x ≠ none → (step (0, x)).1 + rows (step (0, x)).2 = rows x) ∧
      isEntry (step (0, x)).2 = isEntry x := by
  revert str
  decide +kernel

/-- The curves of the hexagons and of the disc start by entering a vertex. -/
theorem colour_startPoint (str : Bool) : ∀ q, colour (startPoint str q) = some q ∧
    rows (startPoint str q) = 0 ∧ isEntry (startPoint str q) = true := by
  revert str
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- The curves of the hexagons and of the disc pass all their points within six steps. -/
theorem exists_step (str : Bool) : ∀ x : Point str, ∀ q, colour x = some q → ∃ m < 6,
    step^[m] (rows x, startPoint str q) = (0, x) ∨
      step^[m] (rows x, startPoint str q) = (0, partner str x) := by
  revert str
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- A curve that enters two vertices along the same edge of a row does so at one point, or the
hexagons are neighbours. -/
theorem eq_of_edgeOf (str : Bool) : ∀ x y : Point str, isEntry x = true → isEntry y = true →
    colour x = colour y → edgeOf x.1 = edgeOf y.1 → x = y ∨ colour x ≠ none ∧
      (rows x - edgeShift x.1 = rows y - edgeShift y.1 + 1 ∨
        rows x - edgeShift x.1 + 1 = rows y - edgeShift y.1) := by
  revert str
  decide +kernel

/-! ### The curves -/

/-- The points on an edge, which do not depend on its row. -/
abbrev mid (n : ℕ) (str : Bool) (e : ZMod (n + 3) × Bool × Fin 3) (top : Bool) : ℕ :=
  pointsOn str e.2 top

variable {str : Bool}

/-- The point `x` of the row `j`. -/
def place (j : ZMod (n + 3)) (x : Point str) : (hexagons n).SidePoint (mid n str) fun _ => 0 :=
  ⟨(j, x.1), x.2⟩

/-- A point in its row. -/
def inRow (x : (hexagons n).SidePoint (mid n str) fun _ => 0) : Point str := ⟨x.1.2, x.2⟩

/-- The point `x` of a row that is counted from the row `j`. -/
def spot (j : ZMod (n + 3)) (x : ℤ × Point str) : (hexagons n).SidePoint (mid n str) fun _ => 0 :=
  place (j + x.1) x.2

/-- No row further is the same row. -/
theorem spot_zero (j : ZMod (n + 3)) (x : Point str) : spot j (0, x) = place j x := by
  rw [spot, Int.cast_zero, add_zero]

/-- The chords of all rows. -/
def chords (str : Bool) : Equiv.Perm ((hexagons n).SidePoint (mid n str) fun _ => 0) :=
  Function.Involutive.toPerm (fun x => place x.1.1 (partner str (inRow x))) fun x =>
    congrArg (place x.1.1) (partner_partner str (inRow x))

/-- A chord joins different points at one vertex. -/
theorem chords_spec (x : (hexagons n).SidePoint (mid n str) fun _ => 0) :
    chords str x ≠ x ∧ (hexagons n).vert (chords str x).1 = (hexagons n).vert x.1 := by
  have h : ∀ (str : Bool) (x : Point str), partner str x ≠ x ∧
      ((partner str x).1.1, (partner str x).1.2.1) = (x.1.1, x.1.2.1) := by decide +kernel
  exact ⟨fun h' => (h str (inRow x)).1 (congrArg inRow h'), Prod.ext rfl (h str (inRow x)).2⟩

/-- The position of a point of a row as seen from another one is that in the row. -/
theorem arcPosition_place (j : ZMod (n + 3)) (x y : Point str) :
    arcPosition (place j x) (place j y) = arc x y := by
  have h : ∀ a b : Leg, ((j, a) = (j, b)) = (a = b) := fun a b => by simp
  have h' : ((hexagons n).rot (place j x).1 = (place j y).1) = (turn 1 x.1 = y.1) := h _ _
  have h'' : ((place j x).1 = (place j y).1) = (x.1 = y.1) := h _ _
  unfold arcPosition legsPassed
  simp only [h', h'']
  rfl

/-- The chords do not cross. -/
theorem noncrossing (str : Bool) (x z : (hexagons n).SidePoint (mid n str) fun _ => 0)
    (hv : (hexagons n).vert z.1 = (hexagons n).vert x.1) (hs : z.2.2.1 = x.2.2.1) (hne : z ≠ x)
    (h : arcPosition x z < arcPosition x (chords str x)) :
    arcPosition x (chords str z) < arcPosition x (chords str x) := by
  obtain ⟨⟨j, a⟩, x⟩ := x
  obtain ⟨⟨j', c⟩, z⟩ := z
  obtain rfl : j' = j := congrArg Prod.fst hv
  have h₁ := arcPosition_place j' (str := str) ⟨a, x⟩
  have := noncrossing_partner str ⟨a, x⟩ ⟨c, z⟩ (congrArg Prod.snd hv) hs (fun h => hne ?_) ?_
  · exact (h₁ _).trans_lt (this.trans_eq (h₁ _).symm)
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    rw [eq_of_heq h]
  · exact (h₁ _).symm.trans_lt (h.trans_eq (h₁ _))

/-- The point of the next hexagon, with its row. -/
theorem joinPoint_place (j : ZMod (n + 3)) (x : Point str) :
    joinPoint (place j x) = place (j + shift x.1 : ZMod (n + 3)) (join x) := by
  obtain ⟨d, _ | _, top, i⟩ := x
  · rfl
  · exact i.elim0

/-- The steps of a curve are those in the rows. -/
theorem semiconj_spot (j : ZMod (n + 3)) :
    Function.Semiconj (spot (str := str) j) step fun x => joinPoint (chords str x) := fun x => by
  show _ = joinPoint (place _ _)
  rw [joinPoint_place, spot, step, Int.cast_add, ← add_assoc]
  rfl

/-- The curve of a point: a hexagon or a disc with its row, or the longitude, `none`. -/
def label (x : (hexagons n).SidePoint (mid n str) fun _ => 0) : Option (ZMod (n + 3) × Fin 3) :=
  (colour (inRow x)).map fun q => (x.1.1 + rows (inRow x), q)

/-- The point at which the curve of a hexagon or of a disc starts. -/
def start (str : Bool) (p : ZMod (n + 3) × Fin 3) :
    (hexagons n).SidePoint (mid n str) fun _ => 0 :=
  place p.1 (startPoint str p.2)

/-- Each curve starts at one of its points. -/
theorem label_start (str : Bool) (p : ZMod (n + 3) × Fin 3) : label (start str p) = some p := by
  obtain ⟨h₁, h₂, -⟩ := colour_startPoint str p.2
  show (colour (startPoint str p.2)).map _ = _
  rw [h₁]
  show some (p.1 + (rows (startPoint str p.2) : ZMod (n + 3)), p.2) = some p
  rw [h₂, Int.cast_zero, add_zero]

/-- A chord belongs to one curve. -/
theorem label_chords (x : (hexagons n).SidePoint (mid n str) fun _ => 0) :
    label (chords str x) = label x := by
  obtain ⟨h₁, h₂, -⟩ := colour_partner str (inRow x)
  show (colour (partner str (inRow x))).map
    (fun q => (x.1.1 + (rows (partner str (inRow x)) : ZMod (n + 3)), q)) = _
  rw [h₁, h₂]
  rfl

/-- A curve goes on as the same curve. -/
theorem label_next (x : (hexagons n).SidePoint (mid n str) fun _ => 0) :
    label (joinPoint (chords str x)) = label x ∧
      isEntry (inRow (joinPoint (chords str x))) = isEntry (inRow x) := by
  obtain ⟨h₁, h₂, h₃⟩ := colour_step str (inRow x)
  have h : joinPoint (chords str x) = spot x.1.1 (step (0, inRow x)) := by
    rw [semiconj_spot x.1.1, spot_zero]
    rfl
  rw [h]
  refine ⟨?_, h₃⟩
  show (colour (step (0, inRow x)).2).map (fun q =>
    (x.1.1 + ((step (0, inRow x)).1 : ZMod (n + 3)) + (rows (step (0, inRow x)).2 : ZMod (n + 3)),
      q)) = (colour (inRow x)).map fun q => (x.1.1 + (rows (inRow x) : ZMod (n + 3)), q)
  rw [h₁]
  rcases h₄ : colour (inRow x) with _ | q
  · rfl
  · rw [← h₂ (by simp [h₄]), Int.cast_add, ← add_assoc]

/-- All points of a curve belong to it. -/
theorem label_iterate (m : ℕ) (x : (hexagons n).SidePoint (mid n str) fun _ => 0) :
    label ((fun y => joinPoint (chords str y))^[m] x) = label x ∧
      isEntry (inRow ((fun y => joinPoint (chords str y))^[m] x)) = isEntry (inRow x) := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(label_next _).1.trans ih.1, (label_next _).2.trans ih.2⟩

/-- The chords that a curve passes belong to it. -/
theorem label_eq_of_iterate {m : ℕ} {x y : (hexagons n).SidePoint (mid n str) fun _ => 0}
    (h : (fun y => joinPoint (chords str y))^[m] y = x ∨
      (fun y => joinPoint (chords str y))^[m] y = chords str x) : label x = label y := by
  rw [← (label_iterate m y).1]
  obtain h | h := h
  · rw [h]
  · rw [h, label_chords]

/-- The curve of a hexagon or of a disc passes all its chords. -/
theorem exists_iterate (x : (hexagons n).SidePoint (mid n str) fun _ => 0)
    {p : ZMod (n + 3) × Fin 3} (hp : label x = some p) : ∃ m,
      (fun y => joinPoint (chords str y))^[m] (start str p) = x ∨
        (fun y => joinPoint (chords str y))^[m] (start str p) = chords str x := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨m, -, h⟩ := exists_step str (inRow x) q hq
  have hs := (semiconj_spot (str := str) x.1.1).iterate_right m (rows (inRow x), startPoint str q)
  refine ⟨m, h.imp (fun h => ?_) fun h => ?_⟩ <;>
  · refine hs.symm.trans ?_
    rw [h, spot_zero]
    rfl

/-- A curve enters one vertex at most along each edge. -/
theorem eq_of_edge_eq {x y : (hexagons n).SidePoint (mid n str) fun _ => 0}
    (hx : isEntry (inRow x) = true) (hy : isEntry (inRow y) = true) (h : label x = label y)
    (he : (hexagons n).edge x.1 = (hexagons n).edge y.1) : x = y := by
  have he₁ : x.1.1 + (edgeShift (inRow x).1 : ZMod (n + 3)) =
      y.1.1 + (edgeShift (inRow y).1 : ZMod (n + 3)) := congrArg Prod.fst he
  have hc : colour (inRow x) = colour (inRow y) := by
    have := congrArg (Option.map Prod.snd) h
    simpa [label, Option.map_map, Function.comp_def] using this
  obtain h₀ | ⟨h₁, h₂⟩ := eq_of_edgeOf str (inRow x) (inRow y) hx hy hc (congrArg Prod.snd he)
  · have hj : x.1.1 = y.1.1 := by
      rw [h₀] at he₁
      exact add_right_cancel he₁
    exact (congrArg (fun j => place j (inRow x)) hj).trans (congrArg (place y.1.1) h₀)
  · exfalso
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 h₁
    have hr : x.1.1 + (rows (inRow x) : ZMod (n + 3)) =
        y.1.1 + (rows (inRow y) : ZMod (n + 3)) := by
      rw [label, label, ← hc, hq] at h
      exact congrArg Prod.fst (Option.some.inj h)
    have hd : ((rows (inRow x) - edgeShift (inRow x).1 : ℤ) : ZMod (n + 3)) =
        ((rows (inRow y) - edgeShift (inRow y).1 : ℤ) : ZMod (n + 3)) := by
      have := congrArg₂ (fun a b => a - b) hr he₁
      simpa only [add_sub_add_left_eq_sub, ← Int.cast_sub] using this
    have : Fact (1 < n + 3) := ⟨by omega⟩
    have h1 : (1 : ZMod (n + 3)) ≠ 0 := one_ne_zero
    rcases h₂ with h₂ | h₂
    · exact h1 (by rw [h₂] at hd; simp at hd)
    · exact h1 (by rw [← h₂] at hd; simp at hd)

/-- The closed curves with the points and chords of all rows, given by their starts. -/
def curves (str : Bool) {P : Type} (s : P → (hexagons n).SidePoint (mid n str) fun _ => 0)
    (hs : ∀ p, isEntry (inRow (s p)) = true)
    (hc : ∀ x, ∃! p, ∃ m, (fun y => joinPoint (chords str y))^[m] (s p) = x ∨
      (fun y => joinPoint (chords str y))^[m] (s p) = chords str x) :
    (hexagons n).PlaquetteSystem P where
  trivalent := isTrivalent_hexagons n
  mid := mid n str
  corner := fun _ => 0
  chord := chords str
  start := s
  chord_chord := (chords str).left_inv
  chord_ne x := (chords_spec x).1
  chord_vert x := (chords_spec x).2
  chord_sheet _ := rfl
  noncrossing := noncrossing str
  start_mid p := match s p with
    | ⟨_, false, _⟩ => rfl
    | ⟨_, true, _, i⟩ => i.elim0
  once p k m _ _ he := eq_of_edge_eq ((label_iterate k _).2.trans (hs p))
    ((label_iterate m _).2.trans (hs p)) ((label_iterate k _).1.trans (label_iterate m _).1.symm) he
  cover := hc

variable (n)

/-- The curves of the hexagons, `(j, 0)` and `(j, 1)`, and of the meridian discs, `(j, 2)`. -/
def discs : (hexagons n).PlaquetteSystem (ZMod (n + 3) × Fin 3) :=
  curves false (start false) (fun p => (colour_startPoint false p.2).2.2) fun x => by
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1
      ((by decide +kernel : ∀ x : Point false, colour x ≠ none) (inRow x))
    have hp : label x = some (x.1.1 + rows (inRow x), q) := by rw [label, hq]; rfl
    refine ⟨_, exists_iterate x hp, ?_⟩
    rintro p ⟨m, h⟩
    exact Option.some.inj ((label_start false p).symm.trans ((label_eq_of_iterate h).symm.trans hp))

/-- The longitude goes to the next row in two steps. -/
theorem iterate_longitudeStart (l : ℕ) : (fun y => joinPoint (chords true y))^[2 * l]
    (place (n := n) 0 longitudeStart) = place l longitudeStart := by
  induction l with
  | zero => rw [Nat.cast_zero]; rfl
  | succ l ih =>
    have h := (semiconj_spot (l : ZMod (n + 3))).iterate_right 2 (0, longitudeStart)
    rw [show 2 * (l + 1) = 2 + 2 * l by ring, Function.iterate_add_apply, ih, ← spot_zero, ← h,
      (by decide +kernel : step^[2] (0, longitudeStart) = (1, longitudeStart)), spot, Int.cast_one,
      Nat.cast_succ]

/-- The longitude passes all its chords. -/
theorem exists_iterate_longitudeStart (x : (hexagons n).SidePoint (mid n true) fun _ => 0)
    (hx : label x = none) : ∃ m,
      (fun y => joinPoint (chords true y))^[m] (place 0 longitudeStart) = x ∨
        (fun y => joinPoint (chords true y))^[m] (place 0 longitudeStart) = chords true x := by
  have h₀ := iterate_longitudeStart n x.1.1.val
  rw [ZMod.natCast_zmod_val] at h₀
  have h₁ : (fun y => joinPoint (chords true y))^[2 * x.1.1.val + 1] (place 0 longitudeStart) =
      place x.1.1 (step (0, longitudeStart)).2 := by
    rw [Function.iterate_succ_apply', h₀, ← spot_zero, ← spot_zero]
    exact (semiconj_spot x.1.1 _).symm.trans (congrArg (spot x.1.1)
      (by decide +kernel : step (0, longitudeStart) = (0, (step (0, longitudeStart)).2)))
  obtain h | h | h | h := (by decide +kernel : ∀ x : Point true, colour x = none →
    x = longitudeStart ∨ x = (step (0, longitudeStart)).2 ∨ partner true x = longitudeStart ∨
      partner true x = (step (0, longitudeStart)).2) (inRow x) (Option.map_eq_none_iff.1 hx)
  · exact ⟨_, Or.inl (h₀.trans (congrArg (place x.1.1) h.symm))⟩
  · exact ⟨_, Or.inl (h₁.trans (congrArg (place x.1.1) h.symm))⟩
  · exact ⟨_, Or.inr (h₀.trans (congrArg (place x.1.1) h.symm))⟩
  · exact ⟨_, Or.inr (h₁.trans (congrArg (place x.1.1) h.symm))⟩

/-- The same curves and the longitude, `none`. -/
def discsAndLongitude : (hexagons n).PlaquetteSystem (Option (ZMod (n + 3) × Fin 3)) :=
  curves true (fun p => p.elim (place 0 longitudeStart) (start true))
    (fun p => by
      cases p
      · exact (by decide +kernel : isEntry longitudeStart = true)
      · exact (colour_startPoint true _).2.2)
    fun x => by
      have hl : ∀ p : Option (ZMod (n + 3) × Fin 3),
          label (p.elim (place (n := n) 0 longitudeStart) (start true)) = p := by
        rintro (_ | p)
        · exact congrArg (Option.map _) (by decide +kernel : colour longitudeStart = none)
        · exact label_start true p
      refine ⟨label x, ?_, ?_⟩
      · rcases h : label x with _ | p
        · exact exists_iterate_longitudeStart n x h
        · exact exists_iterate x h
      · rintro p ⟨m, h⟩
        exact (hl p).symm.trans (label_eq_of_iterate h).symm

variable {n}

/-- A two-cell passes vertices of two rows at most. -/
theorem row_of_iterate (m : ℕ) (p : ZMod (n + 3) × Fin 3) : ∃ r : ℤ, (r = 0 ∨ r = -1) ∧
    p.1 = ((fun y => joinPoint (chords false y))^[m] (start false p)).1.1 + r := by
  obtain ⟨q, -, hq⟩ := Option.map_eq_some_iff.1
    ((label_iterate (str := false) m _).1.trans (label_start false p))
  exact ⟨_, (by decide +kernel : ∀ x : Point false, rows x = 0 ∨ rows x = -1) _,
    (congrArg Prod.fst hq).symm⟩

/-! ### The pieces -/

/-- The piece of a gap of a row: the outside, `none`, or the ball between the discs of two rows. -/
def pieceRow (str : Bool) (d : Leg) (c top : Bool) (i : ℕ) : Option ℤ :=
  if c = false ∧ top = true ∧ 0 < i ∧ i < pointsOn str (edgeOf d) true then none
  else if c = false ∧ i = 0 then some (hexagonShift (turn 2 d)) else some (hexagonShift d)

/-- The two sides of a gap belong to one piece. -/
theorem pieceRow_join (str : Bool) : ∀ (d : Leg) (top : Bool)
    (i : Fin (pointsOn str (edgeOf d) top + 1)), pieceRow str d false top i =
      (pieceRow str (across d) false top i.rev).map (shift d + ·) := by
  revert str
  decide +kernel

/-- The gaps round an end of a side belong to one piece. -/
theorem pieceRow_turn (str : Bool) : ∀ (d : Leg) (top : Bool),
    pieceRow str d false top (pointsOn str (edgeOf d) top) = pieceRow str d true top 0 ∧
      pieceRow str d true top 0 = pieceRow str (turn 1 d) false top 0 := by
  revert str
  decide +kernel

/-- The gaps at the two ends of a chord belong to one piece. -/
theorem pieceRow_partner (str : Bool) : ∀ x : Point str,
    pieceRow str x.1 x.2.1 x.2.2.1 (x.2.2.2 + 1) =
      pieceRow str (partner str x).1 false x.2.2.1 (partner str x).2.2.2 := by
  revert str
  decide +kernel

/-- The gaps on an edge are the first one, the last one, and in the top sheet the second one as seen
from either end, which belongs to the outside. -/
theorem gap_cases (str : Bool) : ∀ (d : Leg) (top : Bool)
    (i : Fin (pointsOn str (edgeOf d) top + 1)), i = 0 ∨ i = Fin.last _ ∨
      top = true ∧ pieceRow str d false true i = none ∧ ((i : ℕ) = 1 ∨ (i.rev : ℕ) = 1) := by
  revert str
  decide +kernel

variable {P : Type} {s : P → (hexagons n).SidePoint (mid n str) fun _ => 0}
  {hs : ∀ p, isEntry (inRow (s p)) = true}
  {hc : ∀ x, ∃! p, ∃ m, (fun y => joinPoint (chords str y))^[m] (s p) = x ∨
    (fun y => joinPoint (chords str y))^[m] (s p) = chords str x}

/-- The piece of a gap: the outside, `none`, or the ball between the discs of two rows. -/
def pieceOf (g : (ofSystem (curves str s hs hc)).Gap) : Option (ZMod (n + 3)) :=
  (pieceRow str g.1.2 g.2.1 g.2.2.1 g.2.2.2).map fun r : ℤ => g.1.1 + (r : ZMod (n + 3))

/-- Adjacent gaps belong to one piece. -/
theorem pieceOf_eq_of_areAdjacent (a b : (ofSystem (curves str s hs hc)).Gap)
    (h : (ofSystem (curves str s hs hc)).AreAdjacent a b) : pieceOf a = pieceOf b := by
  obtain rfl | ⟨⟨j, d⟩, top, rfl, rfl⟩ | ⟨⟨j, d⟩, top, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ := h
  · obtain ⟨⟨j, d⟩, _ | _, top, i⟩ := a
    · refine (congrArg (Option.map _) (pieceRow_join str d top i)).trans ?_
      rw [Option.map_map]
      refine congrArg (fun f => Option.map f (pieceRow str (across d) false top i.rev))
        (funext fun r => ?_)
      show j + ((shift d + r : ℤ) : ZMod (n + 3)) = j + (shift d : ZMod (n + 3)) + r
      rw [Int.cast_add, add_assoc]
    · rfl
  · exact congrArg (Option.map _) (pieceRow_turn str d top).1
  · exact congrArg (Option.map _) (pieceRow_turn str d top).2
  · exact congrArg (Option.map _) (pieceRow_partner str (inRow x))

/-- The class of a gap. -/
def piece (a : (ofSystem (curves str s hs hc)).Gap) :
    Quot (ofSystem (curves str s hs hc)).AreAdjacent := Quot.mk _ a

/-- Adjacent gaps have one class. -/
theorem piece_eq {a b : (ofSystem (curves str s hs hc)).Gap}
    (h : (ofSystem (curves str s hs hc)).AreAdjacent a b) : piece a = piece b := Quot.sound h

variable (hs hc) in
/-- The class of the corner after a leg. -/
def cornerPiece (d : Dart n) : Quot (ofSystem (curves str s hs hc)).AreAdjacent :=
  piece ⟨d, true, true, 0⟩

/-- A corner has one class in both sheets. -/
theorem piece_corner (d : Dart n) (top : Bool) (i : Fin 1) :
    piece ⟨d, true, top, i⟩ = cornerPiece hs hc d := by
  obtain rfl := Subsingleton.elim i 0
  cases top
  · exact piece_eq (Or.inl rfl)
  · rfl

/-- The last gap on an edge belongs to the corner after it. -/
theorem piece_last (d : Dart n) (top : Bool) :
    piece ⟨d, false, top, Fin.last _⟩ = cornerPiece hs hc d :=
  (piece_eq (Or.inr (Or.inl ⟨d, top, rfl, rfl⟩))).trans (piece_corner d top 0)

/-- The first gap on an edge belongs to the corner before it. -/
theorem piece_zero (d : Dart n) (top : Bool) :
    piece ⟨(hexagons n).rot d, false, top, 0⟩ = cornerPiece hs hc d :=
  (piece_eq (Or.inr (Or.inr (Or.inl ⟨d, top, rfl, rfl⟩)))).symm.trans (piece_corner d top 0)

/-- A gap on an edge has one class, seen from either end. -/
theorem piece_flip (d : Dart n) (top : Bool) (i : Fin (pointsOn str (edgeOf d.2) top + 1))
    (j : Fin (pointsOn str (edgeOf (across d.2)) top + 1)) (h : (j : ℕ) = i.rev) :
    piece (hs := hs) (hc := hc) ⟨flipDart n d, false, top, j⟩ = piece ⟨d, false, top, i⟩ :=
  (congrArg (fun j => piece ⟨flipDart n d, false, top, j⟩) (Fin.ext h)).trans
    (piece_eq (hs := hs) (hc := hc) (a := ⟨d, false, top, i⟩) (Or.inl rfl)).symm

/-- The corners of a hexagon have one class. -/
theorem cornerPiece_eq {d d' : Dart n} (h : (hexagons n).face d = (hexagons n).face d') :
    cornerPiece hs hc d = cornerPiece hs hc d' := by
  refine FockGoncharov.apply_eq_of_sameCycle (fun d => ?_) (((hexagons n).face_eq_iff d d').1 h)
  have h₁ := piece_zero (hs := hs) (hc := hc) (((hexagons n).rot⁻¹ * (hexagons n).flip) d) true
  rw [show (hexagons n).rot (((hexagons n).rot⁻¹ * (hexagons n).flip) d) = (hexagons n).flip d from
    (hexagons n).rot.apply_symm_apply _] at h₁
  rw [← h₁, ← piece_last d true]
  exact piece_flip d true (Fin.last _) 0 (by simp)

/-- The corners on either side of an edge between two rows have one class, as no disc is there. -/
theorem cornerPiece_turn (j : ZMod (n + 3)) (d : Leg) (hd : d.2.2 = 2) :
    cornerPiece hs hc (j, turn 2 d) = cornerPiece hs hc (j, d) := by
  obtain ⟨i, t, _⟩ := d
  obtain rfl := hd
  exact (piece_zero (j, turn 2 (i, t, 2)) false).symm.trans (piece_last (j, i, t, 2) false)

/-- The class of a corner depends on the row of its hexagon only. -/
theorem cornerPiece_eq_of_row {d d' : Dart n}
    (h : ((hexagons n).face d).1 = ((hexagons n).face d').1) :
    cornerPiece hs hc d = cornerPiece hs hc d' := by
  have h₁ (d : Dart n) : cornerPiece hs hc d =
      cornerPiece hs hc (((hexagons n).face d).1, false, true, 2) := by
    rcases h₂ : ((hexagons n).face d).2 with _ | _
    · exact cornerPiece_eq (Prod.ext (by simp [hexagons, ofTables]) h₂)
    · exact (cornerPiece_eq (Prod.ext (by simp [hexagons, ofTables]) h₂)).trans
        (cornerPiece_turn _ (false, true, 2) rfl)
  rw [h₁ d, h, ← h₁]

/-- Every edge has a second gap in the top sheet. -/
theorem one_lt_gaps (str : Bool) : ∀ d : Leg, 1 < pointsOn str (edgeOf d) true + 1 := by
  revert str
  decide

variable (hs hc) in
/-- The class of the second gap on an edge in the top sheet, between the two hexagons there. -/
def edgePiece (d : Dart n) : Quot (ofSystem (curves str s hs hc)).AreAdjacent :=
  piece ⟨d, false, true, ⟨1, one_lt_gaps str d.2⟩⟩

/-- It is the second one from the other end as well if the longitude does not run along the edge. -/
theorem one_eq_rev (str : Bool) : ∀ d : Leg, (edgeOf d).1 = true ∨ d.2.2 = 1 →
    1 = ((⟨1, one_lt_gaps str d⟩ : Fin _).rev : ℕ) := by
  revert str
  decide

/-- A hexagon goes from the first point of a leg to the last one of the leg before. -/
theorem partner_zero (str : Bool) : ∀ d : Leg,
    partner str ⟨d, false, true, ⟨0, Nat.lt_of_succ_lt_succ (one_lt_gaps str d)⟩⟩ =
      ⟨turn 2 d, false, true, ⟨pointsOn str (edgeOf (turn 2 d)) true - 1,
        Nat.sub_one_lt (Nat.lt_of_succ_lt_succ (one_lt_gaps str _)).ne'⟩⟩ := by
  revert str
  decide +kernel

/-- The gaps between hexagons have one class. -/
theorem edgePiece_eq (d d' : Dart n) : edgePiece hs hc d = edgePiece hs hc d' := by
  have h := eq_of_invariant (f := edgePiece hs hc)
    (fun j d hd => piece_flip (j, d) true _ _ (one_eq_rev str d hd)) fun j d => by
      refine (piece_flip (j, turn 2 d) true _ _ ?_).trans ((congrArg (fun y : Point str =>
        piece ⟨(j, y.1), y.2.1, y.2.2.1, y.2.2.2.castSucc⟩) (partner_zero str d)).symm.trans
          (piece_eq (Or.inr (Or.inr (Or.inr ⟨⟨(j, d), false, true, ⟨0, _⟩⟩, rfl, rfl⟩)))).symm)
      have := one_lt_gaps str (turn 2 d)
      rw [Fin.val_rev, Fin.val_castSucc]
      dsimp only
      omega
  exact (h d).trans (h d').symm

/-- A gap belongs to the outside or to a corner. -/
theorem piece_cases (a : (ofSystem (curves str s hs hc)).Gap) :
    (pieceOf a = none ∧ ∃ d, piece a = edgePiece hs hc d) ∨
      ∃ d, pieceOf a = some ((hexagons n).face d).1 ∧ piece a = cornerPiece hs hc d := by
  obtain ⟨⟨j, d⟩, _ | _, top, i⟩ := a
  · obtain h | h | ⟨rfl, h₀, h⟩ := gap_cases str d top i
    · obtain ⟨d, rfl⟩ : ∃ d', d = turn 1 d' :=
        ⟨turn 2 d, (by decide : ∀ d, d = turn 1 (turn 2 d)) d⟩
      rw [show i = 0 from h]
      exact Or.inr ⟨(j, d), congrArg (Option.map _) (pieceRow_turn str d top).2.symm,
        piece_zero (j, d) top⟩
    · rw [show i = Fin.last _ from h]
      exact Or.inr ⟨(j, d), congrArg (Option.map _) (pieceRow_turn str d top).1,
        piece_last (j, d) top⟩
    · refine Or.inl ⟨congrArg (Option.map _) h₀, ?_⟩
      obtain h | h := h
      · exact ⟨(j, d), congrArg (fun i => piece ⟨(j, d), false, true, i⟩) (Fin.ext h)⟩
      · exact ⟨flipDart n (j, d), (piece_flip (j, d) true i _ h.symm).symm⟩
  · exact Or.inr ⟨(j, d), rfl, piece_corner _ _ _⟩

/-- The hexagons and the discs leave the outside and one ball in every row, and the longitude does
not cut the outside in two. -/
theorem natCard_pieces : Nat.card (Quot (ofSystem (curves str s hs hc)).AreAdjacent) = n + 4 := by
  have hb : Function.Bijective (Quot.lift pieceOf
      (pieceOf_eq_of_areAdjacent (hs := hs) (hc := hc))) := by
    constructor
    · rintro ⟨a⟩ ⟨b⟩ h
      change pieceOf a = pieceOf b at h
      change piece a = piece b
      obtain ⟨ha, _, ha'⟩ | ⟨d, ha, ha'⟩ := piece_cases a <;>
        obtain ⟨hb, _, hb'⟩ | ⟨d', hb, hb'⟩ := piece_cases b <;> rw [ha'] <;> rw [ha, hb] at h
      · exact (edgePiece_eq _ _).trans hb'.symm
      · cases h
      · cases h
      · exact (cornerPiece_eq_of_row (Option.some.inj h)).trans hb'.symm
    · rintro (_ | j)
      · exact ⟨edgePiece hs hc (0, true, false, 1), by cases str <;> rfl⟩
      · refine ⟨cornerPiece hs hc (j, false, true, 2), congrArg some ?_⟩
        exact (congrArg (j + ·) Int.cast_zero).trans (add_zero j)
  rw [Nat.card_congr (Equiv.ofBijective _ hb), Finite.card_option, Nat.card_zmod]

/-- Every leg has a passage: a hexagon goes from the first point of a leg to the leg before. -/
theorem hasPassage (d : Dart n) : (ofSystem (discs n)).HasPassage d :=
  ⟨⟨d, false, true, ⟨0, (by decide : 0 < 2)⟩⟩, 0, rfl, rfl,
    fun k hk => absurd hk (Nat.not_lt_zero k), rfl,
    fun h => (by decide : ∀ d : Leg, turn 2 d ≠ d) d.2 (congrArg Prod.snd h)⟩

end FurtherNotions.WalkerWang.LongTorus
