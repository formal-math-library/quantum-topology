/-
Strings of any length on the surface of a solid torus.
-/
import Canon.HigherFusion.WalkerWang.BoundaryAnyons.Statements.SmoothBoundary
import Canon.HigherFusion.WalkerWang.BoundaryAnyons.Statements.SurfaceString
import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits
import Canon.Models.FurtherNotions.WalkerWangBoundary.LongTorus

/-!
# Strings of any length

The longitude of a long solid torus carries open strings whose ends are as far apart as one likes,
and a closed one that does not separate its surface.

## Main definitions

* `FurtherNotions.WalkerWang.LongTorus.openString`: the string from the row `0` to another row.
* `FurtherNotions.WalkerWang.LongTorus.closedString`: the string along the whole longitude.

## Main results

* `FurtherNotions.WalkerWang.LongTorus.isBoundedCellulation_discs`: the boundary has genus one.
* `FurtherNotions.WalkerWang.LongTorus.lt_length_of_isPath`: the ends of the string are far apart.
* `FurtherNotions.WalkerWang.LongTorus.disjoint_openString`: no two-cell passes both ends.
* `FurtherNotions.WalkerWang.LongTorus.isNonseparating_closedString`: the longitude does not cut the
  surface in two.
-/

namespace FurtherNotions.WalkerWang.LongTorus

open CombinatorialMapB LatticeConjectures

variable {n : ℕ}

/-- The hexagons and the discs leave the outside and one ball in every row. -/
theorem natCard_pieces_discs : Nat.card (Quot (ofSystem (discs n)).AreAdjacent) = n + 4 :=
  natCard_pieces

/-- The hexagons and the meridian discs cellulate a manifold whose boundary has genus one. -/
theorem isBoundedCellulation_discs : IsBoundedCellulation (ofSystem (discs n)) 1 := by
  refine ⟨hasPassage, ?_⟩
  rw [natCard_pieces_discs]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_bool,
    Fintype.card_fin]
  ring

/-- The number of a point on an edge when the longitude is there: the first point stays the first
one, the last one the last one. -/
def keepIndex (d : Leg) (c top : Bool) : Fin (bif c then 0 else pointsOn false (edgeOf d) top) ↪o
    Fin (bif c then 0 else pointsOn true (edgeOf d) top) :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨if (i : ℕ) = 0 then 0 else pointsOn true (edgeOf d) top - 1, by
      revert d c top; decide +kernel⟩)
    (by
      unfold StrictMono
      revert d c top
      decide +kernel)

/-- A point of `discs` as a point of `discsAndLongitude`. -/
abbrev keep (x : Point false) : Point true := ⟨x.1, x.2.1, x.2.2.1, keepIndex _ _ _ x.2.2.2⟩

/-- The chords stay the same. -/
theorem keep_partner : ∀ x, keep (partner false x) = partner true (keep x) := by
  decide +kernel

/-- The other sides stay the same. -/
theorem keep_join : ∀ x, keep (join x) = join (keep x) := by
  decide +kernel

/-- The starts of the curves stay the same. -/
theorem keep_startPoint : ∀ q, keep (startPoint false q) = startPoint true q := by
  decide +kernel

/-- The string along the longitude from the row `0` to the row `m`. -/
def openString (m : ZMod (n + 3)) : SurfaceString (ofSystem (discs n)) where
  curves := ofSystem (discsAndLongitude n)
  stop := place m longitudeStart
  source := (-1, false, true)
  target := (m, false, false)
  sourceCells := {p | (-1, false, true) ∈ (ofSystem (discs n)).plaquetteVertices p}
  targetCells := {p | (m, false, false) ∈ (ofSystem (discs n)).plaquetteVertices p}
  isSubsystem := by
    refine ⟨fun d c top => keepIndex d.2 c top, fun x => ?_, fun x => ?_, fun p => ?_⟩
    · exact congrArg (place x.1.1) (keep_partner (inRow x))
    · refine Eq.trans ?_ ((congrArg (place _) (keep_join (inRow x))).trans
        (joinPoint_place x.1.1 (keep (inRow x))).symm)
      exact congrArg (fun y => place y.1.1 (keep (inRow y))) (joinPoint_place x.1.1 (inRow x))
    · exact congrArg (place p.1) (keep_startPoint p.2)
  once q x hx y hy := by
    obtain ⟨m, rfl⟩ := (ofSystem (discsAndLongitude n)).mem_loop_iff_iterate.1 hx
    obtain ⟨l, rfl⟩ := (ofSystem (discsAndLongitude n)).mem_loop_iff_iterate.1 hy
    exact (discsAndLongitude n).once q m l
  stop_mem := (ofSystem (discsAndLongitude n)).mem_loop_iff_iterate.2 ⟨2 * m.val, by
    have := iterate_longitudeStart n m.val
    rwa [ZMod.natCast_zmod_val] at this⟩
  stop_mid := rfl
  source_eq := congrArg (·, false, true) (by simp : -1 = 0 + ((-1 : ℤ) : ZMod (n + 3)))
  target_eq := rfl
  mem_sourceCells := fun _ => Iff.rfl
  mem_targetCells := fun _ => Iff.rfl

/-- The string along the whole longitude. -/
def closedString : SurfaceString (ofSystem (discs n)) := openString 0

/-- The longitude does not separate the surface on which it lies. -/
theorem isNonseparating_closedString : (closedString (n := n)).IsNonseparating :=
  ⟨rfl, natCard_pieces.trans natCard_pieces_discs.symm⟩

/-- The rows `-1` and `ℓ` of `2 * ℓ + 3` rows are more than `ℓ` rows apart. -/
theorem lt_of_row {ℓ : ℕ} {r : ℤ} (h : (ℓ : ZMod (2 * ℓ + 3)) = -1 + r) : ℓ < |r| := by
  by_contra! hr
  have h₁ : ((ℓ + 1 - r : ℤ) : ZMod (2 * ℓ + 3)) = 0 := by
    push_cast
    rw [h]
    ring
  have := Int.le_of_dvd (by have := le_abs_self r; omega)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h₁)
  have := neg_abs_le r
  push_cast at *
  omega

/-- The ends of the string to the row `ℓ` of `2 * ℓ + 3` rows are more than `ℓ` edges apart. -/
theorem lt_length_of_isPath {ℓ : ℕ} {γ : List (Dart (2 * ℓ))} (h : (hexagons (2 * ℓ)).IsPath γ
    (openString (n := 2 * ℓ) ℓ).source (openString (n := 2 * ℓ) ℓ).target) : ℓ < γ.length := by
  obtain ⟨r, hr, h⟩ := exists_row_of_isPath h
  exact_mod_cast (lt_of_row h).trans_le hr

/-- No two-cell passes both ends of this string. -/
theorem disjoint_openString {ℓ : ℕ} (hℓ : ℓ ≠ 0) : Disjoint (openString (n := 2 * ℓ) ℓ).sourceCells
    (openString (n := 2 * ℓ) ℓ).targetCells := by
  have hrow {p : ZMod (2 * ℓ + 3) × Fin 3} {v : ZMod (2 * ℓ + 3) × Bool × Bool}
      (h : v ∈ (ofSystem (discs (2 * ℓ))).plaquetteVertices p) :
      ∃ r : ℤ, (r = 0 ∨ r = -1) ∧ p.1 = v.1 + r := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
    obtain ⟨m, rfl⟩ := (ofSystem (discs (2 * ℓ))).mem_loop_iff_iterate.1 hx
    exact row_of_iterate m p
  refine Set.disjoint_left.2 fun p hp hp' => ?_
  obtain ⟨r, hr, h⟩ := hrow hp
  obtain ⟨r', hr', h'⟩ := hrow hp'
  have := lt_of_row (ℓ := ℓ) (r := r - r') (by
    rw [Int.cast_sub, ← add_sub_assoc]
    exact eq_sub_of_add_eq (h'.symm.trans h))
  have : |r - r'| ≤ 1 := by
    rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl <;> decide
  omega

end FurtherNotions.WalkerWang.LongTorus
