import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.TurnMoves
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.BandSite
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.BandSplice

/-!
# The regroupings at a band, joined

The halves of a band between the strand `i` and the copy `X` of a doubled strand `X`, `D`: with
the turn of the doubled strand at the cup or at the cap, each is a zigzag, the lower one below
the crossing of `i` and `X` beside `D`. Before the doubling they are the crossing on a zigzag.

## Main results

* `Canon.FiniteType.LMO.join_band_kink`: before the doubling.
* `Canon.FiniteType.LMO.extendStrands_cupTurn_mul_band`: the upper half.
* `Canon.FiniteType.LMO.band_mul_extendStrands_capTurn`: the lower half.
-/

noncomputable section

namespace Canon.FiniteType

open Gluing StrandBlocks GradedCompletion HorizontalChordAlgebra

variable {R : Type*} [CommRing R] {l m k : ℕ}

namespace ChordSeries

variable {q : Fin l → List (Fin m × Bool)}

/-- A product with a joining depends only on the lists of pieces it composes to. -/
theorem join_mul_join_congr (hq : IsGluing q) {j₁ j₂ : Fin m → List (Fin k × Bool)}
    (h₁ : IsGluing j₁) (h₂ : IsGluing j₂)
    (h : comp q (stackPieces (singlePieces (Function.Embedding.refl (Fin m))) j₁) =
      comp q (stackPieces (singlePieces (Function.Embedding.refl (Fin m))) j₂))
    (x : ChordSeries R m) (y : ChordSeries R k) :
    join hq (x * join h₁ y) = join hq (x * join h₂ y) := by
  conv_lhs => rw [← extendStrands_refl x, ← join_singlePieces, join_mul_join_stackPieces, join_join]
  conv_rhs => rw [← extendStrands_refl x, ← join_singlePieces, join_mul_join_stackPieces, join_join]
  exact join_congr _ _ h _

/-- A product with a joining below it depends only on the lists of pieces it composes to. -/
theorem join_join_mul_congr (hq : IsGluing q) {j₁ j₂ : Fin m → List (Fin k × Bool)}
    (h₁ : IsGluing j₁) (h₂ : IsGluing j₂)
    (h : comp q (stackPieces j₁ (singlePieces (Function.Embedding.refl (Fin m)))) =
      comp q (stackPieces j₂ (singlePieces (Function.Embedding.refl (Fin m)))))
    (y : ChordSeries R k) (x : ChordSeries R m) :
    join hq (join h₁ y * x) = join hq (join h₂ y * x) := by
  conv_lhs => rw [← extendStrands_refl x, ← join_singlePieces, join_mul_join_stackPieces, join_join]
  conv_rhs => rw [← extendStrands_refl x, ← join_singlePieces, join_mul_join_stackPieces, join_join]
  exact join_congr _ _ h _

end ChordSeries

/-- Horizontal series on moved strands. -/
theorem extendStrands_toChordSeries_assoc {Φ : FreeSeries R (Fin 2)} (ι : Fin k ↪ Fin m)
    (g : Fin m → Option (Fin k)) (hg : ∀ a i, g a = some i ↔ ι i = a)
    (A B C : Finset (Fin k)) :
    ChordSeries.extendStrands ι (toChordSeries (assoc A B C Φ)) =
      toChordSeries (assoc (preimage g A) (preimage g B) (preimage g C) Φ) := by
  rw [extendStrands_toChordSeries ι g hg, strandMapSeries_assoc]

namespace LMO

open ChordSeries

variable [Algebra ℚ R] {Φ : FreeSeries R (Fin 2)}

/-- The lower half of a band on horizontal series: on the pieces `a`, `C`, `M`, `N` the regrouping
to the cut, those of the zigzag, and its crossing. -/
def bandLower (Φ : FreeSeries R (Fin 2)) (c : ℤ) : gradedCompletion (degree R (2 + 2)) :=
  assoc {0} {2} {1} Φ * assoc {3} {0, 2} {1} Φ * assoc {3} {0} {2} Φ * halfBraid {0} {3} c *
    assoc {2} {3} {0} Φ

variable (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- Before the doubling the band is the crossing on the zigzag. -/
theorem join_band_kink (hz : IsGluing (![[(0, true), (1, false), (2, true)]] :
      Fin 1 → List (Fin 3 × Bool))) (c : ℤ) :
    join (isGluing_zigzagPieces (0 : Fin 2))
        (toChordSeries (assoc {1} {2} {0} Φ) * toChordSeries (bandLower Φ c)) =
      extendStrands (⟨![0], fun _ _ _ => Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 2) (join hz
        (toChordSeries (assoc {2} {0} {1} Φ * halfBraid {0} {2} c * assoc {1} {2} {0} Φ))) := by
  let ι : Fin 3 ↪ Fin (2 + 2) := ⟨![0, 2, 3], by decide⟩
  have e : toChordSeries (assoc {1} {2} {0} Φ) * toChordSeries (bandLower Φ c) =
      toChordSeries (assoc {3} {0, 2} {1} Φ) * extendStrands ι
        (toChordSeries (assoc {2} {0} {1} Φ * halfBraid {0} {2} c * assoc {1} {2} {0} Φ)) := by
    rw [extendStrands_toChordSeries ι ![some 0, none, some 1, some 2] (by decide), ← map_mul,
      ← map_mul, bandLower]
    refine congrArg _ ?_
    simp only [map_mul, strandMapSeries_assoc]
    rw [strandMapSeries_halfBraid _ (by decide), show preimage
      (![some 0, none, some 1, some 2] : Fin 4 → Option (Fin 3)) {0} = {0} by decide,
      show preimage (![some 0, none, some 1, some 2] : Fin 4 → Option (Fin 3)) {1} = {2} by decide,
      show preimage (![some 0, none, some 1, some 2] : Fin 4 → Option (Fin 3)) {2} = {3} by decide]
    simp only [← mul_assoc]
    rw [assoc_mul_rev hΦ (by decide) (by decide) (by decide), one_mul]
  rw [e, ← one_mul (toChordSeries (assoc {3} {0, 2} {1} Φ)),
    ← map_one (extendStrands (⟨Fin.elim0, fun a => a.elim0⟩ : Fin 0 ↪ Fin (2 + 2))),
    join_assoc_erase_cap (isGluing_zigzagPieces (0 : Fin 2)) (a := 0) (b := 2) (c := 0) (L₁ := [])
      (L₂ := [(3, true)]) (by decide) (fun s => s.elim0) (fun s => s.elim0) Φ
      (A' := {3}) (B' := ∅) (C' := {1}) (by decide) (by decide) (by decide) (by decide),
    assoc_empty_middle hΦ, map_one, map_one, one_mul, one_mul,
    join_extendStrands_eq _ hz ι (⟨![0], fun _ _ _ => Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 2)
      (by decide)]

/-- With the turn of the doubled strand at the cup, the upper half of a band is a zigzag. -/
theorem extendStrands_cupTurn_mul_band (hz : IsGluing (![[(0, true), (1, false), (2, true)]] :
      Fin 1 → List (Fin 3 × Bool)))
    (hu : IsGluing (![[(0, false), (1, true)], [(2, true)]] : Fin 2 → List (Fin 3 × Bool))) :
    extendStrands (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3) (join hu (toChordSeries (assoc {0} {1} {2} Φ))) *
        join (isGluing_bandPieces (0 : Fin 3) 1)
          (pullStrands (addTwo (![0, 1, 1] : Fin 3 → Fin 2))
              (toChordSeries (assoc {1} {2} {0} Φ))) =
      extendStrands (⟨![0], fun _ _ _ => Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 3)
        (join hz (toChordSeries (assoc {2} {1} {0} Φ))) := by
  let ι : Fin 2 ↪ Fin (3 + 2) := ⟨![1, 2], by decide⟩
  let ι₃ : Fin 3 ↪ Fin (3 + 2) := ⟨![3, 1, 2], by decide⟩
  rw [← join_extendStrands_mul _ ι _ (fun s => by
      fin_cases s
      · exact ⟨[(0, true), (3, false)], by decide⟩
      · exact ⟨[], by decide⟩),
    (commute_extendStrands_pullStrands (addTwo ![0, 1, 1]) ι 1 (by decide) _ _).eq,
    ← join_singlePieces ι, ChordSeries.join_join,
    join_mul_join_congr _ _ (isGluing_singlePieces ι₃) (by decide), join_singlePieces,
    pullStrands_toChordSeries _ (fun a => some (addTwo ![0, 1, 1] a)) (fun _ => rfl),
    strandMapSeries_assoc, extendStrands_toChordSeries_assoc ι₃
      ![none, some 1, some 2, some 0, none] (by decide), ← map_mul,
    show preimage (fun a => some (addTwo (![0, 1, 1] : Fin 3 → Fin 2) a)) {1} = {2} ∪ {1} by decide,
    show preimage (fun a => some (addTwo (![0, 1, 1] : Fin 3 → Fin 2) a)) {2} = {3} by decide,
    show preimage (fun a => some (addTwo (![0, 1, 1] : Fin 3 → Fin 2) a)) {0} = {0} by decide,
    show preimage (![none, some 1, some 2, some 0, none] : Fin 5 → Option (Fin 3)) {0} = {3} by decide,
    show preimage (![none, some 1, some 2, some 0, none] : Fin 5 → Option (Fin 3)) {1} = {1} by decide,
    show preimage (![none, some 1, some 2, some 0, none] : Fin 5 → Option (Fin 3)) {2} = {2} by decide,
    assoc_mul_assoc_upper_site hΦ (a := {0}) (M := {3}) (X := {1}) (D := {2}) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    map_mul toChordSeries, map_mul toChordSeries,
        ← one_mul (toChordSeries (assoc ({0} ∪ {3}) {1} {2} Φ)),
    ← map_one (extendStrands (⟨Fin.elim0, fun a => a.elim0⟩ : Fin 0 ↪ Fin (3 + 2))), mul_assoc,
    join_assoc_erase_cap (isGluing_bandPieces (0 : Fin 3) 1) (a := 0) (b := 3) (c := 0) (L₁ := [])
      (L₂ := [(1, true)]) (by decide) (fun s => s.elim0) (fun s => s.elim0) Φ
      (A' := ∅) (B' := {1}) (C' := {2}) (by decide) (by decide) (by decide) (by decide),
    assoc_empty_left hΦ, map_one, map_one, one_mul, one_mul,
    ← mul_one (toChordSeries (assoc {2} ({1} ∪ {3}) {0} Φ)),
    ← map_one (extendStrands (⟨Fin.elim0, fun a => a.elim0⟩ : Fin 0 ↪ Fin (3 + 2))),
    ← mul_assoc,
    join_assoc_erase_cup hΦ (isGluing_bandPieces (0 : Fin 3) 1) (a := 3) (b := 1) (c := 0) (L₁ :=
        [(0, true)])
      (L₂ := []) (by decide) (fun s => s.elim0) (fun s => s.elim0)
      (A' := {2}) (B' := ∅) (C' := {0}) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide),
    assoc_empty_middle hΦ, map_one, map_one, mul_one, mul_one]
  refine Eq.trans ?_ (join_extendStrands_eq (isGluing_bandPieces (0 : Fin 3) 1) hz
      (⟨![0, 3, 1], by decide⟩ : Fin 3 ↪ Fin (3 + 2))
    (⟨![0], fun _ _ _ => Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 3)
    (by decide) _)
  rw [extendStrands_toChordSeries_assoc _ ![some 0, some 2, none, some 1, none] (by decide),
    show preimage (![some 0, some 2, none, some 1, none] : Fin 5 → Option (Fin 3)) {0} = {0} by decide,
    show preimage (![some 0, some 2, none, some 1, none] : Fin 5 → Option (Fin 3)) {1} = {3} by decide,
    show preimage (![some 0, some 2, none, some 1, none] : Fin 5 → Option (Fin 3)) {2} = {1} by decide]

/-- With the turn of the doubled strand at the cap, the lower half of a band is a zigzag below
the crossing of the band beside the other copy. -/
theorem band_mul_extendStrands_capTurn (hz : IsGluing (![[(0, true), (1, false), (2, true)]] :
      Fin 1 → List (Fin 3 × Bool)))
    (ht : IsGluing
        (![[(1, true), (0, false)], [(2, true)]] : Fin 2 → List (Fin 3 × Bool))) (c : ℤ) :
    join (isGluing_zigzagPieces (1 : Fin 3))
          (pullStrands (addTwo (![0, 1, 1] : Fin 3 → Fin 2)) (toChordSeries (bandLower Φ c))) *
        extendStrands (⟨![1, 2], by decide⟩ : Fin 2 ↪ Fin 3) (join ht (toChordSeries (assoc {2} {1} {0} Φ))) =
      toChordSeries (blockCrossing {2} {0} {1} c Φ) *
        extendStrands (⟨![1], fun _ _ _ => Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 3)
          (join hz (toChordSeries (assoc {2} {1} {0} Φ))) := by
  let ι : Fin 2 ↪ Fin (3 + 2) := ⟨![1, 2], by decide⟩
  let ι₃ : Fin 3 ↪ Fin (3 + 2) := ⟨![3, 1, 2], by decide⟩
  let ι₄ : Fin 3 ↪ Fin (3 + 2) := ⟨![4, 0, 2], by decide⟩
  let ι₅ : Fin 3 ↪ Fin (3 + 2) := ⟨![1, 3, 4], by decide⟩
  let ι₀ : Fin 0 ↪ Fin (3 + 2) := ⟨Fin.elim0, fun a => a.elim0⟩
  have hP : ∀ {A B C : Finset (Fin 3)}, extendStrands ι₄ (toChordSeries (assoc A B C Φ)) =
      toChordSeries (assoc (preimage ![some 1, none, some 2, none, some 0] A)
        (preimage ![some 1, none, some 2, none, some 0] B)
        (preimage ![some 1, none, some 2, none, some 0] C) Φ) :=
    fun {A B C} => extendStrands_toChordSeries_assoc ι₄ _ (by decide) A B C
  have g0 : preimage
      (![some 1, none, some 2, none, some 0] : Fin 5 → Option (Fin 3)) {0} = {4} := by decide
  have g1 : preimage
      (![some 1, none, some 2, none, some 0] : Fin 5 → Option (Fin 3)) {1} = {0} := by decide
  have g2 : preimage
      (![some 1, none, some 2, none, some 0] : Fin 5 → Option (Fin 3)) {2} = {2} := by decide
  rw [← join_mul_extendStrands _ ι _ (fun s => by
      fin_cases s
      · exact ⟨[(3, false), (4, true)], by decide⟩
      · exact ⟨[], by decide⟩),
    ← (commute_extendStrands_pullStrands (addTwo ![0, 1, 1]) ι 1 (by decide) _ _).eq,
    ← join_singlePieces ι, ChordSeries.join_join,
    join_join_mul_congr _ _ (isGluing_singlePieces ι₃) (by decide), join_singlePieces,
    pullStrands_toChordSeries _ (fun a => some (addTwo ![0, 1, 1] a)) (fun _ => rfl),
    extendStrands_toChordSeries_assoc ι₃ ![none, some 1, some 2, some 0, none] (by decide),
    ← map_mul]
  simp only [bandLower, map_mul, strandMapSeries_assoc]
  rw [strandMapSeries_halfBraid _ (by decide),
    show preimage (fun a => some (addTwo (![0, 1, 1] : Fin 3 → Fin 2) a)) {0} = {0} by decide,
    show preimage (fun a => some (addTwo (![0, 1, 1] : Fin 3 → Fin 2) a)) {1} = {1} ∪ {2} by decide,
    show preimage (fun a => some (addTwo (![0, 1, 1] : Fin 3 → Fin 2) a)) {2} = {3} by decide,
    show preimage (fun a => some (addTwo (![0, 1, 1] : Fin 3 → Fin 2) a)) {3} = {4} by decide,
    show preimage (fun a => some (addTwo (![0, 1, 1] : Fin 3 → Fin 2) a)) {0, 2} = {0} ∪ {3} by decide,
    show preimage (![none, some 1, some 2, some 0, none] : Fin 5 → Option (Fin 3)) {2} = {2} by decide,
    show preimage (![none, some 1, some 2, some 0, none] : Fin 5 → Option (Fin 3)) {1} = {1} by decide,
    show preimage (![none, some 1, some 2, some 0, none] : Fin 5 → Option (Fin 3)) {0} = {3} by decide]
  simp only [← map_mul]
  rw [assoc_mul_lower_site hΦ (a := {0}) (M := {3}) (N := {4}) (X := {1}) (D := {2}) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) c]
  simp only [map_mul, mul_assoc]
  -- the cap above
  rw [← one_mul (toChordSeries (assoc {4} {0} ({3} ∪ ({1} ∪ {2})) Φ)), ← map_one (extendStrands ι₀),
    mul_assoc, ← mul_assoc (extendStrands ι₀ 1),
    join_assoc_erase_cap (isGluing_zigzagPieces (1 : Fin 3)) (a := 1) (b := 3) (c := 1) (L₁ := [])
      (L₂ := [(4, true)]) (by decide) (fun s => s.elim0) (fun s => s.elim0) Φ
      (A' := {4}) (B' := {0}) (C' := {2}) (by decide) (by decide) (by decide) (by decide),
    map_one, one_mul,
    show toChordSeries (assoc {4} {0} {2} Φ) =
      extendStrands ι₄ (toChordSeries (assoc {0} {1} {2} Φ)) by rw [hP, g0, g1, g2],
    show toChordSeries (halfBraid (R := R) {0} {4} c) =
      extendStrands ι₄ (toChordSeries (halfBraid {1} {0} c)) by
        rw [extendStrands_toChordSeries ι₄ ![some 1, none, some 2, none, some 0] (by decide),
          strandMapSeries_halfBraid _ (by decide), g0, g1],
    ← mul_assoc (extendStrands ι₄ _), ← map_mul, ← mul_assoc (extendStrands ι₄ _),
    join_assoc_erase_cap (isGluing_zigzagPieces (1 : Fin 3)) (a := 1) (b := 3) (c := 1) (L₁ := [])
      (L₂ := [(4, true)]) (by decide) (by decide) (by decide) Φ
      (A' := {2}) (B' := {4}) (C' := {0}) (by decide) (by decide) (by decide) (by decide),
    show toChordSeries (assoc {2} {4} {0} Φ) =
      extendStrands ι₄ (toChordSeries (assoc {2} {0} {1} Φ)) by rw [hP, g0, g1, g2],
    ← map_mul, ← mul_assoc (extendStrands ι₄ _),
    join_assoc_erase_cap (isGluing_zigzagPieces (1 : Fin 3)) (a := 1) (b := 3) (c := 1) (L₁ := [])
      (L₂ := [(4, true)]) (by decide) (by decide) (by decide) Φ
      (A' := {4}) (B' := ∅) (C' := {2}) (by decide) (by decide) (by decide) (by decide),
    assoc_empty_middle hΦ, map_one, mul_one]
  -- the cup below
  simp only [← mul_assoc]
  rw [← mul_one (toChordSeries (assoc {0} ({4} ∪ {3}) ({1} ∪ {2}) Φ)), ← map_one (extendStrands ι₀),
    ← mul_assoc,
    join_assoc_erase_cup hΦ (isGluing_zigzagPieces (1 : Fin 3)) (a := 3) (b := 4) (c := 1) (L₁ :=
        [(1, true)])
      (L₂ := []) (by decide) (fun s => s.elim0) (fun s => s.elim0)
      (A' := {0}) (B' := ∅) (C' := {1} ∪ {2}) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide),
    assoc_empty_middle hΦ, map_one, mul_one,
    join_assoc_erase_cup hΦ (isGluing_zigzagPieces (1 : Fin 3)) (a := 3) (b := 4) (c := 1) (L₁ :=
        [(1, true)])
      (L₂ := []) (by decide) (fun s => s.elim0) (fun s => s.elim0)
      (A' := {2}) (B' := {1}) (C' := ∅) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide),
    assoc_empty_right hΦ, map_one, map_one, mul_one, mul_one,
    show toChordSeries (assoc {4} {3} {1} Φ) =
      extendStrands ι₅ (toChordSeries (assoc {2} {1} {0} Φ)) by
        rw [extendStrands_toChordSeries_assoc ι₅ ![none, some 0, none, some 1, some 2] (by decide)]
        congr 2,
    join_extendStrands_mul _ _ (⟨![1, 0, 2], by decide⟩ : Fin 3 ↪ Fin 3) (fun s => by
      fin_cases s
      · exact ⟨[(1, true), (3, false)], by decide⟩
      · exact ⟨[], by decide⟩
      · exact ⟨[], by decide⟩),
    join_extendStrands_eq _ hz ι₅ ⟨![1], fun _ _ _ => Subsingleton.elim _ _⟩ (by decide),
    ← map_mul toChordSeries, ← map_mul toChordSeries,
        extendStrands_toChordSeries _ ![some 1, some 0, some 2] (by decide)]
  refine congrArg (· * _) (congrArg _ ?_)
  simp only [map_mul, strandMapSeries_assoc, blockCrossing, mul_assoc]
  rw [strandMapSeries_halfBraid _ (by decide)]
  congr 3

end LMO

end Canon.FiniteType

end
