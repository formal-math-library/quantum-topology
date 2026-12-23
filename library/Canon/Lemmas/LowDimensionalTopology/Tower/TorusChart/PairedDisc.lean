/-
A set as a square with the sides glued in pairs.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.BoundaryMap
import Mathlib.Logic.Relation

/-!
# Squares with paired sides

The boundary of the square is cut into `n` sides of equal length.  A paired disc on a set is a map
of the square onto the set that glues the sides in pairs, reversed, and nothing more, with a
section, both with boundedly many pieces.  A map of the square onto itself with a section, under
which the map factors, pushes a paired disc forward.

## Main definitions and results

* `LowDimensionalTopology.Tower.side`, `LowDimensionalTopology.Tower.PairRel`, `LowDimensionalTopology.Tower.PairedDisc`.
* `LowDimensionalTopology.Tower.PairedDisc.push`: pushing forward.
-/

open Set Metric Relation

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The point at `s` of side `i` of `n` on the boundary of the square. -/
def side (n : ℕ) (i : Fin n) (s : ℝ) : ℝ × ℝ :=
  perimeter ((i + s) / n)

/-- Reversed points of paired sides. -/
def PairRel {n : ℕ} (pair : Fin n → Fin n) (z w : ℝ × ℝ) : Prop :=
  ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, z = side n i s ∧ w = side n (pair i) (1 - s)

/-- A side lies in the square. -/
theorem side_mem {n : ℕ} (i : Fin n) (s : ℝ) : side n i s ∈ closedBall (0 : ℝ × ℝ) 1 := by
  simp [side]

/-- The parameter of a point of a side is in the period. -/
theorem sideArg_mem {n : ℕ} (i : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((i : ℝ) + s) / n ∈ Icc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  exact ⟨div_nonneg (by linarith [hs.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ (i : ℕ))]) hn.le,
    (div_le_one hn).2 (by linarith [hs.2])⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {T : Set W} {n K : ℕ}

/-- A map of the square onto `T` that glues its `n` sides in pairs, reversed, and no more, and a
section of it, both with at most `K` pieces. -/
structure PairedDisc (T : Set W) (n K : ℕ) where
  /-- The pairing of the sides. -/
  pair : Fin n → Fin n
  /-- The map. -/
  map : ℝ × ℝ → W
  /-- The section. -/
  sect : W → ℝ × ℝ
  pair_pair : Function.Involutive pair
  pair_ne : ∀ i, pair i ≠ i
  continuousOn_map : ContinuousOn map (closedBall 0 1)
  mapsTo_map : MapsTo map (closedBall 0 1) T
  mapsTo_sect : MapsTo sect T (closedBall 0 1)
  map_sect : ∀ x ∈ T, map (sect x) = x
  map_side : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, map (side n i s) = map (side n (pair i) (1 - s))
  eqvGen_of_map_eq : ∀ z ∈ closedBall (0 : ℝ × ℝ) 1, ∀ w ∈ closedBall (0 : ℝ × ℝ) 1,
    map z = map w → EqvGen (PairRel pair) z w
  hasPiecesOn_map : HasPiecesOn K map (closedBall 0 1)
  hasPiecesOn_sect : HasPiecesOn K sect T

namespace PairedDisc

/-- Related points are related in the image relation. -/
theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {r' : β → β → Prop} {f : α → β}
    (h : ∀ a b, r a b → EqvGen r' (f a) (f b)) {a b : α} (hab : EqvGen r a b) :
    EqvGen r' (f a) (f b) := by
  induction hab with
  | rel a b h' => exact h a b h'
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- **Pushing forward.**  A map `Φ` of the square onto itself with section `Ψ`, such that the map
of the disc factors through `Φ`, gives a paired disc. -/
theorem push (D : PairedDisc T n K) {n' L : ℕ} (Φ Ψ : ℝ × ℝ → ℝ × ℝ) (pair' : Fin n' → Fin n')
    (hinv : Function.Involutive pair') (hne : ∀ i, pair' i ≠ i)
    (hΦc : ContinuousOn Φ (closedBall 0 1)) (hΦ : MapsTo Φ (closedBall 0 1) (closedBall 0 1))
    (hΨ : MapsTo Ψ (closedBall 0 1) (closedBall 0 1))
    (hΦΨ : ∀ y ∈ closedBall (0 : ℝ × ℝ) 1, Φ (Ψ y) = y)
    (hmap : ∀ z ∈ closedBall (0 : ℝ × ℝ) 1, D.map (Ψ (Φ z)) = D.map z)
    (hΦK : HasPiecesOn L Φ (closedBall 0 1)) (hΨK : HasPiecesOn L Ψ (closedBall 0 1))
    (hside : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      D.map (Ψ (side n' i s)) = D.map (Ψ (side n' (pair' i) (1 - s))))
    (hrel : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      EqvGen (PairRel pair') (Φ (side n i s)) (Φ (side n (D.pair i) (1 - s)))) :
    Nonempty (PairedDisc T n' (L * K)) :=
  ⟨{ pair := pair'
     map := D.map ∘ Ψ
     sect := Φ ∘ D.sect
     pair_pair := hinv
     pair_ne := hne
     continuousOn_map := (continuousOn_image_of_comp (isCompact_closedBall _ _) hΦc
       (D.continuousOn_map.congr (g := (D.map ∘ Ψ) ∘ Φ) fun z hz => hmap z hz)).mono fun y hy =>
         ⟨Ψ y, hΨ hy, hΦΨ y hy⟩
     mapsTo_map := D.mapsTo_map.comp hΨ
     mapsTo_sect := hΦ.comp D.mapsTo_sect
     map_sect := fun x hx => (hmap _ (D.mapsTo_sect hx)).trans (D.map_sect x hx)
     map_side := hside
     eqvGen_of_map_eq := fun z hz w hw h => by
       have key := eqvGen_map (r' := PairRel pair') (f := Φ) (fun a b hab => by
         obtain ⟨i, s, hs, rfl, rfl⟩ := hab
         exact hrel i s hs) (D.eqvGen_of_map_eq _ (hΨ hz) _ (hΨ hw) h)
       rwa [hΦΨ z hz, hΦΨ w hw] at key
     hasPiecesOn_map := (D.hasPiecesOn_map.comp hΨK hΨ).mono (Nat.mul_comm K L).le
     hasPiecesOn_sect := hΦK.comp D.hasPiecesOn_sect D.mapsTo_sect }⟩

end PairedDisc

end LowDimensionalTopology.Tower
