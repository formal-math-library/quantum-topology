/-
Straight moves between lifted curves with the same pattern of wall crossings.
-/
import Canon.Lemmas.Skein.Punctured.Arcs

/-!
# Straight moves along the walls

Two lifted simple closed curves of the once-punctured torus which at every parameter lie on the
same wall edge or in the same open unit square are joined by a straight-line homotopy which stays
there: the open unit squares and the open wall edges are convex.  So the homotopy avoids the
lattice, and a parameter which is no wall parameter never gives a point on a wall.  The curves
are therefore joined by a straight move as soon as one wall point is kept apart from the lattice
translates of the other wall points.

## Main results

* `Skein.Punctured.exists_int_lineMap_iff`: a point of the segment between two reals with the
  same integer part, both of them integers or neither, is an integer exactly when they are.
* `Skein.Punctured.lMove_of_walls`: straight moves along the walls.
* `Skein.Punctured.lMove_of_wall_points`: straight moves with fixed wall points.
-/

noncomputable section

namespace Skein.Punctured

open Set

/-- A point of the segment between two reals with the same integer part, of which both or
neither are integers, is an integer exactly when they are. -/
theorem exists_int_lineMap_iff {x y : ℝ} (hfl : ⌊y⌋ = ⌊x⌋)
    (hint : (∃ m : ℤ, y = m) ↔ ∃ m : ℤ, x = m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ m : ℤ, AffineMap.lineMap (k := ℝ) x y t = m) ↔ ∃ m : ℤ, x = m := by
  constructor
  · rintro ⟨n, hn⟩
    by_contra hx
    have hy : ¬ ∃ m : ℤ, y = m := fun h => hx (hint.1 h)
    have hx1 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) fun h => hx ⟨⌊x⌋, h.symm⟩
    have hy1 : (⌊x⌋ : ℝ) < y := by
      rw [← hfl]
      exact lt_of_le_of_ne (Int.floor_le y) fun h => hy ⟨⌊y⌋, h.symm⟩
    have hx2 : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
    have hy2 : y < ⌊x⌋ + 1 := by
      rw [← hfl]
      exact Int.lt_floor_add_one y
    have hz := (convex_Ioo (⌊x⌋ : ℝ) (⌊x⌋ + 1)).lineMap_mem ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ht
    rw [hn] at hz
    obtain ⟨h1, h2⟩ := hz
    have h3 : ⌊x⌋ < n := by exact_mod_cast h1
    have h4 : n < ⌊x⌋ + 1 := by exact_mod_cast h2
    omega
  · rintro ⟨n, hn⟩
    obtain ⟨n', hn'⟩ := hint.2 ⟨n, hn⟩
    have e : n' = n := by
      have h1 : ⌊y⌋ = n' := by rw [hn', Int.floor_intCast]
      have h2 : ⌊x⌋ = n := by rw [hn, Int.floor_intCast]
      rw [← h1, ← h2, hfl]
    exact ⟨n, by rw [hn, hn', e, AffineMap.lineMap_same_apply]⟩

/-- **Straight moves along the walls.**  Let `c` and `c'` be lifted simple closed curves
advancing by the same vector which at every parameter lie on the same wall edge or in the same
open unit square.  If at a wall parameter `s₀` a linear form is positive on both velocities, and
during the straight-line homotopy the point of parameter `s₀` differs by a lattice vector from
no other wall point, then `c'` is reached from `c` by a straight move. -/
theorem lMove_of_walls {c c' : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) (hc' : IsPLoop c' w)
    (hV : ∀ s, IsVert c' s ↔ IsVert c s) (hH : ∀ s, IsHoriz c' s ↔ IsHoriz c s)
    (hfl : ∀ s, ⌊(c' s).1⌋ = ⌊(c s).1⌋ ∧ ⌊(c' s).2⌋ = ⌊(c s).2⌋) {s₀ : ℝ} (hs₀ : IsWall c s₀)
    {ν : ℝ × ℝ →L[ℝ] ℝ} (hν : 0 < ν (deriv c s₀)) (hν' : 0 < ν (deriv c' s₀))
    (hanch : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, IsWall c s →
      AffineMap.lineMap (k := ℝ) (c s) (c' s) t - AffineMap.lineMap (k := ℝ) (c s₀) (c' s₀) t ∈
        lattice → ∃ k : ℤ, s = s₀ + k) :
    LMove c c' := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s,
      (∃ m : ℤ, (AffineMap.lineMap (k := ℝ) (c s) (c' s) t).1 = m) ↔ IsVert c s := by
    intro t ht s
    rw [AffineMap.fst_lineMap]
    exact exists_int_lineMap_iff (hfl s).1 (hV s) ht
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s,
      (∃ m : ℤ, (AffineMap.lineMap (k := ℝ) (c s) (c' s) t).2 = m) ↔ IsHoriz c s := by
    intro t ht s
    rw [AffineMap.snd_lineMap]
    exact exists_int_lineMap_iff (hfl s).2 (hH s) ht
  refine ⟨w, s₀, ν, hc, hc', ?_, hν, hν', ?_⟩
  · rintro t ht s ⟨⟨m, n⟩, hmn⟩
    obtain ⟨m', hm'⟩ := (h1 t ht s).1 ⟨m, (congrArg Prod.fst hmn).symm⟩
    obtain ⟨n', hn'⟩ := (h2 t ht s).1 ⟨n, (congrArg Prod.snd hmn).symm⟩
    exact hc.2.2.2.1 s ⟨(m', n'), Prod.ext hm'.symm hn'.symm⟩
  · intro t ht s hmem
    by_cases hs : IsWall c s
    · exact hanch t ht s hs hmem
    · exfalso
      obtain ⟨⟨m, n⟩, hmn⟩ := hmem
      have e1 : (AffineMap.lineMap (k := ℝ) (c s) (c' s) t).1 -
          (AffineMap.lineMap (k := ℝ) (c s₀) (c' s₀) t).1 = m := (congrArg Prod.fst hmn).symm
      have e2 : (AffineMap.lineMap (k := ℝ) (c s) (c' s) t).2 -
          (AffineMap.lineMap (k := ℝ) (c s₀) (c' s₀) t).2 = n := (congrArg Prod.snd hmn).symm
      rcases hs₀ with h0 | h0
      · obtain ⟨k, hk⟩ := (h1 t ht s₀).2 h0
        refine hs (Or.inl ((h1 t ht s).1 ⟨m + k, ?_⟩))
        push_cast
        linarith
      · obtain ⟨k, hk⟩ := (h2 t ht s₀).2 h0
        refine hs (Or.inr ((h2 t ht s).1 ⟨n + k, ?_⟩))
        push_cast
        linarith

/-- **Straight moves with fixed wall points.**  Let `c` and `c'` be lifted simple closed curves
advancing by the same vector which have the same wall points at the same parameters and between
them lie in the same open unit squares.  If at a wall parameter a linear form is positive on
both velocities, then `c'` is reached from `c` by a straight move. -/
theorem lMove_of_wall_points {c c' : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w)
    (hc' : IsPLoop c' w) (hW : ∀ s, IsWall c s → c' s = c s)
    (hW' : ∀ s, ¬ IsWall c s → ¬ IsWall c' s)
    (hfl : ∀ s, ⌊(c' s).1⌋ = ⌊(c s).1⌋ ∧ ⌊(c' s).2⌋ = ⌊(c s).2⌋) {s₀ : ℝ} (hs₀ : IsWall c s₀)
    {ν : ℝ × ℝ →L[ℝ] ℝ} (hν : 0 < ν (deriv c s₀)) (hν' : 0 < ν (deriv c' s₀)) :
    LMove c c' := by
  refine lMove_of_walls hc hc' (fun s => ?_) (fun s => ?_) hfl hs₀ hν hν' ?_
  · by_cases hs : IsWall c s
    · unfold IsVert
      rw [hW s hs]
    · exact ⟨fun h => absurd (Or.inl h) (hW' s hs), fun h => absurd (Or.inl h) hs⟩
  · by_cases hs : IsWall c s
    · unfold IsHoriz
      rw [hW s hs]
    · exact ⟨fun h => absurd (Or.inr h) (hW' s hs), fun h => absurd (Or.inr h) hs⟩
  · intro t _ s hs hmem
    rw [hW s hs, hW s₀ hs₀, AffineMap.lineMap_same_apply, AffineMap.lineMap_same_apply] at hmem
    refine hc.2.2.2.2 s₀ s ?_
    have h := lattice.neg_mem hmem
    rwa [neg_sub] at h

end Skein.Punctured
