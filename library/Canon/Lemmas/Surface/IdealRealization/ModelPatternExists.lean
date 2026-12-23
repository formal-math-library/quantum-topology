/-
A side labelling for every genus and every number of punctures.
-/
import Canon.Lemmas.Surface.IdealRealization.EulerCharacteristic
import Canon.Lemmas.Surface.IdealRealization.ModelPatternSphere

/-!
# A pattern of ideal triangles for every finite type

For every genus `g` and every number `n ≥ 1` of punctures with `2 - 2 g - n < 0` there is a
labelling `side : F → Fin 3 → E` of the sides of finitely many ideal triangles in which every
label is used by exactly two sides, whose glued space is connected, has `n` cusps (classes of
corners under `Surface.CornerGlued`) and has Euler characteristic `2 - 2 g - n`: it has
`2 (2 g + n - 2)` faces and `3 (2 g + n - 2)` edges.  For `g = 0` the pattern is the cyclic
covering of the thrice-punctured sphere with `n - 2` sheets, for `g ≥ 1` a covering of the
once-punctured torus with `2 g + n - 2` sheets.

## Main results

* `Surface.IdealRealization.eulerCharacteristic_of_card`: the Euler characteristic of the glued
  space of `2 k` triangles with `3 k` edges is `-k`.
* `Surface.IdealRealization.exists_modelPattern`: the pattern of type `(g, n)`.
-/

open AlgebraicTopology

namespace Surface

namespace IdealRealization

open ModelPattern

/-- The glued space of `2 k` ideal triangles with `3 k` edges, no edge being a side three times,
has Euler characteristic `-k`. -/
theorem eulerCharacteristic_of_card {F E : Type*} [Finite F] (side : F → Fin 3 → E)
    (hs : SideLeTwo side) (hsurj : ∀ e : E, ∃ f k, side f k = e) {k : ℕ}
    (hF : Nat.card F = 2 * k) (hE : Nat.card E = 3 * k) :
    eulerCharacteristic (IdealRealization side) = -(k : ℤ) := by
  rw [(IdealTriangulation.ofSide side hsurj hs).eulerCharacteristic_eq, hF, hE]
  push_cast
  ring

/-- **A pattern for every finite type.**  For `n ≥ 1` and `2 - 2 g - n < 0` there are finitely
many ideal triangles with a labelling of their sides such that every label is used by exactly two
sides, the glued space is connected, the corners form `n` classes (the cusps), there are
`2 (2 g + n - 2)` faces and `3 (2 g + n - 2)` edges, and the Euler characteristic of the glued
space is `2 - 2 g - n`. -/
theorem exists_modelPattern (g n : ℕ) (hn : 0 < n) (h : 2 < 2 * g + n) :
    ∃ (F E : Type) (_ : Fintype F) (_ : Fintype E) (side : F → Fin 3 → E),
      SideLeTwo side ∧ (∀ e : E, ∃ f k, side f k = e) ∧
      (∀ p : F × Fin 3, ∃ q : F × Fin 3, q ≠ p ∧ side q.1 q.2 = side p.1 p.2) ∧
      ConnectedSpace (IdealRealization side) ∧
      Nat.card (Quot (CornerGlued side)) = n ∧
      Fintype.card F = 2 * (2 * g + n - 2) ∧ Fintype.card E = 3 * (2 * g + n - 2) ∧
      eulerCharacteristic (IdealRealization side) = 2 - 2 * (g : ℤ) - n := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · -- genus zero: the cyclic covering of the thrice-punctured sphere with `n - 2` sheets
    have hm : 0 < n - 2 := by omega
    have hF : Fintype.card (Fin (n - 2) × Bool) = 2 * (2 * 0 + n - 2) := by
      simp
      omega
    have hE : Fintype.card (Fin (n - 2) × Fin 3) = 3 * (2 * 0 + n - 2) := by
      simp
      omega
    refine ⟨Fin (n - 2) × Bool, Fin (n - 2) × Fin 3, inferInstance, inferInstance,
      sphereSide (n - 2), sideLeTwo_sphereSide, exists_sphereSide_eq, exists_ne_sphereSide_eq,
      connectedSpace_sphereSide hm, ?_, hF, hE, ?_⟩
    · rw [card_quot_cornerGlued_sphereSide hm]
      omega
    · rw [eulerCharacteristic_of_card (sphereSide (n - 2)) sideLeTwo_sphereSide
        exists_sphereSide_eq (k := n - 2) (by rw [Nat.card_eq_fintype_card, hF]; omega)
        (by rw [Nat.card_eq_fintype_card, hE]; omega)]
      push_cast [Nat.cast_sub (show 2 ≤ n by omega)]
      ring
  · -- positive genus: a covering of the once-punctured torus with `2 g + n - 2` sheets
    have hd : (2 * g - 1) % 2 = 1 := by omega
    have hdm : 2 * g - 1 ≤ 2 * g + n - 2 := by omega
    have hm : 0 < 2 * g + n - 2 := by omega
    have hF : Fintype.card (Fin (2 * g + n - 2) × Bool) = 2 * (2 * g + n - 2) := by
      simp
      omega
    have hE : Fintype.card (Fin (2 * g + n - 2) × Fin 3) = 3 * (2 * g + n - 2) := by
      simp
      omega
    refine ⟨Fin (2 * g + n - 2) × Bool, Fin (2 * g + n - 2) × Fin 3, inferInstance,
      inferInstance, torusSide (2 * g + n - 2) (2 * g - 1), sideLeTwo_torusSide hd hdm,
      exists_torusSide_eq, exists_ne_torusSide_eq hd hdm, connectedSpace_torusSide hm, ?_,
      hF, hE, ?_⟩
    · rw [card_quot_cornerGlued_torusSide hd hdm]
      omega
    · rw [eulerCharacteristic_of_card (torusSide (2 * g + n - 2) (2 * g - 1))
        (sideLeTwo_torusSide hd hdm) exists_torusSide_eq (k := 2 * g + n - 2)
        (by rw [Nat.card_eq_fintype_card, hF]) (by rw [Nat.card_eq_fintype_card, hE])]
      push_cast [Nat.cast_sub (show 2 ≤ 2 * g + n by omega)]
      ring

end IdealRealization

end Surface
