import Canon.Other.Proofs.KnotPolynomial.TaitGraph
import Canon.Other.Proofs.Lemmas.Knot.GridCable.Basic

/-!
# Checkerboard shadings of cables

A checkerboard shading of a diagram gives one of each of its grids of parallels: the corners of a
grid alternate, and at the sides of a grid the shading of the diagram is kept or, for an even
number of parallels, forgotten.
-/

namespace Canon.UnorientedDiagram

variable {D E : UnorientedDiagram} {m : ℕ} [NeZero m]

/-- A grid cable of a checkerboard-shaded diagram can be checkerboard-shaded. -/
theorem IsGridCable.nonempty_shading (h : IsGridCable D E m) (S : D.Shading) :
    Nonempty E.Shading := by
  obtain ⟨-, φ, hout, hrow, hcol⟩ := h
  -- the shading of a point of a grid, as a parity
  let β : Fin D.numCrossings → ℕ := fun c => if S.shaded (c, 0) then m else 0
  let χ : (Fin D.numCrossings × Fin m × Fin m) × Fin 4 → Bool := fun z =>
    decide ((β z.1.1 + z.1.2.1 + z.1.2.2 + z.2) % 2 = 1)
  have hflip : ∀ z z' : (Fin D.numCrossings × Fin m × Fin m) × Fin 4,
      ((β z.1.1 + z.1.2.1 + z.1.2.2 + z.2) + (β z'.1.1 + z'.1.2.1 + z'.1.2.2 + z'.2)) % 2 = 1 →
      χ z' = !χ z := fun z z' h => by
    rw [Bool.eq_not, ne_eq, decide_eq_decide]; omega
  have hport : ∀ (x : Fin D.numCrossings × Fin 4) (p : Fin m),
      χ (gridPort (D.edge x) p.rev) = !χ (gridPort x p) := by
    intro x p
    refine hflip _ _ ?_
    have hx := S.shaded_edge x
    have hs : ∀ y : Fin D.numCrossings × Fin 4, S.shaded y =
        if (y.2 : ℕ) % 2 = 0 then S.shaded (y.1, 0) else !S.shaded (y.1, 0) := by
      rintro ⟨c, s⟩
      have h1 := S.shaded_turn (c, 0)
      have h2 := S.shaded_turn (c, 1)
      have h3 := S.shaded_turn (c, 2)
      simp only [turn, show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
        show (2 : Fin 4) + 1 = 3 from rfl] at h1 h2 h3
      fin_cases s <;> simp [h1, h2, h3]
    rw [hs x, hs (D.edge x)] at hx
    obtain ⟨c, s⟩ := x
    generalize D.edge (c, s) = x' at hx ⊢
    obtain ⟨c', s'⟩ := x'
    have := p.isLt
    cases hc : S.shaded (c, 0) <;> cases hc' : S.shaded (c', 0) <;>
      fin_cases s <;> fin_cases s' <;>
      simp [β, gridPort, hc, hc', Fin.val_rev] at hx ⊢ <;> omega
  have hside : ∀ (y : Fin E.numCrossings × Fin 4) (x : Fin D.numCrossings × Fin 4) (p : Fin m),
      Prod.map φ id y = gridPort x p →
      χ (Prod.map φ id (E.edge y)) = !χ (Prod.map φ id y) := fun y x p hy => by
    rw [hout x p y hy, hy]; exact hport x p
  have hback : ∀ y y' : Fin E.numCrossings × Fin 4, E.edge y' = y →
      χ (Prod.map φ id (E.edge y')) = !χ (Prod.map φ id y') →
      χ (Prod.map φ id (E.edge y)) = !χ (Prod.map φ id y) := by
    rintro _ y' rfl h
    rw [E.edge_edge, h, Bool.not_not]
  have hright : ∀ (c : Fin D.numCrossings) (a a' b : Fin m), (a : ℕ) + 1 = a' →
      ∀ y, Prod.map φ id y = ((c, a, b), 1) →
      χ (Prod.map φ id (E.edge y)) = !χ (Prod.map φ id y) := fun c a a' b h y hy => by
    rw [hrow c a b a' h y hy, hy]
    exact hflip _ _ (by dsimp only; simp; omega)
  have hup : ∀ (c : Fin D.numCrossings) (a b b' : Fin m), (b : ℕ) + 1 = b' →
      ∀ y, Prod.map φ id y = ((c, a, b), 2) →
      χ (Prod.map φ id (E.edge y)) = !χ (Prod.map φ id y) := fun c a b b' h y hy => by
    rw [hcol c a b b' h y hy, hy]
    exact hflip _ _ (by dsimp only; simp; omega)
  have hsurj : ∀ z : (Fin D.numCrossings × Fin m × Fin m) × Fin 4, ∃ y, Prod.map φ id y = z :=
    fun z => ⟨(φ.symm z.1, z.2), by simp⟩
  have hinj : Function.Injective (Prod.map φ (id : Fin 4 → Fin 4)) :=
    φ.injective.prodMap Function.injective_id
  refine ⟨⟨fun y => χ (Prod.map φ id y), fun y => ?_, fun y => hflip _ _ ?_⟩⟩
  · generalize hy : Prod.map φ id y = z
    obtain ⟨⟨c, a, b⟩, s⟩ := z
    rw [← hy]
    fin_cases s
    · by_cases hb : (b : ℕ) = 0
      · exact hside y (c, 0) a (hy.trans (by simp [gridPort, Fin.ext_iff, hb]))
      · let b₀ : Fin m := ⟨b - 1, by omega⟩
        obtain ⟨y', hy'⟩ := hsurj ((c, a, b₀), 2)
        have h1 : (b₀ : ℕ) + 1 = b := Nat.sub_add_cancel (Nat.pos_of_ne_zero hb)
        exact hback y y' (hinj ((hcol c a b₀ b h1 y' hy').trans hy.symm))
          (hup c a b₀ b h1 y' hy')
    · by_cases ha : (a : ℕ) + 1 < m
      · exact hright c a ⟨a + 1, ha⟩ b rfl y hy
      · exact hside y (c, 1) b (hy.trans (by simp [gridPort, Fin.ext_iff, Fin.val_rev]; omega))
    · by_cases hb : (b : ℕ) + 1 < m
      · exact hup c a b ⟨b + 1, hb⟩ rfl y hy
      · exact hside y (c, 2) a.rev (hy.trans (by simp [gridPort, Fin.ext_iff, Fin.val_rev]; omega))
    · by_cases ha : (a : ℕ) = 0
      · exact hside y (c, 3) b.rev (hy.trans (by simp [gridPort, Fin.ext_iff, ha]))
      · let a₀ : Fin m := ⟨a - 1, by omega⟩
        obtain ⟨y', hy'⟩ := hsurj ((c, a₀, b), 1)
        have h1 : (a₀ : ℕ) + 1 = a := Nat.sub_add_cancel (Nat.pos_of_ne_zero ha)
        exact hback y y' (hinj ((hrow c a₀ b a h1 y' hy').trans hy.symm))
          (hright c a₀ a b h1 y' hy')
  · obtain ⟨e, s⟩ := y
    simp only [turn, Prod.map_apply, id_eq]
    fin_cases s <;> simp <;> omega

end Canon.UnorientedDiagram
