/-
Surfaces with given coordinates are normal, or octagonal almost normal.
-/
import Canon.Lemmas.NormalSurface.Gluing.MinimalSphere
import Canon.Lemmas.NormalSurface.Gluing.PieceTypes

/-!
# Normal surfaces from coordinates

A surface whose coordinates have no octagon is normal, and one whose coordinates have exactly
one octagon is octagonal almost normal.
-/

open Set

namespace NormalSurface

/-- The pieces of the seven disc types are normal discs. -/
theorem isNormalDisc_of_isPieceOfType {k : Fin 10} (hk : k.val < 7)
    {D : Set (stdSimplex ℝ (Fin 4))} (h : IsPieceOfType k D) : IsNormalDisc D := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin 7, j.castLE (by norm_num) = k := ⟨⟨k.val, hk⟩, rfl⟩
  rw [isPieceOfType_disc] at h
  obtain ⟨φ, c, hφ, hneg, hpos, rfl⟩ := h
  obtain ⟨i, hi⟩ := (by decide : ∀ j, ∃ i, i ∈ separatedCorners j) j
  obtain ⟨l, hl⟩ := (by decide : ∀ j, ∃ l, l ∉ separatedCorners j) j
  exact ⟨φ, c, hφ, fun a => (em (a ∈ separatedCorners j)).elim (fun e => (hneg a e).ne)
    (fun e => (hpos a e).ne'), ⟨i, hneg i hi⟩, ⟨l, hpos l hl⟩, rfl⟩

/-- The pieces of the three octagon types are octagons. -/
theorem isOctagon_of_isPieceOfType {k : Fin 10} (hk : 7 ≤ k.val)
    {D : Set (stdSimplex ℝ (Fin 4))} (h : IsPieceOfType k D) : IsOctagon D := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin 3, j.natAdd 7 = k :=
    ⟨⟨k.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩
  rw [isPieceOfType_octagon] at h
  exact ⟨_, h⟩

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {x : Fin n × Fin 10 → ℕ} {S : Set g.space}

/-- Where there is no octagon, a type with a piece is a disc type. -/
theorem val_lt_seven_of_ne_zero {t : Fin n} {k : Fin 10}
    (ho : x (t, 7) + x (t, 8) + x (t, 9) = 0) (h : x (t, k) ≠ 0) : k.val < 7 := by
  by_contra! hk
  obtain rfl | rfl | rfl : k = 7 ∨ k = 8 ∨ k = 9 := by simp [Fin.ext_iff]; omega
  all_goals omega

/-- Without octagons the surface is normal in each tetrahedron. -/
theorem HasPieceCoordinates.isNormalPieces (h : g.HasPieceCoordinates S x) {t : Fin n}
    (ho : x (t, 7) + x (t, 8) + x (t, 9) = 0) : IsNormalPieces (g.tetrahedronPart t S) := by
  obtain ⟨D, hD, hdisj, hS⟩ := h t
  refine ⟨range D, finite_range D, ?_, ?_, by rw [sUnion_range, hS]⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hne
    exact hdisj fun e => hne (e ▸ rfl)
  · rintro _ ⟨p, rfl⟩
    exact isNormalDisc_of_isPieceOfType (val_lt_seven_of_ne_zero ho p.2.pos.ne') (hD p)

/-- **Coordinates without an octagon give normal surfaces.** -/
theorem HasPieceCoordinates.isNormalSurface (h : g.HasPieceCoordinates S x)
    (ho : octagonCount x = 0) : g.IsNormalSurface S := fun t =>
  h.isNormalPieces (Finset.sum_eq_zero_iff.1 ho t (Finset.mem_univ t))

/-- **Coordinates with one octagon give octagonal almost normal surfaces.** -/
theorem HasPieceCoordinates.isOctagonalAlmostNormalSurface (h : g.HasPieceCoordinates S x)
    (ho : octagonCount x = 1) : g.IsOctagonalAlmostNormalSurface S := by
  classical
  obtain ⟨t₀, ht₀, hrest⟩ : ∃ t₀, x (t₀, 7) + x (t₀, 8) + x (t₀, 9) = 1 ∧
      ∀ t, t ≠ t₀ → x (t, 7) + x (t, 8) + x (t, 9) = 0 := by
    obtain ⟨t₀, -, ht₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ho.trans_ne one_ne_zero)
    refine ⟨t₀, ?_, fun t ht => ?_⟩
    · have := Finset.single_le_sum (f := fun t => x (t, 7) + x (t, 8) + x (t, 9))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t₀)
      unfold octagonCount at ho
      omega
    · have := Finset.add_le_sum (f := fun t => x (t, 7) + x (t, 8) + x (t, 9))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t) (Finset.mem_univ t₀) ht
      unfold octagonCount at ho
      omega
  obtain ⟨D, hD, hdisj, hS⟩ := h t₀
  obtain ⟨p₀, hp₀⟩ : ∃ p : Σ k : Fin 10, Fin (x (t₀, k)), 7 ≤ p.1.val := by
    rcases (show x (t₀, 7) = 1 ∨ x (t₀, 8) = 1 ∨ x (t₀, 9) = 1 by omega) with e | e | e
    · exact ⟨⟨7, ⟨0, by omega⟩⟩, le_rfl⟩
    · exact ⟨⟨8, ⟨0, by omega⟩⟩, by simp⟩
    · exact ⟨⟨9, ⟨0, by omega⟩⟩, by simp⟩
  have huniq : ∀ p : Σ k : Fin 10, Fin (x (t₀, k)), p ≠ p₀ → p.1.val < 7 := by
    rintro ⟨k, i⟩ hne
    by_contra! hk
    obtain ⟨l, j⟩ := p₀
    dsimp only at hk hp₀
    have hi := i.isLt
    have hj := j.isLt
    obtain rfl | rfl | rfl : k = 7 ∨ k = 8 ∨ k = 9 := by simp [Fin.ext_iff]; omega
    all_goals obtain rfl | rfl | rfl : l = 7 ∨ l = 8 ∨ l = 9 := by simp [Fin.ext_iff]; omega
    all_goals first
      | omega
      | exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext (show (i : ℕ) = j by omega))))
  refine ⟨t₀, D p₀, ⋃₀ (D '' {p | p ≠ p₀}), isOctagon_of_isPieceOfType hp₀ (hD p₀),
    ⟨D '' {p | p ≠ p₀}, (toFinite _).image D, ?_, ?_, rfl⟩, ?_, ?_,
    fun t ht => h.isNormalPieces (hrest t ht)⟩
  · rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ hne
    exact hdisj fun e => hne (e ▸ rfl)
  · rintro _ ⟨p, hp, rfl⟩
    exact isNormalDisc_of_isPieceOfType (huniq p hp) (hD p)
  · rw [disjoint_sUnion_right]
    rintro _ ⟨p, hp, rfl⟩
    exact hdisj (Ne.symm hp)
  · rw [hS]
    ext y
    constructor
    · intro hy
      obtain ⟨p, hp⟩ := mem_iUnion.1 hy
      rcases eq_or_ne p p₀ with rfl | hne
      · exact Or.inl hp
      · exact Or.inr ⟨D p, ⟨p, hne, rfl⟩, hp⟩
    · rintro (hy | ⟨_, ⟨p, -, rfl⟩, hy⟩)
      · exact mem_iUnion.2 ⟨p₀, hy⟩
      · exact mem_iUnion.2 ⟨p, hy⟩

end TetrahedralGluing
