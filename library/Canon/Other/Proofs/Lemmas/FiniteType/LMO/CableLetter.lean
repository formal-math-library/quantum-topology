import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.CapMoves
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.Representation

/-!
# The crossing of a doubled block

The series of the crossing of two blocks of strands behind a third one splits: if one of the two
blocks consists of two, it is, between a regrouping of this block above and below, the series of
the two crossings of its halves, as in the cable of a braid.

## Main results

* `Canon.FiniteType.StrandBlocks.assoc_mul_blockCrossing_mul`: a doubled first block.
* `Canon.FiniteType.StrandBlocks.assoc_mul_blockCrossing_mul'`: a doubled second block.
-/

noncomputable section

namespace Canon.FiniteType.StrandBlocks

open HorizontalChordAlgebra GradedCompletion

variable {R : Type*} [CommRing R] [Algebra ℚ R] {m : ℕ} {A B C D : Finset (Fin m)}
  {Φ : FreeSeries R (Fin 2)}

/-- Renaming the strands renames the blocks of a crossing. -/
theorem relabel_blockCrossing (s : Equiv.Perm (Fin m)) (A B C : Finset (Fin m)) (c : ℤ) :
    relabel s (blockCrossing A B C c Φ) =
      blockCrossing (A.map s.toEmbedding) (B.map s.toEmbedding) (C.map s.toEmbedding) c Φ := by
  simp only [blockCrossing, map_mul, relabel_assoc, relabel_halfBraid]

variable (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- A crossing of blocks and the opposite crossing back cancel. -/
theorem blockCrossing_mul_opposite (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (c : ℤ) : blockCrossing A B C c Φ * blockCrossing A C B (-c) Φ = 1 := by
  calc _ = assoc C B A Φ * halfBraid B C c * (assoc A C B Φ * assoc B C A Φ) *
        halfBraid C B (-c) * assoc A B C Φ := by simp only [blockCrossing, mul_assoc]
    _ = assoc C B A Φ * (halfBraid B C c * halfBraid B C (-c)) * assoc A B C Φ := by
        rw [assoc_mul_rev hΦ hAC hAB hBC.symm, mul_one, halfBraid_comm C B]
        simp only [mul_assoc]
    _ = 1 := by
        rw [halfBraid_mul_neg, mul_one, assoc_mul_rev hΦ hBC.symm hAC.symm hAB.symm]

/-- The hexagons: the half-twist of a block of two is that of one half followed by the other. -/
theorem halfBraid_union_mul_assoc (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    {c : ℤ} (hc : c = 1 ∨ c = -1) :
    halfBraid (B ∪ C) D c * assoc D B C Φ =
      assoc D C B Φ * halfBraid C D c * assoc B D C Φ * halfBraid B D c := by
  have key : assoc B C D Φ * halfBraid D (B ∪ C) c * assoc D B C Φ =
      halfBraid D C c * assoc B D C Φ * halfBraid D B c := by
    rcases hc with rfl | rfl
    · exact assoc_hexagon hΦ hBD.symm hCD.symm hBC
    · refine left_inv_eq_right_inv
        (a := assoc C B D Φ * halfBraid D (B ∪ C) 1 * assoc D C B Φ) ?_ ?_
      · calc _ = assoc B C D Φ * halfBraid D (B ∪ C) (-1) *
              (assoc D B C Φ * assoc C B D Φ) * halfBraid D (B ∪ C) 1 * assoc D C B Φ := by
              simp only [mul_assoc]
          _ = assoc B C D Φ * (halfBraid D (B ∪ C) (-1) * halfBraid D (B ∪ C) 1) *
              assoc D C B Φ := by
              rw [assoc_mul_rev hΦ hBD.symm hCD.symm hBC, mul_one]
              simp only [mul_assoc]
          _ = 1 := by rw [halfBraid_neg_mul, mul_one, assoc_mul_rev hΦ hBC hBD hCD]
      · rw [Finset.union_comm B C, assoc_hexagon hΦ hCD.symm hBD.symm hBC.symm]
        calc _ = halfBraid D B 1 * assoc C D B Φ * (halfBraid D C 1 * halfBraid D C (-1)) *
              assoc B D C Φ * halfBraid D B (-1) := by simp only [mul_assoc]
          _ = halfBraid D B 1 * (assoc C D B Φ * assoc B D C Φ) * halfBraid D B (-1) := by
              rw [halfBraid_mul_neg, mul_one]
              simp only [mul_assoc]
          _ = 1 := by
              rw [assoc_mul_rev hΦ hCD hBC.symm hBD.symm, mul_one, halfBraid_mul_neg]
  rw [halfBraid_comm C D, halfBraid_comm B D, halfBraid_comm (B ∪ C) D]
  calc halfBraid D (B ∪ C) c * assoc D B C Φ
      = assoc D C B Φ * (assoc B C D Φ * halfBraid D (B ∪ C) c * assoc D B C Φ) := by
        simp only [← mul_assoc]
        rw [assoc_mul_rev hΦ hCD.symm hBD.symm hBC.symm, one_mul]
    _ = _ := by rw [key]; simp only [mul_assoc]

/-- The two crossings of the halves `C`, `B` of a block with a block `D` make its crossing,
between the regroupings of the doubled block. -/
theorem assoc_mul_blockCrossing_mul (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) {c : ℤ}
    (hc : c = 1 ∨ c = -1) :
    assoc A B C Φ * (blockCrossing (A ∪ B) C D c Φ * blockCrossing A B D c Φ) =
      blockCrossing A (B ∪ C) D c Φ * assoc (A ∪ D) B C Φ := by
  have mid : assoc (A ∪ B) D C Φ * assoc D B A Φ =
      assoc (D ∪ C) B A Φ * assoc B D C Φ * assoc A (B ∪ D) C Φ := by
    have h := assoc_pentagon hΦ hAB hAD hAC hBD hCD.symm
    calc _ = assoc (D ∪ C) B A Φ * (assoc A B (D ∪ C) Φ * assoc (A ∪ B) D C Φ) *
          assoc D B A Φ := by
          simp only [← mul_assoc]
          rw [assoc_mul_rev hΦ (by simp [hBD.symm, hBC.symm]) (by simp [hAC.symm, hAD.symm])
            hAB.symm, one_mul]
      _ = _ := by
          rw [← h]
          simp only [mul_assoc]
          rw [assoc_mul_rev hΦ hAB hAD hBD, mul_one]
  have top : assoc A B C Φ * (assoc D C (A ∪ B) Φ * assoc (D ∪ C) B A Φ) =
      assoc D (B ∪ C) A Φ * assoc D C B Φ := by
    have h := assoc_pentagon hΦ hAB hAC hAD hBC hCD
    have hi : assoc D C (A ∪ B) Φ * assoc (D ∪ C) B A Φ =
        assoc C B A Φ * assoc D (B ∪ C) A Φ * assoc D C B Φ := by
      refine left_inv_eq_right_inv (a := assoc A B (C ∪ D) Φ * assoc (A ∪ B) C D Φ) ?_ ?_
      · calc _ = assoc D C (A ∪ B) Φ * (assoc (D ∪ C) B A Φ * assoc A B (D ∪ C) Φ) *
              assoc (A ∪ B) C D Φ := by
              rw [Finset.union_comm C D]
              simp only [mul_assoc]
          _ = 1 := by
              rw [assoc_mul_rev hΦ (by simp [hBD.symm, hBC.symm]) (by simp [hAD.symm, hAC.symm])
                hAB.symm, mul_one, assoc_mul_rev hΦ hCD.symm (by simp [hAD.symm, hBD.symm])
                (by simp [hAC.symm, hBC.symm])]
      · rw [← h]
        calc _ = assoc B C D Φ * assoc A (B ∪ C) D Φ * (assoc A B C Φ * assoc C B A Φ) *
              assoc D (B ∪ C) A Φ * assoc D C B Φ := by simp only [mul_assoc]
          _ = assoc B C D Φ * (assoc A (B ∪ C) D Φ * assoc D (B ∪ C) A Φ) *
              assoc D C B Φ := by
              rw [assoc_mul_rev hΦ hAB hAC hBC, mul_one]
              simp only [mul_assoc]
          _ = 1 := by
              rw [assoc_mul_rev hΦ (by simp [hAB, hAC]) hAD (by simp [hBD, hCD]), mul_one,
                assoc_mul_rev hΦ hBC hBD hCD]
    rw [hi]
    simp only [← mul_assoc]
    rw [assoc_mul_rev hΦ hAB hAC hBC, one_mul]
  have bottom : assoc A (B ∪ D) C Φ * assoc A D B Φ =
      assoc C B D Φ * 1 * assoc A D (B ∪ C) Φ * assoc (A ∪ D) B C Φ := by
    rw [mul_one, mul_assoc, ← assoc_pentagon hΦ hAD hAB hAC hBD.symm hBC, Finset.union_comm B D]
    simp only [← mul_assoc]
    rw [assoc_mul_rev hΦ hBC.symm hCD hBD, one_mul]
  rw [mul_one] at bottom
  have hCDcomm : Commute (halfBraid (R := R) C D c) (assoc (D ∪ C) B A Φ) :=
    commute_assoc_of_mem (halfBraid_mem_seriesInside (S := D ∪ C) Finset.subset_union_right
      Finset.subset_union_left c) (.inl subset_rfl) (by simp [hBD.symm, hBC.symm])
      (by simp [hAD.symm, hAC.symm]) hAB.symm
  have hBDcomm : Commute (halfBraid (R := R) B D c) (assoc A (B ∪ D) C Φ) :=
    commute_assoc_of_mem (halfBraid_mem_seriesInside (S := B ∪ D) Finset.subset_union_left
      Finset.subset_union_right c) (.inr (.inl subset_rfl)) (by simp [hAB, hAD]) hAC
      (by simp [hBC, hCD.symm])
  calc _ = assoc A B C Φ * assoc D C (A ∪ B) Φ * halfBraid C D c *
        (assoc (A ∪ B) D C Φ * assoc D B A Φ) * halfBraid B D c * assoc A D B Φ := by
        simp only [blockCrossing, mul_assoc]
    _ = assoc A B C Φ * assoc D C (A ∪ B) Φ * (halfBraid C D c * assoc (D ∪ C) B A Φ) *
        assoc B D C Φ * (assoc A (B ∪ D) C Φ * halfBraid B D c) * assoc A D B Φ := by
        rw [mid]; simp only [mul_assoc]
    _ = assoc A B C Φ * (assoc D C (A ∪ B) Φ * assoc (D ∪ C) B A Φ) * halfBraid C D c *
        assoc B D C Φ * halfBraid B D c * (assoc A (B ∪ D) C Φ * assoc A D B Φ) := by
        rw [hCDcomm.eq, ← hBDcomm.eq]; simp only [mul_assoc]
    _ = assoc D (B ∪ C) A Φ *
        (assoc D C B Φ * halfBraid C D c * assoc B D C Φ * halfBraid B D c) *
        assoc C B D Φ * (assoc A D (B ∪ C) Φ * assoc (A ∪ D) B C Φ) := by
        rw [top, bottom]; simp only [mul_assoc]
    _ = assoc D (B ∪ C) A Φ * halfBraid (B ∪ C) D c *
        (assoc D B C Φ * assoc C B D Φ) * (assoc A D (B ∪ C) Φ * assoc (A ∪ D) B C Φ) := by
        rw [← halfBraid_union_mul_assoc hΦ hBC hBD hCD hc]; simp only [mul_assoc]
    _ = _ := by
        rw [assoc_mul_rev hΦ hBD.symm hCD.symm hBC, mul_one, blockCrossing]
        simp only [mul_assoc]

/-- The two crossings of a block `D` with the halves of a block make its crossing, between the
regroupings of the doubled block. -/
theorem assoc_mul_blockCrossing_mul' (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hAD : Disjoint A D) (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) {c : ℤ}
    (hc : c = 1 ∨ c = -1) :
    assoc (A ∪ D) B C Φ * (blockCrossing A D B c Φ * blockCrossing (A ∪ B) D C c Φ) =
      blockCrossing A D (B ∪ C) c Φ * assoc A B C Φ := by
  have h := assoc_mul_blockCrossing_mul hΦ hAB hAC hAD hBC hBD hCD (c := -c) (by omega)
  have inv : ∀ {x y z u v w : gradedCompletion (degree R m)},
      z * u = w * x → u * v = 1 → y * w = 1 → x * v = y * z := fun {x y z u v w} h₁ h₂ h₃ => by
    calc _ = y * w * x * v := by rw [h₃, one_mul]
      _ = y * (z * u) * v := by rw [h₁]; simp only [mul_assoc]
      _ = y * z * (u * v) := by simp only [mul_assoc]
      _ = y * z := by rw [h₂, mul_one]
  refine inv h ?_ ?_
  · calc _ = blockCrossing (A ∪ B) C D (-c) Φ *
          (blockCrossing A B D (-c) Φ * blockCrossing A D B c Φ) *
          blockCrossing (A ∪ B) D C c Φ := by simp only [mul_assoc]
      _ = 1 := by
        have e₁ := blockCrossing_mul_opposite hΦ hAB hAD hBD (-c)
        have e₂ := blockCrossing_mul_opposite hΦ (A := A ∪ B) (B := C) (C := D)
          (by simp [hAC, hBC]) (by simp [hAD, hBD]) hCD (-c)
        rw [neg_neg] at e₁ e₂
        rw [e₁, mul_one, e₂]
  · simpa using blockCrossing_mul_opposite hΦ (A := A) (B := D) (C := B ∪ C) hAD
      (by simp [hAB, hAC]) (by simp [hBD.symm, hCD.symm]) c

end Canon.FiniteType.StrandBlocks

end
