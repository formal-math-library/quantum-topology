import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.ZigzagReduction

/-!
# The regroupings of a doubled zigzag

In the numbering of the doubled zigzag the strands `0, 1`, `2, 3` and `4, 5` double the three
strands of a zigzag. The caps join `3, 4` and `2, 5`, the cups `3, 0` and `2, 1`. The doubled
associator between the regroupings at the caps and at the cups reduces, modulo the relations of
these four turns, to the associators of the two zigzags.

## Main definitions

* `Canon.FiniteType.DoubledZigzag.capPart`, `cupPart`, `middle`: the three factors.

## Main results

* `Canon.FiniteType.DoubledZigzag.capPart_middle_cupPart`
-/

noncomputable section

namespace Canon.FiniteType.StrandBlocks

open HorizontalChordAlgebra GradedCompletion

variable {R : Type*} [CommRing R] {m : ℕ} {a b : Fin m} {x y : gradedCompletion (degree R m)}

variable [Algebra ℚ R] {Φ : FreeSeries R (Fin 2)}

/-- A block containing both strands of a cup and nothing else may be left out of an
associator. -/
theorem CupEq.assoc_erase (hΦ : IsDrinfeldSeries Φ) {A B C A' B' C' : Finset (Fin m)}
    (hab : a ≠ b)
    (hA : ∀ k ∈ avoiding a b, (k ∈ A' ↔ k ∈ A) ∧ (k ∈ B' ↔ k ∈ B) ∧ (k ∈ C' ↔ k ∈ C))
    (h : blockMap C B A a = blockMap C B A b) (ha : a ∉ A' ∧ a ∉ B' ∧ a ∉ C')
    (hb : b ∉ A' ∧ b ∉ B' ∧ b ∉ C') (hd : Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (hd' : Disjoint A' B' ∧ Disjoint A' C' ∧ Disjoint B' C') :
    CupEq a b (assoc A B C Φ) (assoc A' B' C' Φ) := by
  have h' := (CapEq.assoc_erase (R := R) Φ (A := C) (B := B) (C := A) (A' := C') (B' := B')
    (C' := A') hab (fun k hk => ⟨(hA k hk).2.2, (hA k hk).2.1, (hA k hk).1⟩) h
    ⟨ha.2.2, ha.2.1, ha.1⟩ ⟨hb.2.2, hb.2.1, hb.1⟩).antipodeSeries
  rwa [antipodeSeries_assoc hΦ hd.2.2.symm hd.2.1.symm hd.1.symm,
    antipodeSeries_assoc hΦ hd'.2.2.symm hd'.2.1.symm hd'.1.symm] at h'

end Canon.FiniteType.StrandBlocks

namespace Canon.FiniteType.DoubledZigzag

open StrandBlocks HorizontalChordAlgebra GradedCompletion

variable {R : Type*} [CommRing R] (Φ : FreeSeries R (Fin 2))

/-- The regroupings at the two caps. -/
def capPart : gradedCompletion (degree R 8) :=
  assoc {5} {4} {3} Φ * assoc {2} {3} {4, 5} Φ

/-- The regroupings at the two cups. -/
def cupPart : gradedCompletion (degree R 8) :=
  assoc {2, 3} {1} {0} Φ * assoc {1} {2} {3} Φ

/-- The associator of the three pairs. -/
def middle : gradedCompletion (degree R 8) :=
  assoc {0, 1} {2, 3} {4, 5} Φ

variable {Φ} [Algebra ℚ R] (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- The doubled associator between the regroupings reduces to those of the two zigzags, for
every function of series on the first six strands that respects the congruences of the turns. -/
theorem capPart_middle_cupPart {β : Type*} (G : gradedCompletion (degree R 8) → β)
    (hcap₁ : ∀ x y, CapEq 3 4 x y → G x = G y) (hcap₂ : ∀ x y, CapEq 2 5 x y → G x = G y)
    (hcup₁ : ∀ x y, x ∈ seriesInside (R := R) {0, 1, 2, 3, 4, 5} →
      y ∈ seriesInside (R := R) {0, 1, 2, 3, 4, 5} → CupEq 3 0 x y → G x = G y)
    (hcup₂ : ∀ x y, x ∈ seriesInside (R := R) {0, 1, 2, 3, 4, 5} →
      y ∈ seriesInside (R := R) {0, 1, 2, 3, 4, 5} → CupEq 2 1 x y → G x = G y) :
    G (capPart Φ * middle Φ * cupPart Φ) = G (assoc {1} {2} {5} Φ * assoc {0} {3} {4} Φ) := by
  let A : Finset (Fin 8) → Finset (Fin 8) → Finset (Fin 8) → gradedCompletion (degree R 8) :=
    fun X Y Z => assoc X Y Z Φ
  have hrev : ∀ X Y Z, Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z → A X Y Z * A Z Y X = 1 :=
    fun X Y Z h => assoc_mul_rev hΦ h.1 h.2.1 h.2.2
  have hmem : ∀ X Y Z : Finset (Fin 8), X ∪ Y ∪ Z ⊆ {0, 1, 2, 3, 4, 5} →
      A X Y Z ∈ seriesInside (R := R) {0, 1, 2, 3, 4, 5} := fun X Y Z h =>
    assoc_mem_seriesInside ((Finset.subset_union_left.trans Finset.subset_union_left).trans h)
      ((Finset.subset_union_right.trans Finset.subset_union_left).trans h)
      (Finset.subset_union_right.trans h)
  -- the upper part
  have p₁ : A {2} {3} {4, 5} * A {0, 1} {2, 3} {4, 5} =
      A {0, 1} {2} {3, 4, 5} * A {0, 1, 2} {3} {4, 5} * A {3} {2} {0, 1} := by
    have p := assoc_pentagon hΦ (A := ({0, 1} : Finset (Fin 8))) (B := {2}) (C := {3})
      (D := {4, 5}) (by decide) (by decide) (by decide) (by decide) (by decide)
    calc _ = A {2} {3} {4, 5} * A {0, 1} ({2} ∪ {3}) {4, 5} *
          (A {0, 1} {2} {3} * A {3} {2} {0, 1}) := by
          rw [hrev _ _ _ (by decide), mul_one]; rfl
      _ = _ := by rw [← mul_assoc]; exact congrArg (· * _) p
  have c₁ : Commute (A {5} {4} {3}) (A {0, 1} {2} {3, 4, 5}) :=
    commute_assoc_of_mem (S := {3, 4, 5}) (assoc_mem_seriesInside (by decide) (by decide)
        (by decide))
      (.inr (.inr le_rfl)) (by decide) (by decide) (by decide)
  have p₂ : A {5} {4} {3} * A {0, 1, 2} {3} {4, 5} =
      A {0, 1, 2} {3, 4} {5} * A {0, 1, 2} {3} {4} * A {5} {4} {0, 1, 2, 3} := by
    have p := assoc_pentagon hΦ (A := ({0, 1, 2} : Finset (Fin 8))) (B := {3}) (C := {4})
      (D := {5}) (by decide) (by decide) (by decide) (by decide) (by decide)
    calc _ = A {5} {4} {3} * (A {0, 1, 2} {3} ({4} ∪ {5}) * A ({0, 1, 2} ∪ {3}) {4} {5} *
          A {5} {4} ({0, 1, 2} ∪ {3})) := by
          rw [mul_assoc (A {0, 1, 2} {3} ({4} ∪ {5})), hrev _ _ _ (by decide), mul_one]; rfl
      _ = A {5} {4} {3} * (A {3} {4} {5} * A {0, 1, 2} ({3} ∪ {4}) {5} * A {0, 1, 2} {3} {4} *
          A {5} {4} ({0, 1, 2} ∪ {3})) := congrArg (fun z => _ * (z * _)) p.symm
      _ = _ := by
          simp only [← mul_assoc]
          rw [hrev _ _ _ (by decide), one_mul]; rfl
  have p₃ : A {3} {2} {0, 1} * A {2, 3} {1} {0} * A {1} {2} {3} =
      A {2} {1} {0} * A {3} {1, 2} {0} := by
    have p := assoc_pentagon hΦ (A := ({3} : Finset (Fin 8))) (B := {2}) (C := {1})
      (D := {0}) (by decide) (by decide) (by decide) (by decide) (by decide)
    calc _ = A {2} {1} {0} * A {3} ({2} ∪ {1}) {0} * A {3} {2} {1} * A {1} {2} {3} := by
          have e := congrArg (· * A {1} {2} {3}) p.symm
          exact e
      _ = _ := by rw [mul_assoc (_ * _), hrev _ _ _ (by decide), mul_one]; rfl
  have e₁ : capPart Φ * middle Φ * cupPart Φ = A {0, 1} {2} {3, 4, 5} *
      (A {0, 1, 2} {3, 4} {5} * (A {0, 1, 2} {3} {4} * A {5} {4} {0, 1, 2, 3} *
        (A {2} {1} {0} * A {3} {1, 2} {0}))) := by
    calc _ = A {5} {4} {3} * (A {2} {3} {4, 5} * A {0, 1} {2, 3} {4, 5}) *
          (A {2, 3} {1} {0} * A {1} {2} {3}) := by
          simp only [capPart, middle, cupPart, A, mul_assoc]
      _ = A {5} {4} {3} * A {0, 1} {2} {3, 4, 5} * A {0, 1, 2} {3} {4, 5} *
          (A {3} {2} {0, 1} * A {2, 3} {1} {0} * A {1} {2} {3}) := by
          rw [p₁]; simp only [mul_assoc]
      _ = A {0, 1} {2} {3, 4, 5} * (A {5} {4} {3} * A {0, 1, 2} {3} {4, 5}) *
          (A {2} {1} {0} * A {3} {1, 2} {0}) := by
          rw [p₃, c₁.eq]; simp only [mul_assoc]
      _ = _ := by rw [p₂]; simp only [mul_assoc]
  -- the caps at `3, 4`
  have h₁ : CapEq 3 4 (A {0, 1} {2} {3, 4, 5}) (A {0, 1} {2} {5}) :=
    CapEq.assoc_erase Φ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₂ : CapEq 3 4 (A {0, 1, 2} {3, 4} {5}) 1 := by
    rw [← assoc_empty_middle hΦ (A := ({0, 1, 2} : Finset (Fin 8))) (C := ({5} : Finset (Fin 8)))]
    exact CapEq.assoc_erase Φ (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [e₁, hcap₁ _ _ (h₁.mul_right _), hcap₁ _ _ ((h₂.mul_right _).mul_left
    (assoc_mem_seriesInside (by decide) (by decide) (by decide))), one_mul]
  -- the cups
  have c₂ : Commute (A {2} {1} {0}) (A {5} {4} {0, 1, 2, 3}) :=
    commute_assoc_of_mem (S := {0, 1, 2}) (assoc_mem_seriesInside (by decide) (by decide)
        (by decide))
      (.inr (.inr (by decide))) (by decide) (by decide) (by decide)
  have c₃ : Commute (A {2} {1} {0}) (A {0, 1, 2} {3} {4}) :=
    commute_assoc_of_mem (S := {0, 1, 2}) (assoc_mem_seriesInside (by decide) (by decide)
        (by decide))
      (.inl le_rfl) (by decide) (by decide) (by decide)
  have e₂ : A {0, 1} {2} {5} * (A {0, 1, 2} {3} {4} * A {5} {4} {0, 1, 2, 3} *
      (A {2} {1} {0} * A {3} {1, 2} {0})) =
      A {0, 1} {2} {5} * A {2} {1} {0} * A {0, 1, 2} {3} {4} * A {5} {4} {0, 1, 2, 3} *
        A {3} {1, 2} {0} := by
    simp only [mul_assoc]
    rw [← mul_assoc (A {5} {4} {0, 1, 2, 3}) (A {2} {1} {0}), ← c₂.eq,
      mul_assoc (A {2} {1} {0}), ← mul_assoc (A {0, 1, 2} {3} {4}) (A {2} {1} {0}), ← c₃.eq,
      mul_assoc (A {2} {1} {0})]
  let P := A {0, 1} {2} {5} * A {2} {1} {0}
  have hP : P ∈ seriesInside (R := R) {0, 1, 2, 3, 4, 5} :=
    mul_mem (hmem _ _ _ (by decide)) (hmem _ _ _ (by decide))
  have h₃ : CupEq 2 1 (A {3} {1, 2} {0}) 1 := by
    rw [← assoc_empty_middle hΦ (A := ({3} : Finset (Fin 8))) (C := ({0} : Finset (Fin 8)))]
    exact CupEq.assoc_erase hΦ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have h₄ : CupEq 2 1 (A {5} {4} {0, 1, 2, 3}) (A {5} {4} {0, 3}) :=
    CupEq.assoc_erase hΦ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have h₅ : CupEq 2 1 (A {0, 1, 2} {3} {4}) (A {0} {3} {4}) :=
    CupEq.assoc_erase hΦ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have h₆ : CupEq 3 0 (A {5} {4} {0, 3}) 1 := by
    rw [← assoc_empty_right hΦ (A := ({5} : Finset (Fin 8))) (B := ({4} : Finset (Fin 8)))]
    exact CupEq.assoc_erase hΦ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have m₁ : P * A {0, 1, 2} {3} {4} ∈ seriesInside (R := R) {0, 1, 2, 3, 4, 5} :=
    mul_mem hP (hmem _ _ _ (by decide))
  have m₂ : P * A {0} {3} {4} ∈ seriesInside (R := R) {0, 1, 2, 3, 4, 5} :=
    mul_mem hP (hmem _ _ _ (by decide))
  rw [e₂, hcup₂ _ _ (mul_mem (mul_mem m₁ (hmem _ _ _ (by decide))) (hmem _ _ _ (by decide)))
      (mul_mem (mul_mem m₁ (hmem _ _ _ (by decide))) (one_mem _)) (h₃.mul_left _), mul_one,
    hcup₂ _ _ (mul_mem m₁ (hmem _ _ _ (by decide))) (mul_mem m₁ (hmem _ _ _ (by decide)))
      (h₄.mul_left _),
    hcup₂ _ _ (mul_mem m₁ (hmem _ _ _ (by decide))) (mul_mem m₂ (hmem _ _ _ (by decide)))
      ((h₅.mul_left _).mul_right (assoc_mem_seriesInside (by decide) (by decide) (by decide))),
    hcup₁ _ _ (mul_mem m₂ (hmem _ _ _ (by decide))) (mul_mem m₂ (one_mem _)) (h₆.mul_left _),
    mul_one]
  -- the zigzag of the outer strands
  have p₄ : A {0, 1} {2} {5} * A {2} {1} {0} =
      A {2, 5} {1} {0} * A {1} {2} {5} * A {0} {1, 2} {5} := by
    have p := assoc_pentagon hΦ (A := ({0} : Finset (Fin 8))) (B := {1}) (C := {2})
      (D := {5}) (by decide) (by decide) (by decide) (by decide) (by decide)
    calc _ = A ({2} ∪ {5}) {1} {0} * (A {0} {1} ({2} ∪ {5}) * A ({0} ∪ {1}) {2} {5}) *
          A {2} {1} {0} := by
          rw [← mul_assoc (A ({2} ∪ {5}) {1} {0}), hrev _ _ _ (by decide), one_mul]; rfl
      _ = A ({2} ∪ {5}) {1} {0} * (A {1} {2} {5} * A {0} ({1} ∪ {2}) {5} * A {0} {1} {2}) *
          A {2} {1} {0} := congrArg (fun z => _ * z * _) p.symm
      _ = _ := by
          simp only [mul_assoc]
          rw [hrev _ _ _ (by decide), mul_one]; rfl
  have h₇ : CapEq 2 5 (A {2, 5} {1} {0}) 1 := by
    rw [← assoc_empty_left hΦ (B := ({1} : Finset (Fin 8))) (C := ({0} : Finset (Fin 8)))]
    exact CapEq.assoc_erase Φ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₈ : CupEq 2 1 (A {0} {1, 2} {5}) 1 := by
    rw [← assoc_empty_middle hΦ (A := ({0} : Finset (Fin 8))) (C := ({5} : Finset (Fin 8)))]
    exact CupEq.assoc_erase hΦ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  show G (P * A {0} {3} {4}) = _
  rw [show P = _ from p₄, mul_assoc (A {2, 5} {1} {0}), mul_assoc (A {2, 5} {1} {0}),
    hcap₂ _ _ (h₇.mul_right _), one_mul]
  rw [hcup₂ _ _ (mul_mem (mul_mem (hmem _ _ _ (by decide)) (hmem _ _ _ (by decide)))
      (hmem _ _ _ (by decide))) (mul_mem (mul_mem (hmem _ _ _ (by decide)) (one_mem _))
      (hmem _ _ _ (by decide))) ((h₈.mul_left _).mul_right
        (assoc_mem_seriesInside (by decide) (by decide) (by decide))), mul_one]

end Canon.FiniteType.DoubledZigzag
