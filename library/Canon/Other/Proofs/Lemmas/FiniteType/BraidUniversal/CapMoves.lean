import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.BlockRelations
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.CapIdeal

/-!
# Moving a crossing past a cap

A crossing next to a capped pair of strands turns, modulo the relations of the cap, into the
inverse crossing with the other strand of the pair. Doing this at two nested caps carries a
crossing of two strands to their mirror strands.
-/

noncomputable section

namespace Canon.FiniteType.StrandBlocks

open HorizontalChordAlgebra GradedCompletion

variable {R : Type*} [CommRing R] [Algebra ℚ R] {m : ℕ} {Φ : FreeSeries R (Fin 2)}

/-- The series of a crossing of the blocks `B` and `C`, brought to the bracket in which they
follow the block `A`. -/
def blockCrossing (A B C : Finset (Fin m)) (δ : ℤ) (Φ : FreeSeries R (Fin 2)) :
    gradedCompletion (degree R m) :=
  assoc C B A Φ * halfBraid B C δ * assoc A C B Φ

/-- A half-twist with both strands of a cap is nothing. -/
theorem capEq_halfBraid_cap (c w : Fin m) (δ : ℤ) :
    CapEq c w (halfBraid (R := R) {c} {w} δ) 1 := by
  have h0 : CapEq c w ((algebraMap ℚ R (1 / 2)) • ((δ : R) •
      pairChord (R := R) {c} {w})) 0 := fun k => by
    simp only [pairChord, Finset.sum_singleton, map_smul, map_zero, sub_zero, chordSeries,
      component_of]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    split_ifs
    · exact mem_capSubmodule_of_relator (Set.mem_insert _ _)
    · exact zero_mem _
  have hz : GradedCompletion.exp (0 : gradedCompletion (degree R m)) (map_zero _) = 1 := by
    refine GradedCompletion.ext fun k => ?_
    rw [GradedCompletion.exp, component_evalSeries, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [zero_pow hj]
    · simp
  rw [← hz]
  exact h0.exp (zero_mem _) _ _

/-- A half-twist of a strand with both strands of a cap is nothing. -/
theorem capEq_halfBraid_pair {b c w : Fin m} (hbc : b ≠ c) (hbw : b ≠ w) (hcw : c ≠ w) (δ : ℤ) :
    CapEq c w (halfBraid (R := R) {b} ({c} ∪ {w}) δ) 1 := by
  have h0 : CapEq c w ((algebraMap ℚ R (1 / 2)) • ((δ : R) •
      pairChord (R := R) {b} ({c} ∪ {w}))) 0 := fun k => by
    simp only [pairChord, Finset.singleton_union, Finset.sum_singleton, Finset.sum_pair hcw,
      map_smul, map_zero, sub_zero, map_add, chordSeries, component_of]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    split_ifs
    · exact mem_capSubmodule_of_relator
        (Set.mem_insert_of_mem _ ⟨b, (mem_avoiding c w).2 ⟨hbc, hbw⟩, rfl⟩)
    · simp
  have hz : GradedCompletion.exp (0 : gradedCompletion (degree R m)) (map_zero _) = 1 := by
    refine GradedCompletion.ext fun k => ?_
    rw [GradedCompletion.exp, component_evalSeries, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [zero_pow hj]
    · simp
  rw [← hz]
  exact h0.exp (zero_mem _) _ _

variable (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- The hexagon at a cap: a crossing of `b` with the near strand of the cap `c, w` is the inverse
crossing with the far one. -/
theorem capEq_hexagon {b c w : Fin m} (hbc : b ≠ c) (hbw : b ≠ w) (hcw : c ≠ w) {δ : ℤ}
    (hδ : δ = 1 ∨ δ = -1) :
    CapEq c w (assoc {b} {c} {w} Φ * halfBraid {b} {c} δ)
      (assoc {b} {w} {c} Φ * halfBraid {b} {w} (-δ) * assoc {c} {b} {w} Φ) := by
  have d₁ : Disjoint ({b} : Finset (Fin m)) {c} := by simp [hbc]
  have d₂ : Disjoint ({b} : Finset (Fin m)) {w} := by simp [hbw]
  have d₃ : Disjoint ({c} : Finset (Fin m)) {w} := by simp [hcw]
  have r₁ : assoc ({c} : Finset (Fin m)) {w} {b} Φ * assoc {b} {w} {c} Φ = 1 :=
    assoc_mul_rev hΦ d₃ d₁.symm d₂.symm
  have r₂ : assoc ({w} : Finset (Fin m)) {b} {c} Φ * assoc {c} {b} {w} Φ = 1 :=
    assoc_mul_rev hΦ d₂.symm d₃.symm d₁
  rcases hδ with rfl | rfl
  · have h := (capEq_halfBraid_pair (R := R) hbc hbw hcw 1).symm.mul_right
      (assoc {b} {w} {c} Φ * halfBraid {b} {w} (-1) * assoc {c} {b} {w} Φ)
    rw [one_mul, assoc_hexagon' hΦ d₁ d₂ d₃] at h
    refine CapEq.trans ?_ h.symm
    convert CapEq.refl (R := R) (a := c) (b := w)
      (assoc {b} {c} {w} Φ * halfBraid {b} {c} 1) using 1
    simp only [mul_assoc]
    rw [← mul_assoc (assoc {c} {w} {b} Φ), r₁, one_mul,
      ← mul_assoc (halfBraid {b} {w} 1), halfBraid_mul_neg, one_mul, r₂, mul_one]
  · have h := (capEq_halfBraid_pair (R := R) hbc hbw hcw 1).mul_right
      (assoc {b} {c} {w} Φ * halfBraid {b} {c} (-1))
    have e : halfBraid (R := R) {b} ({c} ∪ {w}) 1 * (assoc {b} {c} {w} Φ *
        halfBraid {b} {c} (-1)) =
        assoc {b} {w} {c} Φ * halfBraid {b} {w} 1 * assoc {c} {b} {w} Φ := by
      have hx := assoc_hexagon hΦ d₁ d₂ d₃
      have r₁' : assoc ({b} : Finset (Fin m)) {w} {c} Φ * assoc {c} {w} {b} Φ = 1 :=
        assoc_mul_rev hΦ d₂ d₁ d₃.symm
      calc _ = assoc {b} {w} {c} Φ * (assoc {c} {w} {b} Φ * halfBraid {b} ({c} ∪ {w}) 1 *
            assoc {b} {c} {w} Φ) * halfBraid {b} {c} (-1) := by
            simp only [← mul_assoc, r₁', one_mul]
        _ = _ := by
            rw [hx]
            simp only [mul_assoc, halfBraid_mul_neg, mul_one]
    rw [one_mul, e] at h
    rw [neg_neg]
    exact h.symm

/-- A crossing of `b` and `c` under the cap of `c` and `w`, behind a block `Y`, is the inverse
crossing of `b` and `w` under the cap moved to the place of `b`. -/
theorem capEq_step {Y : Finset (Fin m)} {b c w : Fin m} (hbc : b ≠ c) (hbw : b ≠ w)
    (hcw : c ≠ w) (hb : b ∉ Y) (hc : c ∉ Y) (hw : w ∉ Y) {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) :
    CapEq c w (assoc (Y ∪ {b}) {c} {w} Φ * blockCrossing Y {b} {c} δ Φ)
      (assoc Y {c} {w} Φ * blockCrossing (Y ∪ {c}) {w} {b} (-δ) Φ) := by
  have d₁ : Disjoint ({b} : Finset (Fin m)) {c} := by simp [hbc]
  have d₂ : Disjoint ({b} : Finset (Fin m)) {w} := by simp [hbw]
  have d₃ : Disjoint ({c} : Finset (Fin m)) {w} := by simp [hcw]
  have db : Disjoint Y {b} := by simp [hb]
  have dc : Disjoint Y {c} := by simp [hc]
  have dw : Disjoint Y {w} := by simp [hw]
  have hcwY : Disjoint ({c} ∪ {w} : Finset (Fin m)) Y :=
    Finset.disjoint_union_left.2 ⟨dc.symm, dw.symm⟩
  have hcwb : Disjoint ({c} ∪ {w} : Finset (Fin m)) {b} :=
    Finset.disjoint_union_left.2 ⟨d₁.symm, d₂.symm⟩
  -- the cap undoes the bracket of `b` with `Y`
  have e1 : assoc (Y ∪ {b}) {c} {w} Φ * assoc {c} {b} Y Φ = assoc ({c} ∪ {w}) {b} Y Φ *
      (assoc {b} {c} {w} Φ * assoc Y ({b} ∪ {c}) {w} Φ) := by
    have p := assoc_pentagon hΦ db dc dw d₁ d₃
    calc _ = assoc ({c} ∪ {w}) {b} Y Φ * assoc Y {b} ({c} ∪ {w}) Φ *
          assoc (Y ∪ {b}) {c} {w} Φ * assoc {c} {b} Y Φ := by
          rw [assoc_mul_rev hΦ hcwb hcwY db.symm, one_mul]
      _ = assoc ({c} ∪ {w}) {b} Y Φ * (assoc {b} {c} {w} Φ * assoc Y ({b} ∪ {c}) {w} Φ) *
          (assoc Y {b} {c} Φ * assoc {c} {b} Y Φ) := by
          simp only [mul_assoc]
          rw [← mul_assoc (assoc Y {b} ({c} ∪ {w}) Φ), ← p]
          simp only [mul_assoc]
      _ = _ := by rw [assoc_mul_rev hΦ db dc d₁, mul_one]
  have h1 : CapEq c w (assoc (Y ∪ {b}) {c} {w} Φ * assoc {c} {b} Y Φ)
      (assoc {b} {c} {w} Φ * assoc Y ({b} ∪ {c}) {w} Φ) := by
    have h := CapEq.assoc_erase (R := R) Φ (A' := ∅) (B' := {b}) (C' := Y) hcw
      (A := {c} ∪ {w}) (B := {b}) (C := Y) (fun k hk => by
        obtain ⟨h₁, h₂⟩ := (mem_avoiding c w).1 hk
        simp [h₁, h₂])
      (by simp [blockMap]) ⟨by simp, by simp [hbc.symm], hc⟩ ⟨by simp, by simp [hbw.symm], hw⟩
    rw [assoc_empty_left hΦ] at h
    have := h.mul_right (assoc {b} {c} {w} Φ * assoc Y ({b} ∪ {c}) {w} Φ)
    rwa [one_mul, ← e1] at this
  have hcomm : Commute (halfBraid (R := R) {b} {c} δ) (assoc Y ({b} ∪ {c}) {w} Φ) :=
    commute_assoc_of_mem (halfBraid_mem_seriesInside Finset.subset_union_left
      Finset.subset_union_right δ) (Or.inr (Or.inl le_rfl))
      (Finset.disjoint_union_right.2 ⟨db, dc⟩) dw
      (Finset.disjoint_union_left.2 ⟨d₂, d₃⟩)
  have h2 := (capEq_hexagon hΦ hbc hbw hcw hδ).mul_right
    (assoc Y ({b} ∪ {c}) {w} Φ * assoc Y {c} {b} Φ)
  have hcomm' : Commute (halfBraid (R := R) {b} {w} (-δ)) (assoc Y {c} ({b} ∪ {w}) Φ) :=
    commute_assoc_of_mem (halfBraid_mem_seriesInside Finset.subset_union_left
      Finset.subset_union_right _) (Or.inr (Or.inr le_rfl))
      dc (Finset.disjoint_union_right.2 ⟨db, dw⟩)
      (Finset.disjoint_union_right.2 ⟨d₁.symm, d₃⟩)
  have e3 : assoc {c} {b} {w} Φ * assoc Y ({b} ∪ {c}) {w} Φ * assoc Y {c} {b} Φ =
      assoc Y {c} ({b} ∪ {w}) Φ * assoc (Y ∪ {c}) {b} {w} Φ := by
    rw [Finset.union_comm {b} {c}]
    exact assoc_pentagon hΦ dc db dw d₁.symm d₂
  -- the cap undoes the bracket of `c` with `Y`
  have dYc : Disjoint (Y ∪ {c}) {w} := Finset.disjoint_union_left.2 ⟨dw, d₃⟩
  have dYb : Disjoint (Y ∪ {c}) {b} := Finset.disjoint_union_left.2 ⟨db, d₁.symm⟩
  have h4 : CapEq c w (assoc {b} {w} {c} Φ * assoc Y {c} ({b} ∪ {w}) Φ)
      (assoc Y {c} {w} Φ * assoc {b} {w} (Y ∪ {c}) Φ) := by
    have h := CapEq.assoc_erase (R := R) Φ (A' := Y) (B' := ∅) (C' := {b}) hcw
      (A := Y) (B := {c} ∪ {w}) (C := {b}) (fun k hk => by
        obtain ⟨h₁, h₂⟩ := (mem_avoiding c w).1 hk
        simp [h₁, h₂])
      (by simp [blockMap, hc, hw]) ⟨hc, by simp, by simp [hbc.symm]⟩
      ⟨hw, by simp, by simp [hbw.symm]⟩
    rw [assoc_empty_middle hΦ] at h
    have := h.mul_right (assoc Y {c} {w} Φ * assoc {b} {w} (Y ∪ {c}) Φ)
    rw [one_mul] at this
    refine CapEq.trans ?_ this
    convert CapEq.refl (R := R) (a := c) (b := w)
      (assoc {b} {w} {c} Φ * assoc Y {c} ({b} ∪ {w}) Φ) using 1
    have p := assoc_pentagon hΦ dc dw db d₃ d₂.symm
    calc _ = assoc {b} {w} {c} Φ * (assoc {c} {w} {b} Φ * assoc Y ({c} ∪ {w}) {b} Φ *
          assoc Y {c} {w} Φ) * assoc {b} {w} (Y ∪ {c}) Φ := by
          rw [← mul_assoc (assoc {b} {w} {c} Φ), ← mul_assoc (assoc {b} {w} {c} Φ),
            assoc_mul_rev hΦ d₂ d₁ d₃.symm, one_mul, mul_assoc]
      _ = assoc {b} {w} {c} Φ * assoc Y {c} ({w} ∪ {b}) Φ *
          (assoc (Y ∪ {c}) {w} {b} Φ * assoc {b} {w} (Y ∪ {c}) Φ) := by
          rw [p]; simp only [mul_assoc]
      _ = _ := by rw [assoc_mul_rev hΦ dYc dYb d₂.symm, mul_one, Finset.union_comm {w} {b}]
  have h5 := h4.mul_right (halfBraid {b} {w} (-δ) * assoc (Y ∪ {c}) {b} {w} Φ)
  have h0 := h1.mul_right (halfBraid {b} {c} δ * assoc Y {c} {b} Φ)
  have e0 : assoc {b} {c} {w} Φ * assoc Y ({b} ∪ {c}) {w} Φ *
      (halfBraid {b} {c} δ * assoc Y {c} {b} Φ) =
      assoc {b} {c} {w} Φ * halfBraid {b} {c} δ *
        (assoc Y ({b} ∪ {c}) {w} Φ * assoc Y {c} {b} Φ) := by
    simp only [mul_assoc]
    rw [← mul_assoc (assoc Y ({b} ∪ {c}) {w} Φ), ← hcomm.eq, mul_assoc]
  have e4 : assoc {b} {w} {c} Φ * halfBraid {b} {w} (-δ) * assoc {c} {b} {w} Φ *
      (assoc Y ({b} ∪ {c}) {w} Φ * assoc Y {c} {b} Φ) =
      assoc {b} {w} {c} Φ * assoc Y {c} ({b} ∪ {w}) Φ *
        (halfBraid {b} {w} (-δ) * assoc (Y ∪ {c}) {b} {w} Φ) := by
    simp only [mul_assoc]
    rw [← mul_assoc (assoc {c} {b} {w} Φ), e3, ← mul_assoc (halfBraid {b} {w} (-δ)),
      hcomm'.eq, mul_assoc]
  rw [e0] at h0
  rw [e4] at h2
  have hall := h0.trans (h2.trans h5)
  simp only [blockCrossing, halfBraid_comm ({w} : Finset (Fin m)) {b}, ← mul_assoc] at hall ⊢
  exact hall

end Canon.FiniteType.StrandBlocks

end
