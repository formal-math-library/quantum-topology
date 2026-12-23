import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.AntipodeJoin
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.CapMoves

/-!
# The middle of a stabilised braid is a zigzag

The antipode exchanges the relations of a cap and of a cup. With a cap on `x, x'` above and a cup
on `y, x'` below, the regroupings about a last crossing of either sign reduce to one associator,
that of the zigzag `y, x', x`.
-/

noncomputable section

namespace Canon

open FiniteType FiniteType.StrandBlocks HorizontalChordAlgebra GradedCompletion

namespace FiniteType.StrandBlocks

variable {R : Type*} [CommRing R] {m : ℕ} {a b : Fin m}

variable {x y : gradedCompletion (degree R m)}

/-- The antipode turns a congruence at a cap into one at a cup. -/
theorem CapEq.antipodeSeries (h : CapEq a b x y) :
    CupEq a b (HorizontalChordAlgebra.antipodeSeries x)
      (HorizontalChordAlgebra.antipodeSeries y) := fun k => by
  rw [component_antipodeSeries, component_antipodeSeries, ← map_sub]
  exact antipode_mem_cupSubmodule (h k)

variable [Algebra ℚ R]

variable {Φ : FreeSeries R (Fin 2)} (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- The hexagon in the form that moves a block across two others, for both signs of the
half-twist. -/
theorem hexagon_sign {A B C : Finset (Fin m)} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) {c : ℤ} (hc : c = 1 ∨ c = -1) :
    halfBraid A (B ∪ C) c = assoc A B C Φ * halfBraid A B c * assoc C A B Φ *
      halfBraid A C c * assoc B C A Φ := by
  rcases hc with rfl | rfl
  · exact assoc_hexagon' hΦ hAB hAC hBC
  have h := assoc_hexagon hΦ hAB hAC hBC
  have r₁ := assoc_mul_rev hΦ hAB.symm hBC hAC
  have r₂ := assoc_mul_rev hΦ hAC.symm hBC.symm hAB
  have r₃ := assoc_mul_rev hΦ hBC hAB.symm hAC.symm
  have r₄ := assoc_mul_rev hΦ hBC.symm hAC.symm hAB.symm
  have hinv : assoc B C A Φ * halfBraid A (B ∪ C) 1 * assoc A B C Φ *
      (halfBraid A B (-1) * assoc C A B Φ * halfBraid A C (-1)) = 1 := by
    rw [h]
    simp only [mul_assoc]
    rw [← mul_assoc (halfBraid A B 1) (halfBraid A B (-1)), halfBraid_mul_neg, one_mul,
      ← mul_assoc (assoc B A C Φ) (assoc C A B Φ), r₁, one_mul, halfBraid_mul_neg]
  calc halfBraid A (B ∪ C) (-1)
      = halfBraid A (B ∪ C) (-1) * assoc A C B Φ * (assoc B C A Φ * halfBraid A (B ∪ C) 1 *
          assoc A B C Φ * (halfBraid A B (-1) * assoc C A B Φ * halfBraid A C (-1))) *
          assoc B C A Φ := by
        rw [hinv, mul_one, mul_assoc, assoc_mul_rev hΦ hAC hAB hBC.symm, mul_one]
    _ = _ := by
        simp only [mul_assoc]
        rw [← mul_assoc (assoc A C B Φ) (assoc B C A Φ), assoc_mul_rev hΦ hAC hAB hBC.symm,
          one_mul, ← mul_assoc (halfBraid A (B ∪ C) (-1)), halfBraid_neg_mul, one_mul]

/-- The regroupings about a stabilising crossing between a cap on `x, x'` and a cup on `y, x'`
reduce to the zigzag, for every function of a series that respects the two congruences. -/
theorem zigzag_reduction {β : Type*} (G : gradedCompletion (degree R m) → β) {x y x' : Fin m}
    {L : Finset (Fin m)} (hxy : x ≠ y) (hxx' : x ≠ x') (hyx' : y ≠ x') (hxL : x ∉ L)
    (hyL : y ∉ L) (hx'L : x' ∉ L) {c : ℤ} (hc : c = 1 ∨ c = -1)
    (hcap : ∀ u v, CapEq x x' u v → G u = G v) (hcup : ∀ u v, CupEq y x' u v → G u = G v) :
    G (assoc (L ∪ {y}) {x} {x'} Φ *
        (assoc {x} {y} L Φ * halfBraid {y} {x} c * assoc L {x} {y} Φ) *
        assoc {x'} {y} (L ∪ {x}) Φ) = G (assoc {y} {x'} {x} Φ) := by
  have dLy : Disjoint L {y} := Finset.disjoint_singleton_right.2 hyL
  have dLx : Disjoint L {x} := Finset.disjoint_singleton_right.2 hxL
  have dLx' : Disjoint L {x'} := Finset.disjoint_singleton_right.2 hx'L
  have dyx : Disjoint ({y} : Finset (Fin m)) {x} := by simpa using hxy.symm
  have dxx' : Disjoint ({x} : Finset (Fin m)) {x'} := by simpa using hxx'
  have dyx' : Disjoint ({y} : Finset (Fin m)) {x'} := by simpa using hyx'
  have capS : ∀ k, k ∈ avoiding x x' → k ≠ x ∧ k ≠ x' := fun k => (mem_avoiding x x').1
  -- the left regrouping, at the cap
  have h1 : CapEq x x' (assoc (L ∪ {y}) {x} {x'} Φ)
      (assoc {y} {x} {x'} Φ * assoc L ({y} ∪ {x}) {x'} Φ * assoc L {y} {x} Φ) := by
    rw [assoc_pentagon hΦ dLy dLx dLx' dyx dxx']
    have e : CapEq x x' (assoc L {y} ({x} ∪ {x'}) Φ) (1 : gradedCompletion (degree R m)) := by
      rw [← assoc_empty_right hΦ (A := L) (B := ({y} : Finset (Fin m)))]
      refine CapEq.assoc_erase Φ hxx' (fun k hk => ⟨Iff.rfl, Iff.rfl, ?_⟩) ?_
        ⟨hxL, by simpa using hxy, by simp⟩ ⟨hx'L, by simpa using hyx'.symm, by simp⟩
      · simp [(capS k hk).1, (capS k hk).2]
      · simp [blockMap, hxL, hx'L, hxy, hyx'.symm]
    simpa using (e.mul_right (assoc (L ∪ {y}) {x} {x'} Φ)).symm
  rw [hcap _ _ ((h1.mul_right _).mul_right _)]
  -- the right regrouping, at the cup
  have hcomm : assoc L ({y} ∪ {x}) {x'} Φ * halfBraid {y} {x} c =
      halfBraid {y} {x} c * assoc L ({y} ∪ {x}) {x'} Φ :=
    ((commute_assoc_of_mem (S := {y} ∪ {x}) (halfBraid_mem_seriesInside
      Finset.subset_union_left Finset.subset_union_right c) (Or.inr (Or.inl subset_rfl))
      (by simp [hyL, hxL]) dLx' (by simp [hyx'.symm, hxx'.symm])).eq).symm
  have h2 : assoc L ({y} ∪ {x}) {x'} Φ * assoc L {x} {y} Φ * assoc {x'} {y} (L ∪ {x}) Φ =
      assoc {x'} {y} {x} Φ * assoc L {x} ({y} ∪ {x'}) Φ := by
    have p := assoc_pentagon hΦ dLx dLy dLx' dyx.symm dyx'
    have q : assoc (L ∪ {x}) {y} {x'} Φ * assoc {x'} {y} (L ∪ {x}) Φ = 1 :=
      assoc_mul_rev hΦ (by simp [hyL, hxy.symm]) (by simp [hx'L, hxx'.symm]) dyx'
    calc _ = assoc {x'} {y} {x} Φ * (assoc {x} {y} {x'} Φ * assoc L ({x} ∪ {y}) {x'} Φ *
          assoc L {x} {y} Φ) * assoc {x'} {y} (L ∪ {x}) Φ := by
          rw [Finset.union_comm {x} {y}]
          simp only [mul_assoc]
          rw [← mul_assoc (assoc {x'} {y} {x} Φ) (assoc {x} {y} {x'} Φ),
            assoc_mul_rev hΦ dyx'.symm dxx'.symm dyx, one_mul]
      _ = _ := by rw [p]; simp only [mul_assoc, q, mul_one]
  have h3 : CupEq y x' (assoc L {x} ({y} ∪ {x'}) Φ) (1 : gradedCompletion (degree R m)) := by
    have e : CapEq y x' (assoc ({y} ∪ {x'}) {x} L Φ) (1 : gradedCompletion (degree R m)) := by
      rw [← assoc_empty_left hΦ (B := ({x} : Finset (Fin m))) (C := L)]
      refine CapEq.assoc_erase Φ hyx' (fun k hk => ⟨?_, Iff.rfl, Iff.rfl⟩) ?_
        ⟨by simp, by simpa using hxy.symm, hyL⟩ ⟨by simp, by simpa using hxx'.symm, hx'L⟩
      · simp [((mem_avoiding y x').1 hk).1, ((mem_avoiding y x').1 hk).2]
      · simp [blockMap]
    have := e.antipodeSeries
    rwa [antipodeSeries_assoc hΦ (by simp [hxy, hxx'])
      (by simp [hyL, hx'L]) dLx.symm, antipodeSeries_one] at this
  have hM : assoc {y} {x} {x'} Φ * assoc L ({y} ∪ {x}) {x'} Φ * assoc L {y} {x} Φ *
        (assoc {x} {y} L Φ * halfBraid {y} {x} c * assoc L {x} {y} Φ) *
        assoc {x'} {y} (L ∪ {x}) Φ =
      assoc {y} {x} {x'} Φ * halfBraid {y} {x} c *
        (assoc {x'} {y} {x} Φ * assoc L {x} ({y} ∪ {x'}) Φ) := by
    rw [← h2]
    simp only [mul_assoc]
    rw [← mul_assoc (assoc L {y} {x} Φ) (assoc {x} {y} L Φ), assoc_mul_rev hΦ dLy dLx dyx,
      one_mul, ← mul_assoc (assoc L ({y} ∪ {x}) {x'} Φ) (halfBraid {y} {x} c), hcomm]
    simp only [mul_assoc]
  rw [hM, ← mul_assoc, hcup _ _ (h3.mul_left _), mul_one]
  -- the crossing itself
  have h4 : assoc {y} {x} {x'} Φ * halfBraid {y} {x} c * assoc {x'} {y} {x} Φ =
      halfBraid {y} ({x} ∪ {x'}) c * (assoc {y} {x'} {x} Φ * halfBraid {y} {x'} (-c)) := by
    rw [hexagon_sign hΦ dyx dyx' dxx' hc]
    simp only [mul_assoc]
    rw [← mul_assoc (assoc {x} {x'} {y} Φ) (assoc {y} {x'} {x} Φ),
      assoc_mul_rev hΦ dxx' dyx.symm dyx'.symm, one_mul, halfBraid_mul_neg, mul_one]
  have h5 : CapEq x x' (halfBraid (R := R) {y} ({x} ∪ {x'}) c) 1 :=
    capEq_halfBraid_pair hxy.symm hyx' hxx' c
  rw [h4, hcap _ _ (h5.mul_right _), one_mul]
  refine (hcup _ _ (CupEq.mul_left ?_ _)).trans (by rw [mul_one])
  have := (capEq_halfBraid_cap (R := R) y x' c).antipodeSeries
  rwa [antipodeSeries_halfBraid, antipodeSeries_one] at this

end FiniteType.StrandBlocks

end Canon

end
