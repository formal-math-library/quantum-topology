import Canon.Other.Proofs.Lemmas.FiniteType.DoubledZigzag.Blocks

/-!
# Nested turns

Four strands `b', b, c, c'` are joined by two nested caps and, after the crossing of `c` and `c'`,
by two nested cups. The regrouping of nested cups is symmetric in its two arcs, and so the turns
with one crossing between them reduce to a single zigzag.

## Main results

* `Canon.FiniteType.StrandBlocks.map_nestedCups_symm`: nested cups are symmetric.
* `Canon.FiniteType.StrandBlocks.map_nested_crossing`: the nested turns with one crossing.
-/

noncomputable section

namespace Canon

open FiniteType FiniteType.StrandBlocks HorizontalChordAlgebra GradedCompletion

namespace FiniteType.StrandBlocks

variable {R : Type*} [CommRing R] {m : ℕ} {a b : Fin m}
  {x y : gradedCompletion (degree R m)}

variable [Algebra ℚ R]

/-- A half-twist of a strand with both strands of a cup is nothing. -/
theorem cupEq_halfBraid_pair {b c w : Fin m} (hbc : b ≠ c) (hbw : b ≠ w) (hcw : c ≠ w) (δ : ℤ) :
    CupEq c w (halfBraid (R := R) {b} ({c} ∪ {w}) δ) 1 := by
  have h := (capEq_halfBraid_pair (R := R) hbc hbw hcw (-δ)).antipodeSeries
  rwa [antipodeSeries_halfBraid, neg_neg, antipodeSeries_one] at h

/-- A half-twist with both strands of a cup is nothing. -/
theorem cupEq_halfBraid_cup (c w : Fin m) (δ : ℤ) :
    CupEq c w (halfBraid (R := R) {c} {w} δ) 1 := by
  have h := (capEq_halfBraid_cap (R := R) c w (-δ)).antipodeSeries
  rwa [antipodeSeries_halfBraid, neg_neg, antipodeSeries_one] at h

variable {Φ : FreeSeries R (Fin 2)} (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- A block of both strands of a cup as a block of an associator next to that cup. -/
theorem cupEq_assoc_empty {A B C A' B' C' : Finset (Fin m)} (hab : a ≠ b)
    (hd : Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (hd' : Disjoint A' B' ∧ Disjoint A' C' ∧ Disjoint B' C')
    (he : A' = ∅ ∨ B' = ∅ ∨ C' = ∅)
    (hA : ∀ k ∈ avoiding a b, (k ∈ A' ↔ k ∈ A) ∧ (k ∈ B' ↔ k ∈ B) ∧ (k ∈ C' ↔ k ∈ C))
    (h : blockMap C B A a = blockMap C B A b)
    (ha : a ∉ A' ∧ a ∉ B' ∧ a ∉ C') (hb : b ∉ A' ∧ b ∉ B' ∧ b ∉ C') :
    CupEq a b (assoc A B C Φ) 1 := by
  have e := CupEq.assoc_erase hΦ hab hA h ha hb hd hd'
  rcases he with rfl | rfl | rfl
  · rwa [assoc_empty_left hΦ] at e
  · rwa [assoc_empty_middle hΦ] at e
  · rwa [assoc_empty_right hΦ] at e

section Cups

variable {β : Type*} [AddCommGroup β] (G : gradedCompletion (degree R 4) →+ β)

/-- On the strands `b', b, a', a`, numbered from `0`: the regrouping of nested cups, and its mirror
in the two arcs with a half twist on either pair. -/
theorem map_nestedCups_twist (h13 : ∀ u v, CupEq 1 3 u v → G u = G v)
    (h02 : ∀ u v, CupEq 0 2 u v → G u = G v) {c : ℤ} (hc : c = 1 ∨ c = -1)
    (z : gradedCompletion (degree R 4)) :
    G (z * (assoc ({0, 1} : Finset (Fin 4)) {2} {3} Φ * assoc {2} {0} {1} Φ)) =
      G (z * (halfBraid ({3} : Finset (Fin 4)) {2} (-c) * halfBraid {0} {1} c *
        (assoc {0, 1} {3} {2} Φ * assoc {3} {1} {0} Φ))) := by
  have hc' : -c = 1 ∨ -c = -1 := by omega
  have d13 : ∀ w {u v}, CupEq (1 : Fin 4) 3 u v → G (w * u) = G (w * v) :=
    fun w _ _ h => h13 _ _ (h.mul_left w)
  have d02 : ∀ w {u v}, CupEq (0 : Fin 4) 2 u v → G (w * u) = G (w * v) :=
    fun w _ _ h => h02 _ _ (h.mul_left w)
  -- the crossing of `a'` past `a` and the pair `b'b`
  have e₁ : assoc ({0, 1} : Finset (Fin 4)) {2} {3} Φ = halfBraid {3} {2} (-c) * assoc {0, 1} {3}
      {2} Φ *
      halfBraid {2} {0, 1, 3} c * assoc {2} {0, 1} {3} Φ * halfBraid (R := R) {2} {0, 1} (-c) := by
    have h := hexagon_sign hΦ (A := ({2} : Finset (Fin 4))) (B := {3}) (C := {0, 1}) (by decide)
      (by decide) (by decide) hc
    rw [show ({3} : Finset (Fin 4)) ∪ {0, 1} = {0, 1, 3} from by decide,
      halfBraid_comm {2} {3}] at h
    rw [h]
    simp only [← mul_assoc]
    rw [mul_assoc (halfBraid {3} {2} (-c)) (assoc {0, 1} {3} {2} Φ),
      assoc_mul_rev hΦ (by decide) (by decide) (by decide), mul_one, halfBraid_neg_mul, one_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (assoc {3} {0, 1} {2} Φ) (assoc {2} {0, 1} {3} Φ),
      assoc_mul_rev hΦ (by decide) (by decide) (by decide), one_mul, halfBraid_mul_neg, mul_one]
  -- at the cup of `a'` and `b'` that crossing is one of `b` with `b'`
  have e₂ : ∀ w, G (w * (halfBraid ({2} : Finset (Fin 4)) {0, 1} (-c) * assoc {2} {0} {1} Φ)) =
      G (w * (halfBraid {0} {1} c * assoc {2} {0} {1} Φ)) := fun w => by
    have h := hexagon_sign hΦ (A := ({2} : Finset (Fin 4))) (B := {1}) (C := {0}) (by decide)
      (by decide) (by decide) hc'
    rw [show ({1} : Finset (Fin 4)) ∪ {0} = {0, 1} from by decide] at h
    have h' := hexagon_sign hΦ (A := ({1} : Finset (Fin 4))) (B := {0}) (C := {2}) (by decide)
      (by decide) (by decide) hc'
    rw [halfBraid_comm {1} {0}, halfBraid_comm {1} {2}] at h'
    have k₁ : CupEq (0 : Fin 4) 2 (halfBraid (R := R) {2} {0} (-c)) 1 := by
      rw [halfBraid_comm]; exact cupEq_halfBraid_cup _ _ _
    have k₂ : CupEq (0 : Fin 4) 2 (halfBraid (R := R) {1} ({0} ∪ {2}) (-c)) 1 :=
      cupEq_halfBraid_pair (by decide) (by decide) (by decide) _
    have hh : halfBraid ({0} : Finset (Fin 4)) {1} c * assoc {2} {0} {1} Φ * halfBraid {1}
        ({0} ∪ {2}) (-c) =
        assoc {2} {1} {0} Φ * halfBraid {2} {1} (-c) * assoc {0} {2} {1} Φ := by
      rw [h']
      simp only [mul_assoc]
      rw [← mul_assoc (assoc {2} {0} {1} Φ) (assoc {1} {0} {2} Φ),
        assoc_mul_rev hΦ (by decide) (by decide) (by decide), one_mul,
        ← mul_assoc (halfBraid {0} {1} c), halfBraid_mul_neg, one_mul]
    have hl : halfBraid ({2} : Finset (Fin 4)) {0, 1} (-c) * assoc {2} {0} {1} Φ =
        assoc {2} {1} {0} Φ * halfBraid {2} {1} (-c) * assoc {0} {2} {1} Φ *
          halfBraid {2} {0} (-c) := by
      rw [h]
      simp only [mul_assoc]
      rw [assoc_mul_rev hΦ (by decide) (by decide) (by decide), mul_one]
    rw [hl, ← mul_assoc, d02 _ k₁, mul_one, ← hh, ← mul_assoc, d02 _ k₂, mul_one]
  -- the inner crossing commutes with what sees the pair as one block
  have hmem : halfBraid (R := R) {0} {1} c ∈ seriesInside (R := R) ({0, 1} : Finset (Fin 4)) :=
    halfBraid_mem_seriesInside (by decide) (by decide) c
  have c₁ : assoc ({2} : Finset (Fin 4)) {0, 1} {3} Φ * halfBraid {0} {1} c =
      halfBraid {0} {1} c * assoc {2} {0, 1} {3} Φ :=
    ((commute_assoc_of_mem hmem (Or.inr (Or.inl subset_rfl)) (by decide) (by decide)
      (by decide)).eq).symm
  have c₂ : halfBraid ({2} : Finset (Fin 4)) {0, 1, 3} c * halfBraid {0} {1} c =
      halfBraid {0} {1} c * halfBraid (R := R) {2} {0, 1, 3} c :=
    ((commute_halfBraid_of_mem hmem (Or.inr (by decide)) (by decide) c).eq).symm
  have c₃ : assoc ({0, 1} : Finset (Fin 4)) {3} {2} Φ * halfBraid {0} {1} c =
      halfBraid {0} {1} c * assoc {0, 1} {3} {2} Φ :=
    ((commute_assoc_of_mem hmem (Or.inl subset_rfl) (by decide) (by decide)
      (by decide)).eq).symm
  have c₄ : halfBraid ({2} : Finset (Fin 4)) {0, 1, 3} c * assoc {3} {1} {0} Φ =
      assoc {3} {1} {0} Φ * halfBraid (R := R) {2} {0, 1, 3} c :=
    ((commute_halfBraid_of_mem (assoc_mem_seriesInside (S := {0, 1, 3}) (by decide) (by decide)
      (by decide)) (Or.inr subset_rfl) (by decide) c).eq).symm
  -- the regroupings that see both arcs
  have e₃ : ∀ w, G (w * (assoc ({2} : Finset (Fin 4)) {0, 1} {3} Φ * assoc {2} {0} {1} Φ)) =
      G (w * assoc {3} {1} {0} Φ) := fun w => by
    have p := assoc_pentagon hΦ (A := ({2} : Finset (Fin 4))) (B := {0}) (C := {1}) (D := {3})
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [show ({0} : Finset (Fin 4)) ∪ {1} = {0, 1} from by decide,
      show ({1} : Finset (Fin 4)) ∪ {3} = {1, 3} from by decide,
      show ({2} : Finset (Fin 4)) ∪ {0} = {0, 2} from by decide] at p
    have hp : assoc ({2} : Finset (Fin 4)) {0, 1} {3} Φ * assoc {2} {0} {1} Φ =
        assoc {3} {1} {0} Φ * (assoc {2} {0} {1, 3} Φ * assoc {0, 2} {1} {3} Φ) := by
      rw [← p]
      simp only [← mul_assoc]
      rw [assoc_mul_rev hΦ (by decide) (by decide) (by decide), one_mul]
    have k₁ : CupEq (0 : Fin 4) 2 (assoc {0, 2} {1} {3} Φ) 1 :=
      cupEq_assoc_empty hΦ (A' := ∅) (B' := {1}) (C' := {3}) (by decide) (by decide) (by decide)
        (.inl rfl) (by decide) (by decide) (by decide) (by decide)
    have k₂ : CupEq (1 : Fin 4) 3 (assoc {2} {0} {1, 3} Φ) 1 :=
      cupEq_assoc_empty hΦ (A' := {2}) (B' := {0}) (C' := ∅) (by decide) (by decide) (by decide)
        (.inr (.inr rfl)) (by decide) (by decide) (by decide) (by decide)
    rw [hp, ← mul_assoc _ (assoc {2} {0} {1, 3} Φ), ← mul_assoc, d02 _ k₁, mul_one, ← mul_assoc,
      d13 _ k₂, mul_one]
  -- a crossing of `a'` past all the others
  have e₄ : ∀ w, G (w * halfBraid ({2} : Finset (Fin 4)) {0, 1, 3} c) = G w := fun w => by
    have h := hexagon_sign hΦ (A := ({2} : Finset (Fin 4))) (B := {1, 3}) (C := {0}) (by decide)
      (by decide) (by decide) hc
    rw [show ({1, 3} : Finset (Fin 4)) ∪ {0} = {0, 1, 3} from by decide] at h
    have k₁ : CupEq (1 : Fin 4) 3 (assoc {1, 3} {0} {2} Φ) 1 :=
      cupEq_assoc_empty hΦ (A' := ∅) (B' := {0}) (C' := {2}) (by decide) (by decide) (by decide)
        (.inl rfl) (by decide) (by decide) (by decide) (by decide)
    have k₂ : CupEq (0 : Fin 4) 2 (halfBraid (R := R) {2} {0} c) 1 := by
      rw [halfBraid_comm]; exact cupEq_halfBraid_cup _ _ _
    have k₃ : CupEq (1 : Fin 4) 3 (assoc {0} {2} {1, 3} Φ) 1 :=
      cupEq_assoc_empty hΦ (A' := {0}) (B' := {2}) (C' := ∅) (by decide) (by decide) (by decide)
        (.inr (.inr rfl)) (by decide) (by decide) (by decide) (by decide)
    have k₄ : CupEq (1 : Fin 4) 3 (halfBraid (R := R) {2} {1, 3} c) 1 := by
      rw [show ({1, 3} : Finset (Fin 4)) = {1} ∪ {3} from by decide]
      exact cupEq_halfBraid_pair (by decide) (by decide) (by decide) _
    have k₅ : CupEq (1 : Fin 4) 3 (assoc {2} {1, 3} {0} Φ) 1 :=
      cupEq_assoc_empty hΦ (A' := {2}) (B' := ∅) (C' := {0}) (by decide) (by decide) (by decide)
        (.inr (.inl rfl)) (by decide) (by decide) (by decide) (by decide)
    rw [h]
    simp only [← mul_assoc]
    rw [d13 _ k₁, mul_one, d02 _ k₂, mul_one, d13 _ k₃, mul_one, d13 _ k₄, mul_one, d13 _ k₅,
      mul_one]
  calc G (z * (assoc ({0, 1} : Finset (Fin 4)) {2} {3} Φ * assoc {2} {0} {1} Φ))
      = G (z * (halfBraid {3} {2} (-c) * assoc {0, 1} {3} {2} Φ * halfBraid {2} {0, 1, 3} c *
          assoc {2} {0, 1} {3} Φ) *
          (halfBraid {2} {0, 1} (-c) * assoc {2} {0} {1} Φ)) := by
        rw [e₁]; simp only [mul_assoc]
    _ = G (z * (halfBraid {3} {2} (-c) * assoc {0, 1} {3} {2} Φ * halfBraid {2} {0, 1, 3} c) *
          (assoc {2} {0, 1} {3} Φ * halfBraid {0} {1} c) * assoc {2} {0} {1} Φ) := by
        rw [e₂]; simp only [mul_assoc]
    _ = G (z * (halfBraid {3} {2} (-c) * (assoc {0, 1} {3} {2} Φ *
          (halfBraid {2} {0, 1, 3} c * halfBraid {0} {1} c))) *
          (assoc {2} {0, 1} {3} Φ * assoc {2} {0} {1} Φ)) := by
        rw [c₁]; simp only [mul_assoc]
    _ = G (z * (halfBraid {3} {2} (-c) * halfBraid {0} {1} c * assoc {0, 1} {3} {2} Φ) *
          (halfBraid {2} {0, 1, 3} c * assoc {3} {1} {0} Φ)) := by
        rw [e₃, c₂, ← mul_assoc (assoc {0, 1} {3} {2} Φ), c₃]; simp only [mul_assoc]
    _ = _ := by
        rw [c₄, ← mul_assoc, e₄]; simp only [mul_assoc]

/-- The regrouping of nested cups is symmetric in its two arcs. -/
theorem map_nestedCups_symm (h13 : ∀ u v, CupEq 1 3 u v → G u = G v)
    (h02 : ∀ u v, CupEq 0 2 u v → G u = G v) (z : gradedCompletion (degree R 4)) :
    G (z * (assoc ({0, 1} : Finset (Fin 4)) {2} {3} Φ * assoc {2} {0} {1} Φ)) =
      G (z * (assoc ({0, 1} : Finset (Fin 4)) {3} {2} Φ * assoc {3} {1} {0} Φ)) := by
  set V := assoc ({0, 1} : Finset (Fin 4)) {2} {3} Φ * assoc {2} {0} {1} Φ
  set V' := assoc ({0, 1} : Finset (Fin 4)) {3} {2} Φ * assoc {3} {1} {0} Φ
  set H := halfBraid (R := R) ({3} : Finset (Fin 4)) {2} (-1) * halfBraid {0} {1} 1 with hH
  set H' := halfBraid (R := R) ({3} : Finset (Fin 4)) {2} 1 * halfBraid {0} {1} (-1) with hH'
  have t₁ : ∀ w, G (w * V) = G (w * (H * V')) := fun w =>
    map_nestedCups_twist hΦ G h13 h02 (c := 1) (.inl rfl) w
  have t₂ : ∀ w, G (w * V) = G (w * (H' * V')) := fun w => by
    simpa using map_nestedCups_twist hΦ G h13 h02 (c := -1) (.inr rfl) w
  have hHH' : H * H' = 1 := by
    have hc := commute_of_disjoint
      (halfBraid_mem_seriesInside (R := R) (S := ({0, 1} : Finset (Fin 4))) (A := {0}) (B := {1})
        (by decide) (by decide) 1)
      (halfBraid_mem_seriesInside (R := R) (S := ({2, 3} : Finset (Fin 4))) (A := {3}) (B := {2})
        (by decide) (by decide) 1) (by decide)
    rw [hH, hH', mul_assoc, ← mul_assoc (halfBraid {0} {1} 1), hc.eq]
    simp only [mul_assoc]
    rw [halfBraid_mul_neg, mul_one, halfBraid_neg_mul]
  have hsq : ∀ w, G (w * (H * (H * V'))) = G (w * V') := fun w => by
    rw [← mul_assoc w, ← t₁, t₂, mul_assoc w, ← mul_assoc H, hHH', one_mul]
  obtain ⟨u, hu⟩ := GradedCompletion.isUnit_of_component_zero_eq_one
    (x := algebraMap ℚ R (1 / 2) • (1 + H)) (by
      simp only [map_smul, map_add, component_one, component_mul, hH,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, component_zero_halfBraid, mul_one,
        if_pos]
      rw [← two_smul R, smul_smul, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
      norm_num)
  have hK : algebraMap ℚ R (1 / 2) • (↑u⁻¹ : gradedCompletion (degree R 4)) * (1 + H) = 1 := by
    rw [smul_mul_assoc, ← mul_smul_comm, ← hu, Units.inv_mul]
  set K := algebraMap ℚ R (1 / 2) • (↑u⁻¹ : gradedCompletion (degree R 4))
  have hsplit : ∀ y, G (z * y) = G (z * K * y) + G (z * K * (H * y)) := fun y => by
    rw [← map_add, ← mul_add, mul_assoc z, ← one_add_mul H y, ← mul_assoc K, hK, one_mul]
  have key : G (z * (H * V')) = G (z * V') := by
    rw [hsplit, hsplit V', hsq, add_comm]
  exact (t₁ z).trans key

/-- Nested caps and nested cups with a crossing between them are a zigzag. -/
theorem map_nested_crossing
    (h12 : ∀ u v, CapEq 1 2 u v → G u = G v) (h13 : ∀ u v, CupEq 1 3 u v → G u = G v)
    (h02 : ∀ u v, CupEq 0 2 u v → G u = G v) :
    G (assoc ({3} : Finset (Fin 4)) {2} {1} Φ * assoc {0} {1} {2, 3} Φ * halfBraid {3} {2} 1 *
        (assoc {0, 1} {2} {3} Φ * assoc {2} {0} {1} Φ)) =
      G (assoc {3} {1} {2} Φ) := by
  rw [map_nestedCups_symm hΦ G h13 h02]
  have c₁ : assoc {0} {1} {2, 3} Φ * halfBraid {3} {2} 1 =
      halfBraid ({3} : Finset (Fin 4)) {2} 1 * assoc {0} {1} {2, 3} Φ :=
    ((commute_assoc_of_mem (halfBraid_mem_seriesInside (S := ({2, 3} : Finset (Fin 4)))
      (by decide) (by decide) 1) (Or.inr (Or.inr subset_rfl)) (by decide) (by decide)
      (by decide)).eq).symm
  have p := assoc_pentagon hΦ (A := ({0} : Finset (Fin 4))) (B := {1}) (C := {3}) (D := {2})
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show ({1} : Finset (Fin 4)) ∪ {3} = {1, 3} from by decide,
    show ({3} : Finset (Fin 4)) ∪ {2} = {2, 3} from by decide,
    show ({0} : Finset (Fin 4)) ∪ {1} = {0, 1} from by decide] at p
  have h := hexagon_sign hΦ (A := ({3} : Finset (Fin 4))) (B := {2}) (C := {1}) (by decide)
    (by decide) (by decide) (c := 1) (.inl rfl)
  have k₁ : CupEq (1 : Fin 4) 3 (assoc {0} {1, 3} {2} Φ) 1 :=
    cupEq_assoc_empty hΦ (A' := {0}) (B' := ∅) (C' := {2}) (by decide) (by decide) (by decide)
      (.inr (.inl rfl)) (by decide) (by decide) (by decide) (by decide)
  have k₂ : CapEq (1 : Fin 4) 2 (halfBraid (R := R) {3} ({2} ∪ {1}) 1) 1 := by
    rw [show ({2} : Finset (Fin 4)) ∪ {1} = {1} ∪ {2} from by decide]
    exact capEq_halfBraid_pair (by decide) (by decide) (by decide) _
  have k₃ : CupEq (1 : Fin 4) 3 (halfBraid (R := R) {3} {1} (-1)) 1 := by
    rw [halfBraid_comm]; exact cupEq_halfBraid_cup _ _ _
  have r : assoc ({3} : Finset (Fin 4)) {2} {1} Φ * halfBraid {3} {2} 1 * assoc {1} {3} {2} Φ =
      halfBraid {3} ({2} ∪ {1}) 1 * (assoc {3} {1} {2} Φ * halfBraid {3} {1} (-1)) := by
    rw [h]
    simp only [mul_assoc]
    rw [← mul_assoc (assoc {2} {1} {3} Φ) (assoc {3} {1} {2} Φ),
      assoc_mul_rev hΦ (by decide) (by decide) (by decide), one_mul, halfBraid_mul_neg, mul_one]
  calc G (assoc ({3} : Finset (Fin 4)) {2} {1} Φ * assoc {0} {1} {2, 3} Φ *
        halfBraid {3} {2} 1 * (assoc {0, 1} {3} {2} Φ * assoc {3} {1} {0} Φ))
      = G (assoc {3} {2} {1} Φ * halfBraid {3} {2} 1 * assoc {1} {3} {2} Φ *
          assoc {0} {1, 3} {2} Φ) := by
        rw [mul_assoc (assoc {3} {2} {1} Φ), c₁]
        simp only [mul_assoc]
        rw [← mul_assoc (assoc {0} {1} {2, 3} Φ), ← p]
        simp only [mul_assoc]
        rw [assoc_mul_rev hΦ (by decide) (by decide) (by decide), mul_one]
    _ = G (halfBraid {3} ({2} ∪ {1}) 1 * (assoc {3} {1} {2} Φ * halfBraid {3} {1} (-1))) := by
        rw [h13 _ _ (k₁.mul_left _), mul_one, r]
    _ = G (assoc {3} {1} {2} Φ) := by
        rw [h12 _ _ (k₂.mul_right _), one_mul, h13 _ _ (k₃.mul_left _), mul_one]

end Cups

end FiniteType.StrandBlocks

end Canon

end
