import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.BlockRelations
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Order.Interval.Finset.Fin

/-!
# Braids as series of horizontal chords

A Drinfeld series gives a homomorphism from the braid group to pairs of an invertible series of
horizontal chords and a permutation. The strands are named by their top places. A crossing of the
places `i` and `i + 1` is the half-twist of the two strands, regrouped by associators that hold
all strands before `i` in one block.

## Main definitions

* `Canon.FiniteType.StrandBlocks.crossing`: the series of one crossing.
* `Canon.FiniteType.StrandBlocks.representation`: the homomorphism.
* `Canon.FiniteType.StrandBlocks.braidSeries`: its series part.

## Main results

* `Canon.FiniteType.StrandBlocks.crossing_braid`: the braid relation.
* `Canon.FiniteType.StrandBlocks.braidSeries_mul`: multiplicativity up to relabelling.
* `Canon.FiniteType.StrandBlocks.braidSeries_inclusion`: straight strands added on the right.
-/

noncomputable section

namespace Canon.FiniteType.StrandBlocks

open HorizontalChordAlgebra GradedCompletion

variable {R : Type*} [CommRing R] [Algebra ℚ R] {m : ℕ} {Φ : FreeSeries R (Fin 2)}

omit [Algebra ℚ R] in
/-- The word computation behind the braid relation, from two moves on each side, the slides past
the half-twists and the triangle. -/
theorem braid_word_eq {M : Type*} [Monoid M]
    {p₁ p₂ q₁ q₂ r₁ r₂ P₁ P₂ Q₁ Q₂ R₁ R₂ u v w x y z e₁ e₂ e₃ f₁ f₂ hbc hbd hcd : M}
    (l₁ : p₂ * q₁ = w * e₂ * u) (l₂ : u * q₂ * r₁ = e₃ * v) (l₃ : p₁ * w = P₁ * x * e₁)
    (l₄ : v * r₂ = e₁ * (z * R₂)) (k₁ : P₂ * Q₁ = x * f₁ * y) (k₂ : y * Q₂ * R₁ = f₂ * z)
    (c₁ : Commute hbc w) (c₂ : Commute hbd u) (c₃ : Commute hcd v) (c₄ : Commute hcd x)
    (c₅ : Commute hbd y) (c₆ : Commute hbc z)
    (core : e₁ * hbc * e₂ * hbd * e₃ * hcd * e₁ = hcd * f₁ * hbd * f₂ * hbc) :
    p₁ * hbc * p₂ * (q₁ * hbd * q₂) * (r₁ * hcd * r₂) =
      P₁ * hcd * P₂ * (Q₁ * hbd * Q₂) * (R₁ * hbc * R₂) := by
  calc p₁ * hbc * p₂ * (q₁ * hbd * q₂) * (r₁ * hcd * r₂)
      = p₁ * hbc * (p₂ * q₁) * hbd * q₂ * r₁ * hcd * r₂ := by simp only [mul_assoc]
    _ = p₁ * (hbc * w) * e₂ * (u * hbd) * q₂ * r₁ * hcd * r₂ := by
        rw [l₁]; simp only [mul_assoc]
    _ = p₁ * w * hbc * e₂ * hbd * (u * q₂ * r₁) * hcd * r₂ := by
        rw [c₁.eq, ← c₂.eq]; simp only [mul_assoc]
    _ = p₁ * w * hbc * e₂ * hbd * e₃ * (v * hcd) * r₂ := by rw [l₂]; simp only [mul_assoc]
    _ = p₁ * w * hbc * e₂ * hbd * e₃ * hcd * (v * r₂) := by
        rw [← c₃.eq]; simp only [mul_assoc]
    _ = P₁ * x * (e₁ * hbc * e₂ * hbd * e₃ * hcd * e₁) * (z * R₂) := by
        rw [l₃, l₄]; simp only [mul_assoc]
    _ = P₁ * (x * hcd) * f₁ * hbd * f₂ * (hbc * z) * R₂ := by rw [core]; simp only [mul_assoc]
    _ = P₁ * hcd * x * f₁ * hbd * (f₂ * z) * hbc * R₂ := by
        rw [← c₄.eq, c₆.eq]; simp only [mul_assoc]
    _ = P₁ * hcd * x * f₁ * (hbd * y) * Q₂ * R₁ * hbc * R₂ := by
        rw [← k₂]; simp only [mul_assoc]
    _ = P₁ * hcd * (x * f₁ * y) * hbd * Q₂ * R₁ * hbc * R₂ := by
        rw [c₅.eq]; simp only [mul_assoc]
    _ = _ := by rw [← k₁]; simp only [mul_assoc]

/-- The two expressions for the triangle of half-twists between blocks `b`, `c` and `d`. -/
theorem halfBraid_triangle (hΦ : IsDrinfeldSeries Φ) {b c d : Finset (Fin m)}
    (hbc : Disjoint b c) (hbd : Disjoint b d) (hcd : Disjoint c d) :
    assoc b c d Φ * halfBraid b c 1 * assoc d b c Φ * halfBraid b d 1 * assoc c d b Φ *
          halfBraid c d 1 * assoc b c d Φ =
      halfBraid c d 1 * assoc b d c Φ * halfBraid b d 1 * assoc c b d Φ * halfBraid b c 1 := by
  have h₁ : halfBraid b (c ∪ d) 1 = assoc b c d Φ * halfBraid b c 1 * assoc d b c Φ *
      halfBraid b d 1 * assoc c d b Φ := by
    have h := assoc_hexagon (R := R) hΦ hbd hbc hcd.symm
    rw [Finset.union_comm d c] at h
    calc halfBraid b (c ∪ d) 1
        = assoc b c d Φ * (assoc d c b Φ * halfBraid b (c ∪ d) 1 * assoc b d c Φ) *
            assoc c d b Φ := by
          simp only [← mul_assoc, assoc_mul_rev hΦ hbc hbd hcd, one_mul]
          simp only [mul_assoc, assoc_mul_rev hΦ hbd hbc hcd.symm, mul_one]
      _ = _ := by
          rw [h]
          simp only [mul_assoc]
  have h₂ : Commute (halfBraid c d 1 : gradedCompletion (degree R m)) (halfBraid b (c ∪ d) 1) :=
    commute_halfBraid_of_mem (halfBraid_mem_seriesInside (S := c ∪ d) Finset.subset_union_left
      Finset.subset_union_right 1) (.inr subset_rfl) (Finset.disjoint_union_right.2 ⟨hbc, hbd⟩) 1
  calc _ = halfBraid b (c ∪ d) 1 * halfBraid c d 1 * assoc b c d Φ := by rw [h₁]
    _ = halfBraid c d 1 * halfBraid b (c ∪ d) 1 * assoc b c d Φ := by rw [h₂.eq]
    _ = halfBraid c d 1 * assoc b d c Φ *
          (assoc c d b Φ * halfBraid b (c ∪ d) 1 * assoc b c d Φ) := by
        simp only [← mul_assoc]
        rw [mul_assoc (halfBraid c d 1) (assoc b d c Φ), assoc_mul_rev hΦ hbd hbc hcd.symm, mul_one]
    _ = _ := by
        rw [assoc_hexagon hΦ hbc hbd hcd]
        simp only [← mul_assoc]

/-- The braid relation between the crossings of neighbouring single strands `b`, `c`, `d` that
follow the block `A`. -/
theorem crossing_braid (hΦ : IsDrinfeldSeries Φ) {A b c d : Finset (Fin m)}
    (hAb : Disjoint A b) (hAc : Disjoint A c) (hAd : Disjoint A d)
    (hbc : Disjoint b c) (hbd : Disjoint b d) (hcd : Disjoint c d) :
    assoc c b A Φ * halfBraid b c 1 * assoc A c b Φ *
          (assoc d b (A ∪ c) Φ * halfBraid b d 1 * assoc (A ∪ c) d b Φ) *
        (assoc d c A Φ * halfBraid c d 1 * assoc A d c Φ) =
      assoc d c (A ∪ b) Φ * halfBraid c d 1 * assoc (A ∪ b) d c Φ *
          (assoc d b A Φ * halfBraid b d 1 * assoc A d b Φ) *
        (assoc c b (A ∪ d) Φ * halfBraid b c 1 * assoc (A ∪ d) c b Φ) := by
  set Hbc : gradedCompletion (degree R m) := halfBraid b c 1
  set Hbd : gradedCompletion (degree R m) := halfBraid b d 1
  set Hcd : gradedCompletion (degree R m) := halfBraid c d 1
  have l₁ : assoc A c b Φ * assoc d b (A ∪ c) Φ =
      assoc d (c ∪ b) A Φ * assoc d b c Φ * assoc A c (b ∪ d) Φ := by
    have h := assoc_pentagon hΦ hAc hAb hAd hbc.symm hbd
    calc _ = assoc d (c ∪ b) A Φ * assoc d b c Φ *
          (assoc c b d Φ * assoc A (c ∪ b) d Φ * assoc A c b Φ) * assoc d b (A ∪ c) Φ := by
          simp only [← mul_assoc]
          rw [mul_assoc (assoc d (c ∪ b) A Φ) (assoc d b c Φ),
            assoc_mul_rev hΦ hbd.symm hcd.symm hbc, mul_one,
            assoc_mul_rev hΦ (by simp [hcd.symm, hbd.symm]) hAd.symm
              (by simp [hAc.symm, hAb.symm]), one_mul]
      _ = _ := by
          rw [h]
          simp only [mul_assoc]
          rw [assoc_mul_rev hΦ (by simp [hAb, hbc.symm]) (by simp [hAd, hcd]) hbd, mul_one]
  have l₂ : assoc A c (b ∪ d) Φ * assoc (A ∪ c) d b Φ * assoc d c A Φ =
      assoc c d b Φ * assoc A (c ∪ d) b Φ := by
    rw [Finset.union_comm b d, ← assoc_pentagon hΦ hAc hAd hAb hcd hbd.symm]
    simp only [mul_assoc]
    rw [assoc_mul_rev hΦ hAc hAd hcd, mul_one]
  have l₃ : assoc c b A Φ * assoc d (c ∪ b) A Φ =
      assoc d c (A ∪ b) Φ * assoc (c ∪ d) b A Φ * assoc b c d Φ := by
    rw [Finset.union_comm A b, Finset.union_comm c d,
      ← assoc_pentagon hΦ hcd.symm hbd.symm hAd.symm hbc.symm hAb.symm]
    simp only [mul_assoc]
    rw [assoc_mul_rev hΦ hcd.symm hbd.symm hbc.symm, mul_one]
  have l₄ : assoc A (c ∪ d) b Φ * assoc A d c Φ =
      assoc b c d Φ * (assoc A d (b ∪ c) Φ * assoc (A ∪ d) c b Φ) := by
    rw [Finset.union_comm b c, ← assoc_pentagon hΦ hAd hAc hAb hcd.symm hbc.symm,
      Finset.union_comm d c]
    simp only [← mul_assoc]
    rw [assoc_mul_rev hΦ hbc hbd hcd, one_mul]
  have r₁ : assoc (A ∪ b) d c Φ * assoc d b A Φ =
      assoc (c ∪ d) b A Φ * assoc b d c Φ * assoc A (b ∪ d) c Φ := by
    have h := assoc_pentagon hΦ hAb hAd hAc hbd hcd.symm
    calc _ = assoc (c ∪ d) b A Φ *
          (assoc A b (d ∪ c) Φ * assoc (A ∪ b) d c Φ) * assoc d b A Φ := by
          simp only [← mul_assoc]
          rw [Finset.union_comm d c, assoc_mul_rev hΦ (by simp [hbc.symm, hbd.symm])
            (by simp [hAc.symm, hAd.symm]) hAb.symm, one_mul]
      _ = _ := by
          rw [← h]
          simp only [mul_assoc]
          rw [assoc_mul_rev hΦ hAb hAd hbd, mul_one]
  have r₂ : assoc A (b ∪ d) c Φ * assoc A d b Φ * assoc c b (A ∪ d) Φ =
      assoc c b d Φ * assoc A d (b ∪ c) Φ := by
    have h := assoc_pentagon hΦ hAd hAb hAc hbd.symm hbc
    calc _ = assoc c b d Φ * (assoc d b c Φ * assoc A (d ∪ b) c Φ * assoc A d b Φ) *
          assoc c b (A ∪ d) Φ := by
          simp only [← mul_assoc]
          rw [assoc_mul_rev hΦ hbc.symm hcd hbd, one_mul, Finset.union_comm b d]
      _ = _ := by
          rw [h]
          simp only [mul_assoc]
          rw [assoc_mul_rev hΦ (by simp [hAb, hbd.symm]) (by simp [hAc, hcd.symm]) hbc, mul_one]
  have mbc : Hbc ∈ seriesInside (R := R) (b ∪ c) :=
    halfBraid_mem_seriesInside Finset.subset_union_left Finset.subset_union_right 1
  have mbd : Hbd ∈ seriesInside (R := R) (b ∪ d) :=
    halfBraid_mem_seriesInside Finset.subset_union_left Finset.subset_union_right 1
  have mcd : Hcd ∈ seriesInside (R := R) (c ∪ d) :=
    halfBraid_mem_seriesInside Finset.subset_union_left Finset.subset_union_right 1
  have c₁ : Commute Hbc (assoc d (c ∪ b) A Φ) :=
    commute_assoc_of_mem mbc (.inr (.inl (by rw [Finset.union_comm])))
      (by simp [hcd.symm, hbd.symm]) hAd.symm (by simp [hAc.symm, hAb.symm])
  have c₂ : Commute Hbd (assoc A c (b ∪ d) Φ) :=
    commute_assoc_of_mem mbd (.inr (.inr subset_rfl)) hAc (by simp [hAb, hAd])
      (by simp [hbc.symm, hcd])
  have c₃ : Commute Hcd (assoc A (c ∪ d) b Φ) :=
    commute_assoc_of_mem mcd (.inr (.inl subset_rfl)) (by simp [hAc, hAd]) hAb
      (by simp [hbc.symm, hbd.symm])
  have c₄ : Commute Hcd (assoc (c ∪ d) b A Φ) :=
    commute_assoc_of_mem mcd (.inl subset_rfl) (by simp [hbc.symm, hbd.symm])
      (by simp [hAc.symm, hAd.symm]) hAb.symm
  have c₅ : Commute Hbd (assoc A (b ∪ d) c Φ) :=
    commute_assoc_of_mem mbd (.inr (.inl subset_rfl)) (by simp [hAb, hAd]) hAc
      (by simp [hbc, hcd.symm])
  have c₆ : Commute Hbc (assoc A d (b ∪ c) Φ) :=
    commute_assoc_of_mem mbc (.inr (.inr subset_rfl)) hAd (by simp [hAb, hAc])
      (by simp [hbd.symm, hcd.symm])
  exact braid_word_eq l₁ l₂ l₃ l₄ r₁ r₂ c₁ c₂ c₃ c₄ c₅ c₆ (halfBraid_triangle hΦ hbc hbd hcd)

open Canon.BraidGroup (left right σ toPerm)

section Relabel

omit [Algebra ℚ R]

/-- The permutations of the strands act on the invertible series by relabelling. -/
def relabelUnits : Equiv.Perm (Fin m) →* MulAut (gradedCompletion (degree R m))ˣ where
  toFun s :=
    { Units.map (relabel (R := R) s).toMonoidHom with
      invFun := Units.map (relabel (R := R) s⁻¹).toMonoidHom
      left_inv := fun x => Units.ext (show relabel s⁻¹ (relabel s x.1) = x.1 by
        rw [relabel_relabel, inv_mul_cancel, relabel_one])
      right_inv := fun x => Units.ext (show relabel s (relabel s⁻¹ x.1) = x.1 by
        rw [relabel_relabel, mul_inv_cancel, relabel_one]) }
  map_one' := MulEquiv.ext fun x => Units.ext (show relabel 1 x.1 = x.1 by
    rw [relabel_one])
  map_mul' s t := MulEquiv.ext fun x => Units.ext (show relabel (s * t) x.1 = relabel s
      (relabel t x.1) by
    rw [relabel_relabel])

/-- Relabelling an invertible series relabels the series. -/
@[simp]
theorem coe_relabelUnits (s : Equiv.Perm (Fin m)) (x : (gradedCompletion (degree R m))ˣ) :
    ((relabelUnits s x : (gradedCompletion (degree R m))ˣ) : gradedCompletion (degree R m)) =
      relabel s (x : gradedCompletion (degree R m)) :=
  rfl

end Relabel

variable (Φ) in
/-- The series of the crossing of the strands at the places `i` and `i + 1`, named by their top
places: the strands before them form one block, and `c = ±1` is the sign of the crossing. -/
def crossing (i : Fin (m - 1)) (c : ℤ) : gradedCompletion (degree R m) :=
  assoc {right i} {left i} (Finset.Iio (left i)) Φ * halfBraid {left i} {right i} c *
    assoc (Finset.Iio (left i)) {right i} {left i} Φ

omit [Algebra ℚ R] in
/-- The strands of a crossing and the block before them are disjoint. -/
theorem disjoint_crossing (i : Fin (m - 1)) :
    Disjoint ({left i} : Finset (Fin m)) {right i} ∧
      Disjoint (Finset.Iio (left i)) ({left i} : Finset (Fin m)) ∧
        Disjoint (Finset.Iio (left i)) ({right i} : Finset (Fin m)) := by
  simp [Fin.ext_iff, left, right, Fin.lt_def]

omit [Algebra ℚ R] in
/-- A transposition fixes the set of places before any place up to its own. -/
theorem image_Iio_swap {i : Fin (m - 1)} {a : Fin m} (ha : a ≤ left i) :
    (Finset.Iio a).map (Equiv.swap (left i) (right i)).toEmbedding = Finset.Iio a := by
  ext b
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_Iio]
  have h : ∀ b : Fin m, b < a → Equiv.swap (left i) (right i) b = b := fun b hb =>
    Equiv.swap_apply_of_ne_of_ne (by omega) fun e => by
      subst e
      simp only [Fin.lt_def, Fin.le_def, left, right] at *
      omega
  exact ⟨fun ⟨b', hb', e⟩ => e ▸ (h b' hb').symm ▸ hb', fun hb => ⟨b, hb, h b hb⟩⟩

/-- A crossing with its two strands renamed. -/
theorem relabel_swap_crossing (i : Fin (m - 1)) (c : ℤ) :
    relabel (Equiv.swap (left i) (right i)) (crossing Φ i c) =
      assoc {left i} {right i} (Finset.Iio (left i)) Φ * halfBraid {left i} {right i} c *
        assoc (Finset.Iio (left i)) {left i} {right i} Φ := by
  simp only [crossing, map_mul, relabel_assoc, relabel_halfBraid, Finset.map_singleton,
      Equiv.coe_toEmbedding,
    Equiv.swap_apply_left, Equiv.swap_apply_right, image_Iio_swap le_rfl]
  rw [halfBraid_comm]

/-- A crossing times the renamed opposite crossing is one. -/
theorem crossing_mul_relabel (hΦ : IsDrinfeldSeries Φ) (i : Fin (m - 1)) (c : ℤ) :
    crossing Φ i c * relabel (Equiv.swap (left i) (right i)) (crossing Φ i (-c)) = 1 := by
  obtain ⟨hbc, hAb, hAc⟩ := disjoint_crossing i
  rw [relabel_swap_crossing, crossing]
  simp only [← mul_assoc]
  rw [mul_assoc _ (assoc (Finset.Iio (left i)) {right i} {left i} Φ),
    assoc_mul_rev hΦ hAc hAb hbc.symm, mul_one, mul_assoc _ (halfBraid _ _ c), halfBraid_mul_neg,
    mul_one, assoc_mul_rev hΦ hbc.symm hAc.symm hAb.symm]

/-- The renamed opposite crossing times a crossing is one. -/
theorem relabel_crossing_mul (hΦ : IsDrinfeldSeries Φ) (i : Fin (m - 1)) (c : ℤ) :
    relabel (Equiv.swap (left i) (right i)) (crossing Φ i (-c)) * crossing Φ i c = 1 := by
  obtain ⟨hbc, hAb, hAc⟩ := disjoint_crossing i
  rw [relabel_swap_crossing, crossing]
  simp only [← mul_assoc]
  rw [mul_assoc _ (assoc (Finset.Iio (left i)) {left i} {right i} Φ),
    assoc_mul_rev hΦ hAb hAc hbc, mul_one, mul_assoc _ (halfBraid _ _ (-c))]
  have h : (halfBraid {left i} {right i} (-c) : gradedCompletion (degree R m)) *
      halfBraid {left i} {right i} c = 1 := by
    simpa using halfBraid_mul_neg (R := R) {left i} {right i} (-c)
  rw [h, mul_one, assoc_mul_rev hΦ hbc hAb.symm hAc.symm]

/-- Crossings of far apart places commute. -/
theorem crossing_comm {i j : Fin (m - 1)} (h : (i : ℕ) + 2 ≤ j)
    (c d : ℤ) : Commute (crossing Φ i c) (crossing Φ j d) := by
  obtain ⟨hbc, hAb, hAc⟩ := disjoint_crossing j
  have hi : crossing Φ i c ∈ seriesInside (R := R) (Finset.Iio (left j)) := by
    refine mul_mem (mul_mem (assoc_mem_seriesInside ?_ ?_ ?_)
      (halfBraid_mem_seriesInside ?_ ?_ c)) (assoc_mem_seriesInside ?_ ?_ ?_) <;>
    · intro a ha
      simp only [Finset.mem_singleton, Finset.mem_Iio, Fin.ext_iff, Fin.lt_def, left, right] at *
      omega
  refine ((commute_assoc_of_mem hi (.inr (.inr subset_rfl)) hbc.symm hAc.symm hAb.symm).mul_right
    (commute_of_disjoint hi (halfBraid_mem_seriesInside (S := {left j} ∪ {right j})
      Finset.subset_union_left Finset.subset_union_right d)
      (Finset.disjoint_union_right.2 ⟨hAb, hAc⟩))).mul_right ?_
  exact commute_assoc_of_mem hi (.inl subset_rfl) hAc hAb hbc.symm

omit [Algebra ℚ R] in
/-- A transposition below a place fixes the set of places before it. -/
theorem image_swap_of_disjoint {i : Fin (m - 1)} {j : Fin (m - 1)} (h : (i : ℕ) + 2 ≤ j) :
    (Finset.Iio (left j)).map (Equiv.swap (left i) (right i)).toEmbedding = Finset.Iio (left j) :=
        by
  have hlt : ∀ b : Fin m, b < left j → Equiv.swap (left i) (right i) b < left j := fun b hb => by
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def, left, right] at * <;> omega
  ext b
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_Iio]
  exact ⟨fun ⟨b', hb', e⟩ => e ▸ hlt b' hb', fun hb => ⟨_, hlt b hb, Equiv.swap_apply_self ..⟩⟩

/-- Far apart crossings are unchanged by each other's transposition. -/
theorem relabel_crossing_of_far {i j : Fin (m - 1)} (h : (i : ℕ) + 2 ≤ j) (c : ℤ) :
    relabel (Equiv.swap (left i) (right i)) (crossing Φ j c) = crossing Φ j c ∧
      relabel (Equiv.swap (left j) (right j)) (crossing Φ i c) = crossing Φ i c := by
  have hfix : ∀ {k : Fin (m - 1)} {a : Fin m}, a ≠ left k → a ≠ right k →
      Equiv.swap (left k) (right k) a = a := fun h₁ h₂ => Equiv.swap_apply_of_ne_of_ne h₁ h₂
  constructor
  · simp only [crossing, map_mul, relabel_assoc, relabel_halfBraid, Finset.map_singleton,
        Equiv.coe_toEmbedding,
      image_swap_of_disjoint h]
    rw [hfix, hfix] <;> simp [Fin.ext_iff, left, right] <;> omega
  · simp only [crossing, map_mul, relabel_assoc, relabel_halfBraid, Finset.map_singleton,
        Equiv.coe_toEmbedding]
    rw [image_Iio_swap (by simp only [Fin.le_def, left]; omega), hfix, hfix] <;>
      simp [Fin.ext_iff, left, right] <;> omega

/-- Relabelling series by permutations, and the permutation, as a group. -/
abbrev PermutedSeries (R : Type*) [CommRing R] (m : ℕ) : Type _ :=
  SemidirectProduct (gradedCompletion (degree R m))ˣ (Equiv.Perm (Fin m)) relabelUnits

/-- The value of a generator: the series of a positive crossing with its transposition. -/
def generatorValue (hΦ : IsDrinfeldSeries Φ) (i : Fin (m - 1)) : PermutedSeries R m :=
  ⟨⟨crossing Φ i 1, relabel (Equiv.swap (left i) (right i)) (crossing Φ i (-1)),
    crossing_mul_relabel hΦ i 1, relabel_crossing_mul hΦ i 1⟩, Equiv.swap (left i) (right i)⟩

/-- The values of the generators satisfy the braid relation. -/
theorem generatorValue_braid (hΦ : IsDrinfeldSeries Φ) {i j : Fin (m - 1)} (h : (i : ℕ) + 1 = j) :
    generatorValue hΦ i * generatorValue hΦ j * generatorValue hΦ i =
      generatorValue hΦ j * generatorValue hΦ i * generatorValue hΦ j := by
  have hbc : right i = left j := Fin.ext h
  have ne₁ : left i ≠ right i := by simp [Fin.ext_iff, left, right]
  have ne₂ : left i ≠ right j := by simp [Fin.ext_iff, left, right]; omega
  have ne₃ : right i ≠ right j := by simp [Fin.ext_iff, right]; omega
  refine SemidirectProduct.ext (Units.ext ?_) ?_
  · simp only [generatorValue, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      Units.val_mul, coe_relabelUnits, MulAut.mul_apply, crossing, map_mul,
      relabel_assoc, relabel_halfBraid, Finset.map_singleton, Equiv.coe_toEmbedding, ← hbc]
    have hA : Finset.Iio (right i) = Finset.Iio (left i) ∪ {left i} := by
      ext a
      simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton, Fin.ext_iff, Fin.lt_def]
      show (a : ℕ) < i + 1 ↔ (a : ℕ) < i ∨ (a : ℕ) = i
      omega
    have e : Equiv.swap (left i) (right i) (right j) = right j :=
      Equiv.swap_apply_of_ne_of_ne ne₂.symm ne₃.symm
    have e' : Equiv.swap (right i) (right j) (left i) = left i :=
      Equiv.swap_apply_of_ne_of_ne ne₁ ne₂
    have i₁ : (Finset.Iio (left i)).map (Equiv.swap (left i) (right i)).toEmbedding = Finset.Iio
        (left i) :=
      image_Iio_swap le_rfl
    have i₂ : (Finset.Iio (left i)).map (Equiv.swap (right i) (right j)).toEmbedding =
        Finset.Iio (left i) := by
      rw [hbc]; exact image_Iio_swap (by simp only [Fin.le_def, left]; omega)
    simp only [hA, Finset.map_union, Finset.map_singleton, Equiv.coe_toEmbedding, i₁, i₂, e, e',
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact crossing_braid hΦ (by simp) (by simp [Fin.lt_def, left, right])
      (by simp [Fin.lt_def, left, right]; omega) (by simpa using ne₁) (by simpa using ne₂)
      (by simpa using ne₃)
  · simpa [generatorValue] using congrArg toPerm (BraidGroup.σ_braid (n := m) h)

/-- The values of far apart generators commute. -/
theorem generatorValue_comm (hΦ : IsDrinfeldSeries Φ) {i j : Fin (m - 1)} (h : (i : ℕ) + 2 ≤ j) :
    generatorValue hΦ i * generatorValue hΦ j = generatorValue hΦ j * generatorValue hΦ i := by
  refine SemidirectProduct.ext (Units.ext ?_) ?_
  · simp only [generatorValue, SemidirectProduct.mul_left, Units.val_mul, coe_relabelUnits,
      relabel_crossing_of_far h 1]
    exact (crossing_comm h 1 1).eq
  · simpa [generatorValue] using congrArg toPerm (BraidGroup.σ_comm (n := m) h)

/-- The representation of the braid group by series of horizontal chords and permutations, made
from a Drinfeld series. -/
def representation (hΦ : IsDrinfeldSeries Φ) : BraidGroup m →* PermutedSeries R m :=
  BraidGroup.lift (generatorValue hΦ) (fun _ _ h => generatorValue_comm hΦ h)
    fun _ _ h => generatorValue_braid hΦ h

/-- The series of a braid, on strands named by their top places. -/
def braidSeries (hΦ : IsDrinfeldSeries Φ) (β : BraidGroup m) : gradedCompletion (degree R m) :=
  ((representation hΦ β).left : gradedCompletion (degree R m))

variable (hΦ : IsDrinfeldSeries Φ)

/-- The permutation part of the representation is the permutation of the braid. -/
theorem representation_right (β : BraidGroup m) : (representation hΦ β).right = toPerm β := by
  refine DFunLike.congr_fun (BraidGroup.hom_ext (φ := SemidirectProduct.rightHom.comp
    (representation hΦ)) fun i => ?_) β
  simp [representation, generatorValue]

/-- The trivial braid has series one. -/
theorem braidSeries_one : braidSeries hΦ (1 : BraidGroup m) = 1 := by
  simp [braidSeries]

/-- The series of a product is a product, the lower factor renamed by the upper permutation. -/
theorem braidSeries_mul (β γ : BraidGroup m) :
    braidSeries hΦ (β * γ) = braidSeries hΦ β * relabel (toPerm β) (braidSeries hΦ γ) := by
  simp [braidSeries, SemidirectProduct.mul_left, representation_right]

/-- The series of a generator is that of a positive crossing. -/
theorem braidSeries_σ (i : Fin (m - 1)) : braidSeries hΦ (σ i) = crossing Φ i 1 := by
  simp [braidSeries, representation, generatorValue]

/-- The series of the inverse of a generator is that of a negative crossing. -/
theorem braidSeries_inv_σ (i : Fin (m - 1)) : braidSeries hΦ (σ i)⁻¹ = crossing Φ i (-1) := by
  simp only [braidSeries, map_inv, SemidirectProduct.inv_left, representation, BraidGroup.lift_σ,
    generatorValue, coe_relabelUnits, Units.inv_mk, Equiv.swap_inv]
  rw [relabel_relabel, Equiv.swap_mul_self, relabel_one]

/-- A crossing has constant term one. -/
theorem component_zero_crossing (hΦ : IsDrinfeldSeries Φ) (i : Fin (m - 1)) (c : ℤ) :
    component 0 (crossing Φ i c) = 1 := by
  simp [crossing, component_mul, component_zero_assoc hΦ, component_zero_halfBraid]

/-- The linear term of a crossing is half its signed chord. -/
theorem component_one_crossing (hΦ : IsDrinfeldSeries Φ) (i : Fin (m - 1)) (c : ℤ) :
    component 1 (crossing Φ i c) =
      ((c : R) * algebraMap ℚ R (1 / 2)) • chord (left i) (right i) := by
  simp [crossing, component_mul, Finset.Nat.sum_antidiagonal_succ, component_zero_assoc hΦ,
    component_one_assoc hΦ, component_zero_halfBraid, component_one_halfBraid, pairChord,
    chordSeries]

/-- The linear terms at a generator and at its inverse differ by the chord of the crossing. -/
theorem component_one_braidSeries_sub (i : Fin (m - 1)) :
    component 1 (braidSeries hΦ (σ i)) - component 1 (braidSeries hΦ (σ i)⁻¹) =
      chord (left i) (right i) := by
  rw [braidSeries_σ, braidSeries_inv_σ, component_one_crossing hΦ, component_one_crossing hΦ,
    sub_eq_iff_eq_add]
  conv_rhs => arg 1; rw [← one_smul R (chord (left i) (right i))]
  rw [← add_smul]
  congr 1
  have h : algebraMap ℚ R (1 / 2) + algebraMap ℚ R (1 / 2) = 1 := by
    rw [← map_add]; norm_num
  push_cast
  linear_combination h

/-- The series of a braid has constant term one. -/
theorem component_zero_braidSeries (β : BraidGroup m) : component 0 (braidSeries hΦ β) = 1 := by
  have h0 : ∀ (s : Equiv.Perm (Fin m)) (x : gradedCompletion (degree R m)),
      component 0 x = 1 → component 0 (relabel s x) = 1 := fun s x hx => by
    simp [relabel, strandMapSeries, component_map, hx]
  induction β using BraidGroup.induction_on with
  | one => simp [braidSeries_one, component_one]
  | σ_mul i β ih =>
    simp [braidSeries_mul, braidSeries_σ, component_mul, component_zero_crossing hΦ, h0 _ _ ih]
  | inv_σ_mul i β ih =>
    simp [braidSeries_mul, braidSeries_inv_σ, component_mul, component_zero_crossing hΦ, h0 _ _ ih]

/-- The strands of a braid on `k` strands among `m` strands, the others bare. -/
def firstStrands (k : ℕ) (a : Fin m) : Option (Fin k) :=
  if ha : (a : ℕ) < k then some ⟨a, ha⟩ else none

omit [Algebra ℚ R] in
/-- A single strand stays one strand. -/
theorem preimage_firstStrands_singleton {k : ℕ} (h : k ≤ m) (a : Fin k) :
    preimage (firstStrands (m := m) k) {a} = {Fin.castLE h a} := by
  ext c
  simp only [mem_preimage, firstStrands, Finset.mem_singleton, exists_eq_left]
  split_ifs with hc <;> simp [Fin.ext_iff]
  omega

omit [Algebra ℚ R] in
/-- A block of first strands stays that block. -/
theorem preimage_firstStrands_Iio {k : ℕ} (h : k ≤ m) (a : Fin k) :
    preimage (firstStrands (m := m) k) (Finset.Iio a) = Finset.Iio (Fin.castLE h a) := by
  ext c
  simp only [mem_preimage, firstStrands, Finset.mem_Iio]
  split_ifs with hc
  · exact ⟨fun ⟨b, hb, e⟩ => by cases e; exact hb, fun hb => ⟨_, hb, rfl⟩⟩
  · simp only [and_false, exists_false, false_iff, Fin.lt_def, Fin.val_castLE]
    omega

/-- A crossing keeps its series when straight strands are added on the right. -/
theorem strandMapSeries_crossing {k : ℕ} (h : k ≤ m) (i : Fin (k - 1)) (c : ℤ) :
    strandMapSeries (firstStrands k) (crossing Φ i c) =
      crossing Φ (⟨i, by omega⟩ : Fin (m - 1)) c := by
  have hd := (disjoint_crossing i).1
  simp only [crossing, map_mul, strandMapSeries_assoc, strandMapSeries_halfBraid _ hd,
    preimage_firstStrands_singleton h, preimage_firstStrands_Iio h]
  rfl

omit [Algebra ℚ R] in
/-- Adding straight strands on the right respects the renaming of a crossing. -/
theorem strandMapSeries_relabel_swap {k : ℕ} (h : k ≤ m) (i : Fin (k - 1))
    (x : gradedCompletion (degree R k)) :
    strandMapSeries (firstStrands k) (relabel (Equiv.swap (left i) (right i)) x) =
      relabel (Equiv.swap (left (⟨i, by omega⟩ : Fin (m - 1))) (right ⟨i, by omega⟩))
        (strandMapSeries (firstStrands k) x) := by
  simp only [relabel, strandMapSeries_strandMapSeries, Equiv.symm_swap]
  congr 2
  funext c
  simp only [firstStrands, Option.bind_some, Equiv.swap_apply_def, left, right, Fin.ext_iff]
  split_ifs <;> simp_all <;> omega

/-- Straight strands added on the right are bare in the series. -/
theorem braidSeries_inclusion {k : ℕ} (h : k ≤ m) (β : BraidGroup k) :
    braidSeries hΦ (BraidGroup.inclusion h β) =
      strandMapSeries (firstStrands k) (braidSeries hΦ β) := by
  induction β using BraidGroup.induction_on with
  | one => rw [map_one, braidSeries_one, braidSeries_one, map_one]
  | σ_mul i β ih =>
    simp only [map_mul, BraidGroup.inclusion_σ, braidSeries_mul, braidSeries_σ, ih,
      BraidGroup.toPerm_σ, strandMapSeries_crossing h, strandMapSeries_relabel_swap h]
  | inv_σ_mul i β ih =>
    simp only [map_mul, map_inv, BraidGroup.inclusion_σ, braidSeries_mul, braidSeries_inv_σ, ih,
      BraidGroup.toPerm_σ, Equiv.swap_inv, strandMapSeries_crossing h,
      strandMapSeries_relabel_swap h]

end Canon.FiniteType.StrandBlocks

end
