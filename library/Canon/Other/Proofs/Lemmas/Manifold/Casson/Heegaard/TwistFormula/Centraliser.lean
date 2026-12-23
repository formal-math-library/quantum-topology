import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.HandleConj

/-!
# The rotations of a non-commuting pair into the gauge

A member of `SU(2)` commuting with both members of a pair in gauge is `1` or `-1`, so a pair which
does not commute is carried into the closed gauge by two rotations only.

## Main results

* `Canon.CassonHeegaard.InGauge.eq_one_or_negOne`
* `Canon.CassonHeegaard.finite_setOf_conj_gauge`
-/

noncomputable section

open Matrix Set
open scoped commutatorElement

namespace Canon.CassonHeegaard

variable {a b k l : SUTwoGroup}

/-- Only `1` and `-1` commute with both members of a pair in gauge. -/
theorem InGauge.eq_one_or_negOne (h : InGauge a b) (ha : Commute k a) (hb : Commute k b) :
    k = 1 ∨ k = negOne := by
  obtain ⟨ha2, hb2⟩ := firstRow_of_gauge h.1
  have e1 := congrArg Prod.snd (congrArg firstRow ha.eq)
  have e2 := congrArg Prod.snd (congrArg firstRow hb.eq)
  simp only [firstRow_mul, ha2, mul_zero, zero_mul, zero_add, Complex.star_def] at e1 e2
  rw [hb2] at e2
  have hk2 : (firstRow k).2 = 0 := by
    have him : (starRingEnd ℂ) (firstRow a).1 - (firstRow a).1 ≠ 0 := fun e => by
      have := congrArg Complex.im e
      simp at this
      linarith [h.2.1]
    refine (mul_eq_zero.1 (?_ : ((starRingEnd ℂ) (firstRow a).1 - (firstRow a).1) *
      (firstRow k).2 = 0)).resolve_left him
    linear_combination e1
  rw [hk2, zero_mul, add_zero, mul_zero, zero_add] at e2
  have hk1 : (firstRow k).1.im = 0 := by
    have h' := congrArg Complex.im e2
    simp at h'
    have := h.2.2
    nlinarith
  have hn := normSq_firstRow k
  rw [hk2, map_zero, add_zero, Complex.normSq_apply, hk1, mul_zero, add_zero] at hn
  rcases mul_self_eq_one_iff.1 hn with hr | hr
  · left
    refine firstRow_injective (Prod.ext (Complex.ext ?_ ?_) ?_) <;> simp [hr, hk1, hk2] <;>
      simp [firstRow]
  · right
    refine firstRow_injective (Prod.ext (Complex.ext ?_ ?_) ?_) <;> simp [hr, hk1, hk2] <;>
      simp [firstRow, negOne, ofRow]

/-- Two rotations carrying a pair into the gauge differ by a sign. -/
theorem eq_or_eq_negOne_mul_of_inGauge (hk : InGauge (k * a * k⁻¹) (k * b * k⁻¹))
    (hl : InGauge (l * a * l⁻¹) (l * b * l⁻¹)) : l = k ∨ l = negOne * k := by
  have hmul : k * a * k⁻¹ * (k * b * k⁻¹) = k * (a * b) * k⁻¹ := by group
  have hmul' : l * a * l⁻¹ * (l * b * l⁻¹) = l * (a * b) * l⁻¹ := by group
  obtain ⟨e1, e2⟩ := hl.eq_of_halfTrace hk (by rw [halfTrace_conj, halfTrace_conj])
    (by rw [halfTrace_conj, halfTrace_conj])
    (by rw [hmul, hmul', halfTrace_conj, halfTrace_conj])
  have hc : ∀ x, l * x * l⁻¹ = k * x * k⁻¹ → Commute (l * k⁻¹) (k * x * k⁻¹) := fun x e => by
    calc l * k⁻¹ * (k * x * k⁻¹) = l * x * l⁻¹ * (l * k⁻¹) := by group
      _ = k * x * k⁻¹ * (l * k⁻¹) := by rw [e]
  rcases hk.eq_one_or_negOne (hc a e1) (hc b e2) with h | h
  · exact Or.inl (mul_inv_eq_one.1 h)
  · exact Or.inr (mul_inv_eq_iff_eq_mul.1 h)

/-- A pair which does not commute is carried by finitely many rotations into the closed gauge. -/
theorem finite_setOf_conj_gauge (h : ¬Commute a b) :
    {k : SUTwoGroup | gauge (k * a * k⁻¹) (k * b * k⁻¹) = 1 ∧
      0 ≤ (firstRow (k * a * k⁻¹)).1.im ∧ 0 ≤ (firstRow (k * b * k⁻¹)).2.re}.Finite := by
  obtain ⟨k₀, hk₀⟩ := exists_conj_inGauge h
  refine Set.Finite.subset (Set.toFinite {k₀, negOne * k₀}) fun k ⟨hg, ha, hb⟩ => ?_
  refine eq_or_eq_negOne_mul_of_inGauge hk₀ (inGauge_of_nonneg hg ha hb fun e => h ?_)
  exact (Commute.conj_iff k).1 (commutatorElement_eq_one_iff_commute.1 e)

end Canon.CassonHeegaard

end
