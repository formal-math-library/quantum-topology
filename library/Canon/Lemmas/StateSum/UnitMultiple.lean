/-
Laurent polynomials that differ by a factor `± T ^ k`.
-/
import Canon.Lemmas.StateSum.Extreme

/-!
# Laurent polynomials up to a unit

The units of the ring of Laurent polynomials with integer coefficients are the monomials
`± T ^ k`.  The Kauffman bracket of a link diagram is an invariant of the link only up to such a
factor, and this file records the relation "`g` is `± T ^ k` times `f`".

* `StateSum.UnitMultiple f g`: the relation.
* `StateSum.UnitMultiple.refl`, `StateSum.UnitMultiple.symm`, `StateSum.UnitMultiple.trans`: it is
  an equivalence relation.
* `StateSum.UnitMultiple.of_eq`, `StateSum.UnitMultiple.of_eq_neg_T_mul`: equal polynomials, and
  polynomials that differ by a factor `-T ^ k`, are related.
-/

namespace StateSum

open LaurentPolynomial

/-- The Laurent polynomial `g` is the Laurent polynomial `f` times a monomial `T ^ k` or
`-T ^ k`. -/
def UnitMultiple (f g : ℤ[T;T⁻¹]) : Prop :=
  ∃ k : ℤ, g = T k * f ∨ g = -(T k * f)

/-- Every Laurent polynomial is a unit multiple of itself. -/
theorem UnitMultiple.refl (f : ℤ[T;T⁻¹]) : UnitMultiple f f :=
  ⟨0, Or.inl (by rw [T_zero, one_mul])⟩

/-- Equal Laurent polynomials are unit multiples of each other. -/
theorem UnitMultiple.of_eq {f g : ℤ[T;T⁻¹]} (h : g = f) : UnitMultiple f g :=
  h ▸ UnitMultiple.refl f

/-- A Laurent polynomial times `-T ^ k` is a unit multiple of it. -/
theorem UnitMultiple.of_eq_neg_T_mul {f g : ℤ[T;T⁻¹]} (k : ℤ) (h : g = -T k * f) :
    UnitMultiple f g :=
  ⟨k, Or.inr (by rw [h, neg_mul])⟩

/-- The relation of being a unit multiple is symmetric. -/
theorem UnitMultiple.symm {f g : ℤ[T;T⁻¹]} (h : UnitMultiple f g) : UnitMultiple g f := by
  obtain ⟨k, hk | hk⟩ := h
  · refine ⟨-k, Or.inl ?_⟩
    rw [hk, ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]
  · refine ⟨-k, Or.inr ?_⟩
    rw [hk, mul_neg, neg_neg, ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]

/-- The relation of being a unit multiple is transitive. -/
theorem UnitMultiple.trans {f g h : ℤ[T;T⁻¹]} (hfg : UnitMultiple f g) (hgh : UnitMultiple g h) :
    UnitMultiple f h := by
  obtain ⟨k, hk | hk⟩ := hfg <;> obtain ⟨l, hl | hl⟩ := hgh
  · exact ⟨l + k, Or.inl (by rw [hl, hk, ← mul_assoc, ← T_add])⟩
  · exact ⟨l + k, Or.inr (by rw [hl, hk, ← mul_assoc, ← T_add])⟩
  · exact ⟨l + k, Or.inr (by rw [hl, hk, mul_neg, ← mul_assoc, ← T_add])⟩
  · exact ⟨l + k, Or.inl (by rw [hl, hk, mul_neg, neg_neg, ← mul_assoc, ← T_add])⟩

end StateSum
