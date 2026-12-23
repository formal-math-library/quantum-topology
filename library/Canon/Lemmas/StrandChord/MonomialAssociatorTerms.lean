/-
The terms of degree zero and one of the associator elements of two monomials.
-/
import Canon.StrandChord.MonomialAssociator
import Canon.Lemmas.StrandChord.MonomialFamily
import Canon.Lemmas.StrandChord.KohnoDrinfeld

/-!
# The first terms of the associator elements

Every associator element `Φ(u, v)` of two monomials is `1 + (terms of degree at least two)`:
`StrandChord.component_zero_monomialAssociator` and
`StrandChord.component_one_monomialAssociator`.  The proof reads the element off the products of
cabled Knizhnik–Zamolodchikov associators, `StrandChord.monomialAssociator_eq_family`.
-/

namespace StrandChord

open CompletedHorizontalAlgebra

namespace MonomialCoherence

/-- The element `toLeft n w k` has no term of degree one. -/
theorem component_one_toLeft (n : ℕ) (w : FreeMagma Unit) (k : ℕ) :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 1 (toLeft n w k) = 0 := by
  induction w generalizing k with
  | ih1 x => rw [toLeft_of, GradedCompletion.component_one, if_neg (by decide)]
  | ih2 a b iha ihb =>
    have hc0 : GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 0
        (cabling ℂ n k a.length b.length horizontalKZAssociator) = 1 := by
      unfold cabling
      rw [CompletedHorizontalAlgebra.component_pull, component_zero_horizontalKZAssociator,
        map_one]
    have hc1 : GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
        (cabling ℂ n k a.length b.length horizontalKZAssociator) = 0 := by
      unfold cabling
      rw [CompletedHorizontalAlgebra.component_pull, component_one_horizontalKZAssociator,
        map_zero]
    rw [toLeft_mul, KZAssociator.component_one_mul_of_one
        (by rw [GradedCompletion.component_zero_mul, hc0, component_zero_toLeft, mul_one])
        (component_zero_toLeft n b _),
      KZAssociator.component_one_mul_of_one hc0 (component_zero_toLeft n a k), hc1, iha, ihb,
      add_zero, add_zero]

/-- The elements of the family begin with `1`. -/
theorem component_zero_family (n : ℕ) (u v : FreeMagma Unit) :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 0 (family n u v) = 1 := by
  unfold family
  split_ifs
  · rw [GradedCompletion.component_zero_mul, component_zero_toLeft,
      KZAssociator.component_zero_inverse (component_zero_toLeft n v 0), mul_one]
  · exact GradedCompletion.component_zero_one

/-- The elements of the family have no term of degree one. -/
theorem component_one_family (n : ℕ) (u v : FreeMagma Unit) :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 1 (family n u v) = 0 := by
  unfold family
  split_ifs
  · rw [KZAssociator.component_one_mul_of_one (component_zero_toLeft n u 0)
        (KZAssociator.component_zero_inverse (component_zero_toLeft n v 0)),
      component_one_toLeft, KohnoDrinfeld.component_one_inverse (component_zero_toLeft n v 0)
        (component_one_toLeft n v 0), add_zero]
  · rw [GradedCompletion.component_one, if_neg (by decide)]

end MonomialCoherence

/-- The associator elements are the products of cabled Knizhnik–Zamolodchikov associators along
the chains of steps to the left-normed monomial. -/
theorem monomialAssociator_eq_family : monomialAssociator = MonomialCoherence.family := by
  have fam : monomialAssociator.IsFamily monomialAssociator :=
    Classical.choose_spec monomialAssociator.exists_isFamily
  funext n u v
  by_cases h : u.length = n ∧ v.length = n
  · exact MonomialCoherence.eq_family monomialAssociator
      (fun n hn u v hu hv => fam.1 n u v hn hu hv) fam.2.1 fam.2.2.2.1 fam.2.2.2.2.1 h.1 h.2
  · rw [fam.2.2.2.2.2 n u v h, MonomialCoherence.family_of_not h]

/-- Every associator element begins with `1`. -/
theorem component_zero_monomialAssociator (n : ℕ) (u v : FreeMagma Unit) :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 0
      (monomialAssociator n u v) = 1 := by
  rw [monomialAssociator_eq_family]
  exact MonomialCoherence.component_zero_family n u v

/-- No associator element has a term of degree one. -/
theorem component_one_monomialAssociator (n : ℕ) (u v : FreeMagma Unit) :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
      (monomialAssociator n u v) = 0 := by
  rw [monomialAssociator_eq_family]
  exact MonomialCoherence.component_one_family n u v

end StrandChord
