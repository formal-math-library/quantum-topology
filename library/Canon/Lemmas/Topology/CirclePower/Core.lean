/-
Power maps of the circle: parallel fibres and roots of maps to the circle.
-/
import Canon.Lemmas.Topology.CirclePower.Basic

/-!
# Power maps of the circle and multiples of a class: basic lemmas

Facts in Mathlib's terms about a continuous map `f` from a space `N` to the unit circle and the
power maps `z ↦ z ^ n` of the circle.  They give the two halves of the rule that a fibre of a
map in the class `n φ` is `n` parallel fibres of a map in the class `φ`.

## The circle

* `Circle.card_zpow_preimage`: every point of the circle has exactly `n` roots of order `n`.
-/

open Real Bundle Topology

open scoped ComplexConjugate

namespace Circle

/-- Every point of the circle has exactly `n` roots of order `n`, for `n ≥ 1`. -/
theorem card_zpow_preimage {n : ℕ} (hn : 0 < n) (q : Circle) :
    Nat.card ↥((fun z : Circle => z ^ (n : ℤ)) ⁻¹' {q}) = n := by
  have hfin := finite_zpow_preimage hn q
  obtain ⟨ζ, hinj, hζ⟩ := exists_injective_zpow_eq hn q
  have hinj' : Function.Injective
      (fun k : Fin n => (⟨ζ k, hζ k⟩ : ↥((fun z : Circle => z ^ (n : ℤ)) ⁻¹' {q}))) :=
    fun k l hkl => hinj (congrArg Subtype.val hkl)
  have hinj'' : Function.Injective
      (fun z : ↥((fun z : Circle => z ^ (n : ℤ)) ⁻¹' {q}) =>
        (⟨((z : Circle) : ℂ), by
          have hz : (z : Circle) ^ (n : ℤ) = q := z.2
          rw [zpow_natCast] at hz
          rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn, ← Circle.coe_pow, hz]⟩ :
          ↥(Polynomial.nthRoots n (q : ℂ)).toFinset)) := by
    intro z w hzw
    have h1 : ((z : Circle) : ℂ) = ((w : Circle) : ℂ) := Subtype.mk.inj hzw
    exact Subtype.ext (Circle.ext h1)
  refine le_antisymm ?_ ?_
  · calc Nat.card ↥((fun z : Circle => z ^ (n : ℤ)) ⁻¹' {q})
        ≤ Nat.card ↥(Polynomial.nthRoots n (q : ℂ)).toFinset :=
          Nat.card_le_card_of_injective _ hinj''
      _ = (Polynomial.nthRoots n (q : ℂ)).toFinset.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ Multiset.card (Polynomial.nthRoots n (q : ℂ)) := Multiset.toFinset_card_le _
      _ ≤ n := Polynomial.card_nthRoots n _
  · have h := Nat.card_le_card_of_injective _ hinj'
    rwa [Nat.card_fin] at h

end Circle
