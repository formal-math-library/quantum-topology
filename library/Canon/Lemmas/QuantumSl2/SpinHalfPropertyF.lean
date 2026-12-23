/-
Property F for the Verlinde categories of quantum `sl₂`, decided by the object of spin `1/2`.
-/
import Canon.QuantumSl2.SpinHalf
import Canon.Lemmas.QuantumSl2.TiltingModular
import Canon.Lemmas.QuantumSl2.TiltingPropertyFInto

/-!
# Property F is decided by the object of spin `1/2`

Every object of `C(sl₂, q, ℓ)` is a summand of a sum of tensor powers of the object `V_1` of spin
`1/2`, so the braid group images on all tensor powers are finite exactly when those on the tensor
powers of `V_1` are.
-/

namespace QuantumSl2.VerlindeCat

open CategoryTheory

variable {ℓ : ℕ} {s : ℂˣ}

/-- For `q ^ 2 = s ^ 4` a primitive root of unity of order `ℓ ≥ 2`, finite braid group images on
all tensor powers of the object of spin `1/2` force `ℓ` to be `2`, `3`, `4` or `6`: otherwise the
braid group on three strands, or on four for `ℓ = 10`, has infinite image there. -/
theorem mem_of_finite_range_rep_spinHalf (hℓ : 2 ≤ ℓ) (h4 : IsPrimitiveRoot ((s : ℂ) ^ 4) ℓ)
    (h : ∀ m, (Set.range (BraidRep.rep (spinHalf s) m)).Finite) :
    ℓ ∈ ({2, 3, 4, 6} : Set ℕ) := by
  by_contra hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
  by_cases h10 : ℓ = 10
  · subst h10
    let _ := exactPairing s
    exact BraidRep.not_finite_range_rep_four h4 (cup_comp_cap s) (braiding_fundamental s)
      (id_fundamental_ne_zero s (pow_four_ne_neg_one_of_isPrimitiveRoot (by omega) h4)) (h 4)
  · exact not_finite_range_homRep_fundamental s (by omega) hn.2.2.2 h10 h4
      (BraidRep.finite_range_homRep ℂ _ _ 3 (h 3))

/-- For `q ^ 2 = s ^ 4` a primitive root of unity of order `ℓ ≥ 2`, the braid groups have finite
images on the tensor powers of the object of spin `1/2`, equivalently on those of every object,
equivalently the category has property F, equivalently property F into the simple objects,
exactly for `ℓ ∈ {2, 3, 4, 6}`, and it is weakly integral for exactly these `ℓ`. -/
theorem tfae_propertyF_spinHalf (hℓ : 2 ≤ ℓ) (h4 : IsPrimitiveRoot ((s : ℂ) ^ 4) ℓ) :
    List.TFAE [∀ m, (Set.range (BraidRep.rep (spinHalf s) m)).Finite,
      PropertyF.HasFiniteBraidGroupImages (VerlindeCat s),
      PropertyF.HasPropertyF ℂ (VerlindeCat s),
      PropertyF.HasPropertyFInto ℂ (VerlindeCat s),
      ℓ ∈ ({2, 3, 4, 6} : Set ℕ),
      TensorCat.IsWeaklyIntegral ℂ (VerlindeCat s)] := by
  have h := tfae_propertyFInto hℓ h4
  tfae_have 2 → 1 := fun h2 m => h2 (spinHalf s) m
  tfae_have 1 → 5 := mem_of_finite_range_rep_spinHalf hℓ h4
  tfae_have 2 ↔ 3 := h.out 0 1
  tfae_have 3 ↔ 4 := h.out 1 2
  tfae_have 4 ↔ 5 := h.out 2 3
  tfae_have 5 ↔ 6 := h.out 3 4
  tfae_finish

end QuantumSl2.VerlindeCat
