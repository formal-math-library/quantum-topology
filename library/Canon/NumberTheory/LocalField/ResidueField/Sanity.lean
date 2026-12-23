import Canon.NumberTheory.LocalField.ResidueField
import Canon.NumberTheory.Padics.LocalField
import Mathlib.Algebra.CharP.Algebra
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Tests for the residue field of a local field

The residue field is the quotient `R / ℘`, a finite field onto which the ring of integers
reduces with kernel the elements of valuation less than `1`. For `k = ℚ_[p]` the ring of
integers is `ℤ_[p]` and the residue field is `ℤ/pℤ`: it has `p` elements and characteristic `p`,
so the residue fields of `ℚ_[2]` and `ℚ_[3]` are not isomorphic.
-/

namespace IsNonarchimedeanLocalField.ResidueFieldSanity

open ValuativeRel

section General

variable (k : Type*) [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- The residue field is the quotient `R / ℘` of the ring of integers by its maximal ideal. -/
theorem residueField_eq_quotient : ResidueField k = (𝒪[k] ⧸ 𝓂[k]) :=
  rfl

/-- The residue field of a local field is finite. -/
theorem finite_residueField : Finite (ResidueField k) :=
  inferInstanceAs (Finite 𝓀[k])

/-- The residue field of a local field is a field. -/
theorem isField_residueField : IsField (ResidueField k) :=
  Field.toIsField _

/-- Every element of the residue field is the class of an integer of `k`. -/
theorem residue_surjective :
    Function.Surjective (IsLocalRing.residue 𝒪[k] : 𝒪[k] → ResidueField k) :=
  IsLocalRing.residue_surjective

/-- An integer of `k` has class zero in the residue field exactly when its valuation is less
than `1`, that is, when it lies in `℘`. -/
theorem residue_eq_zero_iff (x : 𝒪[k]) :
    (IsLocalRing.residue 𝒪[k] x : ResidueField k) = 0 ↔ valuation k (x : k) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact Valuation.Integer.not_isUnit_iff_valuation_lt_one

/-- The integers of valuation `1` are the ones with nonzero class in the residue field. -/
theorem residue_ne_zero_iff (x : 𝒪[k]) :
    (IsLocalRing.residue 𝒪[k] x : ResidueField k) ≠ 0 ↔ valuation k (x : k) = 1 := by
  rw [Ne, residue_eq_zero_iff, not_lt]
  exact ⟨fun h => le_antisymm x.2 h, fun h => h.ge⟩

end General

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- The ring of integers of `ℚ_[p]` is `ℤ_[p]`, the `p`-adic numbers of norm at most `1`. -/
theorem integer_padic : 𝒪[ℚ_[p]] = PadicInt.subring p :=
  Subring.ext fun x => by
    rw [Valuation.mem_integer_iff, Padic.valuation_le_one_iff]
    rfl

/-- The residue field of `ℚ_[p]` is `ℤ/pℤ`. -/
theorem nonempty_ringEquiv_zmod : Nonempty (ResidueField ℚ_[p] ≃+* ZMod p) := by
  have e : 𝒪[ℚ_[p]] ≃+* ℤ_[p] := RingEquiv.subringCongr (integer_padic p)
  exact ⟨(IsLocalRing.ResidueField.mapEquiv e).trans PadicInt.residueField⟩

/-- The residue field of `ℚ_[p]` has `p` elements. -/
theorem card_residueField_padic : Nat.card (ResidueField ℚ_[p]) = p := by
  obtain ⟨e⟩ := nonempty_ringEquiv_zmod p
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

/-- In the residue field of `ℚ_[p]` the number `p` is zero. -/
theorem natCast_self_eq_zero : (p : ResidueField ℚ_[p]) = 0 := by
  obtain ⟨e⟩ := nonempty_ringEquiv_zmod p
  exact e.injective (by rw [map_natCast, map_zero, ZMod.natCast_self])

/-- The residue field of `ℚ_[p]` has characteristic `p`, while `ℚ_[p]` has characteristic `0`. -/
theorem charP_residueField_padic : CharP (ResidueField ℚ_[p]) p := by
  obtain ⟨e⟩ := nonempty_ringEquiv_zmod p
  exact charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective p

/-- Reduction to the residue field is not injective on the integers of `ℚ_[p]`: the residue
field is a proper quotient of the ring of integers. -/
theorem not_injective_residue_padic :
    ¬ Function.Injective (IsLocalRing.residue 𝒪[ℚ_[p]] : 𝒪[ℚ_[p]] → ResidueField ℚ_[p]) := by
  intro h
  have h0 : ((p : ℕ) : 𝒪[ℚ_[p]]) = 0 :=
    h (by rw [map_natCast, map_zero]; exact natCast_self_eq_zero p)
  have h1 : ((p : ℕ) : ℚ_[p]) = 0 := by
    have := congrArg (Subtype.val) h0
    simpa using this
  exact (Fact.out : p.Prime).ne_zero (Nat.cast_eq_zero.1 h1)

end Padic

/-- The residue fields of `ℚ_[2]` and `ℚ_[3]` are not isomorphic: they have `2` and `3`
elements. -/
theorem not_nonempty_ringEquiv_two_three :
    ¬ Nonempty (ResidueField ℚ_[2] ≃+* ResidueField ℚ_[3]) := by
  rintro ⟨e⟩
  have h := Nat.card_congr e.toEquiv
  rw [card_residueField_padic 2, card_residueField_padic 3] at h
  exact absurd h (by norm_num)

end IsNonarchimedeanLocalField.ResidueFieldSanity
