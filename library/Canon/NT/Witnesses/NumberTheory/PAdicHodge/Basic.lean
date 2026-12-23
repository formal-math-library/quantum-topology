import Canon.NumberTheory.PAdicHodge.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Teichmuller

open IsLocalRing

namespace NT.Witnesses.NumberTheory.PAdicHodge.Basic

/-- The residue field `𝔽_9` of `W(𝔽_9)`. -/
abbrev F9 : Type := GaloisField 3 2

/-- The ring map `ℤ_3 ≅ W(𝔽_3) → W(𝔽_9)`. -/
noncomputable def padicToWitt : ℤ_[3] →+* WittVector 3 F9 :=
  (WittVector.map (algebraMap (ZMod 3) F9)).comp (WittVector.fromPadicInt 3)

/-- `W(𝔽_9)` as a `ℤ_3`-algebra. -/
noncomputable instance : Algebra ℤ_[3] (WittVector 3 F9) := padicToWitt.toAlgebra

/-- `ℤ_3 → W(𝔽_9)` is a local homomorphism: nonunits `3b` go to nonunits `3 f(b)`. -/
instance : IsLocalHom (algebraMap ℤ_[3] (WittVector 3 F9)) := by
  refine ⟨fun a ha => ?_⟩
  by_contra h
  have hm : a ∈ maximalIdeal ℤ_[3] := h
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hm
  obtain ⟨b, rfl⟩ := hm
  rw [map_mul, map_natCast] at ha
  exact (WittVector.irreducible 3 (k := F9)).not_isUnit (isUnit_of_mul_isUnit_right ha)

/-- `W(𝔽_9) → 𝔽_9`, `x ↦ x_0`, is surjective (Teichmüller lifts). -/
theorem constantCoeff_surjective :
    Function.Surjective (WittVector.constantCoeff : WittVector 3 F9 →+* F9) :=
  fun x => ⟨WittVector.teichmuller 3 x, WittVector.teichmuller_coeff_zero 3 x⟩

/-- The residue field of `W(𝔽_9)` is `𝔽_9`. -/
noncomputable def residueFieldEquiv : ResidueField (WittVector 3 F9) ≃+* F9 :=
  (Ideal.quotEquivOfEq (eq_maximalIdeal
      (RingHom.ker_isMaximal_of_surjective _ constantCoeff_surjective))).symm.trans
    (RingHom.quotientKerEquivOfSurjective constantCoeff_surjective)

/-- The residue field of `W(𝔽_9)` is finite. -/
instance : Finite (ResidueField (WittVector 3 F9)) :=
  Finite.of_equiv _ residueFieldEquiv.symm.toEquiv

/-- The residue field of `ℤ_3` is finite (it is `𝔽_3`). -/
instance : Finite (ResidueField ℤ_[3]) :=
  Finite.of_equiv _ (PadicInt.residueField (p := 3)).symm.toEquiv

/-- The unramified quadratic extension `ℚ_9/ℚ_3`, on rings of integers `ℤ_3 → W(𝔽_9)`: `3` is a
uniformiser of `W(𝔽_9)` and the residue extension `𝔽_9/𝔽_3` is separable. -/
theorem isUnramifiedExtension_witt_galoisField :
    IsUnramifiedExtension ℤ_[3] (WittVector 3 F9) where
  map_maximalIdeal := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
    exact ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).1
      (WittVector.irreducible 3)).symm
  isSeparable := by
    have : PerfectField (ResidueField ℤ_[3]) := PerfectField.ofFinite
    have : Module.Finite (ResidueField ℤ_[3]) (ResidueField (WittVector 3 F9)) :=
      Module.Finite.of_finite
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- The extension `ℤ_3 → W(𝔽_9)` is proper: the residue fields have `3` and `9` elements. -/
theorem card_residueField_witt_galoisField :
    Nat.card (ResidueField (WittVector 3 F9)) = 9 := by
  rw [Nat.card_congr residueFieldEquiv.toEquiv, GaloisField.card 3 2 (by norm_num)]
  norm_num

end NT.Witnesses.NumberTheory.PAdicHodge.Basic
