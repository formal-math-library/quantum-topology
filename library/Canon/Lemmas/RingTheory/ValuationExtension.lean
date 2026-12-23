/-
Extension of a discrete valuation ring of a field to a finite extension of the field.
-/
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Extension of discrete valuation rings along a finite extension of fields

Let `K ⊆ L` be a finite extension of fields of characteristic zero and `O` a discrete valuation
ring of `K`. The integral closure of `O` in `L` is a Dedekind domain, it has a maximal ideal
over the maximal ideal of `O`, and the valuation ring of `L` for that maximal ideal is a discrete
valuation ring of `L` whose intersection with `K` is `O`. For function fields of curves this
says that a dominant map of curves is onto on the points of the smooth projective models.

## Main statement

* `ValuationSubring.exists_isDiscreteValuationRing_comap_eq`: a discrete valuation ring of `K`
  is the preimage of a discrete valuation ring of `L`.
-/

open IsDedekindDomain

/-- **Extension of discrete valuation rings along a finite extension.** Let `φ : K →+* L` be a
finite extension of fields of characteristic zero and `O` a discrete valuation ring of `K`.
Then `L` has a discrete valuation ring whose preimage in `K` is `O`. -/
theorem ValuationSubring.exists_isDiscreteValuationRing_comap_eq {K L : Type*} [Field K]
    [Field L] [CharZero K] (φ : K →+* L) (hφ : φ.Finite) (O : ValuationSubring K)
    [IsDiscreteValuationRing O] :
    ∃ O' : ValuationSubring L, IsDiscreteValuationRing O' ∧ O'.comap φ = O := by
  let _ : Algebra K L := φ.toAlgebra
  have hfin : FiniteDimensional K L := hφ
  let _ : Algebra O L := ((algebraMap K L).comp (algebraMap O K)).toAlgebra
  have htower : IsScalarTower O K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hded : IsDedekindDomain (integralClosure O L) := integralClosure.isDedekindDomain O K L
  have hfrac : IsFractionRing (integralClosure O L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension O K L (integralClosure O L)
  have hinj : Function.Injective (algebraMap O (integralClosure O L)) := by
    intro a b hab
    have h1 : algebraMap O L a = algebraMap O L b := congrArg Subtype.val hab
    exact Subtype.ext (φ.injective h1)
  obtain ⟨𝔮, h𝔮, h𝔮O⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := integralClosure O L) (IsLocalRing.maximalIdeal O)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have h𝔮0 : 𝔮 ≠ ⊥ := by
    rintro rfl
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1 hinj] at h𝔮O
    exact IsDiscreteValuationRing.not_a_field O h𝔮O.symm
  let v : HeightOneSpectrum (integralClosure O L) := ⟨𝔮, h𝔮.isPrime, h𝔮0⟩
  refine ⟨(v.valuation L).valuationSubring, inferInstance, ?_⟩
  have hmem : ∀ a : O, (v.valuation L) (φ a) ≤ 1 := fun a =>
    v.valuation_le_one (⟨algebraMap O L a, isIntegral_algebraMap⟩ : integralClosure O L)
  have hlt : ∀ a : O, a ∈ IsLocalRing.maximalIdeal O → (v.valuation L) (φ a) < 1 := by
    intro a ha
    have h1 : algebraMap O (integralClosure O L) a ∈ 𝔮 := by
      rw [← h𝔮O] at ha
      exact Ideal.mem_comap.1 ha
    exact (v.valuation_lt_one_iff_mem (algebraMap O (integralClosure O L) a)).2 h1
  ext z
  rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff]
  constructor
  · intro hz
    by_contra hzO
    have hz0 : z ≠ 0 := fun h0 => hzO (h0 ▸ zero_mem O)
    have hinv : z⁻¹ ∈ O := (O.mem_or_inv_mem z).resolve_left hzO
    have hnonunit : (⟨z⁻¹, hinv⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
      rw [IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff]
      intro hu
      obtain ⟨w, hw⟩ := hu.exists_left_inv
      have hw' : (w : K) * z⁻¹ = 1 := congrArg Subtype.val hw
      have : (w : K) = z := by
        field_simp at hw'
        exact hw'
      exact hzO (this ▸ w.2)
    have h1 := hlt ⟨z⁻¹, hinv⟩ hnonunit
    have h2 : (v.valuation L) (φ z) * (v.valuation L) (φ z⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hz0, map_one, map_one]
    have h3 : (v.valuation L) (φ z) * (v.valuation L) (φ z⁻¹) < 1 := by
      calc (v.valuation L) (φ z) * (v.valuation L) (φ z⁻¹)
          ≤ 1 * (v.valuation L) (φ z⁻¹) := mul_le_mul_left hz _
        _ < 1 := by rw [one_mul]; exact h1
    exact absurd h2 h3.ne
  · intro hz
    exact hmem ⟨z, hz⟩
