import Canon.Other.Proofs.Lemmas.Category.Frobenius.CrosscapState

/-!
# Crosscaps from bands

A band on a commutative monoid and comonoid is an endomorphism which commutes with the
multiplication on the left. If the involution commutes with the product of the band and the copy
and two bands are a copy, involution and product, the band at the unit is a crosscap.

## Main results

* `FrobeniusWord.mulBy_band`, `FrobeniusWord.band_absorb`, `FrobeniusWord.isCrosscap_of_band`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Canon.FrobeniusWord

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A] [ComonObj A]
  {φ Λ : A ⟶ A}

omit [ComonObj A] in
/-- A band is the multiplication by its value at the unit. -/
theorem mulBy_band (hmul : μ[A] ≫ Λ = Λ ▷ A ≫ μ) : mulBy (η[A] ≫ Λ) = Λ := by
  rw [mulBy, comp_whiskerRight_assoc, ← hmul, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]

variable [IsMonHom φ] [IsComonHom φ] (hmul : μ[A] ≫ Λ = Λ ▷ A ≫ μ)
  (hband : (A ◁ Λ ≫ μ[A] ≫ Δ[A]) ≫ φ ▷ A = φ ▷ A ≫ A ◁ Λ ≫ μ[A] ≫ Δ[A])

include hband

omit [IsMonHom φ] in
/-- The involution is absorbed beside a band. -/
theorem band_absorb_mul : φ ▷ A ≫ A ◁ Λ ≫ μ[A] = A ◁ Λ ≫ μ := by
  have h := congrArg (· ≫ ε[A] ▷ A ≫ (λ_ A).hom) hband
  simp only [Category.assoc, ← comp_whiskerRight_assoc, IsComonHom.hom_counit,
    ComonObj.counit_comul_assoc, Iso.inv_hom_id, Category.comp_id] at h
  exact h.symm

omit [IsComonHom φ] in
/-- The involution fixes the value of a band at the unit. -/
theorem band_fixed : (η[A] ≫ Λ) ≫ φ = η ≫ Λ := by
  have hu : η[A] ≫ Λ = (λ_ (𝟙_ C)).inv ≫ η[A] ▷ 𝟙_ C ≫ A ◁ η ≫ A ◁ Λ ≫ μ := by
    rw [← whiskerLeft_comp_assoc, ← whisker_exchange_assoc, MonObj.one_mul,
      leftUnitor_naturality, Iso.inv_hom_id_assoc]
  have h : (η[A] ≫ Λ) ≫ Δ ≫ φ ▷ A = (η[A] ≫ Λ) ≫ Δ := by
    rw [hu]
    simp only [Category.assoc] at hband ⊢
    rw [hband, whisker_exchange_assoc, ← comp_whiskerRight_assoc, IsMonHom.one_hom]
  have h' := congrArg (· ≫ A ◁ ε[A] ≫ (ρ_ A).hom) h
  simp only [Category.assoc, ← whisker_exchange_assoc, rightUnitor_naturality,
    ComonObj.comul_counit_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at h'
  simpa using h'

variable [SymmetricCategory C] [IsCommMonObj A]

include hmul

/-- The involution is absorbed by a band. -/
theorem band_absorb : φ ≫ Λ = Λ ∧ Λ ≫ φ = Λ := by
  have h : φ ≫ Λ = Λ := by
    rw [← mulBy_band hmul, ← rightUnitor_inv_mul, rightUnitor_inv_naturality_assoc,
      whiskerLeft_comp_assoc, ← whisker_exchange_assoc, band_absorb_mul hband,
      ← whiskerLeft_comp_assoc]
  refine ⟨h, ?_⟩
  conv_lhs => rw [← mulBy_band hmul]
  rw [mulBy_hom, band_fixed hband, mulBy_band hmul, h]

/-- The value of a band at the unit is a crosscap. -/
theorem isCrosscap_of_band (hφ : φ ≫ φ = 𝟙 A) (hsq : Λ ≫ Λ = Δ ≫ A ◁ φ ≫ μ ≫ φ) :
    IsCrosscap φ (η ≫ Λ) where
  involutive := hφ
  fixed := band_fixed hband
  absorb := by rw [mulBy_band hmul, (band_absorb hmul hband).1]
  sq := by
    have e : Δ ≫ A ◁ φ ≫ μ[A] = Λ ≫ Λ := by
      calc _ = (Λ ≫ Λ) ≫ φ := by
            rw [hsq]; simp only [Category.assoc, hφ, Category.comp_id]
        _ = _ := by rw [Category.assoc, (band_absorb hmul hband).2]
    rw [mulBy_band hmul, Category.assoc, ← e]

end Canon.FrobeniusWord
