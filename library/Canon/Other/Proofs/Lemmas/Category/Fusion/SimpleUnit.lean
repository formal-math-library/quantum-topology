import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Lemmas.Category.Semisimple.FiniteLength
import Canon.Other.Proofs.Lemmas.Category.TensorExact

/-!
# The unit of a tensor category is simple

A simple subobject `S` of the unit gives an epimorphism from `S` to `S ⊗ Sᘁ`, hence a morphism
from the unit back to `S`; as the endomorphisms of the unit are scalars, `S` is the whole unit.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C]

/-- The transpose of a monomorphism into the unit is an epimorphism. -/
theorem epi_transpose_of_mono {S : C} (i : S ⟶ 𝟙_ C) [Mono i] :
    Epi (ExactPairing.coevaluation S Sᘁ ≫ i ▷ Sᘁ ≫ (λ_ Sᘁ).hom) := by
  refine Preadditive.epi_of_cancel_zero _ fun {W} t ht => ?_
  have h : i ▷ W = (tensorRight W).map i := rfl
  have : Mono (i ▷ W) := h ▸ inferInstance
  have h1 : ExactPairing.coevaluation S Sᘁ ≫ S ◁ t = 0 := by
    rw [← cancel_mono (i ▷ W), zero_comp, Category.assoc, whisker_exchange,
      ← cancel_mono (λ_ W).hom, zero_comp]
    simpa using ht
  have h2 : tensorLeftHomEquiv (𝟙_ C) S Sᘁ W ((ρ_ Sᘁ).hom ≫ t) =
      tensorLeftHomEquiv (𝟙_ C) S Sᘁ W 0 := by
    simp [tensorLeftHomEquiv, h1]
  exact (cancel_epi (ρ_ Sᘁ).hom).1
    (((tensorLeftHomEquiv (𝟙_ C) S Sᘁ W).injective h2).trans comp_zero.symm)

/-- The unit object of a tensor category is simple. -/
theorem IsTensorCategory.simple_unit (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
    [IsTensorCategory k C] : Simple (𝟙_ C) := by
  have hf := IsTensorCategory.finrank_end_unit (k := k) (C := C)
  have hne : 𝟙 (𝟙_ C) ≠ 0 := fun h => by
    have : Subsingleton (𝟙_ C ⟶ 𝟙_ C) := ⟨fun a b => by
      rw [← Category.id_comp a, ← Category.id_comp b, h, zero_comp, zero_comp]⟩
    simp [Module.finrank_zero_of_subsingleton] at hf
  have := (IsLocallyFinite.hasFiniteLength (k := k) (𝟙_ C)).1
  obtain ⟨U, hU⟩ := exists_simple_subobject fun h => hne (h.eq_of_src _ _)
  have := hU
  let S : C := (U : C)
  let η := ExactPairing.coevaluation S Sᘁ
  have hη : η ≠ 0 := fun h => id_nonzero S <| by
    have := ExactPairing.evaluation_coevaluation S Sᘁ
    rw [show ExactPairing.coevaluation S Sᘁ = 0 from h] at this
    simp only [MonoidalPreadditive.zero_whiskerRight, zero_comp] at this
    rw [← cancel_epi (λ_ S).hom, ← cancel_mono (ρ_ S).inv]
    simpa using this.symm
  have := epi_transpose_of_mono U.arrow
  let a := ExactPairing.coevaluation S Sᘁ ≫ U.arrow ▷ Sᘁ ≫ (λ_ Sᘁ).hom
  have : Epi a := this
  have : Epi (S ◁ a) := inferInstanceAs (Epi ((tensorLeft S).map a))
  let q := (ρ_ S).inv ≫ S ◁ a
  have hq : q ≠ 0 := fun h => hη <| by
    rw [← Category.comp_id η, (IsZero.iff_id_eq_zero _).1 ?_, comp_zero]
    exact IsZero.of_epi_eq_zero q h
  have := mono_of_nonzero_from_simple hq
  have := isIso_of_mono_of_epi q
  have hb : η ≫ inv q ≠ 0 := fun h => hη ((cancel_mono (inv q)).1 (h.trans zero_comp.symm))
  have hφ : (η ≫ inv q) ≫ U.arrow ≠ 0 := fun h =>
    hb ((cancel_mono U.arrow).1 (h.trans zero_comp.symm))
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hf hne ((η ≫ inv q) ≫ U.arrow)
  have hc0 : c ≠ 0 := fun h => hφ (by rw [← hc, h, zero_smul])
  have : IsSplitEpi U.arrow := ⟨⟨⟨c⁻¹ • (η ≫ inv q), by
    rw [Linear.smul_comp, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩⟩⟩
  have := isIso_of_mono_of_isSplitEpi U.arrow
  exact Simple.of_iso (asIso U.arrow).symm

end Canon
