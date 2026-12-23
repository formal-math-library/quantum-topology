/-
Functoriality of the quantization by an associator.
-/
import Canon.Lemmas.Quantization.DrinfeldYetter.Map
import Canon.Lemmas.Quantization.DrinfeldYetter.QuantizedEnveloping

/-!
# Functoriality of the quantization

A morphism `f` of Lie bialgebras gives, as a series constant in `ħ`, the morphism `U(f)` of their
quantizations by one associator: it is the map of coinvariants of `U(f) ⊗ U(f)` in the coordinates
of `U(g)`.

## Main results

* `LieBialgebra.FormalDimod.isHom_quantQUE`: `U(f)` is a morphism of the quantizations.
-/

open CategoryTheory MonoidalCategory FormalHom TensorProduct
open scoped ComonObj

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option maxSynthPendingDepth 3

namespace LieBialgebra

section Conjugation

variable {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D] {Y Y' X X' : D}
  [BimonObj Y] [BimonObj Y']

/-- A morphism of monoids stays one when both sides are carried along isomorphisms. -/
theorem isMonHom_conj (h : Y ⟶ Y') [IsMonHom h] (e : Y ≅ X) (e' : Y' ≅ X') :
    letI := BimonObj.ofIso e
    letI := BimonObj.ofIso e'
    IsMonHom (e.inv ≫ h ≫ e'.hom) := by
  let _ := BimonObj.ofIso e
  let _ := BimonObj.ofIso e'
  constructor
  · change (MonObj.one (X := Y) ≫ e.hom) ≫ e.inv ≫ h ≫ e'.hom = MonObj.one (X := Y') ≫ e'.hom
    rw [Category.assoc, Iso.hom_inv_id_assoc, IsMonHom.one_hom_assoc]
  · change ((e.inv ⊗ₘ e.inv) ≫ MonObj.mul (X := Y) ≫ e.hom) ≫ e.inv ≫ h ≫ e'.hom =
      ((e.inv ≫ h ≫ e'.hom) ⊗ₘ (e.inv ≫ h ≫ e'.hom)) ≫
        (e'.inv ⊗ₘ e'.inv) ≫ MonObj.mul (X := Y') ≫ e'.hom
    simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc,
      Iso.hom_inv_id, Category.comp_id, IsMonHom.mul_hom_assoc]

/-- A morphism of comonoids stays one when both sides are carried along isomorphisms. -/
theorem isComonHom_conj (h : Y ⟶ Y') [IsComonHom h] (e : Y ≅ X) (e' : Y' ≅ X') :
    letI := BimonObj.ofIso e
    letI := BimonObj.ofIso e'
    IsComonHom (e.inv ≫ h ≫ e'.hom) := by
  let _ := BimonObj.ofIso e
  let _ := BimonObj.ofIso e'
  constructor
  · change (e.inv ≫ h ≫ e'.hom) ≫ e'.inv ≫ ε[Y'] = e.inv ≫ ε[Y]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, IsComonHom.hom_counit]
  · change (e.inv ≫ h ≫ e'.hom) ≫ e'.inv ≫ Δ[Y'] ≫ (e'.hom ⊗ₘ e'.hom) =
      (e.inv ≫ Δ[Y] ≫ (e.hom ⊗ₘ e.hom)) ≫ ((e.inv ≫ h ≫ e'.hom) ⊗ₘ (e.inv ≫ h ≫ e'.hom))
    simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom,
      IsComonHom.hom_comul_assoc]

end Conjugation

namespace FormalDimod

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {g' : Type v} [LieRing g'] [LieAlgebra k g']

/-- The map of coinvariants of `U(f) ⊗ U(f)` in the coordinates of `U(g)` is `U(f)`. -/
theorem envIso_coinvEnvHom {L : LieBialgebra k g} {L' : LieBialgebra k g'} (Φ : UnitAssociator k)
    (f : g →ₗ⁅k⁆ g') (hf : TensorProduct.map f.toLinearMap f.toLinearMap ∘ₗ L.cobracket =
      L'.cobracket ∘ₗ f.toLinearMap) :
    ((envIso L Φ).inv ≫ coinvEnvHom (Φ := Φ) f hf ≫ (envIso L' Φ).hom).series =
      const (envMap f).toLinearMap := by
  change FormalHom.comp
      (FormalHom.comp (const (coinvEnvLeft (envDimod L')).toLinearMap)
        (const ((isHom_envMap f hf).tensor (isHom_envMap f hf)).coinvMap))
      (const (coinvEnvLeft (envDimod L)).symm.toLinearMap) = _
  rw [const_comp_const, const_comp_const]
  refine congrArg const (LinearMap.ext fun a => ?_)
  change coinvEnvLeft (envDimod L') (Submodule.Quotient.mk
    (envMap f 1 ⊗ₜ[k] envMap f a)) = envMap f a
  rw [coinvEnvLeft_mk, actLift_envDimod, map_one,
    UniversalEnvelopingAlgebra.hopfAlgebra.antipode_one, one_mul]

/-- A morphism of Lie bialgebras gives a morphism of their quantizations. -/
theorem isHom_quantQUE {L : LieBialgebra k g} {L' : LieBialgebra k g'} (Φ : UnitAssociator k)
    (f : g →ₗ⁅k⁆ g') (hf : TensorProduct.map f.toLinearMap f.toLinearMap ∘ₗ L.cobracket =
      L'.cobracket ∘ₗ f.toLinearMap) :
    (quantQUE L Φ).IsHom (quantQUE L' Φ) (const (envMap f).toLinearMap) := by
  rw [← envIso_coinvEnvHom Φ f hf]
  let _ := Quantization.coinvariantBimon (coinvariants L Φ) (envObj L Φ)
    isBraidedOplax_coinvariants
  let _ := Quantization.coinvariantBimon (coinvariants L' Φ) (envObj L' Φ)
    isBraidedOplax_coinvariants
  have := isMonHom_coinvEnvHom (Φ := Φ) f hf
  have := isComonHom_coinvEnvHom (Φ := Φ) f hf
  let _ := quantBimon L Φ
  let _ := quantBimon L' Φ
  have : IsMonHom ((envIso L Φ).inv ≫ coinvEnvHom (Φ := Φ) f hf ≫ (envIso L' Φ).hom) :=
    isMonHom_conj _ _ _
  have : IsComonHom ((envIso L Φ).inv ≫ coinvEnvHom (Φ := Φ) f hf ≫ (envIso L' Φ).hom) :=
    isComonHom_conj _ _ _
  exact SeriesModule.isHom_of_isMonHom_of_isComonHom (quantQUE_spec L Φ) (quantQUE_spec L' Φ) _

omit [Algebra ℚ k] in
/-- The map of enveloping algebras of the identity is the identity. -/
theorem envMap_id : envMap (LieHom.id : g →ₗ⁅k⁆ g) = AlgHom.id k _ :=
  UniversalEnvelopingAlgebra.hopfAlgebra.algHom_ext k g fun x => by
    simp [-UniversalEnvelopingAlgebra.ι_apply]

omit [Algebra ℚ k] in
/-- The map of enveloping algebras of a composite is the composite. -/
theorem envMap_comp {g'' : Type v} [LieRing g''] [LieAlgebra k g''] (f : g →ₗ⁅k⁆ g')
    (f' : g' →ₗ⁅k⁆ g'') : envMap (f'.comp f) = (envMap f').comp (envMap f) :=
  UniversalEnvelopingAlgebra.hopfAlgebra.algHom_ext k g fun x => by
    simp [-UniversalEnvelopingAlgebra.ι_apply]

end FormalDimod

end LieBialgebra
