import Canon.Lemmas.ClassicalLanglands.Picard.Functor.DegreeConnected
import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.VanishingSubbundle
import Canon.Lemmas.SatakeTheory.VacuumChart.CharacterBundle
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightComponents

/-!
# The degrees of a family of torsors of a split torus

A torsor of a split torus on a curve gives a line bundle for every character. The degrees of these
bundles do not depend on the point of a connected base, and bundles of lower degree receive no maps
from bundles of higher degree.

## Main definition

* `SatakeTheory.CoarseFunctor.characterClass`: the class of the line bundle of a character, as a
  homomorphism.

## Main result

* `SatakeTheory.CoarseFunctor.exists_degree`: **the degrees of a family**.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve forall_apply_eq_of_tmul eq_zero_of_smul_eq_zero
  exists_ne_zero_forall_smul_mem_span)
open ClassicalLanglands.Picard.TwoChartCurve (Bundle BundleClass)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k Λ R R' : Type u} [Field k] [AddCommGroup Λ] [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] {C : TwoChartCurve k}

/-- Functions of weights multiply isomorphically. -/
def weightMulEquiv {B : Type u} [CommRing B] [Algebra k B]
    (U : AffineTorsor k (AddMonoidAlgebra k Λ) B) (χ ψ : Λ) :
    torusWeight U χ ⊗[B] torusWeight U ψ ≃ₗ[B] torusWeight U (χ + ψ) :=
  have := U.isTorsor.faithfullyFlat
  Submodule.tensorEquivMul (weightUnit U χ) (weightUnit U ψ) ≪≫ₗ .ofEq _ _ (torusWeight_mul U χ ψ)

/-- The line bundle of a sum of characters is a tensor product. -/
def characterBundleTensor (U : TwoChartTorsor (AddMonoidAlgebra k Λ) C R) (χ ψ : Λ) :
    Bundle.Iso ((characterBundle U χ).tensor (characterBundle U ψ))
      (characterBundle U (χ + ψ)) where
  equiv₀ := weightMulEquiv U.P₀ χ ψ
  equiv₁ := weightMulEquiv U.P₁ χ ψ
  equiv := weightMulEquiv U.P χ ψ
  equiv_ι₀ := forall_apply_eq_of_tmul
    ((weightMulEquiv U.P χ ψ).toLinearMap.toAddMonoidHom.comp
      ((characterBundle U χ).tensor (characterBundle U ψ)).ι₀.toAddMonoidHom)
    ((characterBundle U (χ + ψ)).ι₀.toAddMonoidHom.comp
      (weightMulEquiv U.P₀ χ ψ).toLinearMap.toAddMonoidHom)
    fun _ _ ↦ Subtype.ext (map_mul U.ι₀.toAlgHom _ _).symm
  equiv_ι₁ := forall_apply_eq_of_tmul
    ((weightMulEquiv U.P χ ψ).toLinearMap.toAddMonoidHom.comp
      ((characterBundle U χ).tensor (characterBundle U ψ)).ι₁.toAddMonoidHom)
    ((characterBundle U (χ + ψ)).ι₁.toAddMonoidHom.comp
      (weightMulEquiv U.P₁ χ ψ).toLinearMap.toAddMonoidHom)
    fun _ _ ↦ Subtype.ext (map_mul U.ι₁.toAlgHom _ _).symm

/-- The class of the line bundle of a character. -/
def characterClass (U : TwoChartTorsor (AddMonoidAlgebra k Λ) C R) :
    Multiplicative Λ →* C.BundleClass R :=
  .mk' (fun χ ↦ .mk (characterBundle U χ.toAdd)) fun χ ψ ↦
    (BundleClass.mk_eq_mk_iff.2 ⟨characterBundleTensor U χ.toAdd ψ.toAdd⟩).symm

section Degree

variable [IsAlgClosed k]

/-- The degrees of the line bundles at the points of the base. -/
theorem degree_characterClass {F : Type u} [Field F] [Algebra k F] [Algebra R F]
    [IsScalarTower k R F] {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C R}
    {U' : TwoChartTorsor (AddMonoidAlgebra k Λ) C F}
    (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R F) U U') (χ : Multiplicative Λ) :
    (characterClass U' χ).degree = (BundleClass.baseChange F (characterClass U χ)).degree :=
  congrArg _ (BundleClass.mk_eq_mk_iff.2 (characterMap χ.toAdd h).nonempty_iso).symm

/-- A non-zero map of line bundles over a field does not lower the degree. -/
theorem degree_le_of_not_hasNoMaps {F : Type u} [Field F] [Algebra k F]
    {U V : TwoChartTorsor (AddMonoidAlgebra k Λ) C F} {χ ψ : Λ} (h : ¬ HasNoMaps U V χ ψ) :
    (characterBundle U χ).euler ≤ (characterBundle V ψ).euler := by
  simp only [HasNoMaps, not_forall] at h
  obtain ⟨f₀, f₁, f, h₀, h₁, hf⟩ := h
  have := C.isDomain (K := F)
  refine Bundle.Hom.euler_le (L := characterBundle U χ) (L' := characterBundle V ψ)
    ⟨f₀, f₁, f, fun a ↦ Subtype.ext (h₀ a), fun a ↦ Subtype.ext (h₁ a)⟩ ?_
  refine (injective_iff_map_eq_zero f).2 fun x hx ↦ ?_
  by_contra hx0
  obtain ⟨b, hb, hspan⟩ := exists_ne_zero_forall_smul_mem_span (B := F ⊗[k] C.A) hx0
  refine hf (LinearMap.ext fun y ↦ eq_zero_of_smul_eq_zero hb ?_)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hspan y)
  rw [← map_smul, ← hc, map_smul, hx, smul_zero]

/-- **The degrees of the line bundles of a family of torsors of a split torus** over a connected
base: line bundles of lower degree receive no maps. -/
theorem exists_degree [ConnectedSpace (PrimeSpectrum R)]
    (U : TwoChartTorsor (AddMonoidAlgebra k Λ) C R) :
    ∃ l : Λ →+ ℤ, (∀ (F : Type u) [Field F] [Algebra k F] (φ : R →ₐ[k] F)
        (U₁ : TwoChartTorsor (AddMonoidAlgebra k Λ) C F), Nonempty (TwoChartTorsor.Hom φ U U₁) →
          ∀ χ, (characterBundle U₁ χ).euler = l χ + (Bundle.trivial C F).euler) ∧
      ∀ (F : Type u) [Field F] [Algebra k F] (φ ψ : R →ₐ[k] F)
        (U₁ U₂ : TwoChartTorsor (AddMonoidAlgebra k Λ) C F),
        Nonempty (TwoChartTorsor.Hom φ U U₁) → Nonempty (TwoChartTorsor.Hom ψ U U₂) →
          ∀ χ χ', l χ' < l χ → HasNoMaps U₁ U₂ χ χ' := by
  let p : PrimeSpectrum R := Classical.arbitrary _
  let K := p.asIdeal.ResidueField
  let l : Λ →+ ℤ := AddMonoidHom.toMultiplicative.symm
    (BundleClass.degree.comp ((BundleClass.baseChange K).comp (characterClass U)))
  have key (F : Type u) [Field F] [Algebra k F] (φ : R →ₐ[k] F)
      (U₁ : TwoChartTorsor (AddMonoidAlgebra k Λ) C F) :
      Nonempty (TwoChartTorsor.Hom φ U U₁) → ∀ χ,
        (characterBundle U₁ χ).euler = l χ + (Bundle.trivial C F).euler := by
    rintro ⟨h⟩ χ
    let _ : Algebra R F := φ.toAlgebra
    have : IsScalarTower k R F := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
    have h₁ := (degree_characterClass h (.ofAdd χ)).trans
      (BundleClass.degree_baseChange_eq F K (characterClass U (.ofAdd χ)))
    exact sub_eq_iff_eq_add.1 (congrArg Multiplicative.toAdd h₁)
  refine ⟨l, key, fun F _ _ φ ψ U₁ U₂ h₁ h₂ χ χ' hl ↦ by_contra fun h ↦ ?_⟩
  have := degree_le_of_not_hasNoMaps h
  rw [key F φ U₁ h₁, key F ψ U₂ h₂] at this
  omega

end Degree

end SatakeTheory.CoarseFunctor
