import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.FieldAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.Module

/-!
# Derivations over a smooth base, as operators

The derivations over `S` of an `S`-algebra `B` over `k` are differential operators over `k`.  If `B`
is smooth over `S` and they are the extension of scalars of a vector space, such as a Lie ring of
derivations, the same holds for localisations.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Spencer.relativeAction`: the derivations over `S` in the operators.
* `SatakeTheory.CoarseFunctor.Spencer.derivationBasis`: derivations dual to differentials.
* `SatakeTheory.CoarseFunctor.Spencer.exists_basis_localization`: localisation.
-/

universe u

noncomputable section

open ClassicalLanglands DerivedGeometry KaehlerDifferential
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor.Spencer

section Relative

open SatakeTheory.CoarseFunctor.Point DeRhamForm

/-- The image of a field action under a map of rings. -/
def mapRing {A L D D' : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [Ring D] [Ring D'] (ρ : FieldAction A L D) (φ : D →+* D') :
    FieldAction A L D' where
  coeff := φ.comp ρ.coeff
  field := φ.toAddMonoidHom.comp ρ.field
  field_smul a x := (congrArg φ (ρ.field_smul a x)).trans (map_mul φ _ _)
  field_lie x y := (congrArg φ (ρ.field_lie x y)).trans (by simp)
  field_mul_coeff x a := (map_mul φ _ _).symm.trans <|
    (congrArg φ (ρ.field_mul_coeff x a)).trans (by simp)

variable (k S B : Type u) [CommRing k] [CommRing S] [CommRing B] [Algebra k S] [Algebra k B]
  [Algebra S B] [IsScalarTower k S B]

/-- The derivations over `S` as operators over `k`. -/
def relativeOperator : Derivation S B B →+ differentialOperators k B where
  toFun δ := ⟨(δ.restrictScalars k : B →ₗ[k] B), 1, Derivation.isDifferentialOperatorLE_one _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The functions and the derivations over `S` in the operators over `k`. -/
def relativeAction : FieldAction B (Derivation S B B) (differentialOperators k B) where
  coeff := (mulOperator (k := k)).toRingHom
  field := relativeOperator k S B
  field_smul _ _ := rfl
  field_lie _ _ := Subtype.ext (LinearMap.ext fun b => Derivation.commutator_apply b)
  field_mul_coeff δ a := Subtype.ext (LinearMap.ext fun b => by
    change δ (a * b) = a * δ b + δ a * b
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b])

variable {k S B} in
/-- An element killed by a basis of the derivations over `S` is killed by all of them. -/
theorem relativeOperator_smul_eq_zero {ι M : Type*} [AddCommGroup M]
    [Module (differentialOperators k B) M] (b : Module.Basis ι B (Derivation S B B)) {x : M}
    (hx : ∀ i, relativeOperator k S B (b i) • x = 0) (δ : Derivation S B B) :
    relativeOperator k S B δ • x = 0 := by
  let φ : Derivation S B B →ₗ[B] (relativeAction k S B).Connection M :=
    { toFun := fun δ => ⁅δ, (relativeAction k S B).toConnection x⁆
      map_add' := fun δ δ' => add_lie δ δ' _
      map_smul' := fun a δ => IsFlatConnection.smul_lie a δ _ }
  exact LinearMap.congr_fun (b.ext (f₁ := φ) (f₂ := 0) hx) δ

end Relative

section Basis

variable {S B : Type*} [CommRing S] [CommRing B] [Algebra S B] {ι : Type*} [Finite ι]
  [DecidableEq ι]

/-- The derivations dual to a basis of differentials. -/
def derivationBasis (ω : Module.Basis ι B Ω[B⁄S]) : Module.Basis ι B (Derivation S B B) :=
  ω.dualBasis.map (linearMapEquivDerivation S B)

theorem derivationBasis_apply (ω : Module.Basis ι B Ω[B⁄S]) (i : ι) (b : B) :
    derivationBasis ω i b = ω.repr (D S B b) i := by
  rw [derivationBasis, Module.Basis.map_apply, Module.Basis.coe_dualBasis]
  rfl

end Basis

section Constant

variable {k S C h : Type*} [Field k] [CommRing S] [CommRing C] [Algebra k C] [Algebra S C]
  [Algebra.Smooth S C] [AddCommGroup h] [Module k h] {d : ℕ}

/-- If the derivations of `C` over `S` are the extension of scalars of a vector space, a basis of it
is dual to a basis of differentials. -/
theorem exists_basis_of_isBaseChange {κ : h →ₗ[k] Derivation S C C} (hκ : IsBaseChange C κ)
    (b : Module.Basis (Fin d) k h) : ∃ ω : Module.Basis (Fin d) C Ω[C⁄S],
      ∀ j c, ω.repr (D S C c) j = κ (b j) c := by
  let β : Module.Basis (Fin d) C (Module.Dual C Ω[C⁄S]) :=
    ((b.baseChange C).map hκ.equiv).map (linearMapEquivDerivation S C).symm
  let e : Ω[C⁄S] ≃ₗ[C] (Fin d → C) := (Module.evalEquiv C Ω[C⁄S]).trans (β.constr C).symm
  refine ⟨.ofEquivFun e, fun j c => ?_⟩
  rw [Module.Basis.ofEquivFun_repr_apply]
  change β j (D S C c) = _
  rw [Module.Basis.map_apply, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    IsBaseChange.equiv_tmul, one_smul]
  exact Derivation.liftKaehlerDifferential_comp_D _ c

end Constant

section Localization

variable {k S C h : Type*} [Field k] [CommRing S] [CommRing C] [Algebra k C] [Algebra S C]
  [Algebra.Smooth S C] [AddCommGroup h] [Module k h] {m : ℕ} (M : Submonoid C) (B : Type*)
  [CommRing B] [Algebra C B] [Algebra k B] [Algebra S B] [IsScalarTower k C B] [IsScalarTower S C B]
  [IsLocalization M B]

include M in
/-- If the derivations of `C` over `S` are the extension of scalars of a vector space, so are those
of a localisation. -/
theorem exists_basis_localization {κ : h →ₗ[k] Derivation S C C} (hκ : IsBaseChange C κ)
    (b : Module.Basis (Fin m) k h) : ∃ (g : h →ₗ[k] Derivation S B B)
      (b' : Module.Basis (Fin m) B (Derivation S B B)), (∀ i, b' i = g (b i)) ∧
        ∀ y c, g y (algebraMap C B c) = algebraMap C B (κ y c) := by
  obtain ⟨ω, hω⟩ := exists_basis_of_isBaseChange hκ b
  let b' := derivationBasis (ω.ofIsLocalizedModule B M (KaehlerDifferential.map S S C B))
  refine ⟨b.constr k b', b', fun i => (b.constr_basis k b' i).symm, fun y c => ?_⟩
  let φ : h →ₗ[k] B :=
    { toFun := fun y => b.constr k b' y (algebraMap C B c)
      map_add' := fun y z => by rw [map_add]; rfl
      map_smul' := fun a y => by rw [map_smul]; rfl }
  let ψ : h →ₗ[k] B :=
    { toFun := fun y => algebraMap C B (κ y c)
      map_add' := fun y z => by rw [map_add, Derivation.add_apply, map_add]
      map_smul' := fun a y => by
        rw [map_smul, Derivation.smul_apply, Algebra.smul_def, map_mul,
          ← IsScalarTower.algebraMap_apply, RingHom.id_apply, Algebra.smul_def] }
  refine LinearMap.congr_fun (b.ext (f₁ := φ) (f₂ := ψ) fun j => ?_) y
  change b.constr k b' (b j) (algebraMap C B c) = algebraMap C B (κ (b j) c)
  rw [b.constr_basis, derivationBasis_apply, ← hω, ← KaehlerDifferential.map_D S S C B]
  exact ω.ofIsLocalizedModule_repr_apply B M _ _ _

end Localization

end SatakeTheory.CoarseFunctor.Spencer
