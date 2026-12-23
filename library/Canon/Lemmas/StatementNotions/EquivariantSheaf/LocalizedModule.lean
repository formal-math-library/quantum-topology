/-
Localised modules and extension of scalars.
-/
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localised modules and extension of scalars

A map of modules that additive equivalences identify with a localisation is a localisation, and a
module that is the extension of scalars to the localised ring is the localised module.

## Main results

* `IsLocalizedModule.of_addEquiv`
* `ModuleCat.isLocalizedModule_of_isIso_homEquiv_symm`
-/

open CategoryTheory

/-- A map that additive equivalences identify with a localisation is one. -/
theorem IsLocalizedModule.of_addEquiv {R R' M N M' N' : Type*} [CommRing R] [CommRing R']
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R' M']
    [AddCommGroup N'] [Module R' N'] (g : R) (g' : R') (f : M →ₗ[R] N) (f' : M' →ₗ[R'] N')
    (e₁ : M' ≃+ M) (e₂ : N' ≃+ N) (h₁ : ∀ x, e₁ (g' • x) = g • e₁ x)
    (h₂ : ∀ x, e₂ (g' • x) = g • e₂ x) (h : ∀ x, f (e₁ x) = e₂ (f' x))
    (hf : IsLocalizedModule (Submonoid.powers g') f') :
    IsLocalizedModule (Submonoid.powers g) f := by
  have h₁' (n : ℕ) (x : M') : e₁ (g' ^ n • x) = g ^ n • e₁ x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', mul_smul, mul_smul, h₁, ih]
  have h₂' (n : ℕ) (x : N') : e₂ (g' ^ n • x) = g ^ n • e₂ x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', mul_smul, mul_smul, h₂, ih]
  refine ⟨?_, fun y => ?_, fun {x₁ x₂} hx => ?_⟩
  · rintro ⟨_, n, rfl⟩
    have hu := (Module.End.isUnit_iff _).1 (hf.map_units ⟨g' ^ n, n, rfl⟩)
    refine (Module.End.isUnit_iff _).2 ?_
    refine (Function.Bijective.of_comp_iff _ e₂.bijective).1 ?_
    exact (congrArg Function.Bijective (funext fun x => h₂' n x)).mp (e₂.bijective.comp hu)
  · obtain ⟨y, rfl⟩ := e₂.surjective y
    obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := hf.surj y
    exact ⟨⟨e₁ x, ⟨g ^ n, n, rfl⟩⟩, ((h₂' n y).symm.trans (congrArg e₂ hx)).trans (h x).symm⟩
  · obtain ⟨x₁, rfl⟩ := e₁.surjective x₁
    obtain ⟨x₂, rfl⟩ := e₁.surjective x₂
    rw [h, h] at hx
    obtain ⟨⟨_, n, rfl⟩, hc⟩ := hf.exists_of_eq (e₂.injective hx)
    exact ⟨⟨g ^ n, n, rfl⟩, ((h₁' n x₁).symm.trans (congrArg e₁ hc)).trans (h₁' n x₂)⟩

/-- A semilinear map that additive equivalences identify with a localisation is one. -/
theorem ModuleCat.isLocalizedModule_of_addEquiv {R R₁ R' R₁' : Type} [CommRing R] [CommRing R₁]
    [CommRing R'] [CommRing R₁'] {f : R →+* R₁} {f' : R' →+* R₁'} (g : R) (g' : R')
    {M : ModuleCat.{0} R} {M₁ : ModuleCat.{0} R₁} {M' : ModuleCat.{0} R'} {M₁' : ModuleCat.{0} R₁'}
    {m : M ⟶ (ModuleCat.restrictScalars f).obj M₁}
    {m' : M' ⟶ (ModuleCat.restrictScalars f').obj M₁'} (e₁ : M' ≃+ M) (e₂ : M₁' ≃+ M₁) (h₁ : ∀ x, e₁ (g' • x) = g • e₁ x)
    (h₂ : ∀ x, e₂ (f' g' • x) = f g • e₂ x) (h : ∀ x, m (e₁ x) = e₂ (m' x))
    (hm : IsLocalizedModule (Submonoid.powers g') m'.hom) :
    IsLocalizedModule (Submonoid.powers g) m.hom :=
  IsLocalizedModule.of_addEquiv g g' m.hom m'.hom e₁
    (N := (ModuleCat.restrictScalars f).obj M₁) (N' := (ModuleCat.restrictScalars f').obj M₁')
    e₂ h₁ h₂ h hm

/-- A module that is the extension of scalars to the localised ring is the localised module. -/
theorem ModuleCat.isLocalizedModule_of_isIso_homEquiv_symm {R R' : Type} [CommRing R] [CommRing R']
    (f : R →+* R') (g : R) (hg : letI := f.toAlgebra; IsLocalization.Away g R')
    {M : ModuleCat.{0} R} {M' : ModuleCat.{0} R'} (m : M ⟶ (ModuleCat.restrictScalars f).obj M')
    (hm : IsIso (((ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} f).homEquiv M M').symm m)) :
    IsLocalizedModule (Submonoid.powers g) m.hom := by
  let := f.toAlgebra
  let : Module R M' := Module.compHom M' f
  have : IsScalarTower R R' M' := ⟨fun r s x => mul_smul (f r) s x⟩
  let m' : M →ₗ[R] M' := m.hom
  suffices h : IsBaseChange R' m' from
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers g) R' m').2 h
  rw [ConcreteCategory.isIso_iff_bijective] at hm
  have he : ⇑((((ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} f).homEquiv M M').symm m)) =
      TensorProduct.lift
        (((Algebra.linearMap R' <| Module.End R' (M →ₗ[R] M')).flip m').restrictScalars R) := by
    funext z
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add a b ha hb' => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) ha hb').trans
        (map_add _ _ _).symm)
    | tmul r x => rfl
  exact (congrArg Function.Bijective he).mp hm
