import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AffineComplexes
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.FiniteOrder
import Canon.Lemmas.MainEquivalence.Crystals.RootModules

/-!
# Crystals of finite order on affine lines

A crystal of finite order on a smooth domain is a module over the operators that is an ideal with a
logarithmic connection. On an affine line over a smooth domain translations keep such a module, so
the inverse images along two sections agree.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_logarithmic_of_pow_eq_one`: the ideal.
* `SatakeTheory.CoarseFunctor.Joint.pullbackClass_aeval_eq`: sections of an affine line.
-/

noncomputable section

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack
open SatakeTheory.MainEquivalence
open DerivedCategory (singleFunctor)
open DerivedGeometry.SmoothCrystals (functionsModule inverseImage)
open SatakeTheory.CoarseFunctor.Spencer (derivationOperator)

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] functionsModule

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A]

omit [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [Algebra.Smooth k A] in
/-- Inverse images of classes along a composite of maps of algebras. -/
theorem pullbackClass_algHom_comp {B C : Type u} [CommRing B] [Algebra k B] [CommRing C]
    [Algebra k C] (f : A →ₐ[k] B) (g : B →ₐ[k] C)
    (c : SheafClasses ((deRhamSpec k).obj (op (CommAlgCat.of k A)))) :
    pullbackClass ((deRhamSpec k).map (CommAlgCat.ofHom (g.comp f)).op) c =
      pullbackClass ((deRhamSpec k).map (CommAlgCat.ofHom g).op)
        (pullbackClass ((deRhamSpec k).map (CommAlgCat.ofHom f).op) c) :=
  (congrArg (fun h => pullbackClass h c) ((deRhamSpec k).map_comp (CommAlgCat.ofHom g).op
    (CommAlgCat.ofHom f).op)).trans (pullbackClass_pullbackClass _ _ _).symm

/-- Crystals of modules that an automorphism keeps. -/
theorem pullbackClass_eq_of_changeOperators_iso (g : A ≃ₐ[k] A)
    {L : ModuleCat.{u} (differentialOperators k A)} (i : L ≅ (changeOperators g).obj L) :
    pullbackClass ((deRhamSpec k).map (CommAlgCat.ofHom g.toAlgHom).op)
      (sheafClass ((moduleCrystal k A).obj ((singleFunctor _ 0).obj L)).as.as) =
        sheafClass ((moduleCrystal k A).obj ((singleFunctor _ 0).obj L)).as.as := by
  obtain ⟨d⟩ := nonempty_single_derivedPullback_iso g
  refine (pullbackClass_sheafClass _ _).trans (sheafClass_eq_iff.2 ⟨?_⟩)
  exact (derivedPullbackCompModuleCrystal g.toAlgHom).symm.app _ ≪≫ (moduleCrystal k A).mapIso
    ((derivedPullback g.toAlgHom).mapIso ((singleFunctor _ 0).mapIso i) ≪≫ d.app L)

/-- **A crystal of finite order on a smooth domain is an ideal with a logarithmic connection.** -/
theorem exists_logarithmic_of_pow_eq_one [IsDomain A]
    {c : SheafClasses ((deRhamSpec k).obj (op (CommAlgCat.of k A)))} {m : ℕ} (hm : m ≠ 0)
    (hc : c ^ m = 1) :
    ∃ (L : ModuleCat.{u} (differentialOperators k A)) (ψ : L →ₗ[A] A) (v : A),
      sheafClass ((moduleCrystal k A).obj ((singleFunctor _ 0).obj L)).as.as = c ∧
      v ≠ 0 ∧ ψ ≠ 0 ∧ Function.Injective ψ ∧ ∀ (D : Derivation k A A) (l : L),
        m * v * ψ (derivationOperator D • l) = m * v * D (ψ l) - D v * ψ l := by
  obtain ⟨i, h₀, h₁⟩ := exists_finite_affineModule (IsUnit.of_pow_eq_one hc hm)
  obtain ⟨b, hb, _, σ, hσ, ⟨θ⟩, ⟨x⟩, n, ⟨c₀⟩⟩ :=
    exists_restrictScalars_iso_of_pow_eq_one (⊥ : Ideal A) hm hc
  let B := Localization.Away b
  have : Algebra.Etale A B := .of_isLocalizationAway b
  obtain ⟨ε⟩ := nonempty_inverseImage_iso_moduleAlong k A B
  let O := unitObject ((deRhamSpec k).obj (op (.of k A)))
  obtain ⟨l⟩ := nonempty_hoTensor_shift_iso c O 0
  obtain ⟨d⟩ := nonempty_moduleAlong_unitObject_shift_iso (IsScalarTower.toAlgHom k A B) 0
  obtain ⟨a⟩ := nonempty_affineModule_unitObject_iso c₀ (l := 0) rfl
  let R : ModuleCat.{u} (differentialOperators k B) ⥤ ModuleCat.{u} (differentialOperators k B) :=
    ModuleCat.restrictScalars σ
  let O' : StableHomotopy (isStableCategory_qcoh _) := O⟦(0 : ℤ)⟧
  let e : (inverseImage k A B).obj ((affineModule k A).obj (((hoTensor c).obj O)⟦(0 : ℤ)⟧)) ≅
      R.obj (ModuleCat.of (differentialOperators k B) B) :=
    ε.app _ ≪≫ (moduleAlong _).mapIso l.symm ≪≫ θ.app O' ≪≫ R.mapIso (d ≪≫ a)
  have hinj : Function.Injective (algebraMap A B) :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors hb)
  obtain rfl : i = 0 := by
    by_contra hi
    have h := (Functor.map_isZero (inverseImage k A B) (h₀ 0 (Ne.symm hi))).of_iso e.symm
    have := hinj.nontrivial
    exact not_subsingleton B (ModuleCat.subsingleton_of_isZero h)
  obtain ⟨ψ, v, hv, hψ, hψ', hD⟩ := exists_logarithmic_embedding
    (powers_le_nonZeroDivisors_of_noZeroDivisors hb) hσ hm e x
  exact ⟨_, ψ, v, sheafClass_moduleCrystal_affineModule h₀, hv, hψ, hψ', hD⟩

open Polynomial in
/-- **The values of a crystal of finite order agree along an affine line.** -/
theorem pullbackClass_aeval_eq [IsDomain A]
    {c : SheafClasses ((deRhamSpec k).obj (op (CommAlgCat.of k A[X])))} {m : ℕ} (hm : m ≠ 0)
    (hc : c ^ m = 1) (r s : A) :
    pullbackClass ((deRhamSpec k).map (CommAlgCat.ofHom ((aeval r).restrictScalars k)).op) c =
      pullbackClass ((deRhamSpec k).map (CommAlgCat.ofHom ((aeval s).restrictScalars k)).op) c := by
  have : Algebra.Smooth A A[X] := {}
  have := Algebra.Smooth.comp k A A[X]
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap k A).injective
  obtain ⟨L, ψ, v, hL, hv, hψ, hψ', hD⟩ := exists_logarithmic_of_pow_eq_one hm hc
  obtain ⟨h, -, hh, e⟩ := _root_.MainEquivalence.exists_derivative_eq (N := LinearMap.range ψ)
    (fun h => hψ (LinearMap.range_eq_bot.1 h)) hm hv (by
      rintro _ ⟨l, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, hD (derivative'.restrictScalars k) l⟩)
  let g : A[X] ≃ₐ[k] A[X] := (taylorEquiv (r - s)).restrictScalars k
  obtain ⟨θ, hθ⟩ := exists_addEquiv_smul g hm hv hh hψ hψ' hD
    (_root_.MainEquivalence.taylor_mul_pow_eq hh e _)
  let l : L ≃ₗ[differentialOperators k A[X]] (changeOperators g).obj L :=
    { θ with map_smul' := hθ }
  have key := pullbackClass_eq_of_changeOperators_iso g (L := L) l.toModuleIso
  have hg : (aeval r).restrictScalars k = ((aeval s).restrictScalars k).comp g.toAlgHom :=
    AlgHom.ext fun p => by
      change aeval r p = aeval s (taylor (r - s) p)
      rw [coe_aeval_eq_eval, coe_aeval_eq_eval, taylor_eval, add_sub_cancel]
  rw [hL] at key
  rw [hg, pullbackClass_algHom_comp, key]

end SatakeTheory.CoarseFunctor.Joint

end
