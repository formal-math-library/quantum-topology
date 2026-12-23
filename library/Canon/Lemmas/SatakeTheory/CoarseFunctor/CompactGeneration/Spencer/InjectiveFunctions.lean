import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.InjectiveRestriction
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.OperatorExtension

/-!
# Injective modules over the operators of a smooth algebra

Injective modules over the differential operators of a smooth algebra are injective over the
functions.  Near each prime there are coordinates, so the operators are free from the right; an
injective module is a retract of a product of injective modules over localisations.

## Main result

* `SatakeTheory.CoarseFunctor.Spencer.injective_functions`
-/

universe u

noncomputable section

open CategoryTheory ClassicalLanglands DerivedGeometry DerivedGeometry.SmoothCrystals
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor.Spencer

attribute [local instance] functionsModule

/-- **Injective modules over the operators** of a smooth algebra are injective over the
functions. -/
theorem injective_functions {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] (I : ModuleCat.{u} (differentialOperators k A)) [Injective I] :
    Module.Injective A I := by
  choose f hf H using fun p : PrimeSpectrum A => exists_coordinateSystem_away (k := k) p.asIdeal
  have (p : PrimeSpectrum A) : Algebra.FormallyEtale A (Localization.Away (f p)) :=
    .of_isLocalization (Submonoid.powers (f p))
  obtain ⟨J, hJ, u, r, hu, hr, hru⟩ := exists_retraction (k := k)
    (S := fun p : PrimeSpectrum A => Localization.Away (f p)) (eq_zero_of_forall_tmul_eq_zero hf) I
  refine ⟨fun X Y _ _ _ _ φ hφ g => ?_⟩
  -- extensions to the modules over the localisations
  have key (p) : ∃ h : Y →+ J p, (∀ a y, h (a • y) =
      extendOperator k A (Localization.Away (f p)) (mulOperator a) • h y) ∧
        ∀ x, h (φ x) = u p (g x) := by
    let B := Localization.Away (f p)
    obtain ⟨n, ⟨c⟩⟩ := H p B
    have := hJ p
    have : Module.Injective (differentialOperators k B) (J p) :=
      Module.injective_module_of_injective_object _ (J p)
    have : Module.Injective B (J p) := c.differentialFrame.injective_of_injective fun _ _ => rfl
    let _ : Module A (J p) := Module.compHom (J p) (algebraMap A B)
    have : IsScalarTower A B (J p) := ⟨fun a b x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
    have : Module.Flat A B := IsLocalization.flat B (Submonoid.powers (f p))
    have he (a : A) : extendOperator k A B (mulOperator a) = mulOperator (algebraMap A B a) :=
      extendOperator_eq fun r => (map_mul (algebraMap A B) a r).symm
    let v : X →ₗ[A] J p :=
      { toFun x := u p (g x)
        map_add' x y := by simp
        map_smul' a x := by
          rw [map_smul]
          exact (hu p (mulOperator a) (g x)).trans (congrArg (· • u p (g x)) (he a)) }
    obtain ⟨h, hh⟩ := Module.Injective.out (φ.baseChange B)
      (Module.Flat.lTensor_preserves_injective_linearMap φ hφ) (v.liftBaseChange B)
    refine ⟨(h.restrictScalars A ∘ₗ TensorProduct.mk A B Y 1).toAddMonoidHom, fun a y => ?_,
      fun x => (hh (1 ⊗ₜ x)).trans (by simp [v])⟩
    rw [he]
    exact (congrArg h ((TensorProduct.tmul_smul a 1 y).trans (algebraMap_smul B a _).symm)).trans
      (h.map_smul (algebraMap A B a) (1 ⊗ₜ y))
  choose h hh hφ using key
  let R : Y →ₗ[A] I :=
    { toFun y := r fun p => h p y
      map_add' x y := (congrArg r (funext fun p => map_add (h p) x y)).trans (map_add r _ _)
      map_smul' a y := by
        simp only [hh]
        exact hr (mulOperator a) fun p => h p y }
  exact ⟨R, fun x => (congrArg r (funext fun p => hφ p x)).trans (hru (g x))⟩

end SatakeTheory.CoarseFunctor.Spencer

end
