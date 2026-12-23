import Canon.Lemmas.MainEquivalence.Reducible.EtaleImage

/-!
# Modules over the operators that come from a localisation

Along a localisation the unit of the adjunction between inverse and direct images of modules over
the operators is invertible at the modules on which the denominators are, among them the direct
images.

## Main results

* `SatakeTheory.MainEquivalence.isIso_inverseImageAdjunction_unit_app`: the unit.
* `SatakeTheory.MainEquivalence.bijective_smul_etaleImage`: direct images.
-/

universe u

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals

namespace SatakeTheory.MainEquivalence

attribute [local instance] functionsModule

variable {k A B : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] [Algebra.FormallyEtale A B] (S : Submonoid A)
  [IsLocalization S B]

include S

/-- The unit at a module on which the denominators are invertible. -/
theorem isIso_inverseImageAdjunction_unit_app [∀ n, Module.Finite A (PrincipalParts k A n)]
    [∀ n, Module.Projective A (PrincipalParts k A n)]
    {M : ModuleCat.{u} (differentialOperators k A)}
    (h : ∀ s ∈ S, Function.Bijective fun x : M => s • x) :
    IsIso ((inverseImageAdjunction k A B).unit.app M) := by
  let f := functionsMap ((inverseImageAdjunction k A B).unit.app M)
  have : IsLocalizedModule S f := isLocalizedModule_unit S M
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y hxy => ?_, fun z => ?_⟩
  · obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists S f).1 hxy
    exact (h c c.2).injective hc
  · obtain ⟨⟨m, s⟩, hm⟩ := IsLocalizedModule.surj S f z
    obtain ⟨m, rfl⟩ := (h s s.2).surjective m
    exact ⟨m, (IsLocalizedModule.smul_injective f s (hm.trans (f.map_smul _ m))).symm⟩

/-- Denominators are invertible on direct images from a localisation. -/
theorem bijective_smul_etaleImage {s : A} (hs : s ∈ S)
    (N : ModuleCat.{u} (differentialOperators k B)) :
    Function.Bijective fun x : (etaleImage k A B).obj N => s • x := by
  obtain ⟨u, hu⟩ := IsLocalization.map_units B (⟨s, hs⟩ : S)
  have h (x) : etaleImageEquiv A N (s • x) = u • etaleImageEquiv A N x := by
    rw [etaleImageEquiv_functions_smul, ← hu]
    rfl
  exact ((etaleImageEquiv A N).bijective.of_comp_iff' _).1
    ((congrArg Function.Bijective (funext h)).mpr
      ((MulAction.bijective u).comp (etaleImageEquiv A N).bijective))

end SatakeTheory.MainEquivalence

end
