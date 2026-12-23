import Canon.Lemmas.Supplements.TheorySpaces.FixedPointSuspension

/-!
# The twists `X^δ` and `X^γ` by their defining relations

For the sign representation `σ` of `ℤ/2`, the virtual representations `δ = σ - 1` and `γ = 1 - σ`
have spheres with `S¹ ∧ S^δ ≃ S^σ` and `S^σ ∧ S^γ ≃ S¹`. So `X^δ = S^δ ∧ X` is the `ℤ/2`-spectrum
whose suspension is `S^σ ∧ X`, and `X^γ = S^γ ∧ X` is the one whose smash product with `S^σ` is the
suspension of `X`. These relations determine both twists up to isomorphism in the homotopy category
of `ℤ/2`-spectra.

## Main statements

* `GSpectrum.nonempty_iso_deltaTwist_iff`
* `GSpectrum.nonempty_iso_gammaTwist_iff`
-/

open CategoryTheory FurtherNotions.ReflectionComparison Supplements.TheorySpaces

namespace GSpectrum

/-- The suspension of `X^δ` is `X ∧ S^σ`. -/
private noncomputable def suspensionDeltaTwist (X : GSpectrum.{0} ℤˣ) :
    (toBorelHomotopyCategory ℤˣ).obj X.deltaTwist.suspension ≅
      (toBorelHomotopyCategory ℤˣ).obj X.smashSign :=
  Localization.isoOfHom (toBorelHomotopyCategory ℤˣ) (borelWeakEquivalences ℤˣ)
    (circleEval X.smashSign) (SequentialSpectrum.weakEquivalences_loopCounit _)

/-- The twist `X^δ = S^δ ∧ X` by `δ = σ - 1` is the `ℤ/2`-spectrum `Y` with `S¹ ∧ Y ≃ S^σ ∧ X`. -/
theorem nonempty_iso_deltaTwist_iff (X Y : GSpectrum.{0} ℤˣ) :
    Nonempty ((toBorelHomotopyCategory ℤˣ).obj Y ≅ (toBorelHomotopyCategory ℤˣ).obj X.deltaTwist) ↔
      Nonempty ((toBorelHomotopyCategory ℤˣ).obj Y.suspension ≅
        (toBorelHomotopyCategory ℤˣ).obj X.smashSign) :=
  ⟨fun ⟨i⟩ => ⟨hoSuspension.mapIso i ≪≫ suspensionDeltaTwist X⟩,
    fun ⟨i⟩ => ⟨hoSuspension.preimageIso (i ≪≫ (suspensionDeltaTwist X).symm)⟩⟩

/-- The twist `X^γ = S^γ ∧ X` by `γ = 1 - σ` is the `ℤ/2`-spectrum `Y` with `S^σ ∧ Y ≃ S¹ ∧ X`. -/
theorem nonempty_iso_gammaTwist_iff (X Y : GSpectrum.{0} ℤˣ) :
    Nonempty ((toBorelHomotopyCategory ℤˣ).obj Y ≅ (toBorelHomotopyCategory ℤˣ).obj X.gammaTwist) ↔
      Nonempty ((toBorelHomotopyCategory ℤˣ).obj Y.smashSign ≅
        (toBorelHomotopyCategory ℤˣ).obj X.suspension) :=
  ⟨fun ⟨i⟩ => ⟨(suspensionDeltaTwist Y).symm ≪≫
      hoSuspension.mapIso (hoDelta.mapIso i ≪≫ (toDeltaGamma.app X).symm)⟩,
    fun ⟨i⟩ => ⟨hoDelta.preimageIso (hoSuspension.preimageIso
      (Y := (toBorelHomotopyCategory ℤˣ).obj X) (suspensionDeltaTwist Y ≪≫ i) ≪≫
        toDeltaGamma.app X)⟩⟩

end GSpectrum
