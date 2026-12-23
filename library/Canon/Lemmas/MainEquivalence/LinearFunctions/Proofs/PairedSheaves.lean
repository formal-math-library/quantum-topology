import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairedValues

/-!
# Pairings of pulled back sheaves

Two maps `τ` and `τ'` to `B` pull back pairs of sheaves of representations.  Where they agree, a
pairing of two representations is a function.

## Main definition

* `MainEquivalence.pairValue`: the pairing.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {B S T : Prestack k} {𝒱 : Type*} [Category* 𝒱]
  [MonoidalCategory 𝒱] (V : 𝒱 ⥤ sheafColours B) [V.Monoidal]

/-- **A pairing of pulled back sheaves, where the two maps agree**: both are `σ` over `S`. -/
def pairValue {τ τ' : T ⟶ B} {g : S ⟶ T} {σ : S ⟶ B} (h : g ≫ τ = σ) (h' : g ≫ τ' = σ) {U U' : 𝒱}
    (q : U ⊗ U' ⟶ 𝟙_ 𝒱) : (colourPullback g).obj
      ((colourPullback τ).obj (V.obj U) ⊗ (colourPullback τ').obj (V.obj U')) ⟶ 𝟙_ _ :=
  δ (colourPullback g) _ _ ≫ (eqToHom (colourPullback_obj_of_comp h (V.obj U)).symm ⊗ₘ
    eqToHom (colourPullback_obj_of_comp h' (V.obj U')).symm) ≫
      μ (V ⋙ colourPullback σ) U U' ≫ (V ⋙ colourPullback σ).map q ≫ η _

/-- The pairing of values of local systems. -/
theorem pairingFunction_eq {X : Over (Spec (CommRingCat.of k))} (x : point k ⟶ schemeDeRham X)
    {τ τ' : T ⟶ localSystems X B} {g : S ⟶ T} {σ : S ⟶ localSystems X B} (h : g ≫ τ = σ)
    (h' : g ≫ τ' = σ) {U U' : 𝒱} (q : U ⊗ U' ⟶ 𝟙_ 𝒱) : pairingFunction x V h h' q =
      pairValue V (σ := σ ≫ evaluationAt x B) (by rw [← h, Category.assoc])
        (by rw [← h', Category.assoc]) q :=
  rfl

end MainEquivalence

end
