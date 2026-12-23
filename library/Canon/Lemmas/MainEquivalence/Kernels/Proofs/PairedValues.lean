import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CurveIntegrals

/-!
# Pairings of values of local systems

Two families `τ` and `τ'` of local systems over `T` have values at a point `x` of the curve, and so
have pairs of representations.  Where the two families agree, a pairing of two representations is a
function of these values.

## Main definitions

* `SatakeTheory.MainEquivalence.valueLabels`: the values at `x` of two families.
* `SatakeTheory.MainEquivalence.pairingFunction`: the pairing, where the families agree.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.LaxMonoidal
  Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {B S T : Prestack k} (x : point k ⟶ schemeDeRham X) {𝒱 : Type*} [Category* 𝒱]
  (V : 𝒱 ⥤ sheafColours B)

/-- **The values at `x` of two families**, for pairs of labels. -/
abbrev valueLabels (τ τ' : T ⟶ localSystems X B) : 𝒱 × 𝒱 ⥤ sheafColours T :=
  (V ⋙ colourPullback (τ ≫ evaluationAt x B)).prod (V ⋙ colourPullback (τ' ≫ evaluationAt x B)) ⋙
    MonoidalCategory.tensor _

/-- **A pairing of labels, where the two families agree**: both are `σ` over `S`. -/
def pairingFunction [MonoidalCategory 𝒱] [V.Monoidal] {τ τ' : T ⟶ localSystems X B} {g : S ⟶ T}
    {σ : S ⟶ localSystems X B} (h : g ≫ τ = σ) (h' : g ≫ τ' = σ) {U U' : 𝒱} (q : U ⊗ U' ⟶ 𝟙_ 𝒱) :
    (valueLabels x V τ τ' ⋙ colourPullback g).obj (U, U') ⟶ 𝟙_ _ :=
  δ (colourPullback g) _ _ ≫
    (eqToHom (colourPullback_obj_of_comp (by rw [← h, Category.assoc]) (V.obj U)).symm ⊗ₘ
      eqToHom (colourPullback_obj_of_comp (by rw [← h', Category.assoc]) (V.obj U')).symm) ≫
      μ (V ⋙ colourPullback (σ ≫ evaluationAt x B)) U U' ≫
        (V ⋙ colourPullback (σ ≫ evaluationAt x B)).map q ≫ η _

end SatakeTheory.MainEquivalence

end
