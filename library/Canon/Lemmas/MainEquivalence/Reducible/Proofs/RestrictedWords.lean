import Canon.Lemmas.MainEquivalence.LinearFunctions.TensoredArrows
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RestrictedProducts

/-!
# Restriction of words

Along a map of the labels, words of labels restrict to the words of the restricted labels.

## Main definitions

* `SatakeTheory.MainEquivalence.restrictedFactors`: the restriction of the factors of a word.
* `SatakeTheory.MainEquivalence.restrictWord`: the restriction of words.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory.CoarseFunctor MonoidalCategory _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

instance isIso_restrictProduct {Y Y₀ B B₀ : Prestack k} {f : Y₀ ⟶ Y} {p : Y ⟶ B} {p₀ : Y₀ ⟶ B₀}
    {b : B₀ ⟶ B} {n : ℕ} {v : Fin n → (Y ⟶ B)} {v₀ : Fin n → (Y₀ ⟶ B₀)} (h : f ≫ p = p₀ ≫ b)
    (h' : ∀ j, f ≫ v j = v₀ j ≫ b) (A : sheafColours B) (C : Fin n → sheafColours B) :
    IsIso (restrictProduct h h' A C) := by
  have := isIso_tupleMap (colourPullback f) fun j =>
    eqToHom (colourPullback_obj_comm (h' j).symm (C j))
  unfold restrictProduct
  infer_instance

variable {X : Over (Spec (CommRingCat.of k))} {B B₀ : Prestack k} (x : point k ⟶ schemeDeRham X)
  (b : B₀ ⟶ B) {𝒱 𝒲 : Type*} [Category* 𝒱] [Category* 𝒲] (V : 𝒱 ⥤ sheafColours B) (E : 𝒲 ⥤ 𝒱)
  (U : 𝒱) {n : ℕ} (W : Fin n → 𝒲) (P : sheafColours (pointTuples X n))

/-- **The factors of a word restrict**: values in labels and the crystal. -/
def restrictedFactors :
    (wordValues x (V ⋙ colourPullback b) E n).obj (U, W) ⊗ (colourPullback (prod.snd _ _)).obj P ⟶
      (restrictTuples X b n).obj
        ((wordValues x V E n).obj (U, W) ⊗ (colourPullback (prod.snd _ _)).obj P) :=
  arrowMul (restrictTuples X b n) (restrictedValues x b V E U W) (eqToHom
    (colourPullback_obj_of_comp ((prod.map_snd _ _).trans (Category.comp_id _)) P))

instance : IsIso (restrictedFactors x b V E U W P) := by
  have : IsIso (restrictedValues x b V E U W) := isIso_restrictProduct _ _ _ _
  unfold restrictedFactors arrowMul
  infer_instance

/-- **Words restrict** to the words of the restricted labels. -/
def restrictWord [IsProper X.hom] :
    (colourPullback (localSystemsMap X b)).obj ((labelWords x V E n).obj ((U, W), P)) ≅
      (labelWords x (V ⋙ colourPullback b) E n).obj ((U, W), P) :=
  have := isIso_restrictIntegral (inv (restrictedFactors x b V E U W P))
  asIso (restrictIntegral (localSystemsMap X b) (inv (restrictedFactors x b V E U W P)))

end SatakeTheory.MainEquivalence

end
