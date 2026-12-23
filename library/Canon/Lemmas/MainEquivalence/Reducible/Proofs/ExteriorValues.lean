import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RestrictedProducts

/-!
# Values in labels of a product

Labels of `B` and of `B₂` have an exterior product, a label of `B × B₂`.  Maps of values of the two
factors, over a map between the tuples of points, multiply.

## Main definitions

* `SatakeTheory.MainEquivalence.exteriorValues`: exterior products of values in labels.
* `SatakeTheory.MainEquivalence.pairValues`: maps of values on two factors multiply.
* `SatakeTheory.MainEquivalence.exteriorIntegral`: integrals of exterior products.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

/-- A map to a tuple from a map to its first entry and maps to the others. -/
def toCons {𝒲 : Type*} [Category* 𝒲] {n : ℕ} {W : Fin (n + 1) → 𝒲} {W₀ : 𝒲} {W' : Fin n → 𝒲}
    (w₀ : W 0 ⟶ W₀) (w : ∀ j : Fin n, W j.succ ⟶ W' j) : W ⟶ (Fin.cons W₀ W' : Fin (n + 1) → 𝒲) :=
  Fin.cases w₀ w

variable {k : Type u} [Field k] [CharZero k]

/-- **Exterior products of values in labels.** -/
abbrev exteriorValues {B B₂ : Prestack k} {𝒱 𝒱₂ : Type*} [Category* 𝒱] [Category* 𝒱₂]
    (V : 𝒱 ⥤ sheafColours B) (V₂ : 𝒱₂ ⥤ sheafColours B₂) : 𝒱 × 𝒱₂ ⥤ sheafColours (prod B B₂) :=
  (V ⋙ colourPullback (prod.fst B B₂)).prod (V₂ ⋙ colourPullback (prod.snd B B₂)) ⋙
    MonoidalCategory.tensor _

variable {L S Z Y Y' : Prestack k} (p : Z ⟶ L) (q : Z ⟶ S)

/-- **Maps of values on two factors multiply.** -/
def pairValues (f : Y' ⟶ Y) {A' : sheafColours (prod L Y')} {A : sheafColours (prod L Y)}
    {C' : sheafColours (prod S Y')} {C : sheafColours (prod S Y)}
    (φ : A' ⟶ (colourPullback (prod.map (𝟙 L) f)).obj A)
    (ψ : C' ⟶ (colourPullback (prod.map (𝟙 S) f)).obj C) :
    (colourPullback (prod.map p (𝟙 Y'))).obj A' ⊗ (colourPullback (prod.map q (𝟙 Y'))).obj C' ⟶
      (colourPullback (prod.map (𝟙 Z) f)).obj ((colourPullback (prod.map p (𝟙 Y))).obj A ⊗
        (colourPullback (prod.map q (𝟙 Y))).obj C) :=
  ((colourPullback (prod.map p (𝟙 Y'))).map φ ≫
      eqToHom (colourPullback_obj_comm (prodMap_square p f).symm A) ⊗ₘ
    (colourPullback (prod.map q (𝟙 Y'))).map ψ ≫
      eqToHom (colourPullback_obj_comm (prodMap_square q f).symm C)) ≫
        μ (colourPullback (prod.map (𝟙 Z) f)) _ _

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {ι : Type u} [Fintype ι]

/-- **Integrals of exterior products**, times a crystal. -/
abbrev exteriorIntegral (A : sheafColours (prod L (tuplesDeRham X ι)))
    (C : sheafColours (prod S (tuplesDeRham X ι))) (P : sheafColours (tuplesDeRham X ι)) :
    sheafColours Z :=
  (integrate X Z ι).obj (((colourPullback (prod.map p (𝟙 _))).obj A ⊗
    (colourPullback (prod.map q (𝟙 _))).obj C) ⊗ (colourPullback (prod.snd _ _)).obj P)

end SatakeTheory.MainEquivalence

end
