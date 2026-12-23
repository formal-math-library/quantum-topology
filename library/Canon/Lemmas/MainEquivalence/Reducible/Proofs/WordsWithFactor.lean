import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelWord
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.MultipliedWords

/-!
# Words with a fixed factor

The sheaves of words, times a fixed sheaf, absorb further values of the universal local system at
`x`.  The fixed sheaf may itself be such a value.

## Main definitions

* `MainEquivalence.LabelWord.mulHom`: the product of two further factors of the label at `x`.
* `MainEquivalence.LabelWord.mulSheaf`: products of words with a value at `x`.
* `MainEquivalence.LabelWord.multiples`: the sheaves of words with a fixed factor.
* `MainEquivalence.LabelWord.mulMultiples`: their products with a further value at `x`.
* `MainEquivalence.LabelWord.sheavesWith`, `MainEquivalence.LabelWord.mulWith`: the case where the
  fixed factor is a value at `x`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

namespace MainEquivalence.LabelWord

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]

/-- **The product of two further factors** of the label at `x`. -/
def mulHom {L L' L'' : 𝒱} (π : L ⊗ L' ⟶ L'') (a : LabelWord x 𝒱) :
    (mul L).obj ((mul L').obj a) ⟶ (mul L'').obj a :=
  .map (Prod.mkHom (Prod.mkHom ((α_ L L' a.labels.1).inv ≫ π ▷ _) (𝟙 _)) (𝟙 _))

variable [IsProper X.hom] {B : Prestack k} (V : 𝒱 ⥤ sheafColours B) [V.Monoidal] (N : 𝒱)

/-- **Products of words with a further value** at `x`. -/
def mulSheaf (L : 𝒱) (a : LabelWord x 𝒱) :
    (colourPullback (evaluationAt x B)).obj (V.obj L) ⊗ (sheaves V).obj a ≅
      (sheaves V).obj ((mul L).obj a) :=
  multiplyWord x V (𝟭 𝒱) L _ _ _

section Multiples

variable (D : sheafColours (localSystems X B))

/-- **The sheaves of words with a fixed factor.** -/
def multiples : LabelWord x 𝒱 ⥤q sheafColours (localSystems X B) :=
  sheaves V ⋙q (tensorRight D).toPrefunctor

/-- Their products with a further value at `x`. -/
def mulMultiples (L : 𝒱) (a : LabelWord x 𝒱) :
    (colourPullback (evaluationAt x B)).obj (V.obj L) ⊗ (multiples V D).obj a ≅
      (multiples V D).obj ((mul L).obj a) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (mulSheaf V L a) D

end Multiples

/-- The sheaves of words whose fixed factor is the value at `x` in the label `N`. -/
abbrev sheavesWith : LabelWord x 𝒱 ⥤q sheafColours (localSystems X B) :=
  multiples V ((colourPullback (evaluationAt x B)).obj (V.obj N))

/-- Their products with a further value at `x`. -/
abbrev mulWith (L : 𝒱) (a : LabelWord x 𝒱) :
    (colourPullback (evaluationAt x B)).obj (V.obj L) ⊗ (sheavesWith V N).obj a ≅
      (sheavesWith V N).obj ((mul L).obj a) :=
  mulMultiples V _ L a

end MainEquivalence.LabelWord

end
