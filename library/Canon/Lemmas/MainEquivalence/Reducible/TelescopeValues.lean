import Canon.Lemmas.MainEquivalence.LinearFunctions.Products
import Canon.Lemmas.MainEquivalence.Reducible.LabelTelescopes

/-!
# Telescopes of functions

Let `F : 𝒞 ⥤ 𝒲` be a monoidal functor, for example pullback of sheaves along an affine map `R ⟶ Y`,
and `A` the functions on `R`, with their evaluation `F A ⟶ 𝟙`.  A telescope of products of labels
with powers of an object `C` for `A` may be given by functions: its labels are the powers of one
label `l`, and the products map to `A` as the products of a function of `l` with functions of `C`.

## Main definitions

* `SatakeTheory.MainEquivalence.LabelTelescope.HasValues`: telescopes given by functions.
* `SatakeTheory.MainEquivalence.LabelTelescope.HasImage`: images under monoidal functors.
-/

noncomputable section

universe w v' v u' u

open CategoryTheory Limits MonoidalCategory Pretriangulated BraidRep Functor.LaxMonoidal
  Functor.OplaxMonoidal MainEquivalence

namespace SatakeTheory.MainEquivalence.LabelTelescope

variable {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] {𝒞 : Type u} [Category.{v} 𝒞]
  [MonoidalCategory 𝒞] [SymmetricCategory 𝒞] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal] {J : 𝒟} {C : 𝒞}
  {ι : Ψ.obj J ⟶ C} {𝒯 : Type u'} [Category.{v'} 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯]
  [HasShift 𝒯 ℤ] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] [HasCoproducts.{w} 𝒯]
  {Q : 𝒞 ⥤ 𝒯} {A : 𝒞}

section Values

variable {𝒲 : Type*} [Category* 𝒲] [MonoidalCategory 𝒲] (F : 𝒞 ⥤ 𝒲) [F.Monoidal]

/-- The telescope for `A` **has values**: the labels are the powers of one label `l`, and the maps
to `A` are the products of the functions `φ` of `l` and `γ` of `C`. -/
def HasValues (T : LabelTelescope.{w} ι Q (Q.obj A)) (β : F.obj A ⟶ 𝟙_ 𝒲) {l : 𝒟}
    (φ : (Ψ ⋙ F).obj l ⟶ 𝟙_ 𝒲) (γ : F.obj C ⟶ 𝟙_ 𝒲) : Prop :=
  ∃ e : ∀ m, T.label m ≅ tensorPow l m, ∀ m n, ∃ t : (labelProducts Ψ C n).obj (T.label m) ⟶ A,
    Q.map t = T.toPart m n ≫ T.proj m ∧ F.map t ≫ β = δ F _ _ ≫
      (((Ψ ⋙ F).map (e m).hom ≫ functionPower (Ψ ⋙ F) φ m) ⊗ₘ functionPower F γ n) ≫ (λ_ _).hom

end Values

variable {𝒟₀ : Type*} [Category* 𝒟₀] [MonoidalCategory 𝒟₀] {𝒞₀ : Type u} [Category.{v} 𝒞₀]
  [MonoidalCategory 𝒞₀] [SymmetricCategory 𝒞₀] {Ψ₀ : 𝒟₀ ⥤ 𝒞₀} [Ψ₀.Monoidal] {J₀ : 𝒟₀} {C₀ : 𝒞₀}
  {ι₀ : Ψ₀.obj J₀ ⟶ C₀} {𝒯₀ : Type u'} [Category.{v'} 𝒯₀] [Preadditive 𝒯₀] [HasZeroObject 𝒯₀]
  [HasShift 𝒯₀ ℤ] [∀ n : ℤ, (shiftFunctor 𝒯₀ n).Additive] [Pretriangulated 𝒯₀]
  [HasCoproducts.{w} 𝒯₀] {Q₀ : 𝒞₀ ⥤ 𝒯₀} {A₀ : 𝒞₀} {B : 𝒞₀ ⥤ 𝒞} [B.Monoidal] {P : 𝒯₀ ⥤ 𝒯}
  {Λ : 𝒟₀ ⥤ 𝒟}

/-- The telescope `T` is **the image** of `T₀` under monoidal functors: its labels are the images of
the labels, and the products map to `A` as those of `T₀`. -/
def HasImage (T₀ : LabelTelescope.{w} ι₀ Q₀ (Q₀.obj A₀)) (q : Q₀ ⋙ P ≅ B ⋙ Q)
    (θ : Ψ₀ ⋙ B ≅ Λ ⋙ Ψ) (c : B.obj C₀ ≅ C) (a : B.obj A₀ ≅ A)
    (T : LabelTelescope.{w} ι Q (Q.obj A)) : Prop :=
  ∃ e : ∀ m, T.label m ≅ Λ.obj (T₀.label m), ∀ m n, T.toPart m n ≫ T.proj m =
    Q.map (((Ψ.map (e m).hom ≫ θ.inv.app _) ⊗ₘ (tensorPowMap c.inv n ≫ (tensorPowIso B C₀ n).hom)) ≫
      μ B _ _) ≫ q.inv.app _ ≫ P.map (T₀.toPart m n ≫ T₀.proj m) ≫ q.hom.app A₀ ≫ Q.map a.hom

end SatakeTheory.MainEquivalence.LabelTelescope

end
