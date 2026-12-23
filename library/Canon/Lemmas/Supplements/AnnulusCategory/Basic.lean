/-
The tensor category of the annulus, as the trace of a braided tensor category.
-/
import Canon.PrTensor.Basic
import Canon.PrTensor.DeligneKelly
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The tensor category of the annulus

The category `∫_Ann A` of the annulus is the trace of the braided tensor category `A`: a disc may be
cut out of it along a ray, and the discs that pass the ray go once round the annulus.  Its tensor
product is the one for which the discs `A → ∫_Ann A` form a tensor functor, and a disc that goes
once round the annulus is an automorphism `ν` of this functor with two laws.

* `Supplements.AnnulusTensor.IsAnnulusAutomorphism I ν`: the two laws.
* `Supplements.goRound I ν X Y`: the disc `Y` beside `X` goes once round the annulus.
* `Supplements.IsAnnulusBalancing G η`: the isomorphisms `η X Y : G (X ⊗ Y) ≅ G (Y ⊗ X)` make the
  functor `G` balanced.
* `Supplements.IsAnnulusCategory k I ν`: the tensor category `D` with the functor `I : A → D` and
  its automorphism `ν` is the category of the annulus.
* `Supplements.RestrictsToRight`, `Supplements.RestrictsToLeft`: a module category over `D`
  restricts to one over `A`, with loops.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal (μ ε)
open Functor.OplaxMonoidal (δ η)

noncomputable section

namespace Supplements

section Turn

variable {A D : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A] [Category* D]
  [MonoidalCategory D]

/-- The laws (3.4) and (3.5) for an automorphism `ν` of a tensor functor `F : A → D`. -/
structure AnnulusTensor.IsAnnulusAutomorphism (F : A ⥤ D) [F.Monoidal] (ν : F ≅ F) : Prop where
  /-- The law (3.4), `id_a ⊗ ν_b = σ_{a,b}⁻¹ ∘ (ν_b ⊗ id_a) ∘ σ_{b,a}⁻¹`. -/
  id_tensor (a b : A) : F.obj a ◁ ν.hom.app b = μ F a b ≫ F.map (β_ b a).inv ≫ δ F b a ≫
    ν.hom.app b ▷ F.obj a ≫ μ F b a ≫ F.map (β_ a b).inv ≫ δ F a b
  /-- The law (3.5), `ν_{a ⊗ b} = (ν_a ⊗ ν_b) ∘ σ_{b,a} ∘ σ_{a,b}`. -/
  tensor (a b : A) : ν.hom.app (a ⊗ b) = F.map (β_ a b).hom ≫ F.map (β_ b a).hom ≫ δ F a b ≫
    (ν.hom.app a ⊗ₘ ν.hom.app b) ≫ μ F a b

/-- The disc `Y` goes once round the annulus and comes to the other side of `X`. -/
def goRound (I : A ⥤ D) [I.Monoidal] (ν : I ≅ I) (X Y : A) : I.obj (X ⊗ Y) ≅ I.obj (Y ⊗ X) :=
  (Functor.Monoidal.μIso I X Y).symm ≪≫ whiskerLeftIso (I.obj X) (ν.app Y) ≪≫
    Functor.Monoidal.μIso I X Y ≪≫ I.mapIso (β_ X Y)

/-- The isomorphisms `t X Y : G (X ⊗ Y) ≅ G (Y ⊗ X)`, in which `Y` goes once round the annulus, make
the functor `G` balanced: they are natural, and two discs may go round together or one by one. -/
structure IsAnnulusBalancing (G : A ⥤ D) (t : ∀ X Y : A, G.obj (X ⊗ Y) ≅ G.obj (Y ⊗ X)) :
    Prop where
  /-- The isomorphisms are natural. -/
  naturality {X X' Y Y' : A} (f : X ⟶ X') (g : Y ⟶ Y') :
    G.map (f ⊗ₘ g) ≫ (t X' Y').hom = (t X Y).hom ≫ G.map (g ⊗ₘ f)
  /-- Two discs go round together as they do one by one, up to a full turn about each other.  This
  agrees with the law (3.5); on the page the turn stands on the other side, which contradicts (3.5)
  (`AnnulusTensor.IsAnnulusAutomorphism.printed_iff`). -/
  tensor (X Y Z : A) : (t X (Y ⊗ Z)).hom =
    G.map (α_ X Y Z).inv ≫ (t (X ⊗ Y) Z).hom ≫ G.map (α_ Z X Y).inv ≫ (t (Z ⊗ X) Y).hom ≫
      G.map ((α_ Y Z X).inv ≫ ((β_ Y Z).hom ≫ (β_ Z Y).hom) ▷ X)

end Turn

variable (k : Type u) [Field k] {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A]
  {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- The tensor category `D`, with the tensor functor `I` from the braided tensor category `A` and
the automorphism `ν` of `I`, is the category `∫_Ann A` of the annulus: `ν` obeys the laws (3.4) and
(3.5), and `I` is universal among the balanced functors on `A`, so that `D` is the trace of `A`.
Tensor functors on `D` are then tensor functors on `A` with a loop that obeys these laws
(`Supplements.IsAnnulusCategory.exists_monoidal`,
`Supplements.IsAnnulusCategory.existsUnique_isMonoidal`). -/
structure IsAnnulusCategory (I : A ⥤ D) [I.Monoidal] (ν : I ≅ I) : Prop
    extends AnnulusTensor.IsAnnulusAutomorphism I ν where
  /-- The category `D` is a tensor category in the presentable setting. -/
  isPrTensor : IsPrTensor k D
  /-- The functor `I` is cocontinuous and linear. -/
  isCocontinuousLinear : IsCocontinuousLinear k I
  /-- A transformation of balanced functors comes from exactly one transformation on `D`. -/
  existsUnique_natTrans (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
    [IsLocallyPresentable.{u} L] {G H : D ⥤ L} (hG : IsCocontinuousLinear k G)
    (hH : IsCocontinuousLinear k H) (θ : I ⋙ G ⟶ I ⋙ H)
    (hθ : ∀ X Y, G.map (goRound I ν X Y).hom ≫ θ.app (Y ⊗ X) =
      θ.app (X ⊗ Y) ≫ H.map (goRound I ν X Y).hom) :
    ∃! θ' : G ⟶ H, ∀ X, θ'.app (I.obj X) = θ.app X
  /-- Every balanced functor comes from a functor on `D`. -/
  exists_functor (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
    [IsLocallyPresentable.{u} L] {G : A ⥤ L} (hG : IsCocontinuousLinear k G)
    {t : ∀ X Y : A, G.obj (X ⊗ Y) ≅ G.obj (Y ⊗ X)} (ht : IsAnnulusBalancing G t) :
    ∃ (G' : D ⥤ L) (_ : IsCocontinuousLinear k G') (e : I ⋙ G' ≅ G), ∀ X Y,
      G'.map (goRound I ν X Y).hom ≫ e.hom.app (Y ⊗ X) = e.hom.app (X ⊗ Y) ≫ (t X Y).hom

section Restriction

variable {A D : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A] [Category* D]
  [MonoidalCategory D] {N : Type*} [Category* N] (I : A ⥤ D) [I.Monoidal] (ν : I ≅ I)

open MonoidalRightAction in
/-- The right module category `N` over `D` restricts to the right module category `N` over `A` with
the loops `E`: the functor `A → End(N)` is the composite `A → D → End(N)`, and `ν` goes to `E`. -/
structure RestrictsToRight [MonoidalRightAction D N] [MonoidalRightAction A N]
    (E : ∀ (n : N) (a : A), n ⊙ᵣ a ≅ n ⊙ᵣ a) (φ : ∀ (n : N) (a : A), n ⊙ᵣ I.obj a ≅ n ⊙ᵣ a) :
    Prop where
  naturality {n n' : N} {a a' : A} (f : n ⟶ n') (g : a ⟶ a') :
    (f ⊙ᵣₘ I.map g) ≫ (φ n' a').hom = (φ n a).hom ≫ (f ⊙ᵣₘ g)
  associativity (n : N) (a b : A) : n ⊴ᵣ μ I a b ≫ (φ n (a ⊗ b)).hom ≫ (αᵣ n a b).hom =
    (αᵣ n (I.obj a) (I.obj b)).hom ≫ (φ n a).hom ⊵ᵣ I.obj b ≫ (φ (n ⊙ᵣ a) b).hom
  unitality (n : N) : n ⊴ᵣ ε I ≫ (φ n (𝟙_ A)).hom ≫ (ρᵣ n).hom = (ρᵣ n).hom
  loop (n : N) (a : A) : n ⊴ᵣ ν.hom.app a ≫ (φ n a).hom = (φ n a).hom ≫ (E n a).hom

open MonoidalLeftAction in
/-- The left module category `N` over `D` restricts to the left module category `N` over `A` with
the loops `Λ`: the functor `A → End(N)` is the composite `A → D → End(N)`, and `ν` goes to `Λ`. -/
structure RestrictsToLeft [MonoidalLeftAction D N] [MonoidalLeftAction A N]
    (Λ : ∀ (a : A) (n : N), a ⊙ₗ n ≅ a ⊙ₗ n) (φ : ∀ (a : A) (n : N), I.obj a ⊙ₗ n ≅ a ⊙ₗ n) :
    Prop where
  naturality {a a' : A} {n n' : N} (g : a ⟶ a') (f : n ⟶ n') :
    (I.map g ⊙ₗₘ f) ≫ (φ a' n').hom = (φ a n).hom ≫ (g ⊙ₗₘ f)
  associativity (a b : A) (n : N) : μ I a b ⊵ₗ n ≫ (φ (a ⊗ b) n).hom ≫ (αₗ a b n).hom =
    (αₗ (I.obj a) (I.obj b) n).hom ≫ I.obj a ⊴ₗ (φ b n).hom ≫ (φ a (b ⊙ₗ n)).hom
  unitality (n : N) : ε I ⊵ₗ n ≫ (φ (𝟙_ A) n).hom ≫ (λₗ n).hom = (λₗ n).hom
  loop (a : A) (n : N) : ν.hom.app a ⊵ₗ n ≫ (φ a n).hom = (φ a n).hom ≫ (Λ a n).hom

end Restriction

end Supplements

end
