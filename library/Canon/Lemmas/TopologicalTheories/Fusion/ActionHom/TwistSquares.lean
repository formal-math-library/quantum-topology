/-
The transformation commuting two actions is natural in squares.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.Bicategory.HomomorphismCellSquares
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.Twist

/-!
# Squares and the commutation of two actions

* `FarTopology.Fusion.Twist.twistNat`: the naturality square at three 1-morphisms.
* `FarTopology.Fusion.Twist.twistNat_legsComm`: it is natural in three 2-morphisms.
* `FarTopology.Fusion.Twist.twistNat_squareComm`: it is natural in three squares.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.Twist

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  (β : Braiding MC.toTensorAssociator)

/-- The component `c ▷ (b ▷ m) ⟶ b ▷ (c ▷ m)`. -/
def twistApp (c b : C) (m : M) : A.actObj c (A.actObj b m) ⟶ A.actObj b (A.actObj c m) :=
  (trans A β).app ((c, b), m)

/-- The naturality square of the commutation. -/
def twistNat {c b c' b' : C} {m m' : M} (f : c ⟶ c') (g : b ⟶ b') (x : m ⟶ m') :
    A.actHom f (A.actHom g x) ≫ twistApp A β c' b' m' ≅
      twistApp A β c b m ≫ A.actHom g (A.actHom f x) :=
  (trans A β).naturality ((f ×ₘ g) ×ₘ x)

/-- The squares are natural in 2-morphisms. -/
theorem twistNat_legsComm {c b c' b' : C} {m m' : M} {f f₂ : c ⟶ c'} {g g₂ : b ⟶ b'}
    {x x₂ : m ⟶ m'} (s : f ⟶ f₂) (t : g ⟶ g₂) (r : x ⟶ x₂) :
    LegsComm (twistNat A β f g x) (twistNat A β f₂ g₂ x₂)
      (A.act.map₂ (f := f ×ₘ A.actHom g x) (g := f₂ ×ₘ A.actHom g₂ x₂)
        (s ×ₘ A.act.map₂ (f := g ×ₘ x) (g := g₂ ×ₘ x₂) (t ×ₘ r)))
      (A.act.map₂ (f := g ×ₘ A.actHom f x) (g := g₂ ×ₘ A.actHom f₂ x₂)
        (t ×ₘ A.act.map₂ (f := f ×ₘ x) (g := f₂ ×ₘ x₂) (s ×ₘ r))) :=
  (trans A β).naturality_naturality (f := ((f ×ₘ g) ×ₘ x : ((c, b), m) ⟶ ((c', b'), m')))
    (g := (f₂ ×ₘ g₂) ×ₘ x₂) ((s ×ₘ t) ×ₘ r)

section Squares

variable {a a' b b' : C} {z z' : M} {d d' e e' : C} {y y' : M}
  {p : a ⟶ a'} {q : b ⟶ b'} {r : z ⟶ z'} {p₁ : d ⟶ d'} {q₁ : e ⟶ e'} {r₁ : y ⟶ y'}
  {f : a ⟶ d} {f' : a' ⟶ d'} {g : b ⟶ e} {g' : b' ⟶ e'} {h : z ⟶ y} {h' : z' ⟶ y'}
  (σ : p ≫ f' ≅ f ≫ p₁) (τ : q ≫ g' ≅ g ≫ q₁) (υ : r ≫ h' ≅ h ≫ r₁)

/-- Three squares as one square of the product. -/
abbrev tripleSq :
    ((p ×ₘ q) ×ₘ r : ((a, b), z) ⟶ ((a', b'), z')) ≫
        ((f' ×ₘ g') ×ₘ h' : ((a', b'), z') ⟶ ((d', e'), y')) ≅
      ((f ×ₘ g) ×ₘ h : ((a, b), z) ⟶ ((d, e), y)) ≫
        ((p₁ ×ₘ q₁) ×ₘ r₁ : ((d, e), y) ⟶ ((d', e'), y')) :=
  Iso.prod (Iso.prod σ τ) υ

/-- The image of three squares under the iterated action. -/
theorem iterAct_mapSquare :
    (iterAct A).mapSquare (tripleSq σ τ υ) = A.actNat σ (A.actNat τ υ) := by
  refine (Pseudofunctor.mapSquare_comp _ _ _).trans ?_
  refine (Pseudofunctor.mapSquare_comp _ _ _).trans (congrArg A.act.mapSquare ?_)
  refine Iso.ext (Prod.ext ?_ ?_)
  · change 𝟙 _ ≫ (𝟙 _ ≫ σ.hom ≫ 𝟙 _) ≫ 𝟙 _ = σ.hom
    simp
  · change (A.act.mapComp (q ×ₘ r) (g' ×ₘ h')).inv ≫
        A.act.map₂ ((𝟙 _ ≫ τ.hom ≫ 𝟙 _) ×ₘ (𝟙 _ ≫ υ.hom ≫ 𝟙 _)) ≫
          (A.act.mapComp (g ×ₘ h) (q₁ ×ₘ r₁)).hom =
      (A.act.mapComp (q ×ₘ r) (g' ×ₘ h')).inv ≫ A.act.map₂ (τ.hom ×ₘ υ.hom) ≫
          (A.act.mapComp (g ×ₘ h) (q₁ ×ₘ r₁)).hom
    simp

/-- The image of three squares under the iterated action in exchanged order. -/
theorem swap_iterAct_mapSquare :
    (swapFst.comp (iterAct A)).mapSquare (tripleSq σ τ υ) = A.actNat τ (A.actNat σ υ) := by
  refine (Pseudofunctor.mapSquare_comp _ _ _).trans ?_
  refine Eq.trans (congrArg (iterAct A).mapSquare ?_) (iterAct_mapSquare A τ σ υ)
  refine Iso.ext (Prod.ext (Prod.ext ?_ ?_) ?_)
  · change 𝟙 _ ≫ τ.hom ≫ 𝟙 _ = τ.hom
    simp
  · change 𝟙 _ ≫ σ.hom ≫ 𝟙 _ = σ.hom
    simp
  · change 𝟙 _ ≫ υ.hom ≫ 𝟙 _ = υ.hom
    simp

/-- The commutation is natural in squares. -/
theorem twistNat_squareComm :
    SquareComm (pasteNat (A.actNat σ (A.actNat τ υ)) (twistNat A β p₁ q₁ r₁))
      (pasteNat (twistNat A β p q r) (A.actNat τ (A.actNat σ υ)))
      (twistNat A β f g h).hom (twistNat A β f' g' h').hom := by
  rw [← iterAct_mapSquare A σ τ υ, ← swap_iterAct_mapSquare A σ τ υ]
  exact (trans A β).naturality_squareComm (tripleSq σ τ υ)

end Squares

end FarTopology.Fusion.Twist

end
