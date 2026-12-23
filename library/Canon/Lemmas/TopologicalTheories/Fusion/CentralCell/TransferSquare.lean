/-
Squares over a homomorphism moved along a transformation.
-/
import Canon.Lemmas.Bicategory.OverNatural
import Canon.Lemmas.Bicategory.SquareCalculus
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.Twist

/-!
# Squares over cells moved along a transformation

Let `σ : P ⋙ T ⟶ L ⋙ Q` be a transformation between composites of homomorphisms. A square over
`f` along `P` gives one over `L f` along `Q`.

* `FarTopology.Fusion.transferSquare`: the square.
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {C' : Type u₃} [Bicategory.{w₃, v₃} C'] {M' : Type u₄} [Bicategory.{w₄, v₄} M']
  {P : C ⥤ᵖ M} {T : M ⥤ᵖ M'} {L : C ⥤ᵖ C'} {Q : C' ⥤ᵖ M'} (σ : P.comp T ⟶ L.comp Q)

/-- The square over `L f` made from a square over `f`. -/
def transferSquare {z z' : M} {X Y : C} {e : z ⟶ P.obj X} {e' : z' ⟶ P.obj Y} {u : z ⟶ z'}
    {f : X ⟶ Y} (n : u ≫ e' ≅ e ≫ P.map f) :
    T.map u ≫ (T.map e' ≫ σ.app Y) ≅ (T.map e ≫ σ.app X) ≫ Q.map (L.map f) :=
  pasteNat (T.mapSquare n) (σ.naturality f)

end FarTopology.Fusion

end
