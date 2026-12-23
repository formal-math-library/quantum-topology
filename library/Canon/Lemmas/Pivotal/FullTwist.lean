import Canon.Lemmas.Pivotal.Braided
import Canon.Lemmas.Pivotal.LeftLoop
import Canon.Lemmas.Pivotal.BraidedMate
import Canon.Lemmas.Center.Mate

/-!
# The full twist of three strands in a braided monoidal category

The double braiding of `X` with `Y ⊗ Z` followed by the double braiding of `Y` with `Z` is the
double braiding of `X ⊗ Y` with `Z` followed by the double braiding of `X` with `Y`: both are
the full twist of three strands. Hence the formula `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`
is associative, and it is compatible with mates.

* `Pivotal.rightMate_tensorHom`: for the tensor pairings, the mate of a tensor product of
  morphisms is the tensor product of the mates in the opposite order (no braiding is needed).
* `Pivotal.monodromy_tensor_assoc`: the full twist of three strands, bracketed in the two ways.
* `Pivotal.monodromy_comp_tensorHom_assoc`: associativity of the balancing formula.
* `Pivotal.rightMate_monodromy_comp_tensorHom`: the mate of a balanced product.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For the tensor pairings, the mate of a tensor product of morphisms is the tensor product
of the mates, in the opposite order. -/
theorem rightMate_tensorHom (X X' Y Y' Z Z' W W' : C) [ExactPairing X X'] [ExactPairing Y Y']
    [ExactPairing Z Z'] [ExactPairing W W'] (f : X ⟶ Y) (g : Z ⟶ W) :
    rightMate (X ⊗ Z) (Z' ⊗ X') (Y ⊗ W) (W' ⊗ Y') (f ⊗ₘ g) =
      rightMate Z Z' W W' g ⊗ₘ rightMate X X' Y Y' f := by
  rw [tensorHom_def, CenterInduction.rightMate_comp (Y' := Z' ⊗ Y'),
    CenterInduction.rightMate_whiskerRight, CenterInduction.rightMate_whiskerLeft, tensorHom_def]

variable [BraidedCategory C]

/-- The full twist of three strands, bracketed in the two ways. -/
theorem monodromy_tensor_assoc (X Y Z : C) :
    (α_ X Y Z).hom ≫ monodromy X (Y ⊗ Z) ≫ X ◁ monodromy Y Z ≫ (α_ X Y Z).inv =
      monodromy (X ⊗ Y) Z ≫ monodromy X Y ▷ Z := by
  -- the right-hand side: slide the first crossing of `X` and `Y` through the double braiding
  have h1 : monodromy (X ⊗ Y) Z ≫ monodromy X Y ▷ Z =
      (β_ X Y).hom ▷ Z ≫ monodromy (Y ⊗ X) Z ≫ (β_ Y X).hom ▷ Z := by
    rw [← Category.assoc, monodromy_naturality_left, Category.assoc, ← comp_whiskerRight]
    rfl
  -- the double braiding of `Y ⊗ X` with `Z`, by the hexagon identities
  have h2 : monodromy (Y ⊗ X) Z = (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫
      monodromy Y Z ▷ X ≫ (α_ Y Z X).hom ≫ Y ◁ (β_ Z X).hom ≫ (α_ Y X Z).inv := by
    have h := monodromy_tensor_left Y X Z
    calc
      _ = (α_ Y X Z).hom ≫ ((α_ Y X Z).inv ≫ monodromy (Y ⊗ X) Z ≫ (α_ Y X Z).hom) ≫
            (α_ Y X Z).inv := by simp
      _ = _ := by rw [h]; simp
  -- the left-hand side: slide the double braiding of `Y` and `Z` through the braiding with `X`
  have h3 : monodromy X (Y ⊗ Z) ≫ X ◁ monodromy Y Z =
      (β_ X (Y ⊗ Z)).hom ≫ monodromy Y Z ▷ X ≫ (β_ (Y ⊗ Z) X).hom := by
    rw [braiding_naturality_left]
    simp [monodromy]
  calc
    _ = (α_ X Y Z).hom ≫ (monodromy X (Y ⊗ Z) ≫ X ◁ monodromy Y Z) ≫ (α_ X Y Z).inv := by
      simp
    _ = _ := by
      rw [h3, h1, h2, braiding_tensor_right_hom, braiding_tensor_left_hom]
      simp

/-- The balancing formula is associative: for endomorphisms `a`, `b`, `c` of `X`, `Y`, `Z`, the
double braiding of `X` with `Y ⊗ Z` followed by `a` and the balanced product of `b` and `c` is
the double braiding of `X ⊗ Y` with `Z` followed by the balanced product of `a` and `b`, and
`c`. -/
theorem monodromy_comp_tensorHom_assoc {X Y Z : C} (a : X ⟶ X) (b : Y ⟶ Y) (c : Z ⟶ Z) :
    (α_ X Y Z).hom ≫ monodromy X (Y ⊗ Z) ≫ (a ⊗ₘ (monodromy Y Z ≫ (b ⊗ₘ c))) ≫
        (α_ X Y Z).inv =
      monodromy (X ⊗ Y) Z ≫ ((monodromy X Y ≫ (a ⊗ₘ b)) ⊗ₘ c) := by
  have h1 : (a ⊗ₘ (monodromy Y Z ≫ (b ⊗ₘ c))) ≫ (α_ X Y Z).inv =
      (X ◁ monodromy Y Z ≫ (α_ X Y Z).inv) ≫ ((a ⊗ₘ b) ⊗ₘ c) := by
    rw [Category.assoc, ← associator_inv_naturality, ← Category.assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp]
  have h2 : (monodromy X Y ≫ (a ⊗ₘ b)) ⊗ₘ c = monodromy X Y ▷ Z ≫ ((a ⊗ₘ b) ⊗ₘ c) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [h1, h2, ← Category.assoc (monodromy (X ⊗ Y) Z), ← monodromy_tensor_assoc]
  simp only [Category.assoc]

/-- The mate of a balanced product, with respect to the tensor pairing, is the balanced product
of the mates. -/
theorem rightMate_monodromy_comp_tensorHom (X X' Y Y' : C) [ExactPairing X X']
    [ExactPairing Y Y'] (a : X ⟶ X) (b : Y ⟶ Y) :
    rightMate (X ⊗ Y) (Y' ⊗ X') (X ⊗ Y) (Y' ⊗ X') (monodromy X Y ≫ (a ⊗ₘ b)) =
      monodromy Y' X' ≫ (rightMate Y Y' Y Y' b ⊗ₘ rightMate X X' X X' a) := by
  rw [CenterInduction.rightMate_comp (Y' := Y' ⊗ X'),
    rightMate_monodromy, rightMate_tensorHom, tensorHom_def, Category.assoc,
    monodromy_naturality_right, ← Category.assoc, monodromy_naturality_left, Category.assoc]

end Pivotal
