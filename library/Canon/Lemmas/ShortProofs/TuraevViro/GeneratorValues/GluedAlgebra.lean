/-
The values of two pants glued along a leg, from the grafted tree.
-/
import Canon.Lemmas.DrinfeldCenter.Forget
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.Bending
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeNatural
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeColours

/-!
# The values of glued pants

When the tree of one pair of pants is grafted onto the loop at a leg of another, the value is
that of the second followed at this leg by the mate of the first.  Read through identifications
of the colours of the leaves with the colours of the letters this is the second value followed
by the bent first one.

## Main definitions

* `pantsLegs`: morphisms at the three leaves of the tree of the pants, unit factors left out.

## Main results

* `forget_map_contractLeg`: mates in the centre are mates of the underlying morphisms.
* `comp_bendEquiv`: identifications of the colours move into the pairing.
* `pantsLegs_grafted_right`, `pantsLegs_grafted_left`: **the value of the grafted trees.**
* `pantsShape_blockMap`: morphisms at the leaves of the tree of the pants.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet TensorCat

section Centre

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Mates in the centre are mates of the underlying morphisms. -/
theorem forget_map_contractLeg {X Y W : DrinfeldCenter C} (e : Y ⊗ X ⟶ 𝟙_ (DrinfeldCenter C))
    (φ : 𝟙_ (DrinfeldCenter C) ⟶ X ⊗ W) :
    (DrinfeldCenter.forget C).map (contractLeg e φ) =
      contractLeg (C := C) ((DrinfeldCenter.forget C).map e)
        ((DrinfeldCenter.forget C).map φ) := by
  dsimp only [contractLeg]
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    DrinfeldCenter.forget_map_whiskerLeft, DrinfeldCenter.forget_map_whiskerRight,
    DrinfeldCenter.forget_map_associator_inv, DrinfeldCenter.forget_map_rightUnitor_inv,
    DrinfeldCenter.forget_map_leftUnitor_hom]
  rfl

end Centre

section Bend

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

/-- **The mate of a value under identifications of the colours is the bent value**: the pairing
is the evaluation moved along the identifications `a` and `b`. -/
theorem comp_bendEquiv {x z₁ z₂ B B' : C} (a : z₂ ⟶ (HasRightDual.rightDual x : C))
    (b : z₁ ⟶ x) (u : B ⟶ B') (φ : 𝟙_ C ⟶ z₁ ⊗ B) :
    a ≫ Pieces.bendEquiv k x B' (φ ≫ (b ⊗ₘ u)) =
      contractLeg ((a ⊗ₘ b) ≫ ε_ x (HasRightDual.rightDual x : C)) φ ≫ u := by
  rw [tensorHom_def, ← Category.assoc, Pieces.bendEquiv_comp_whiskerLeft, ← Category.assoc]
  refine congrArg (· ≫ u) ?_
  rw [show Pieces.bendEquiv k x B (φ ≫ b ▷ B) =
      contractLeg (ε_ x (HasRightDual.rightDual x : C)) (φ ≫ b ▷ B) from Pieces.bendEquiv_apply _,
    contractLeg_comp_whiskerRight, comp_contractLeg]
  refine congrArg (contractLeg · φ) ?_
  rw [tensorHom_def, Category.assoc]

end Bend

section Legs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Morphisms at the three leaves of the tree of the pants, the factors of the ends of its
branches left out. -/
def pantsLegs {A A' B B' D D' : C} (a : A ⟶ A') (b : B ⟶ B') (d : D ⟶ D') :
    A ⊗ ((B ⊗ 𝟙_ C) ⊗ ((D ⊗ 𝟙_ C) ⊗ 𝟙_ C)) ⟶ A' ⊗ (B' ⊗ D') :=
  a ⊗ₘ (((ρ_ B).hom ≫ b) ⊗ₘ ((ρ_ (D ⊗ 𝟙_ C)).hom ≫ (ρ_ D).hom ≫ d))

/-- Morphisms before the legs. -/
theorem comp_pantsLegs {A₀ A A' B₀ B B' D₀ D D' : C} (a₀ : A₀ ⟶ A) (b₀ : B₀ ⟶ B) (d₀ : D₀ ⟶ D)
    (a : A ⟶ A') (b : B ⟶ B') (d : D ⟶ D') :
    (a₀ ⊗ₘ ((b₀ ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ ((d₀ ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ 𝟙 (𝟙_ C)))) ≫ pantsLegs a b d =
      pantsLegs (a₀ ≫ a) (b₀ ≫ b) (d₀ ≫ d) := by
  dsimp only [pantsLegs]
  simp only [tensorHom_id, tensorHom_comp_tensorHom, rightUnitor_naturality_assoc]

/-- A morphism after the second of the inner legs. -/
theorem pantsLegs_comp_right {A A' B B' D D' D'' : C} (a : A ⟶ A') (b : B ⟶ B') (d : D ⟶ D')
    (g : D' ⟶ D'') : pantsLegs a b (d ≫ g) = pantsLegs a b d ≫ A' ◁ (B' ◁ g) := by
  simp [pantsLegs, ← id_tensorHom]

/-- A morphism after the first of the inner legs. -/
theorem pantsLegs_comp_left {A A' B B' B'' D D' : C} (a : A ⟶ A') (b : B ⟶ B') (g : B' ⟶ B'')
    (d : D ⟶ D') : pantsLegs a (b ≫ g) d = pantsLegs a b d ≫ A' ◁ (g ▷ D') := by
  simp [pantsLegs, ← id_tensorHom, ← tensorHom_id]

end Legs

section Grafted

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {A A' Y E E' W B B' P V x z : C}

/-- **Pants grafted at the right leg**: the upper value followed by the bent lower one. -/
theorem pantsLegs_grafted_right {η₀ : A ⟶ A'} {η₁ : E ⟶ E'} {h : B' ⟶ P} {j₀ : A' ⟶ Y}
    {j₁ : E' ⟶ W} {u : P ⟶ V} {a : B' ⟶ (HasRightDual.rightDual x : C)} {b : z ⟶ x}
    {φ₁ : 𝟙_ C ⟶ z ⊗ P}
    (hh : h = contractLeg ((a ⊗ₘ b) ≫ ε_ x (HasRightDual.rightDual x : C)) φ₁)
    (φ₂ : 𝟙_ C ⟶ A ⊗ ((E ⊗ 𝟙_ C) ⊗ ((B' ⊗ 𝟙_ C) ⊗ 𝟙_ C))) :
    φ₂ ≫ (η₀ ⊗ₘ ((η₁ ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ ((h ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ 𝟙 (𝟙_ C)))) ≫ pantsLegs j₀ j₁ u =
      (φ₂ ≫ pantsLegs (η₀ ≫ j₀) (η₁ ≫ j₁) a) ≫
        Y ◁ (W ◁ Pieces.bendEquiv k x V (φ₁ ≫ (b ⊗ₘ u))) := by
  rw [comp_pantsLegs, hh, ← comp_bendEquiv (k := k), pantsLegs_comp_right, Category.assoc]

/-- **Pants grafted at the left leg.** -/
theorem pantsLegs_grafted_left {η₀ : A ⟶ A'} {η₁ : E ⟶ E'} {h : B' ⟶ P} {j₀ : A' ⟶ Y}
    {j₁ : E' ⟶ W} {u : P ⟶ V} {a : B' ⟶ (HasRightDual.rightDual x : C)} {b : z ⟶ x}
    {φ₁ : 𝟙_ C ⟶ z ⊗ P}
    (hh : h = contractLeg ((a ⊗ₘ b) ≫ ε_ x (HasRightDual.rightDual x : C)) φ₁)
    (φ₂ : 𝟙_ C ⟶ A ⊗ ((B' ⊗ 𝟙_ C) ⊗ ((E ⊗ 𝟙_ C) ⊗ 𝟙_ C))) :
    φ₂ ≫ (η₀ ⊗ₘ ((h ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ ((η₁ ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ 𝟙 (𝟙_ C)))) ≫ pantsLegs j₀ u j₁ =
      (φ₂ ≫ pantsLegs (η₀ ≫ j₀) a (η₁ ≫ j₁)) ≫
        Y ◁ (Pieces.bendEquiv k x V (φ₁ ≫ (b ⊗ₘ u)) ▷ W) := by
  rw [comp_pantsLegs, hh, ← comp_bendEquiv (k := k), pantsLegs_comp_left, Category.assoc]

end Grafted

section Shape

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t} (s : ι → ι)
  {z z' : ι → Center C}

/-- Morphisms at the leaves of the tree of the pants from the outer mark: the loop at the outer
disc, then the two branches. -/
theorem pantsShape_blockMap (η : ∀ i, z i ⟶ z' i) (i : ι) :
    (TreeShape.blockMap s η (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))) i).f =
      (η i).f ⊗ₘ (((η (s (s i))).f ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ
        (((η (s (s (s (s (s i)))))).f ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ 𝟙 (𝟙_ C))) :=
  rfl

end Shape

end ShortProofs.TuraevViroExtended

end
