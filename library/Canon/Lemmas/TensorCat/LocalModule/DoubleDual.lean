import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.LocalModule.RigidAlgebra

/-!
# The double dual of a module over an algebra with trivial twist

Let `C` be a braided category with duals and a twist `θ`, and `δ_X = u_X ∘ θ_X : X ⟶ X^**` the
balancing that belongs to `θ`, with the Drinfeld morphism `u`.  Let `A` be a commutative algebra
with `θ_A = 𝟙`.

## Main definitions and results

* `Published5.RightMod.doubleDual`: the dual of the dual of a right module `M`, with the transposed
  action, twice.
* `Published5.RightMod.act_comp_balancing`: `δ_M` is a module map for every right module `M`,
  whether local or not.
* `Published5.LocalMod.drinfeldMorphism_val`: over a rigid algebra, the Drinfeld morphism of a local
  module is that of the underlying object, so the balancing of the local modules is that of `C`.
-/

universe w v u

open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj TensorCat

namespace Published5

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A map `p` from `X` to its double dual `Z`, the Drinfeld morphism after `t`, commutes with a
right action `a` on `X` and the action that transposing twice gives on `Z`, if `t` commutes with `a`
up to the double braiding. -/
theorem act_comp_of_evaluation {X Y Z A : C} [ExactPairing X Y] [ExactPairing Y Z] {t : X ⟶ X}
    {a : X ⊗ A ⟶ X} {b : Y ⊗ A ⟶ Y} {c : Z ⊗ A ⟶ Z} {p : X ⟶ Z}
    (hb : b ▷ X ≫ ε_ X Y = (α_ Y A X).hom ≫ Y ◁ ((β_ A X).hom ≫ a) ≫ ε_ X Y)
    (hc : c ▷ Y ≫ ε_ Y Z = (α_ Z A Y).hom ≫ Z ◁ ((β_ A Y).hom ≫ b) ≫ ε_ Y Z)
    (hp : p ▷ Y ≫ ε_ Y Z = t ▷ Y ≫ (β_ X Y).hom ≫ ε_ X Y)
    (ht : a ≫ t = (β_ X A).hom ≫ (β_ A X).hom ≫ t ▷ A ≫ a) : a ≫ p = p ▷ A ≫ c := by
  refine Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := Y) ?_
  have h1 : a ≫ t = t ▷ A ≫ (β_ X A).hom ≫ (β_ A X).hom ≫ a := by
    rw [ht, ← braiding_naturality_right_assoc, ← braiding_naturality_left_assoc]
  have h2 : (β_ X A).hom ▷ Y ≫ (β_ (A ⊗ X) Y).hom ≫ (α_ Y A X).inv =
      (α_ X A Y).hom ≫ X ◁ (β_ A Y).hom ≫ (β_ X (Y ⊗ A)).hom := by
    rw [braiding_naturality_left_assoc, braiding_tensor_left_hom, braiding_tensor_right_hom]
    simp only [Category.assoc]
  calc (a ≫ p) ▷ Y ≫ ε_ Y Z
      = (t ▷ A ≫ (β_ X A).hom) ▷ Y ≫ ((β_ A X).hom ≫ a) ▷ Y ≫ (β_ X Y).hom ≫ ε_ X Y := by
        rw [comp_whiskerRight, Category.assoc, hp, ← comp_whiskerRight_assoc, h1]
        simp only [comp_whiskerRight, Category.assoc]
    _ = t ▷ A ▷ Y ≫ ((β_ X A).hom ▷ Y ≫ (β_ (A ⊗ X) Y).hom ≫ (α_ Y A X).inv) ≫
          b ▷ X ≫ ε_ X Y := by
        rw [braiding_naturality_left_assoc, hb]
        simp only [comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]
    _ = (p ▷ A ≫ c) ▷ Y ≫ ε_ Y Z := by
        rw [h2, comp_whiskerRight (p ▷ A) c Y, Category.assoc (p ▷ A ▷ Y), hc,
          associator_naturality_left_assoc, ← whisker_exchange_assoc, hp, whisker_exchange_assoc,
          MonoidalCategory.whiskerLeft_comp, Category.assoc (X ◁ _),
          braiding_naturality_right_assoc]
        simp only [Category.assoc, associator_naturality_left_assoc]

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A : C} [MonObj A] [IsCommMonObj A]

/-- The dual of the dual of a right module, with the transposed action, twice. -/
def RightMod.doubleDual (M : RightMod A) : RightMod A :=
  letI : ExactPairing (RightMod.dual M (M.Xᘁ : C)).X ((M.Xᘁ : C)ᘁ : C) :=
    inferInstanceAs (ExactPairing (M.Xᘁ : C) ((M.Xᘁ : C)ᘁ : C))
  RightMod.dual (RightMod.dual M (M.Xᘁ : C)) ((M.Xᘁ : C)ᘁ : C)

/-- **The balancing `δ_M : M ⟶ M^**` is a module map** for every right module `M` over a commutative
algebra `A` with `θ_A = 𝟙`. -/
theorem RightMod.act_comp_balancing (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A) (M : RightMod A) :
    M.act ≫ θ.hom.app M.X ≫ drinfeldMorphism M.X =
      (θ.hom.app M.X ≫ drinfeldMorphism M.X) ▷ A ≫ (RightMod.doubleDual M).act := by
  let _ : ExactPairing (RightMod.dual M (M.Xᘁ : C)).X ((M.Xᘁ : C)ᘁ : C) :=
    inferInstanceAs (ExactPairing (M.Xᘁ : C) ((M.Xᘁ : C)ᘁ : C))
  refine act_comp_of_evaluation (X := M.X) (t := θ.hom.app M.X)
    (RightMod.dualAct_evaluation M (M.Xᘁ : C))
    (RightMod.dualAct_evaluation (RightMod.dual M (M.Xᘁ : C)) ((M.Xᘁ : C)ᘁ : C)) ?_ ?_
  · rw [comp_whiskerRight, Category.assoc]
    exact congrArg (θ.hom.app M.X ▷ (M.Xᘁ : C) ≫ ·)
      (drinfeldMorphism_whiskerRight_comp_evaluation M.X)
  · refine (θ.hom.naturality M.act).trans ?_
    change θ.hom.app (M.X ⊗ A) ≫ M.act = _
    rw [hθ, hA]
    simp only [Category.assoc]
    exact congrArg (fun t => (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ t ≫ M.act) (tensorHom_id _ _)

namespace LocalMod

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

omit [RightRigidCategory C] in
/-- A map to a second dual over `A` that is given by the braiding is given by the braiding of `C`,
after every map `e` from the underlying object of the unit module. -/
theorem whiskerRight_comp_eq_braiding_comp {L M N : LocalMod A} {u : L ⟶ M}
    {f : M ⊗ N ⟶ 𝟙_ (LocalMod A)} {g : N ⊗ L ⟶ 𝟙_ (LocalMod A)}
    (h : u ▷ N ≫ f = (β_ L N).hom ≫ g) {Z : C} (e : (𝟙_ (LocalMod A)).X ⟶ Z) :
    u.1 ▷ N.X ≫ TensorCat.LocalMod.tensorπ M N ≫ f.1 ≫ e =
      (β_ L.X N.X).hom ≫ TensorCat.LocalMod.tensorπ N L ≫ g.1 ≫ e := by
  have h1 : TensorCat.LocalMod.tensorπ L N ≫ (u ▷ N ≫ f).1 ≫ e =
      TensorCat.LocalMod.tensorπ L N ≫ ((β_ L N).hom ≫ g).1 ≫ e := by rw [h]
  have h2 : TensorCat.LocalMod.tensorπ L N ≫ (β_ L N).hom.1 =
      (β_ L.X N.X).hom ≫ TensorCat.LocalMod.tensorπ N L := TensorCat.LocalMod.tensorπ_braiding L N
  rwa [TensorCat.LocalMod.comp_val, TensorCat.LocalMod.comp_val, Category.assoc, Category.assoc,
    TensorCat.LocalMod.tensorπ_whiskerRight_assoc, reassoc_of% h2] at h1

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
variable [MonoidalLinear k C]

/-- **The Drinfeld morphism of a local module is that of its underlying object**, for the duals of
local modules over a rigid algebra: the balancing of the local modules is the one of `C`. -/
theorem drinfeldMorphism_val (h : IsRigidAlgebra k θ A) (hA : θ.hom.app A = 𝟙 A) (M : LocalMod A) :
    letI := rightRigidCategory h hA
    (drinfeldMorphism M).1 = drinfeldMorphism M.X := by
  let _ := rightRigidCategory h hA
  have hε (N : LocalMod A) : TensorCat.LocalMod.tensorπ (Nᘁ : LocalMod A) N ≫
      (ε_ N (Nᘁ : LocalMod A)).1 ≫ (show A ⟶ 𝟙_ C from counit h) = ε_ N.X (N.Xᘁ : C) :=
    (exists_exactPairing h hA N).choose_spec (counit h) (one_counit h)
  refine Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := (M.Xᘁ : C))
    (X' := ((M.Xᘁ : C)ᘁ : C)) (Eq.trans ?_ (drinfeldMorphism_whiskerRight_comp_evaluation M.X).symm)
  refine (congrArg ((drinfeldMorphism M).1 ▷ (M.Xᘁ : C) ≫ ·) (hε (Mᘁ : LocalMod A)).symm).trans ?_
  refine Eq.trans ?_ (congrArg ((β_ M.X (M.Xᘁ : C)).hom ≫ ·) (hε M))
  exact whiskerRight_comp_eq_braiding_comp (drinfeldMorphism_whiskerRight_comp_evaluation M) _

end LocalMod

end Published5
