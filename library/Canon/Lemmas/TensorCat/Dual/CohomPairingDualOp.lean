/-
The internal co-Hom pairing of a finite bimodule category, on the dual bimodule category.
-/
import Canon.Lemmas.TensorCat.Dual.ActionExact
import Canon.Lemmas.TensorCat.Dual.CohomCompatibility
import Canon.Lemmas.TensorCat.Dual.DualOp
import Canon.TensorCat.TC.Adjunction

/-!
# The internal co-Hom pairing on the dual bimodule category

Let `M` be a bimodule category, with a left action of `A` and a right action of `B`, whose
acting categories have left duals, and let `ch` be a choice of internal co-Homs `⟨X, Y⟩` in
`B` (`TensorCat.CoHom`). The opposite category `Mᵒᵖ` is a bimodule category with `B` acting
on the left and `A` on the right, through left duals (`TensorCat.dualOpLeftAction`,
`TensorCat.dualOpRightAction`). This file makes the functor `(X, Y) ↦ ⟨X, Y⟩` on `Mᵒᵖ × M`
a balanced functor of bimodule categories.

## Main definitions

* `TensorCat.CoHom.dualOpLeftLinear`: the functor `X ↦ ⟨X, m⟩` on `Mᵒᵖ` commutes with the
  left actions of `B`, by the isomorphisms `⟨X ⊙ᵣ ᘁb, m⟩ ≅ b ⊗ ⟨X, m⟩`.
* `TensorCat.CoHom.dualOpBalanced`: the balanced functor `Mᵒᵖ × M → B` over `A`, with
  balancing `⟨ᘁa ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩`.
* `TensorCat.FinBimodCat.dualOpInternalCoHom`: a choice of internal co-Homs of a finite
  bimodule category `M`; they exist because the action of a finite tensor category is exact
  in the acting variable.
* `TensorCat.FinBimodCat.dualOpCohom`: the balanced functor for a finite bimodule category
  `M` and its dual `M.dualOp`, with values in the identity bimodule category of `B`;
  `TensorCat.FinBimodCat.dualOpCohomLeftLinear`, `dualOpCohomRightLinear` are its linear
  structures and `TensorCat.FinBimodCat.dualOpCohomAdj'` is the adjunction between `⟨m, -⟩`
  and `m ⊙ᵣ -`.

## Main results

* `TensorCat.CoHom.dualOpBalanced_isBimoduleBalanced`,
  `TensorCat.FinBimodCat.dualOpCohom_isBimoduleBalanced`: the linear structures are
  compatible with each other and with the balancing.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Opposite

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section Mate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- The comparison of the left dual of a tensor product with the tensor product of the left
duals is the mate of the identity: it carries the coevaluation of the tensor product of the
pairings to the coevaluation of the chosen left dual. -/
theorem coevaluation_leftDualTensorIso_inv (b b' : C) :
    η_ ((ᘁb' : C) ⊗ (ᘁb : C)) (b ⊗ b') ≫ (leftDualTensorIso b b').inv ▷ (b ⊗ b') =
      η_ (ᘁ(b ⊗ b') : C) (b ⊗ b') ≫ (ᘁ(b ⊗ b') : C) ◁ 𝟙 (b ⊗ b') :=
  @coevaluation_comp_leftAdjointMate C _ _ (b ⊗ b') (b ⊗ b') _ ⟨(ᘁb' : C) ⊗ (ᘁb : C)⟩ (𝟙 _)

/-- The isomorphism of the unit object with its chosen left dual is the mate of the
identity: it carries the coevaluation of the unit object with itself to the coevaluation of
the chosen left dual. -/
theorem coevaluation_leftDualUnitIso_inv :
    η_ (𝟙_ C) (𝟙_ C) ≫ (leftDualUnitIso C).inv ▷ (𝟙_ C) =
      @ExactPairing.coevaluation C _ _ _ (𝟙_ C) (LeftRigidCategory.leftDual (𝟙_ C)).exact ≫
        _ ◁ 𝟙 (𝟙_ C) :=
  @coevaluation_comp_leftAdjointMate C _ _ (𝟙_ C) (𝟙_ C) (LeftRigidCategory.leftDual _)
    hasLeftDualUnit (𝟙 _)

end Mate

namespace CoHom

section LeftLinear

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [LeftRigidCategory B]
  {M : Type u} [Category.{v} M] [MonoidalRightAction B M] (ch : ∀ X Y : M, CoHom B X Y)

attribute [local instance] dualOpLeftAction

/-- The isomorphisms `⟨X ⊙ᵣ ᘁb, Y⟩ ≅ b ⊗ ⟨X, Y⟩` are compatible with the tensor product, for
the chosen left duals: the left dual of a tensor product is compared with the tensor product
of the left duals by `leftDualTensorIso`. -/
theorem leftLineator_hom_leftDualTensorIso (X Y : M) (b b' : B) :
    (leftLineator ch X Y (b ⊗ b') (ᘁ(b ⊗ b'))).hom ≫ (α_ b b' (ch X Y).obj).hom =
      map ch ((αᵣ X (ᘁb' : B) (ᘁb : B)).inv ≫ X ⊴ᵣ (leftDualTensorIso b b').inv) (𝟙 Y) ≫
        (leftLineator ch (X ⊙ᵣ (ᘁb' : B)) Y b (ᘁb)).hom ≫
          b ◁ (leftLineator ch X Y b' (ᘁb')).hom := by
  have h₁ := leftLineator_hom_mate ch X Y (𝟙 (b ⊗ b')) (leftDualTensorIso b b').inv
    (coevaluation_leftDualTensorIso_inv b b')
  have h₂ := leftLineator_hom_tensor ch X Y b (ᘁb) b' (ᘁb')
  have h₃ : map ch ((αᵣ X (ᘁb' : B) (ᘁb : B)).inv ≫ X ⊴ᵣ (leftDualTensorIso b b').inv) (𝟙 Y) =
      map ch (X ⊴ᵣ (leftDualTensorIso b b').inv) (𝟙 Y) ≫
        map ch (αᵣ X (ᘁb' : B) (ᘁb : B)).inv (𝟙 Y) := by
    rw [← map_comp, Category.comp_id]
  rw [id_whiskerRight, Category.comp_id] at h₁
  rw [h₃, Category.assoc, ← h₂, reassoc_of% h₁]

/-- The isomorphism `⟨X ⊙ᵣ ᘁ𝟙, Y⟩ ≅ 𝟙 ⊗ ⟨X, Y⟩` for the chosen left dual of the unit object
is induced by the unit isomorphism of the action and `CategoryTheory.leftDualUnitIso`. -/
theorem leftLineator_hom_leftDualUnitIso (X Y : M) :
    (leftLineator ch X Y (𝟙_ B)
        (@HasLeftDual.leftDual B _ _ (𝟙_ B) (LeftRigidCategory.leftDual _))).hom ≫
        (λ_ (ch X Y).obj).hom =
      map ch ((ρᵣ X).inv ≫ X ⊴ᵣ (leftDualUnitIso B).inv) (𝟙 Y) := by
  have h₁ := leftLineator_hom_mate ch X Y (b' := @HasLeftDual.leftDual B _ _ (𝟙_ B)
    (LeftRigidCategory.leftDual _)) (𝟙 (𝟙_ B)) (leftDualUnitIso B).inv
    coevaluation_leftDualUnitIso_inv
  have h₂ := leftLineator_hom_unit ch X Y
  have h₃ : map ch ((ρᵣ X).inv ≫ X ⊴ᵣ (leftDualUnitIso B).inv) (𝟙 Y) =
      map ch (X ⊴ᵣ (leftDualUnitIso B).inv) (𝟙 Y) ≫ map ch (ρᵣ X).inv (𝟙 Y) := by
    rw [← map_comp, Category.comp_id]
  rw [id_whiskerRight, Category.comp_id] at h₁
  rw [h₃, ← h₂, reassoc_of% h₁]

/-- For a fixed second variable the internal co-Hom functor `X ↦ ⟨X, m⟩`, on the opposite
category with the left action through left duals, commutes with the left actions of `B`. -/
@[reducible]
noncomputable def dualOpLeftLinear (m : M) : ((functor ch).flip.obj m).LeftLinear B :=
  leftLinearOfLineator _ (fun b n => leftLineator ch n.unop m b (ᘁb))
    (fun f n =>
      leftLineator_hom_mate ch n.unop m f (ᘁf) (coevaluation_comp_leftAdjointMate f))
    (fun b _ _ g => map_leftLineator_hom ch g.unop (𝟙 m) b (ᘁb))
    (fun b b' n => leftLineator_hom_leftDualTensorIso ch n.unop m b b')
    (fun n => leftLineator_hom_leftDualUnitIso ch n.unop m)

end LeftLinear

section Balanced

variable {A B : Type u} [Category.{v} A] [MonoidalCategory A] [LeftRigidCategory A]
  [Category.{v} B] [MonoidalCategory B] {M : Type u} [Category.{v} M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
  (ch : ∀ X Y : M, CoHom B X Y)

/-- The isomorphisms `⟨ᘁa ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩` are natural in the three variables: in `a`
through the left dual of a morphism. -/
theorem balancing_hom_naturality {X X' Y Y' : M} {a a' : A} (f : X' ⟶ X) (g : a ⟶ a')
    (h : Y ⟶ Y') :
    map ch ((ᘁg) ⊵ₗ X' ≫ (ᘁa : A) ⊴ₗ f) (𝟙 Y) ≫ map ch (𝟙 ((ᘁa' : A) ⊙ₗ X')) h ≫
        (balancing ch X' Y' a' (ᘁa')).hom =
      (balancing ch X Y a (ᘁa)).hom ≫ map ch f (𝟙 (a ⊙ₗ Y)) ≫ map ch (𝟙 X') (g ⊙ₗₘ h) := by
  have h₁ := balancing_hom_mate ch X' Y' g (ᘁg) (coevaluation_comp_leftAdjointMate g)
  have h₂ := map_balancing_hom ch f h a (ᘁa)
  have e₁ : map ch ((ᘁg) ⊵ₗ X' ≫ (ᘁa : A) ⊴ₗ f) (𝟙 Y) ≫ map ch (𝟙 ((ᘁa' : A) ⊙ₗ X')) h =
      map ch ((ᘁa : A) ⊴ₗ f) h ≫ map ch ((ᘁg) ⊵ₗ X') (𝟙 Y') := by
    rw [← map_comp, ← map_comp]
    simp
  have e₂ : map ch f (𝟙 (a ⊙ₗ Y)) ≫ map ch (𝟙 X') (g ⊙ₗₘ h) =
      map ch f (a ⊴ₗ h) ≫ map ch (𝟙 X') (g ⊵ₗ Y') := by
    rw [← map_comp, ← map_comp, MonoidalLeftAction.actionHom_def']
    simp
  rw [reassoc_of% e₁, h₁, reassoc_of% h₂, e₂]

/-- The pentagon for the isomorphisms `⟨ᘁa ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩`, for the chosen left
duals. -/
theorem balancing_hom_leftDualTensorIso (X Y : M) (a a' : A) :
    map ch ((αₗ (ᘁa' : A) (ᘁa : A) X).inv ≫ (leftDualTensorIso a a').inv ⊵ₗ X) (𝟙 Y) ≫
        (balancing ch ((ᘁa : A) ⊙ₗ X) Y a' (ᘁa')).hom ≫
          (balancing ch X (a' ⊙ₗ Y) a (ᘁa)).hom =
      (balancing ch X Y (a ⊗ a') (ᘁ(a ⊗ a'))).hom ≫ map ch (𝟙 X) (αₗ a a' Y).hom := by
  have h₁ := balancing_hom_mate ch X Y (𝟙 (a ⊗ a')) (leftDualTensorIso a a').inv
    (coevaluation_leftDualTensorIso_inv a a')
  have h₂ := balancing_hom_tensor ch X Y a (ᘁa) a' (ᘁa')
  have h₃ : map ch ((αₗ (ᘁa' : A) (ᘁa : A) X).inv ≫ (leftDualTensorIso a a').inv ⊵ₗ X)
      (𝟙 Y) = map ch ((leftDualTensorIso a a').inv ⊵ₗ X) (𝟙 Y) ≫
        map ch (αₗ (ᘁa' : A) (ᘁa : A) X).inv (𝟙 Y) := by
    rw [← map_comp, Category.comp_id]
  rw [MonoidalLeftAction.id_actionHomLeft, map_id, Category.comp_id] at h₁
  rw [h₃, Category.assoc, h₂, reassoc_of% h₁]

/-- The triangle for the isomorphisms `⟨ᘁa ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩`, for the chosen left
dual of the unit object. -/
theorem balancing_hom_leftDualUnitIso (X Y : M) :
    (balancing ch X Y (𝟙_ A)
        (@HasLeftDual.leftDual A _ _ (𝟙_ A) (LeftRigidCategory.leftDual _))).hom ≫
        map ch (𝟙 X) (λₗ Y).hom =
      map ch ((λₗ X).inv ≫ (leftDualUnitIso A).inv ⊵ₗ X) (𝟙 Y) := by
  have h₁ := balancing_hom_mate ch X Y (a' := @HasLeftDual.leftDual A _ _ (𝟙_ A)
    (LeftRigidCategory.leftDual _)) (𝟙 (𝟙_ A)) (leftDualUnitIso A).inv
    coevaluation_leftDualUnitIso_inv
  have h₂ := balancing_hom_unit (A := A) ch X Y
  have h₃ : map ch ((λₗ X).inv ≫ (leftDualUnitIso A).inv ⊵ₗ X) (𝟙 Y) =
      map ch ((leftDualUnitIso A).inv ⊵ₗ X) (𝟙 Y) ≫ map ch (λₗ X).inv (𝟙 Y) := by
    rw [← map_comp, Category.comp_id]
  rw [MonoidalLeftAction.id_actionHomLeft, map_id, Category.comp_id] at h₁
  rw [h₃, ← h₂, reassoc_of% h₁]

end Balanced

section Pairing

variable {k : Type w} [Field k] {A B : Type u} [Category.{v} A] [MonoidalCategory A]
  [LeftRigidCategory A] [Category.{v} B] [MonoidalCategory B] [LeftRigidCategory B]
  [Preadditive B] [Linear k B] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]

attribute [local instance] opLinear dualOpLeftAction dualOpRightAction dualOpBimoduleCategory

/-- The internal co-Hom pairing `(X, Y) ↦ ⟨X, Y⟩` of a bimodule category `M`, as a functor
on `Mᵒᵖ × M` balanced over `A`, for the right action of `A` on `Mᵒᵖ` through left duals: the
balancing is `⟨ᘁa ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩`. -/
noncomputable def dualOpBalanced
    (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (ch : ∀ X Y : M, CoHom B X Y) : BalancedFunctor k A Mᵒᵖ M B where
  functor := functor ch
  isRightExactBilinear := isRightExactBilinear_functor h ch
  balancing n a m := balancing ch n.unop m a (ᘁa)
  balancing_naturality f g h := by
    rw [MonoidalRightAction.actionHom_def]
    exact balancing_hom_naturality ch f.unop g h
  pentagon n a a' m := balancing_hom_leftDualTensorIso ch n.unop m a a'
  triangle n m := balancing_hom_leftDualUnitIso ch n.unop m

/-- The internal co-Hom pairing of a bimodule category is a balanced functor of bimodule
categories: its linear structures for the left action of `B` on `Mᵒᵖ` and for the right
action of `B` on `M` are compatible with each other and with the balancing. -/
theorem dualOpBalanced_isBimoduleBalanced [RightRigidCategory B]
    (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (ch : ∀ X Y : M, CoHom B X Y) :
    letI : ∀ m : M, Functor.LeftLinear
        ((dualOpBalanced (A := A) h ch).functor.flip.obj m) B := dualOpLeftLinear ch
    letI : ∀ n : Mᵒᵖ, Functor.RightLinear
        ((dualOpBalanced (A := A) h ch).functor.obj n) B := fun n => rightLinear h ch n.unop
    (dualOpBalanced (A := A) h ch).IsBimoduleBalanced B B := by
  let _ : ∀ m : M, Functor.LeftLinear
      ((dualOpBalanced (A := A) h ch).functor.flip.obj m) B := dualOpLeftLinear ch
  let _ : ∀ n : Mᵒᵖ, Functor.RightLinear
      ((dualOpBalanced (A := A) h ch).functor.obj n) B := fun n => rightLinear h ch n.unop
  have e : ∀ (n : Mᵒᵖ) (m : M) (c : B),
      δᵣ ((dualOpBalanced (A := A) h ch).functor.obj n) m c = sigma ch n.unop m c :=
    fun n m c => δᵣ_rightLinear h ch n.unop m c
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b n m m' g
    have h₁ := map_leftLineator_hom ch (𝟙 n.unop) g b (ᘁb)
    rw [MonoidalRightAction.id_actionHomLeft] at h₁
    exact h₁
  · intro n n' f m c
    rw [e, e]
    exact map_sigma ch f.unop m c
  · intro b n m c
    rw [e, e]
    exact leftLineator_hom_sigma ch n.unop m b (ᘁb) c
  · intro b n a m
    exact balancing_hom_leftLineator_hom ch n.unop m a (ᘁa) b (ᘁb)
  · intro n a m c
    rw [e, e]
    exact balancing_hom_sigma ch n.unop m a (ᘁa) c

end Pairing

end CoHom

namespace FinBimodCat

variable {k : Type v} [Field k] {A B : FinTensorCat.{v, v, u} k} (M : FinBimodCat k A B)

attribute [local instance] FinTensorCat.rigidCategory

/-- A choice of internal co-Homs `⟨X, Y⟩` in `B` for a finite bimodule category `M` from `A`
to `B`: the functor `b ↦ X ⊙ᵣ b` preserves finite limits, since the action of a finite tensor
category is exact in the acting variable, so it has a left adjoint. -/
noncomputable def dualOpInternalCoHom (X Y : M.carrier) : CoHom B.carrier X Y :=
  haveI : Limits.HasFiniteLimits M.carrier := by
    obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := k) (C := M.carrier)
    infer_instance
  haveI := B.preservesFiniteLimits_rightAction_flip_obj (IsLocallyFinite.abelian (k := k))
    M.rightAction_bilinear X
  Classical.choice (nonempty_coHom_of_preservesFiniteLimits
    (IsLocallyFinite.finite_hom (k := k)) M.rightAction_bilinear X Y)

/-- The internal co-Hom pairing of a finite bimodule category `M` from `A` to `B`, as a
balanced functor from `M.dualOp × M` to the identity bimodule category of `B`:
`(op X, Y) ↦ ⟨X, Y⟩`, balanced over `A` by the isomorphisms
`⟨ᘁa ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩`. -/
noncomputable def dualOpCohom :
    BalancedFunctor k A.carrier M.dualOp.carrier M.carrier (regular B).carrier :=
  CoHom.dualOpBalanced (A := A.carrier) (B := B.carrier) (M := M.carrier)
    M.rightAction_bilinear M.dualOpInternalCoHom

/-- For every `m` the functor `op X ↦ ⟨X, m⟩` on the dual of `M` commutes with the left
actions of `B`. -/
@[reducible]
noncomputable def dualOpCohomLeftLinear (m : M.carrier) :
    Functor.LeftLinear (M.dualOpCohom.functor.flip.obj m) B.carrier :=
  CoHom.dualOpLeftLinear (B := B.carrier) M.dualOpInternalCoHom m

/-- For every object `op X` of the dual of `M` the functor `m ↦ ⟨X, m⟩` commutes with the
right actions of `B`. -/
@[reducible]
noncomputable def dualOpCohomRightLinear (n : M.dualOp.carrier) :
    Functor.RightLinear (M.dualOpCohom.functor.obj n) B.carrier :=
  CoHom.rightLinear (B := B.carrier) M.rightAction_bilinear M.dualOpInternalCoHom (unop n)

attribute [local instance] dualOpCohomLeftLinear dualOpCohomRightLinear

/-- The left lineator `⟨X ⊙ᵣ ᘁb, m⟩ ⟶ b ⊗ ⟨X, m⟩` of the internal co-Hom pairing is the
isomorphism of the internal co-Homs for the chosen left dual. -/
theorem dualOpCohom_δₗ (m : M.carrier) (b : B.carrier) (n : M.dualOp.carrier) :
    δₗ (M.dualOpCohom.functor.flip.obj m) b n =
      (CoHom.leftLineator M.dualOpInternalCoHom (unop n) m b (ᘁb : B.carrier)).hom :=
  rfl

/-- The right lineator `⟨X, m ⊙ᵣ b⟩ ⟶ ⟨X, m⟩ ⊗ b` of the internal co-Hom pairing is the
lineator of the internal co-Hom functor. -/
theorem dualOpCohom_δᵣ (n : M.dualOp.carrier) (m : M.carrier) (b : B.carrier) :
    δᵣ (M.dualOpCohom.functor.obj n) m b = CoHom.sigma M.dualOpInternalCoHom (unop n) m b :=
  CoHom.δᵣ_rightLinear (B := B.carrier) M.rightAction_bilinear M.dualOpInternalCoHom (unop n)
    m b

/-- The internal co-Hom pairing of a finite bimodule category is a balanced functor of
bimodule categories: its linear structures are compatible with each other and with the
balancing. -/
theorem dualOpCohom_isBimoduleBalanced :
    M.dualOpCohom.IsBimoduleBalanced B.carrier B.carrier :=
  CoHom.dualOpBalanced_isBimoduleBalanced (A := A.carrier) (B := B.carrier) (M := M.carrier)
    M.rightAction_bilinear M.dualOpInternalCoHom

/-- For every `m` the functor `m' ↦ ⟨m, m'⟩` from `M` to `B` is left adjoint to the functor
`b ↦ m ⊙ᵣ b`: the defining adjunction of the internal co-Hom. -/
noncomputable def dualOpCohomAdj' (m : M.carrier) :
    M.dualOpCohom.functor.obj (op m) ⊣ (Composite.rightUnit M).functor.functor.obj m :=
  CoHom.adjunction M.dualOpInternalCoHom m

end FinBimodCat

end TensorCat
