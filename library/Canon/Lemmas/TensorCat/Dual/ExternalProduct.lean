/-
Existence of the external product of two finite bimodule categories.
-/
import Canon.Lemmas.TensorCat.Dual.DenseBimoduleFunctor
import Canon.Lemmas.TensorCat.Dual.ProductAction
import Canon.Lemmas.TensorCat.Dual.RexParameter
import Canon.Lemmas.TensorCat.Finite.DeligneExistence
import Canon.TensorCat.TC.Product

/-!
# The external product of finite bimodule categories

Let `M` be a finite bimodule category from `A₁` to `B₁` and `N` one from `A₂` to `B₂`, and
let the finite tensor categories `A` and `B` be presented as Deligne tensor products
`A₁ ⊠ A₂` and `B₁ ⊠ B₂`. A Deligne tensor product `P` of the underlying categories of `M`
and `N` is a finite bimodule category from `A` to `B`, presented as the external product of
`M` and `N`.

* `IsDeligneTensorProduct.exists_denseLeftActionFunctor`,
  `IsDeligneTensorProduct.exists_denseRightActionFunctor`: the functors
  `((a₁, a₂), (m, n)) ↦ (a₁ ⊙ₗ m) ⊠ (a₂ ⊙ₗ n)` and
  `((b₁, b₂), (m, n)) ↦ (m ⊙ᵣ b₁) ⊠ (n ⊙ᵣ b₂)` are right exact linear in each of their four
  variables, so they factor through functors `A × P → P` and `B × P → P`, right exact linear
  in each variable.
* `FinBimodCat.exists_externalProduct`: these functors are a left action of `A` and a right
  action of `B` on `P`, with associativity, unit and middle isomorphisms determined by
  those of `M` and `N` on the objects `m ⊠ n`, and `P` with these actions is an external
  product of `M` and `N`.

The actions and their coherence come from `TensorCat.DenseLeftActionData`,
`TensorCat.DenseRightActionData` and `TensorCat.DenseBimoduleData`, applied to the
componentwise actions of `A₁ × A₂` and `B₁ × B₂` on `M × N`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v

variable {k : Type w} [Field k]

attribute [local instance] prodLeftAction prodRightAction prodBimoduleCategory

section ActionFunctor

variable {A₁ : Type (v + 1)} [Category.{v} A₁] [Preadditive A₁] [Linear k A₁]
  [IsFiniteAbelian k A₁] [MonoidalCategory A₁]
variable {A₂ : Type (v + 1)} [Category.{v} A₂] [Preadditive A₂] [Linear k A₂]
  [IsFiniteAbelian k A₂] [MonoidalCategory A₂]
variable {A : Type (v + 1)} [Category.{v} A] [Preadditive A] [Linear k A]
variable {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
variable {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

/-- Let `U : A₁ × A₂ → A` and `T : M × N → P` be Deligne tensor products of finite linear
abelian categories, where `A₁` acts on the left on `M` and `A₂` on `N`, right exactly and
linearly in each variable. Then the functor `((a₁, a₂), (m, n)) ↦ T (a₁ ⊙ₗ m, a₂ ⊙ₗ n)`
factors through a functor `A × P → P`, right exact linear in each variable. -/
theorem IsDeligneTensorProduct.exists_denseLeftActionFunctor [MonoidalLeftAction A₁ M]
    [MonoidalLeftAction A₂ N] {U : A₁ × A₂ ⥤ A} {T : M ⥤ N ⥤ P}
    (hU : IsDeligneTensorProduct k (Functor.curry.obj U)) (hT : IsDeligneTensorProduct k T)
    (hM : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A₁ M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A₂ N)) :
    ∃ t : DenseLeftActionFunctor U (Functor.uncurry.obj T), IsRightExactBilinear k t.act := by
  let V := Functor.uncurry.obj T
  let F₀ : A₁ × A₂ ⥤ M × N ⥤ P :=
    MonoidalLeftAction.curriedAction (A₁ × A₂) (M × N) ⋙
      (Functor.whiskeringRight (M × N) (M × N) P).obj V
  have hF : ∀ x : A₁ × A₂, IsRightExactBilinear k (Functor.curry.obj (F₀.obj x)) := by
    intro x
    refine ⟨fun m => ?_, fun n => ?_⟩
    · refine IsRightExactLinear.of_iso
        (F := (MonoidalLeftAction.curriedAction A₂ N).obj x.2 ⋙ T.obj (x.1 ⊙ₗ m))
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun {n n'} f => ?_))
        ((hN.1 x.2).comp (hT.1.1 _))
      change (T.obj (x.1 ⊙ₗ m)).map (x.2 ⊴ₗ f) ≫ 𝟙 _ =
        𝟙 _ ≫ (T.map (x.1 ⊴ₗ 𝟙 m)).app (x.2 ⊙ₗ n) ≫ (T.obj (x.1 ⊙ₗ m)).map (x.2 ⊴ₗ f)
      rw [MonoidalLeftAction.actionHomRight_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp, Category.id_comp, Category.comp_id]
    · refine IsRightExactLinear.of_iso
        (F := (MonoidalLeftAction.curriedAction A₁ M).obj x.1 ⋙ T.flip.obj (x.2 ⊙ₗ n))
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun {m m'} f => ?_))
        ((hM.1 x.1).comp (hT.1.2 _))
      change (T.map (x.1 ⊴ₗ f)).app (x.2 ⊙ₗ n) ≫ 𝟙 _ =
        𝟙 _ ≫ (T.map (x.1 ⊴ₗ f)).app (x.2 ⊙ₗ n) ≫ (T.obj (x.1 ⊙ₗ m')).map (x.2 ⊴ₗ 𝟙 n)
      rw [MonoidalLeftAction.actionHomRight_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id]
  have hF' : ∀ y : M × N, IsRightExactBilinear k (Functor.curry.obj (F₀.flip.obj y)) := by
    intro y
    refine ⟨fun a₁ => ?_, fun a₂ => ?_⟩
    · refine IsRightExactLinear.of_iso
        (F := (MonoidalLeftAction.curriedAction A₂ N).flip.obj y.2 ⋙ T.obj (a₁ ⊙ₗ y.1))
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun {a a'} f => ?_))
        ((hN.2 y.2).comp (hT.1.1 _))
      change (T.obj (a₁ ⊙ₗ y.1)).map (f ⊵ₗ y.2) ≫ 𝟙 _ =
        𝟙 _ ≫ (T.map (𝟙 a₁ ⊵ₗ y.1)).app (a ⊙ₗ y.2) ≫ (T.obj (a₁ ⊙ₗ y.1)).map (f ⊵ₗ y.2)
      rw [MonoidalLeftAction.id_actionHomLeft, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp, Category.id_comp, Category.comp_id]
    · refine IsRightExactLinear.of_iso
        (F := (MonoidalLeftAction.curriedAction A₁ M).flip.obj y.1 ⋙ T.flip.obj (a₂ ⊙ₗ y.2))
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun {a a'} f => ?_))
        ((hM.2 y.1).comp (hT.1.2 _))
      change (T.map (f ⊵ₗ y.1)).app (a₂ ⊙ₗ y.2) ≫ 𝟙 _ =
        𝟙 _ ≫ (T.map (f ⊵ₗ y.1)).app (a₂ ⊙ₗ y.2) ≫ (T.obj (a' ⊙ₗ y.1)).map (𝟙 a₂ ⊵ₗ y.2)
      rw [MonoidalLeftAction.id_actionHomLeft, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id]
  obtain ⟨G, hG, ⟨e⟩⟩ := hU.exists_bifunctor_iso hT hT.abelian F₀ hF hF'
  rw [Functor.uncurry_obj_curry_obj] at e
  exact ⟨{  act := G
            φ := fun x y => (e.app x).app y
            φ_natural_left := fun f y => congrArg (fun t => t.app y) (e.hom.naturality f)
            φ_natural_right := fun x _ _ g => (e.hom.app x).naturality g }, hG⟩

/-- Let `U : B₁ × B₂ → B` and `T : M × N → P` be Deligne tensor products of finite linear
abelian categories, where `B₁` acts on the right on `M` and `B₂` on `N`, right exactly and
linearly in each variable. Then the functor `((b₁, b₂), (m, n)) ↦ T (m ⊙ᵣ b₁, n ⊙ᵣ b₂)`
factors through a functor `B × P → P`, right exact linear in each variable. -/
theorem IsDeligneTensorProduct.exists_denseRightActionFunctor [MonoidalRightAction A₁ M]
    [MonoidalRightAction A₂ N] {U : A₁ × A₂ ⥤ A} {T : M ⥤ N ⥤ P}
    (hU : IsDeligneTensorProduct k (Functor.curry.obj U)) (hT : IsDeligneTensorProduct k T)
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction A₁ M))
    (hN : IsRightExactBilinear k (MonoidalRightAction.curriedAction A₂ N)) :
    ∃ t : DenseRightActionFunctor U (Functor.uncurry.obj T), IsRightExactBilinear k t.act := by
  let V := Functor.uncurry.obj T
  let F₀ : A₁ × A₂ ⥤ M × N ⥤ P :=
    MonoidalRightAction.curriedAction (A₁ × A₂) (M × N) ⋙
      (Functor.whiskeringRight (M × N) (M × N) P).obj V
  have hF : ∀ x : A₁ × A₂, IsRightExactBilinear k (Functor.curry.obj (F₀.obj x)) := by
    intro x
    refine ⟨fun m => ?_, fun n => ?_⟩
    · refine IsRightExactLinear.of_iso
        (F := (MonoidalRightAction.curriedAction A₂ N).obj x.2 ⋙ T.obj (m ⊙ᵣ x.1))
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun {n n'} f => ?_))
        ((hN.1 x.2).comp (hT.1.1 _))
      change (T.obj (m ⊙ᵣ x.1)).map (f ⊵ᵣ x.2) ≫ 𝟙 _ =
        𝟙 _ ≫ (T.map (𝟙 m ⊵ᵣ x.1)).app (n ⊙ᵣ x.2) ≫ (T.obj (m ⊙ᵣ x.1)).map (f ⊵ᵣ x.2)
      rw [MonoidalRightAction.id_actionHomLeft, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp, Category.id_comp, Category.comp_id]
    · refine IsRightExactLinear.of_iso
        (F := (MonoidalRightAction.curriedAction A₁ M).obj x.1 ⋙ T.flip.obj (n ⊙ᵣ x.2))
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun {m m'} f => ?_))
        ((hM.1 x.1).comp (hT.1.2 _))
      change (T.map (f ⊵ᵣ x.1)).app (n ⊙ᵣ x.2) ≫ 𝟙 _ =
        𝟙 _ ≫ (T.map (f ⊵ᵣ x.1)).app (n ⊙ᵣ x.2) ≫ (T.obj (m' ⊙ᵣ x.1)).map (𝟙 n ⊵ᵣ x.2)
      rw [MonoidalRightAction.id_actionHomLeft, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id]
  have hF' : ∀ y : M × N, IsRightExactBilinear k (Functor.curry.obj (F₀.flip.obj y)) := by
    intro y
    refine ⟨fun a₁ => ?_, fun a₂ => ?_⟩
    · refine IsRightExactLinear.of_iso
        (F := (MonoidalRightAction.curriedAction A₂ N).flip.obj y.2 ⋙ T.obj (y.1 ⊙ᵣ a₁))
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun {a a'} f => ?_))
        ((hN.2 y.2).comp (hT.1.1 _))
      change (T.obj (y.1 ⊙ᵣ a₁)).map (y.2 ⊴ᵣ f) ≫ 𝟙 _ =
        𝟙 _ ≫ (T.map (y.1 ⊴ᵣ 𝟙 a₁)).app (y.2 ⊙ᵣ a) ≫ (T.obj (y.1 ⊙ᵣ a₁)).map (y.2 ⊴ᵣ f)
      rw [MonoidalRightAction.actionHomRight_id, CategoryTheory.Functor.map_id,
        NatTrans.id_app, Category.id_comp, Category.id_comp, Category.comp_id]
    · refine IsRightExactLinear.of_iso
        (F := (MonoidalRightAction.curriedAction A₁ M).flip.obj y.1 ⋙ T.flip.obj (y.2 ⊙ᵣ a₂))
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun {a a'} f => ?_))
        ((hM.2 y.1).comp (hT.1.2 _))
      change (T.map (y.1 ⊴ᵣ f)).app (y.2 ⊙ᵣ a₂) ≫ 𝟙 _ =
        𝟙 _ ≫ (T.map (y.1 ⊴ᵣ f)).app (y.2 ⊙ᵣ a₂) ≫ (T.obj (y.1 ⊙ᵣ a')).map (y.2 ⊴ᵣ 𝟙 a₂)
      rw [MonoidalRightAction.actionHomRight_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id]
  obtain ⟨G, hG, ⟨e⟩⟩ := hU.exists_bifunctor_iso hT hT.abelian F₀ hF hF'
  rw [Functor.uncurry_obj_curry_obj] at e
  exact ⟨{  act := G
            φ := fun y x => (e.app x).app y
            φ_natural_left := fun g x => (e.hom.app x).naturality g
            φ_natural_right := fun y _ _ f => congrArg (fun t => t.app y) (e.hom.naturality f) },
    hG⟩

end ActionFunctor

section Bundled

variable {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, v + 1} k}

/-- Existence of the external product of finite bimodule categories: for finite bimodule
categories `M`, from `A₁` to `B₁`, and `N`, from `A₂` to `B₂`, and presentations of `A` as
`A₁ ⊠ A₂` and of `B` as `B₁ ⊠ B₂`, there is a finite bimodule category from `A` to `B`
presented as the product of `M` and `N`. Its underlying category is a Deligne tensor
product of `M` and `N`; the actions and the middle associator are determined by their values
on the objects `m ⊠ n`. -/
theorem FinBimodCat.exists_externalProduct (M : FinBimodCat k A₁ B₁) (N : FinBimodCat k A₂ B₂)
    (TA : FinTensorCat.Product A₁ A₂ A) (TB : FinTensorCat.Product B₁ B₂ B) :
    ∃ P : FinBimodCat k A B, Nonempty (FinBimodCat.ExternalProduct M N TA TB P) := by
  obtain ⟨P, _, _, _, T, hP, hT⟩ :=
    IsFiniteAbelian.exists_isDeligneTensorProduct (k := k) M.carrier N.carrier
  obtain ⟨tL, htL⟩ := TA.isDeligneTensorProduct.exists_denseLeftActionFunctor hT
    M.leftAction_bilinear N.leftAction_bilinear
  obtain ⟨tR, htR⟩ := TB.isDeligneTensorProduct.exists_denseRightActionFunctor hT
    M.rightAction_bilinear N.rightAction_bilinear
  have hU₁ : IsRexDense k TA.functor := by
    have h := TA.isDeligneTensorProduct.isRexDense
    rwa [Functor.uncurry_obj_curry_obj] at h
  have hU₂ : IsRexDense k TB.functor := by
    have h := TB.isDeligneTensorProduct.isRexDense
    rwa [Functor.uncurry_obj_curry_obj] at h
  have hV := hT.isRexDense
  let dL := tL.denseLeftActionData hU₁ hV hT.abelian A.tensor_bilinear htL
  let dR := tR.denseRightActionData hU₂ hV hT.abelian B.tensor_bilinear htR
  let _ : MonoidalLeftAction A.carrier P := dL.monoidalLeftAction
  let _ : MonoidalRightAction B.carrier P := dR.monoidalRightAction
  let dB : DenseBimoduleData TA.functor TB.functor (Functor.uncurry.obj T) :=
    tL.denseBimoduleData tR hU₁ hU₂ hV hT.abelian A.tensor_bilinear B.tensor_bilinear htL htR
  let _ : BimoduleCategory A.carrier B.carrier P := dB.bimoduleCategory
  refine ⟨{ carrier := P
            isFiniteAbelian := hP
            leftAction_bilinear := htL
            rightAction_bilinear := htR }, ⟨?_⟩⟩
  exact
    { functor := T
      isDeligneTensorProduct := hT
      leftIso := fun a₁ a₂ m n => (tL.φ (a₁, a₂) (m, n)).symm
      rightIso := fun m n b₁ b₂ => (tR.φ (m, n) (b₁, b₂)).symm
      leftIso_naturality := fun f₁ f₂ g h =>
        (Category.assoc _ _ _).symm.trans (tL.φ_inv_naturality (Prod.mkHom f₁ f₂) (Prod.mkHom g h))
      rightIso_naturality := fun g h f₁ f₂ =>
        (Category.assoc _ _ _).symm.trans (tR.φ_inv_naturality (Prod.mkHom g h) (Prod.mkHom f₁ f₂))
      leftIso_associativity := fun a₁ a₁' a₂ a₂' m n =>
        (Category.assoc _ _ _).symm.trans
          (dL.actionAssocIso_inv_app_comp (a₁, a₂) (a₁', a₂') (m, n))
      leftIso_unitality := fun m n => dL.actionUnitIso_inv_app_comp (m, n)
      rightIso_associativity := fun m n b₁ b₁' b₂ b₂' =>
        (Category.assoc _ _ _).symm.trans
          (dR.actionAssocIso_inv_app_comp (m, n) (b₁, b₂) (b₁', b₂'))
      rightIso_unitality := fun m n => dR.actionUnitIso_inv_app_comp (m, n)
      middle := fun a₁ a₂ m n b₁ b₂ =>
        (Category.assoc _ _ _).symm.trans (dB.middle_inv_app (a₁, a₂) (m, n) (b₁, b₂)) }

end Bundled

end TensorCat
