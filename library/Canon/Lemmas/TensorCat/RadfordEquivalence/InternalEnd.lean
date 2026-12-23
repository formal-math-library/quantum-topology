/-
Morphisms to an algebra of internal endomorphisms, through the evaluation.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Distinguished.DoubleDualSwap

/-!
# Morphisms to the internal endomorphisms of an object

Let `C` act on `M` with internal morphisms `Hom(m, n)`. A morphism `X ⟶ Hom(m, n)` is determined by
its composite `X ⊙ m ⟶ n` with the evaluation, and a morphism `Z ⟶ c ⊗ Hom(m, n)` by its composite
`Z ⊙ m ⟶ c ⊙ n`.

An isomorphism `R ⊙ m ≅ L ⊙ m` and an exact pairing of `L` and `K` define a morphism
`K ⊗ R ⟶ Hom(m, m)`. For the algebra `Hom(𝟙, 𝟙)` of a tensor category, on which its enveloping
category acts, this is the mate of the isomorphism `(V ⊠ 𝟙) ⊗ Hom(𝟙, 𝟙) ≅ (𝟙 ⊠ V) ⊗ Hom(𝟙, 𝟙)`.

## Main results

* `CategoryTheory.MonoidalCategory.MonoidalLeftAction.pairingToInternalEnd`: the morphism
  `K ⊗ R ⟶ Hom(m, m)`.
* `CategoryTheory.MonoidalCategory.MonoidalLeftAction.coevaluation_pairingToInternalEnd`,
  `CategoryTheory.MonoidalCategory.MonoidalLeftAction.pairingToInternalEnd_mul`: its composites
  with a morphism `L ⊗ Hom(m, m) ⟶ R ⊗ Hom(m, m)` and with the multiplication of `Hom(m, m)`.
* `CategoryTheory.EnvelopingCategory.hopfFreeSwapBaseIso_hom_ev`: the isomorphism
  `(V ⊠ 𝟙) ⊗ Hom(𝟙, 𝟙) ≅ (𝟙 ⊠ V) ⊗ Hom(𝟙, 𝟙)` through the evaluation.
-/

universe w v₁ u₁ v₃ u₃

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction

open scoped RightMod

namespace MonoidalCategory.MonoidalLeftAction

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {M : Type u₃} [Category.{v₃} M]
  [MonoidalLeftAction C M] [HasInternalHom C M]

open Functor.LaxLeftLinear

/-- The morphism `X ⟶ Hom(m, n)` that corresponds to `g : X ⊙ m ⟶ n`, followed by the evaluation. -/
theorem homEquiv_actionHomLeft_ev {X : C} {m n : M} (g : X ⊙ₗ m ⟶ n) :
    (internalHomAdjunction C m).homEquiv X n g ⊵ₗ m ≫ internalHomEv C m n = g :=
  ((internalHomAdjunction C m).homEquiv_counit X n _).symm.trans (Equiv.symm_apply_apply _ g)

/-- Morphisms to `Hom(m, n)` with the same composite with the evaluation are equal. -/
theorem eq_of_actionHomLeft_ev {X : C} {m n : M} {f g : X ⟶ (internalHomFunctor C m).obj n}
    (h : f ⊵ₗ m ≫ internalHomEv C m n = g ⊵ₗ m ≫ internalHomEv C m n) : f = g :=
  ((internalHomAdjunction C m).homEquiv X n).symm.injective
    (((internalHomAdjunction C m).homEquiv_counit X n f).trans
      (h.trans ((internalHomAdjunction C m).homEquiv_counit X n g).symm))

theorem μₗ_actionHomLeft_ev (m : M) (c : C) (n : M) :
    μₗ (internalHomFunctor C m) c n ⊵ₗ m ≫ internalHomEv C m (c ⊙ₗ n) =
      (αₗ c ((internalHomFunctor C m).obj n) m).hom ≫ c ⊴ₗ internalHomEv C m n :=
  homEquiv_actionHomLeft_ev C _

/-- Morphisms to `c ⊗ Hom(m, n)` with the same composite with the evaluation are equal. -/
theorem eq_of_actionHomLeft_whisker_ev [RightRigidCategory C] {Z c : C} {m n : M}
    {f g : Z ⟶ c ⊗ (internalHomFunctor C m).obj n}
    (h : f ⊵ₗ m ≫ (αₗ c ((internalHomFunctor C m).obj n) m).hom ≫ c ⊴ₗ internalHomEv C m n =
      g ⊵ₗ m ≫ (αₗ c ((internalHomFunctor C m).obj n) m).hom ≫ c ⊴ₗ internalHomEv C m n) :
    f = g := by
  have h1 : f ≫ μₗ (internalHomFunctor C m) c n = g ≫ μₗ (internalHomFunctor C m) c n := by
    apply eq_of_actionHomLeft_ev
    rw [comp_actionHomLeft_assoc, comp_actionHomLeft_assoc, μₗ_actionHomLeft_ev, h]
  have h2 := μₗ_comp_internalHomLineatorInv C m c n
  have h3 := congrArg (fun x => x ≫ internalHomLineatorInv C m c n) h1
  have h4 : ∀ x : Z ⟶ c ⊗ (internalHomFunctor C m).obj n,
      (x ≫ μₗ (internalHomFunctor C m) c n) ≫ internalHomLineatorInv C m c n = x := fun x => by
    rw [Category.assoc]; erw [h2, Category.comp_id]
  exact (h4 f).symm.trans (h3.trans (h4 g))

/-- The morphism `K ⊗ R ⟶ Hom(m, m)` that corresponds to `K ⊙ (R ⊙ m) ≅ K ⊙ (L ⊙ m) ⟶ m`, by an
isomorphism `R ⊙ m ≅ L ⊙ m` and the evaluation of an exact pairing of `L` and `K`. -/
noncomputable def pairingToInternalEnd {L K R : C} [ExactPairing L K] {m : M}
    (β : R ⊙ₗ m ≅ L ⊙ₗ m) : K ⊗ R ⟶ (internalHomFunctor C m).obj m :=
  (internalHomAdjunction C m).homEquiv _ _
    ((αₗ K R m).hom ≫ K ⊴ₗ β.hom ≫ (αₗ K L m).inv ≫ ε_ L K ⊵ₗ m ≫ (λₗ m).hom)

theorem pairingToInternalEnd_ev {L K R : C} [ExactPairing L K] {m : M} (β : R ⊙ₗ m ≅ L ⊙ₗ m) :
    pairingToInternalEnd C (K := K) β ⊵ₗ m ≫ internalHomEv C m m =
      (αₗ K R m).hom ≫ K ⊴ₗ β.hom ≫ (αₗ K L m).inv ≫ ε_ L K ⊵ₗ m ≫ (λₗ m).hom :=
  homEquiv_actionHomLeft_ev C _

theorem one_actionHomLeft_ev (m : M) :
    (MonObj.one : 𝟙_ C ⟶ (internalHomFunctor C m).obj m) ⊵ₗ m ≫ internalHomEv C m m =
      (λₗ m).hom :=
  homEquiv_actionHomLeft_ev C _

theorem mul_actionHomLeft_ev (m : M) :
    (MonObj.mul : (internalHomFunctor C m).obj m ⊗ (internalHomFunctor C m).obj m ⟶
        (internalHomFunctor C m).obj m) ⊵ₗ m ≫ internalHomEv C m m =
      (αₗ _ _ m).hom ≫ _ ⊴ₗ internalHomEv C m m ≫ internalHomEv C m m :=
  homEquiv_actionHomLeft_ev C _

theorem unit_actionHomLeft_ev (c : C) (m : M) :
    ((ρ_ c).inv ≫ c ◁ (MonObj.one : 𝟙_ C ⟶ (internalHomFunctor C m).obj m)) ⊵ₗ m ≫
        (αₗ _ _ _).hom ≫ c ⊴ₗ internalHomEv C m m = 𝟙 _ := by
  rw [comp_actionHomLeft_assoc, whiskerLeft_actionHomLeft_assoc, Iso.inv_hom_id_assoc,
    ← actionHomRight_comp, one_actionHomLeft_ev, ← rightUnitor_actionHom, inv_hom_actionHomLeft]

omit [HasInternalHom C M] in
/-- The zigzag identity of an exact pairing of `L` and `K`, acting on `n`. -/
theorem actionZigzag_of_exactPairing (L K : C) [ExactPairing L K] (n : M) :
    (λₗ (L ⊙ₗ n)).inv ≫ η_ L K ⊵ₗ (L ⊙ₗ n) ≫ (αₗ L K (L ⊙ₗ n)).hom ≫
      L ⊴ₗ ((αₗ K L n).inv ≫ ε_ L K ⊵ₗ n ≫ (λₗ n).hom) = 𝟙 _ :=
  letI : HasRightDual L := ⟨K⟩
  actionZigzag C L n

variable {L K R : C} [ExactPairing L K] {m : M} (β : R ⊙ₗ m ≅ L ⊙ₗ m)

/-- The morphism `K ⊗ R ⟶ Hom(m, m)` is the mate of the inverse of a morphism
`ρ : L ⊗ Hom(m, m) ⟶ R ⊗ Hom(m, m)` that is the isomorphism `L ⊙ m ≅ R ⊙ m` through the
evaluation. -/
theorem coevaluation_pairingToInternalEnd [RightRigidCategory C]
    (ρ : L ⊗ (internalHomFunctor C m).obj m ⟶ R ⊗ (internalHomFunctor C m).obj m)
    (hρ : ρ ⊵ₗ m ≫ (αₗ _ _ _).hom ≫ R ⊴ₗ internalHomEv C m m =
      (αₗ _ _ _).hom ≫ L ⊴ₗ internalHomEv C m m ≫ β.inv) :
    (λ_ R).inv ≫ η_ L K ▷ R ≫ (α_ L K R).hom ≫ L ◁ pairingToInternalEnd C β ≫ ρ =
      (ρ_ R).inv ≫ R ◁ (MonObj.one : 𝟙_ C ⟶ (internalHomFunctor C m).obj m) := by
  apply eq_of_actionHomLeft_whisker_ev
  rw [unit_actionHomLeft_ev]
  simp only [comp_actionHomLeft, Category.assoc]
  rw [hρ, whiskerLeft_actionHomLeft_assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc,
    pairingToInternalEnd_ev]
  have h1 : (λ_ R).inv ⊵ₗ m ≫ (αₗ (𝟙_ C) R m).hom = (λₗ (R ⊙ₗ m)).inv := by
    rw [← cancel_mono (λₗ (R ⊙ₗ m)).hom, Category.assoc, ← leftUnitor_actionHom,
      inv_hom_actionHomLeft, Iso.inv_hom_id]
  have h2 : (αₗ L K (R ⊙ₗ m)).hom ≫ L ⊴ₗ K ⊴ₗ β.hom =
      (L ⊗ K) ⊴ₗ β.hom ≫ (αₗ L K (L ⊙ₗ m)).hom := by
    rw [tensor_actionHomRight]; simp
  have h3 := actionUnitIso_inv_naturality (C := C) β.hom
  have h0 : (η_ L K ▷ R) ⊵ₗ m ≫ (αₗ (L ⊗ K) R m).hom =
      (αₗ (𝟙_ C) R m).hom ≫ η_ L K ⊵ₗ (R ⊙ₗ m) := by
    rw [whiskerRight_actionHomLeft]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [actionHomRight_comp, Category.assoc, associator_actionHom_assoc, reassoc_of% h0,
    reassoc_of% h1, actionHomRight_comp_assoc, reassoc_of% h2,
    ← action_exchange_assoc, reassoc_of% h3]
  have h4 := actionZigzag_of_exactPairing C L K m
  rw [reassoc_of% h4]
  exact β.hom_inv_id

/-- The product in `Hom(m, m)` of `K ⊗ R' ⟶ K ⊗ R ⟶ Hom(m, m)` with the second factor of a morphism
`c : L' ⟶ R' ⊗ Hom(m, m)` is the unit at the pairing of `K` with `l : L' ⟶ L`, if `l` is the
composite of `c`, `r` and the isomorphism `R ⊙ m ≅ L ⊙ m` through the evaluation. -/
theorem pairingToInternalEnd_mul {L' R' : C}
    (c : L' ⟶ R' ⊗ (internalHomFunctor C m).obj m) (r : R' ⟶ R) (l : L' ⟶ L)
    (h : (c ⊵ₗ m ≫ (αₗ _ _ _).hom ≫ R' ⊴ₗ internalHomEv C m m) ≫ r ⊵ₗ m ≫ β.hom = l ⊵ₗ m) :
    K ◁ c ≫ (α_ _ _ _).inv ≫ (K ◁ r ≫ pairingToInternalEnd C β) ▷ _ ≫
        (MonObj.mul : (internalHomFunctor C m).obj m ⊗ (internalHomFunctor C m).obj m ⟶ _) =
      K ◁ l ≫ ε_ L K ≫ (MonObj.one : 𝟙_ C ⟶ (internalHomFunctor C m).obj m) := by
  apply eq_of_actionHomLeft_ev
  have h1 : ∀ {X Y : C} (f : X ⟶ Y) (Z : C), (f ▷ Z) ⊵ₗ m ≫ (αₗ Y Z m).hom =
      (αₗ X Z m).hom ≫ f ⊵ₗ (Z ⊙ₗ m) := fun f Z => by
    rw [whiskerRight_actionHomLeft]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h2 : (K ◁ r) ⊵ₗ m ≫ (αₗ K R m).hom = (αₗ K R' m).hom ≫ K ⊴ₗ r ⊵ₗ m := by
    rw [whiskerLeft_actionHomLeft]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h3 : (K ◁ c) ⊵ₗ m ≫ (αₗ K _ m).hom = (αₗ K L' m).hom ≫ K ⊴ₗ c ⊵ₗ m := by
    rw [whiskerLeft_actionHomLeft]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h4 : (α_ K R' ((internalHomFunctor C m).obj m)).inv ⊵ₗ m ≫ (αₗ (K ⊗ R') _ m).hom ≫
      (αₗ K R' _).hom = (αₗ K _ m).hom ≫ K ⊴ₗ (αₗ R' _ m).hom := by
    rw [← associator_actionHom, ← comp_actionHomLeft_assoc, Iso.inv_hom_id, id_actionHomLeft,
      Category.id_comp]
  have h5 : (K ⊗ R') ⊴ₗ internalHomEv C m m ≫ (αₗ K R' m).hom =
      (αₗ K R' _).hom ≫ K ⊴ₗ R' ⊴ₗ internalHomEv C m m := by
    rw [tensor_actionHomRight]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [comp_actionHomLeft, Category.assoc]
  rw [one_actionHomLeft_ev, mul_actionHomLeft_ev,
    reassoc_of% (h1 (K ◁ r ≫ pairingToInternalEnd C β)), ← action_exchange_assoc,
    comp_actionHomLeft_assoc, pairingToInternalEnd_ev, reassoc_of% h2,
    reassoc_of% h5, reassoc_of% h4, reassoc_of% h3]
  rw [← actionHomRight_comp_assoc, ← actionHomRight_comp_assoc, ← actionHomRight_comp_assoc,
    ← actionHomRight_comp_assoc, Category.assoc, Category.assoc, Category.assoc]
  rw [Category.assoc, Category.assoc] at h
  rw [h, whiskerLeft_actionHomLeft_assoc]

end MonoidalCategory.MonoidalLeftAction

namespace EnvelopingCategory

variable {k : Type w} [Field k] {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P] {E : EnvelopingCategory k T P}
  [MonoidalLeftAction P T]
  (φ : E.tensor ⋙ (Functor.whiskeringRight T P (T ⥤ T)).obj (curriedAction P T) ≅
      curriedTensor T ⋙ Functor.whiskeringLeft T T T ⋙
        (Functor.whiskeringLeft T (T ⥤ T) (T ⥤ T)).obj (curriedTensor T).flip)

section Swap

variable [MonoidalLeftAction.HasInternalHom P T] [RightRigidCategory P]

attribute [local instance] internalHomModFunctorLeftLinear

/-- The isomorphism `(V ⊠ 𝟙) ⊗ A ≅ (𝟙 ⊠ V) ⊗ A` through the evaluation of `A = Hom(𝟙, 𝟙)`. -/
theorem hopfFreeSwapBaseIso_hom_ev (V : T) :
    (DualDistinguishedObject.hopfFreeSwapBaseIso φ V).hom ⊵ₗ 𝟙_ T ≫ (αₗ _ _ _).hom ≫
        _ ⊴ₗ internalHomEv P (𝟙_ T) (𝟙_ T) =
      (αₗ _ _ _).hom ≫ _ ⊴ₗ internalHomEv P (𝟙_ T) (𝟙_ T) ≫
        (leftActionUnitIso φ V).hom ≫ (rightActionUnitIso φ V).inv := by
  have h1 := μₗ_actionHomLeft_ev P (𝟙_ T) ((E.tensor.obj V).obj (𝟙_ T)) (𝟙_ T)
  have h2 := μₗ_actionHomLeft_ev P (𝟙_ T) ((E.tensor.obj (𝟙_ T)).obj V) (𝟙_ T)
  have h3 : (DualDistinguishedObject.hopfFreeSwapBaseIso φ V).hom ≫
      Functor.LaxLeftLinear.μₗ (internalHomFunctor P (𝟙_ T)) ((E.tensor.obj (𝟙_ T)).obj V) (𝟙_ T) =
      Functor.LaxLeftLinear.μₗ (internalHomFunctor P (𝟙_ T)) ((E.tensor.obj V).obj (𝟙_ T)) (𝟙_ T) ≫
        (internalHomFunctor P (𝟙_ T)).map
          ((leftActionUnitIso φ V).hom ≫ (rightActionUnitIso φ V).inv) := by
    have h := internalHomLineatorInv_comp_μₗ P (𝟙_ T) ((E.tensor.obj (𝟙_ T)).obj V) (𝟙_ T)
    have h' : (DualDistinguishedObject.hopfFreeSwapBaseIso φ V).hom =
        Functor.LaxLeftLinear.μₗ (internalHomFunctor P (𝟙_ T)) ((E.tensor.obj V).obj (𝟙_ T))
          (𝟙_ T) ≫
        (internalHomFunctor P (𝟙_ T)).map
          ((leftActionUnitIso φ V).hom ≫ (rightActionUnitIso φ V).inv) ≫
        internalHomLineatorInv P (𝟙_ T) ((E.tensor.obj (𝟙_ T)).obj V) (𝟙_ T) := rfl
    rw [h', Category.assoc, Category.assoc, h, Category.comp_id]
  have h4 := (internalHomAdjunction P (𝟙_ T)).counit_naturality
    ((leftActionUnitIso φ V).hom ≫ (rightActionUnitIso φ V).inv)
  rw [← h2, ← comp_actionHomLeft_assoc, h3, comp_actionHomLeft_assoc]
  refine (congrArg _ h4).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun x => x ≫ _) h1).trans
    (Category.assoc _ _ _))

end Swap

end EnvelopingCategory

end CategoryTheory
