import Canon.Models.KarCondensates

universe w v u

namespace KarCondensation

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

namespace CondBimod

variable {P Q R : KarObj B}

/-- The mirror of `relIdem M N` on `M.X ≫ N.X`: the left coaction of `N` followed by the right
action of `M`. -/
def mirror (M : CondBimod P Q) (N : CondBimod Q R) : M.X ≫ N.X ⟶ M.X ≫ N.X :=
  M.X ◁ N.coactL ≫ (α_ M.X Q.e N.X).inv ≫ M.actR ▷ N.X

/-- `relIdem` followed by its mirror is `relIdem`: the print's `ǫ` on `m₁m₂`, the restriction
of `ǫ₁ǫ₂`, is `relIdem M N`. -/
theorem relIdem_comp_mirror (M : CondBimod P Q) (N : CondBimod Q R) :
    relIdem M N ≫ mirror M N = relIdem M N := by
  calc relIdem M N ≫ mirror M N
      = M.coactR ▷ N.X ≫ (α_ M.X Q.e N.X).hom ≫ M.X ◁ (N.actL ≫ N.coactL) ≫
          (α_ M.X Q.e N.X).inv ≫ M.actR ▷ N.X := by
        unfold relIdem mirror
        bicategory
    _ = M.coactR ▷ N.X ≫ (α_ M.X Q.e N.X).hom ≫ M.X ◁ (Q.m.comul ▷ N.X) ≫
          M.X ◁ (α_ Q.e Q.e N.X).hom ≫ (α_ M.X Q.e (Q.e ≫ N.X)).inv ≫
          ((M.X ≫ Q.e) ◁ N.actL ≫ M.actR ▷ N.X) := by
        rw [actL_coactL_comul]
        bicategory
    _ = M.coactR ▷ N.X ≫ (α_ M.X Q.e N.X).hom ≫ M.X ◁ (Q.m.comul ▷ N.X) ≫
          M.X ◁ (α_ Q.e Q.e N.X).hom ≫ (α_ M.X Q.e (Q.e ≫ N.X)).inv ≫
          (M.actR ▷ (Q.e ≫ N.X) ≫ M.X ◁ N.actL) := by
        rw [whisker_exchange]
    _ = (M.coactR ≫ M.X ◁ Q.m.comul ≫ (α_ M.X Q.e Q.e).inv ≫ M.actR ▷ Q.e) ▷ N.X ≫
          (α_ M.X Q.e N.X).hom ≫ M.X ◁ N.actL := by
        bicategory
    _ = relIdem M N := by
        rw [← actR_coactR_comul, ← Category.assoc M.coactR, M.coactR_actR, Category.id_comp]
        rfl

/-- `relIdem` followed by its mirror is the mirror. -/
theorem relIdem_comp_mirror_eq_mirror (M : CondBimod P Q) (N : CondBimod Q R) :
    relIdem M N ≫ mirror M N = mirror M N := by
  calc relIdem M N ≫ mirror M N
      = M.coactR ▷ N.X ≫ (α_ M.X Q.e N.X).hom ≫ M.X ◁ (N.actL ≫ N.coactL) ≫
          (α_ M.X Q.e N.X).inv ≫ M.actR ▷ N.X := by
        unfold relIdem mirror
        bicategory
    _ = (M.coactR ▷ N.X ≫ (M.X ≫ Q.e) ◁ N.coactL) ≫ (α_ M.X Q.e (Q.e ≫ N.X)).hom ≫
          M.X ◁ (α_ Q.e Q.e N.X).inv ≫ M.X ◁ (Q.m.mul ▷ N.X) ≫ (α_ M.X Q.e N.X).inv ≫
          M.actR ▷ N.X := by
        rw [actL_coactL]
        bicategory
    _ = (M.X ◁ N.coactL ≫ M.coactR ▷ (Q.e ≫ N.X)) ≫ (α_ M.X Q.e (Q.e ≫ N.X)).hom ≫
          M.X ◁ (α_ Q.e Q.e N.X).inv ≫ M.X ◁ (Q.m.mul ▷ N.X) ≫ (α_ M.X Q.e N.X).inv ≫
          M.actR ▷ N.X := by
        rw [← whisker_exchange]
    _ = M.X ◁ N.coactL ≫ (α_ M.X Q.e N.X).inv ≫
          (M.coactR ▷ Q.e ≫ (α_ M.X Q.e Q.e).hom ≫ M.X ◁ Q.m.mul ≫ M.actR) ▷ N.X := by
        bicategory
    _ = M.X ◁ N.coactL ≫ (α_ M.X Q.e N.X).inv ≫
          ((M.coactR ≫ M.actR) ▷ Q.e ≫ M.actR) ▷ N.X := by
        rw [M.actR_mul]
        bicategory
    _ = mirror M N := by
        rw [M.coactR_actR, id_whiskerRight, Category.id_comp]
        rfl

/-- **The print's idempotent is `relIdem`.** The right coaction of `M` followed by the left
action of `N` equals the left coaction of `N` followed by the right action of `M`. -/
theorem relIdem_eq_mirror (M : CondBimod P Q) (N : CondBimod Q R) :
    relIdem M N = M.X ◁ N.coactL ≫ (α_ M.X Q.e N.X).inv ≫ M.actR ▷ N.X :=
  (relIdem_comp_mirror M N).symm.trans (relIdem_comp_mirror_eq_mirror M N)

end CondBimod

namespace Condensate

variable [HomSplitting B] {P : KarObj B} (E : CondBimod P P)
  (Em : CondensationMonad (B := KarObj B) (X := P) E)

/-- `mulB` commutes with the left coaction of its first factor. -/
theorem mulB_coactL : mulB E Em ≫ E.coactL =
    E.coactL ▷ E.X ≫ (α_ P.e E.X E.X).hom ≫ P.e ◁ mulB E Em := by
  calc mulB E Em ≫ E.coactL
      = E.coactL ▷ E.X ≫ (E.actL ▷ E.X ≫ mulB E Em) ≫ E.coactL := by
        rw [Category.assoc, ← comp_whiskerRight_assoc, E.coactL_actL, id_whiskerRight,
          Category.id_comp]
    _ = E.coactL ▷ E.X ≫ (α_ P.e E.X E.X).hom ≫ (P.e ◁ mulB E Em ≫ P.m.comul ▷ E.X) ≫
          (α_ P.e P.e E.X).hom ≫ P.e ◁ E.actL := by
        rw [← actL_mulB]
        simp only [Category.assoc]
        rw [E.actL_coactL_comul]
    _ = E.coactL ▷ E.X ≫ (α_ P.e E.X E.X).hom ≫ (P.m.comul ▷ (E.X ≫ E.X) ≫
          (P.e ≫ P.e) ◁ mulB E Em) ≫ (α_ P.e P.e E.X).hom ≫ P.e ◁ E.actL := by
        rw [whisker_exchange]
    _ = E.coactL ▷ E.X ≫ (α_ P.e E.X E.X).hom ≫ P.m.comul ▷ (E.X ≫ E.X) ≫
          (α_ P.e P.e (E.X ≫ E.X)).hom ≫ P.e ◁ (P.e ◁ mulB E Em ≫ E.actL) := by
        bicategory
    _ = E.coactL ▷ E.X ≫ (α_ P.e E.X E.X).hom ≫ P.m.comul ▷ (E.X ≫ E.X) ≫
          (α_ P.e P.e (E.X ≫ E.X)).hom ≫
          P.e ◁ ((α_ P.e E.X E.X).inv ≫ E.actL ▷ E.X ≫ mulB E Em) := by
        rw [mulB_actL]
    _ = (E.coactL ≫ P.m.comul ▷ E.X ≫ (α_ P.e P.e E.X).hom ≫ P.e ◁ E.actL) ▷ E.X ≫
          (α_ P.e E.X E.X).hom ≫ P.e ◁ mulB E Em := by
        bicategory
    _ = E.coactL ▷ E.X ≫ (α_ P.e E.X E.X).hom ≫ P.e ◁ mulB E Em := by
        rw [← E.actL_coactL_comul, ← Category.assoc E.coactL, E.coactL_actL, Category.id_comp]

/-- The multiplication of the product condensation monad on `P.e ≫ E.X`: the left action of
`E` absorbs the inner `P.e`, then `mulB`. -/
noncomputable def productMul : (P.e ≫ E.X) ≫ (P.e ≫ E.X) ⟶ P.e ≫ E.X :=
  (α_ P.e E.X (P.e ≫ E.X)).hom ≫ P.e ◁ (E.X ◁ E.actL) ≫ P.e ◁ mulB E Em

/-- The comultiplication of the product condensation monad on `P.e ≫ E.X`: `comulB`, then the
left coaction of `E` on the second factor. -/
noncomputable def productComul : P.e ≫ E.X ⟶ (P.e ≫ E.X) ≫ (P.e ≫ E.X) :=
  P.e ◁ comulB E Em ≫ P.e ◁ (E.X ◁ E.coactL) ≫ (α_ P.e E.X (P.e ≫ E.X)).inv

/-- `productComul` is a section of `productMul`. -/
theorem productComul_mul : productComul E Em ≫ productMul E Em = 𝟙 (P.e ≫ E.X) := by
  calc productComul E Em ≫ productMul E Em
      = P.e ◁ (comulB E Em ≫ E.X ◁ (E.coactL ≫ E.actL) ≫ mulB E Em) := by
        unfold productComul productMul
        bicategory
    _ = 𝟙 (P.e ≫ E.X) := by
        rw [E.coactL_actL, whiskerLeft_id, Category.id_comp, comulB_mulB, whiskerLeft_id]

/-- `productMul` is associative. -/
theorem productMul_assoc :
    (α_ (P.e ≫ E.X) (P.e ≫ E.X) (P.e ≫ E.X)).inv ≫ productMul E Em ▷ (P.e ≫ E.X) ≫
      productMul E Em = (P.e ≫ E.X) ◁ productMul E Em ≫ productMul E Em := by
  have hL : (α_ (P.e ≫ E.X) (P.e ≫ E.X) (P.e ≫ E.X)).inv ≫ productMul E Em ▷ (P.e ≫ E.X) ≫
      productMul E Em = 𝟙 _ ⊗≫ P.e ◁ ((E.X ◁ E.actL) ▷ (P.e ≫ E.X) ≫
        (E.X ≫ E.X) ◁ E.actL) ⊗≫ P.e ◁ (E.X ◁ mulB E Em ≫ mulB E Em) ⊗≫ 𝟙 _ := by
    calc (α_ (P.e ≫ E.X) (P.e ≫ E.X) (P.e ≫ E.X)).inv ≫ productMul E Em ▷ (P.e ≫ E.X) ≫
          productMul E Em
        = 𝟙 _ ⊗≫ P.e ◁ ((E.X ◁ E.actL) ▷ (P.e ≫ E.X) ≫
            (mulB E Em ▷ (P.e ≫ E.X) ≫ E.X ◁ E.actL) ≫ mulB E Em) ⊗≫ 𝟙 _ := by
          unfold productMul
          bicategory
      _ = 𝟙 _ ⊗≫ P.e ◁ ((E.X ◁ E.actL) ▷ (P.e ≫ E.X) ≫
            ((E.X ≫ E.X) ◁ E.actL ≫ mulB E Em ▷ E.X) ≫ mulB E Em) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange (mulB E Em) E.actL]
      _ = 𝟙 _ ⊗≫ P.e ◁ ((E.X ◁ E.actL) ▷ (P.e ≫ E.X) ≫ (E.X ≫ E.X) ◁ E.actL) ⊗≫
            P.e ◁ (mulB E Em ▷ E.X ≫ mulB E Em) ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by
          rw [mulB_assoc_left]
          bicategory
  have hR : (P.e ≫ E.X) ◁ productMul E Em ≫ productMul E Em = 𝟙 _ ⊗≫
      P.e ◁ ((E.X ◁ E.actL) ▷ (P.e ≫ E.X) ≫ (E.X ≫ E.X) ◁ E.actL) ⊗≫
        P.e ◁ (E.X ◁ mulB E Em ≫ mulB E Em) ⊗≫ 𝟙 _ := by
    calc (P.e ≫ E.X) ◁ productMul E Em ≫ productMul E Em
        = 𝟙 _ ⊗≫ P.e ◁ E.X ◁ (P.e ◁ (E.X ◁ E.actL) ⊗≫
            ((α_ P.e E.X E.X).hom ≫ P.e ◁ mulB E Em ≫ E.actL)) ⊗≫ P.e ◁ mulB E Em ⊗≫ 𝟙 _ := by
          unfold productMul
          bicategory
      _ = 𝟙 _ ⊗≫ P.e ◁ E.X ◁ ((P.e ≫ E.X) ◁ E.actL ≫ E.actL ▷ E.X) ⊗≫
            P.e ◁ (E.X ◁ mulB E Em ≫ mulB E Em) ⊗≫ 𝟙 _ := by
          rw [actL_mulB]
          bicategory
      _ = _ := by
          rw [whisker_exchange E.actL E.actL]
          bicategory
  rw [hL, hR]

/-- `productComul` is a map of right modules (the Frobenius law on the right). -/
theorem productComul_frobenius_right :
    productComul E Em ▷ (P.e ≫ E.X) ≫ (α_ (P.e ≫ E.X) (P.e ≫ E.X) (P.e ≫ E.X)).hom ≫
      (P.e ≫ E.X) ◁ productMul E Em = productMul E Em ≫ productComul E Em := by
  calc productComul E Em ▷ (P.e ≫ E.X) ≫ (α_ (P.e ≫ E.X) (P.e ≫ E.X) (P.e ≫ E.X)).hom ≫
        (P.e ≫ E.X) ◁ productMul E Em
      = 𝟙 _ ⊗≫ P.e ◁ (comulB E Em ▷ (P.e ≫ E.X) ⊗≫ E.X ◁ ((E.coactL ▷ (P.e ≫ E.X) ≫
          (P.e ≫ E.X) ◁ E.actL) ⊗≫ P.e ◁ mulB E Em)) ⊗≫ 𝟙 _ := by
        unfold productComul productMul
        bicategory
    _ = 𝟙 _ ⊗≫ P.e ◁ (comulB E Em ▷ (P.e ≫ E.X) ⊗≫ E.X ◁ (E.X ◁ E.actL ≫
          (E.coactL ▷ E.X ≫ (α_ P.e E.X E.X).hom ≫ P.e ◁ mulB E Em))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange E.coactL E.actL]
        bicategory
    _ = 𝟙 _ ⊗≫ P.e ◁ ((comulB E Em ▷ (P.e ≫ E.X) ≫ (E.X ≫ E.X) ◁ E.actL) ⊗≫
          E.X ◁ mulB E Em ⊗≫ E.X ◁ E.coactL) ⊗≫ 𝟙 _ := by
        rw [← mulB_coactL]
        bicategory
    _ = 𝟙 _ ⊗≫ P.e ◁ (E.X ◁ E.actL ≫ (comulB E Em ▷ E.X ≫ (α_ E.X E.X E.X).hom ≫
          E.X ◁ mulB E Em) ≫ E.X ◁ E.coactL) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (comulB E Em) E.actL]
        bicategory
    _ = productMul E Em ≫ productComul E Em := by
        rw [comulB_frobenius_right]
        unfold productComul productMul
        bicategory

/-- `productComul` is a map of left modules (the Frobenius law on the left). -/
theorem productComul_frobenius_left :
    (P.e ≫ E.X) ◁ productComul E Em ≫ (α_ (P.e ≫ E.X) (P.e ≫ E.X) (P.e ≫ E.X)).inv ≫
      productMul E Em ▷ (P.e ≫ E.X) = productMul E Em ≫ productComul E Em := by
  calc (P.e ≫ E.X) ◁ productComul E Em ≫ (α_ (P.e ≫ E.X) (P.e ≫ E.X) (P.e ≫ E.X)).inv ≫
        productMul E Em ▷ (P.e ≫ E.X)
      = 𝟙 _ ⊗≫ P.e ◁ E.X ◁ (P.e ◁ comulB E Em ⊗≫ ((P.e ≫ E.X) ◁ E.coactL ≫
          E.actL ▷ (P.e ≫ E.X))) ⊗≫ P.e ◁ (mulB E Em ▷ (P.e ≫ E.X)) ⊗≫ 𝟙 _ := by
        unfold productComul productMul
        bicategory
    _ = 𝟙 _ ⊗≫ P.e ◁ E.X ◁ (P.e ◁ comulB E Em ≫ (α_ P.e E.X E.X).inv ≫ E.actL ▷ E.X) ⊗≫
          P.e ◁ ((E.X ≫ E.X) ◁ E.coactL ≫ mulB E Em ▷ (P.e ≫ E.X)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange E.actL E.coactL]
        bicategory
    _ = 𝟙 _ ⊗≫ P.e ◁ (E.X ◁ E.actL ≫ (E.X ◁ comulB E Em ≫ (α_ E.X E.X E.X).inv ≫
          mulB E Em ▷ E.X) ≫ E.X ◁ E.coactL) ⊗≫ 𝟙 _ := by
        rw [← comulB_actL, whisker_exchange (mulB E Em) E.coactL]
        bicategory
    _ = productMul E Em ≫ productComul E Em := by
        rw [comulB_frobenius_left]
        unfold productComul productMul
        bicategory

/-- **Our reading of the print's product condensation monad** `(X, eE)` (Gaiotto–Johnson-Freyd,
Theorem 2.3.11): the 1-morphism `P.e ≫ E.X` of `𝓑` is printed; the print gives no formula for
`mul` and `comul`; `P.m.mul` does not enter. -/
noncomputable def productMonad : CondensationMonad (P.e ≫ E.X) where
  mul := productMul E Em
  comul := productComul E Em
  mul_assoc := productMul_assoc E Em
  frobenius_right := productComul_frobenius_right E Em
  frobenius_left := productComul_frobenius_left E Em
  comul_mul := productComul_mul E Em

/-- **The printed condensate** `(P.obj, P.e ≫ E.X, productMonad)` of `Em`, an object of
`Kar(𝓑)`. -/
noncomputable def printedCondensate : KarObj B :=
  ⟨P.obj, P.e ≫ E.X, productMonad E Em⟩

/-- The left action `P.e ≫ E.X ⟶ E.X` is multiplicative from `productMonad` to `monadB`. -/
theorem productMul_actL : productMul E Em ≫ E.actL =
    (E.actL ▷ (P.e ≫ E.X) ≫ E.X ◁ E.actL) ≫ mulB E Em := by
  calc productMul E Em ≫ E.actL
      = (α_ P.e E.X (P.e ≫ E.X)).hom ≫ P.e ◁ (E.X ◁ E.actL) ≫
          ((α_ P.e E.X E.X).inv ≫ E.actL ▷ E.X ≫ mulB E Em) := by
        rw [mulB_actL]
        unfold productMul
        simp only [Category.assoc]
    _ = ((P.e ≫ E.X) ◁ E.actL ≫ E.actL ▷ E.X) ≫ mulB E Em := by
        bicategory
    _ = (E.actL ▷ (P.e ≫ E.X) ≫ E.X ◁ E.actL) ≫ mulB E Em := by
        rw [whisker_exchange]

/-- The left coaction `E.X ⟶ P.e ≫ E.X` is multiplicative from `monadB` to `productMonad`. -/
theorem coactL_productMul : (E.coactL ▷ E.X ≫ (P.e ≫ E.X) ◁ E.coactL) ≫ productMul E Em =
    mulB E Em ≫ E.coactL := by
  calc (E.coactL ▷ E.X ≫ (P.e ≫ E.X) ◁ E.coactL) ≫ productMul E Em
      = E.coactL ▷ E.X ≫ (α_ P.e E.X E.X).hom ≫ P.e ◁ (E.X ◁ (E.coactL ≫ E.actL)) ≫
          P.e ◁ mulB E Em := by
        unfold productMul
        bicategory
    _ = mulB E Em ≫ E.coactL := by
        rw [E.coactL_actL, whiskerLeft_id, whiskerLeft_id, Category.id_comp, mulB_coactL]

/-- The left action `P.e ≫ E.X ⟶ E.X` is comultiplicative from `productMonad` to `monadB`. -/
theorem productComul_actL : productComul E Em ≫ (E.actL ▷ (P.e ≫ E.X) ≫ E.X ◁ E.actL) =
    E.actL ≫ comulB E Em := by
  calc productComul E Em ≫ (E.actL ▷ (P.e ≫ E.X) ≫ E.X ◁ E.actL)
      = P.e ◁ comulB E Em ≫ (α_ P.e E.X E.X).inv ≫
          ((P.e ≫ E.X) ◁ E.coactL ≫ E.actL ▷ (P.e ≫ E.X)) ≫ E.X ◁ E.actL := by
        unfold productComul
        bicategory
    _ = P.e ◁ comulB E Em ≫ (α_ P.e E.X E.X).inv ≫
          (E.actL ▷ E.X ≫ E.X ◁ E.coactL) ≫ E.X ◁ E.actL := by
        rw [whisker_exchange E.actL E.coactL]
    _ = P.e ◁ comulB E Em ≫ (α_ P.e E.X E.X).inv ≫ E.actL ▷ E.X ≫
          E.X ◁ (E.coactL ≫ E.actL) := by
        bicategory
    _ = E.actL ≫ comulB E Em := by
        rw [E.coactL_actL, whiskerLeft_id, Category.comp_id, comulB_actL]

/-- `comulB` commutes with the left coaction of its first factor. -/
theorem coactL_comulB : E.coactL ≫ P.e ◁ comulB E Em =
    comulB E Em ≫ E.coactL ▷ E.X ≫ (α_ P.e E.X E.X).hom := by
  symm
  calc comulB E Em ≫ E.coactL ▷ E.X ≫ (α_ P.e E.X E.X).hom
      = (E.coactL ≫ E.actL ≫ comulB E Em) ≫ E.coactL ▷ E.X ≫ (α_ P.e E.X E.X).hom := by
        rw [← Category.assoc E.coactL, E.coactL_actL, Category.id_comp]
    _ = E.coactL ≫ P.e ◁ comulB E Em ≫ (α_ P.e E.X E.X).inv ≫
          (E.actL ≫ E.coactL) ▷ E.X ≫ (α_ P.e E.X E.X).hom := by
        rw [comulB_actL]
        simp only [Category.assoc, comp_whiskerRight]
    _ = E.coactL ≫ P.e ◁ comulB E Em ≫ (α_ P.e E.X E.X).inv ≫
          (P.m.comul ▷ E.X ≫ (α_ P.e P.e E.X).hom ≫ P.e ◁ E.actL) ▷ E.X ≫
          (α_ P.e E.X E.X).hom := by
        rw [E.actL_coactL_comul]
    _ = E.coactL ≫ (P.e ◁ comulB E Em ≫ P.m.comul ▷ (E.X ≫ E.X)) ≫
          (α_ P.e P.e (E.X ≫ E.X)).hom ≫ P.e ◁ ((α_ P.e E.X E.X).inv ≫ E.actL ▷ E.X) := by
        bicategory
    _ = E.coactL ≫ (P.m.comul ▷ E.X ≫ (P.e ≫ P.e) ◁ comulB E Em) ≫
          (α_ P.e P.e (E.X ≫ E.X)).hom ≫ P.e ◁ ((α_ P.e E.X E.X).inv ≫ E.actL ▷ E.X) := by
        rw [whisker_exchange P.m.comul (comulB E Em)]
    _ = (E.coactL ≫ P.m.comul ▷ E.X ≫ (α_ P.e P.e E.X).hom) ≫
          P.e ◁ (P.e ◁ comulB E Em ≫ (α_ P.e E.X E.X).inv ≫ E.actL ▷ E.X) := by
        bicategory
    _ = (E.coactL ≫ P.e ◁ E.coactL) ≫ P.e ◁ (E.actL ≫ comulB E Em) := by
        rw [← E.coactL_comul, ← comulB_actL]
    _ = E.coactL ≫ P.e ◁ comulB E Em := by
        rw [Category.assoc, ← whiskerLeft_comp, ← Category.assoc E.coactL, E.coactL_actL,
          Category.id_comp]

/-- The left coaction `E.X ⟶ P.e ≫ E.X` is comultiplicative from `monadB` to `productMonad`. -/
theorem coactL_productComul : E.coactL ≫ productComul E Em =
    comulB E Em ≫ (E.coactL ▷ E.X ≫ (P.e ≫ E.X) ◁ E.coactL) := by
  calc E.coactL ≫ productComul E Em
      = (E.coactL ≫ P.e ◁ comulB E Em) ≫ P.e ◁ (E.X ◁ E.coactL) ≫
          (α_ P.e E.X (P.e ≫ E.X)).inv := by
        unfold productComul
        simp only [Category.assoc]
    _ = (comulB E Em ≫ E.coactL ▷ E.X ≫ (α_ P.e E.X E.X).hom) ≫ P.e ◁ (E.X ◁ E.coactL) ≫
          (α_ P.e E.X (P.e ≫ E.X)).inv := by
        rw [coactL_comulB]
    _ = comulB E Em ≫ (E.coactL ▷ E.X ≫ (P.e ≫ E.X) ◁ E.coactL) := by
        bicategory

/-- **The condensate's monad is a retract of the printed one.** The left coaction
`E.X ⟶ P.e ≫ E.X` and the left action `P.e ≫ E.X ⟶ E.X` compose to `𝟙 E.X`; the action is
multiplicative and comultiplicative from `productMonad` to `monadB`, and the coaction is
multiplicative and comultiplicative from `monadB` to `productMonad`. -/
theorem monadB_retract_productMonad :
    E.coactL ≫ E.actL = 𝟙 E.X ∧
      (productMonad E Em).mul ≫ E.actL =
        (E.actL ▷ (P.e ≫ E.X) ≫ E.X ◁ E.actL) ≫ (monadB E Em).mul ∧
      (productMonad E Em).comul ≫ (E.actL ▷ (P.e ≫ E.X) ≫ E.X ◁ E.actL) =
        E.actL ≫ (monadB E Em).comul ∧
      (E.coactL ▷ E.X ≫ (P.e ≫ E.X) ◁ E.coactL) ≫ (productMonad E Em).mul =
        (monadB E Em).mul ≫ E.coactL ∧
      E.coactL ≫ (productMonad E Em).comul =
        (monadB E Em).comul ≫ (E.coactL ▷ E.X ≫ (P.e ≫ E.X) ◁ E.coactL) :=
  ⟨E.coactL_actL, productMul_actL E Em, productComul_actL E Em, coactL_productMul E Em,
    coactL_productComul E Em⟩

end Condensate

end KarCondensation

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
