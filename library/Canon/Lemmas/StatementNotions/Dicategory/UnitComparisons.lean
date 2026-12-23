/-
The comparisons that remove the unit from a threefold tensor product.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalUnit
import Canon.Lemmas.StatementNotions.Dicategory.Comparisons
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.Pentagonator

/-!
# Comparisons that remove the unit

In a threefold tensor product on the homotopy 2-category of a dicategory object, the unit can be
removed before and after the brackets are changed. The comparisons of the two ways, for the three
places of the unit, are natural in the other two factors and satisfy the axioms of a monoidal
bicategory.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.comparisonUnitors`: such comparisons, as 2-unitors.
* `StatementNotions.HomotopyTwoCategory.comparisonUnit`: the unit with its unitors and these
  2-unitors.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.HomotopyTwoCategory

open HomBicategory Smc

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

/-! ### Unitors of tensor products -/

section

variable {A : Type*} [Category A] [MonoidalCategory A] (x y : A)

/-- The left unitor of a tensor product, with tensor products of isomorphisms. -/
theorem leftUnitor_tensorHom :
    (λ_ x).hom ⊗ₘ 𝟙 y = (α_ (𝟙_ A) x y).hom ≫ (λ_ (x ⊗ y)).hom := by
  simp

/-- The triangle identity, with tensor products of isomorphisms. -/
theorem triangle_tensorHom :
    (ρ_ x).hom ⊗ₘ 𝟙 y = (α_ x (𝟙_ A) y).hom ≫ (𝟙 x ⊗ₘ (λ_ y).hom) := by
  simp

/-- The right unitor of a tensor product, with tensor products of isomorphisms. -/
theorem rightUnitor_tensorHom :
    (ρ_ (x ⊗ y)).hom = (α_ x y (𝟙_ A)).hom ≫ (𝟙 x ⊗ₘ (ρ_ y).hom) := by
  simp

end

section

variable {X Y : smc.{u, v}.Obj} {l : X ⟶ Y} {d e p q r s t : Y.carrier}

/-- The left unitor of a tensor product, for tensor decompositions. -/
theorem assocIso_cancelUnit (t₁ : p ≅ q ⊗ e) (t₂ : q ≅ l.toFunctor.obj (𝟙_ X.carrier) ⊗ d)
    (t₃ : r ≅ d ⊗ e) (t₄ : s ≅ l.toFunctor.obj (𝟙_ X.carrier) ⊗ r) :
    t₁.hom ≫ ((cancelUnit l t₂).hom ⊗ₘ 𝟙 e) ≫ t₃.inv =
      (assocIso t₁ t₂ t₄ t₃).hom ≫ (cancelUnit l t₄).hom := by
  simp [assocIso, cancelUnit, MonoidalCategory.whisker_exchange_assoc]

/-- A unit on the right is removed by the right unitor, for tensor decompositions. -/
theorem swapTensor_cancelUnit_hom (t₁ : p ≅ d ⊗ l.toFunctor.obj (𝟙_ X.carrier))
    (t₂ : q ≅ l.toFunctor.obj (𝟙_ X.carrier) ⊗ d) :
    (swapTensor t₁ t₂ ≪≫ cancelUnit l t₂).hom =
      t₁.hom ≫ d ◁ (unitComparison l).inv ≫ (ρ_ d).hom := by
  simp [swapTensor, cancelUnit, ← BraidedCategory.braiding_naturality_right_assoc]

variable {q' r' : Y.carrier}

/-- The triangle identity, for tensor decompositions. -/
theorem triangle_cancelUnit (t₁ : p ≅ q ⊗ e) (t₂ : q ≅ d ⊗ l.toFunctor.obj (𝟙_ X.carrier))
    (t₂' : q' ≅ l.toFunctor.obj (𝟙_ X.carrier) ⊗ d)
    (t₃ : r ≅ l.toFunctor.obj (𝟙_ X.carrier) ⊗ e) (t₄ : s ≅ d ⊗ r) (t₅ : t ≅ d ⊗ e) :
    t₁.hom ≫ ((swapTensor t₂ t₂' ≪≫ cancelUnit l t₂').hom ⊗ₘ 𝟙 e) ≫ t₅.inv =
      (assocIso t₁ t₂ t₄ t₃).hom ≫ t₄.hom ≫ (𝟙 d ⊗ₘ (cancelUnit l t₃).hom) ≫ t₅.inv := by
  rw [swapTensor_cancelUnit_hom]
  simp [assocIso, cancelUnit]

/-- The right unitor of a tensor product, for tensor decompositions. -/
theorem swapTensor_cancelUnit (t₁ : p ≅ t ⊗ l.toFunctor.obj (𝟙_ X.carrier))
    (t₁' : q ≅ l.toFunctor.obj (𝟙_ X.carrier) ⊗ t) (t₂ : t ≅ d ⊗ e)
    (t₃ : r ≅ e ⊗ l.toFunctor.obj (𝟙_ X.carrier)) (t₃' : r' ≅ l.toFunctor.obj (𝟙_ X.carrier) ⊗ e)
    (t₄ : s ≅ d ⊗ r) :
    (swapTensor t₁ t₁' ≪≫ cancelUnit l t₁').hom = (assocIso t₁ t₂ t₄ t₃).hom ≫
      t₄.hom ≫ (𝟙 d ⊗ₘ (swapTensor t₃ t₃' ≪≫ cancelUnit l t₃').hom) ≫ t₂.inv := by
  have k : (ρ_ t).hom = t₂.hom ▷ 𝟙_ _ ≫ (ρ_ (d ⊗ e)).hom ≫ t₂.inv := by simp
  rw [swapTensor_cancelUnit_hom, swapTensor_cancelUnit_hom, k,
    MonoidalCategory.whisker_exchange_assoc]
  simp [assocIso]

end

/-! ### Naturality -/

namespace IsComparison

open TensorAssociator TensorUnit

variable {C : Dicategory smc.{u, v}} {A B A' B' : HomotopyTwoCategory C} (f : A ⟶ A') (g : B ⟶ B')

/-- The comparisons that remove the unit in the first place are natural. -/
theorem left_naturality
    {x : (tensorAssociator C).tensorHom ((unitWithUnitors C).lApp A) (𝟙 B) ⟶
      (tensorAssociator C).assocApp (unitWithUnitors C).unit A B ≫ (unitWithUnitors C).lApp _}
    {x' : (tensorAssociator C).tensorHom ((unitWithUnitors C).lApp A') (𝟙 B') ⟶
      (tensorAssociator C).assocApp (unitWithUnitors C).unit A' B' ≫ (unitWithUnitors C).lApp _}
    (hx : IsComparison x) (hx' : IsComparison x') :
    (tensorAssociator C).tensorHom
          ((tensorAssociator C).tensorHom (𝟙 (unitWithUnitors C).unit) f) g ◁ x' ≫
        (pasteNat ((tensorAssociator C).assocNat (𝟙 (unitWithUnitors C).unit) f g)
          ((unitWithUnitors C).lNat ((tensorAssociator C).tensorHom f g))).hom =
      ((tensorAssociator C).tensorNat ((unitWithUnitors C).lNat f) (idNat g)).hom ≫
        x ▷ (tensorAssociator C).tensorHom f g := by
  rw [hx.eq ⟨isCoherent_eqToIso (leftUnitor_tensorHom A.cell B.cell) _ _⟩,
    hx'.eq ⟨isCoherent_eqToIso (leftUnitor_tensorHom A'.cell B'.cell) _ _⟩]
  exact Fits.modification
    ((fits_refl (isOver_leftUnitorOne f)).tensorNat (fits_idNat g))
    ((fits_refl (isOver_assocOneIso ((𝟙 (tensorUnit C) ×ₘ f) ×ₘ g))).paste
      (fits_refl (isOver_leftUnitorOne ((tensorAssociator C).tensorHom f g))))
    (leftUnitor_tensorHom _ _) (leftUnitor_tensorHom _ _) (assocIso_cancelUnit ..)

/-- The comparisons that remove the unit in the second place are natural. -/
theorem middle_naturality
    {x : (tensorAssociator C).tensorHom ((unitWithUnitors C).rApp A) (𝟙 B) ⟶
      (tensorAssociator C).assocApp A (unitWithUnitors C).unit B ≫
        (tensorAssociator C).tensorHom (𝟙 A) ((unitWithUnitors C).lApp B)}
    {x' : (tensorAssociator C).tensorHom ((unitWithUnitors C).rApp A') (𝟙 B') ⟶
      (tensorAssociator C).assocApp A' (unitWithUnitors C).unit B' ≫
        (tensorAssociator C).tensorHom (𝟙 A') ((unitWithUnitors C).lApp B')}
    (hx : IsComparison x) (hx' : IsComparison x') :
    (tensorAssociator C).tensorHom
          ((tensorAssociator C).tensorHom f (𝟙 (unitWithUnitors C).unit)) g ◁ x' ≫
        (pasteNat ((tensorAssociator C).assocNat f (𝟙 (unitWithUnitors C).unit) g)
          ((tensorAssociator C).tensorNat (idNat f) ((unitWithUnitors C).lNat g))).hom =
      ((tensorAssociator C).tensorNat ((unitWithUnitors C).rNat f) (idNat g)).hom ≫
        x ▷ (tensorAssociator C).tensorHom f g := by
  rw [hx.eq ⟨isCoherent_eqToIso (triangle_tensorHom A.cell B.cell) _ _⟩,
    hx'.eq ⟨isCoherent_eqToIso (triangle_tensorHom A'.cell B'.cell) _ _⟩]
  exact Fits.modification
    ((fits_refl (isOver_rightUnitorOne f)).tensorNat (fits_idNat g))
    ((fits_refl (isOver_assocOneIso ((f ×ₘ 𝟙 (tensorUnit C)) ×ₘ g))).paste
      ((fits_idNat f).tensorNat (fits_refl (isOver_leftUnitorOne g))))
    (triangle_tensorHom _ _) (triangle_tensorHom _ _) (triangle_cancelUnit ..)

/-- The comparisons that remove the unit in the third place are natural. -/
theorem right_naturality
    {x : (unitWithUnitors C).rApp ((tensorAssociator C).tensorObj A B) ⟶
      (tensorAssociator C).assocApp A B (unitWithUnitors C).unit ≫
        (tensorAssociator C).tensorHom (𝟙 A) ((unitWithUnitors C).rApp B)}
    {x' : (unitWithUnitors C).rApp ((tensorAssociator C).tensorObj A' B') ⟶
      (tensorAssociator C).assocApp A' B' (unitWithUnitors C).unit ≫
        (tensorAssociator C).tensorHom (𝟙 A') ((unitWithUnitors C).rApp B')}
    (hx : IsComparison x) (hx' : IsComparison x') :
    (tensorAssociator C).tensorHom
          ((tensorAssociator C).tensorHom f g) (𝟙 (unitWithUnitors C).unit) ◁ x' ≫
        (pasteNat ((tensorAssociator C).assocNat f g (𝟙 (unitWithUnitors C).unit))
          ((tensorAssociator C).tensorNat (idNat f) ((unitWithUnitors C).rNat g))).hom =
      ((unitWithUnitors C).rNat ((tensorAssociator C).tensorHom f g)).hom ≫
        x ▷ (tensorAssociator C).tensorHom f g := by
  rw [hx.eq ⟨isCoherent_eqToIso (rightUnitor_tensorHom A.cell B.cell) _ _⟩,
    hx'.eq ⟨isCoherent_eqToIso (rightUnitor_tensorHom A'.cell B'.cell) _ _⟩]
  exact Fits.modification
    (fits_refl (isOver_rightUnitorOne ((tensorAssociator C).tensorHom f g)))
    ((fits_refl (isOver_assocOneIso ((f ×ₘ g) ×ₘ 𝟙 (tensorUnit C)))).paste
      ((fits_idNat f).tensorNat (fits_refl (isOver_rightUnitorOne g))))
    (rightUnitor_tensorHom _ _) (rightUnitor_tensorHom _ _) (swapTensor_cancelUnit ..)

end IsComparison

section

open TensorAssociator TensorUnit

variable {C : Dicategory smc.{u, v}}

variable (C) in
/-- The pentagonator, in the form that monoidal bicategories take. -/
def bundledPentagonator : Pentagonator (tensorAssociator C) :=
  ⟨(pentagonator C).1, (pentagonator C).2⟩

instance {a b c d : HomotopyTwoCategory C} :
    IsComparison ((bundledPentagonator C).app a b c d).hom :=
  ⟨isCoherent_eqToIso (pentagon_tensorHom a.cell b.cell c.cell d.cell) _ _⟩

variable
  {l : ∀ A B : HomotopyTwoCategory C,
    (tensorAssociator C).tensorHom ((unitWithUnitors C).lApp A) (𝟙 B) ≅
      (tensorAssociator C).assocApp (unitWithUnitors C).unit A B ≫ (unitWithUnitors C).lApp _}
  {m : ∀ A B : HomotopyTwoCategory C,
    (tensorAssociator C).tensorHom ((unitWithUnitors C).rApp A) (𝟙 B) ≅
      (tensorAssociator C).assocApp A (unitWithUnitors C).unit B ≫
        (tensorAssociator C).tensorHom (𝟙 A) ((unitWithUnitors C).lApp B)}
  {r : ∀ A B : HomotopyTwoCategory C,
    (unitWithUnitors C).rApp ((tensorAssociator C).tensorObj A B) ≅
      (tensorAssociator C).assocApp A B (unitWithUnitors C).unit ≫
        (tensorAssociator C).tensorHom (𝟙 A) ((unitWithUnitors C).rApp B)}
  (hl : ∀ A B, IsComparison (l A B).hom) (hm : ∀ A B, IsComparison (m A B).hom)
  (hr : ∀ A B, IsComparison (r A B).hom)

/-- Comparisons that remove the unit, as 2-unitors. -/
def comparisonUnitors : TwoUnitors (unitWithUnitors C) where
  lambda := l
  lambda_naturality f g := IsComparison.left_naturality f g (hl _ _) (hl _ _)
  mu := m
  mu_naturality f g := IsComparison.middle_naturality f g (hm _ _) (hm _ _)
  rho := r
  rho_naturality f g := IsComparison.right_naturality f g (hr _ _) (hr _ _)

variable {a b : HomotopyTwoCategory C}

instance : IsComparison ((comparisonUnitors hl hm hr).lambda a b).hom := hl a b

instance : IsComparison ((comparisonUnitors hl hm hr).mu a b).hom := hm a b

instance : IsComparison ((comparisonUnitors hl hm hr).rho a b).hom := hr a b

instance : IsComparison ((comparisonUnitors hl hm hr).leftApp a b).hom :=
  inferInstanceAs (IsComparison ((comparisonUnitors hl hm hr).lambda a b).inv)

instance : IsComparison ((comparisonUnitors hl hm hr).middleApp a b).hom :=
  inferInstanceAs (IsComparison ((comparisonUnitors hl hm hr).mu a b).inv)

instance : IsComparison ((comparisonUnitors hl hm hr).rightApp a b).hom :=
  inferInstanceAs (IsComparison ((comparisonUnitors hl hm hr).rho a b).inv)

set_option synthInstance.maxSize 1000 in
/-- The unit of the tensor product, with its unitors and with comparisons as 2-unitors. -/
def comparisonUnit : Bicategory.TensorUnit (tensorAssociator C) (bundledPentagonator C) where
  __ := unitWithUnitors C
  twoUnitors := comparisonUnitors hl hm hr
  unitPrism₁ _ _ _ := IsComparison.eq inferInstance inferInstance
  unitPrism₂ _ _ _ := IsComparison.eq inferInstance inferInstance
  unitPrism₃ _ _ _ := IsComparison.eq inferInstance inferInstance
  unitPrism₄ _ _ _ := IsComparison.eq inferInstance inferInstance

end

end StatementNotions.HomotopyTwoCategory
