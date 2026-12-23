/-
The end of a finite ribbon category as a coend, through a normalised integral and cointegral.
-/
import Canon.CategoryTheory.Monoidal.Rigid.Tensor
import Canon.Lemmas.TensorCat.BraidedHopfIntegral
import Canon.Lemmas.TensorCat.LyubashenkoEndAction
import Canon.TensorCat.CoendHopfPairing

/-!
# The Fourier transform of the Lyubashenko end

A two-sided cointegral `L` of the end `E` acts on every object by a natural endomorphism, and its
coproduct gives the legs `X* ⊗ X ⟶ E` that send `f ⊗ x` to `f(L₁ x) L₂`.  If `l` is a two-sided
integral with `l(L) = 1` and the endomorphisms of `E` form a finite-dimensional space, then the
antipode is invertible with inverse `a ↦ l(a L₁) L₂`, it fixes the unit and `L`, and these legs
make `E` the coend of `X* ⊗ X`.

## Main definitions

* `LyubashenkoEnd.elementAction`: the action of an element on an object.
* `LyubashenkoEnd.fourierLeg`: the legs given by the coproduct of an element.

## Main results

* `LyubashenkoEnd.exists_antipode_inverse`: the antipode and its inverse.
* `LyubashenkoEnd.isRightDualCoend_fourierLeg`: the end is the coend.
-/

universe w v u

namespace CategoryTheory.RibbonCategory.LyubashenkoEnd

open MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] (E : LyubashenkoEnd C)

/-- The action of an element on an object. -/
def elementAction (L : 𝟙_ C ⟶ E.obj) (X : C) : X ⟶ X :=
  (λ_ X).inv ≫ L ▷ X ≫ E.action X

@[reassoc]
theorem elementAction_naturality (L : 𝟙_ C ⟶ E.obj) {X Y : C} (f : X ⟶ Y) :
    f ≫ E.elementAction L Y = E.elementAction L X ≫ f := by
  simp only [elementAction, Category.assoc, ← E.action_naturality]
  rw [← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

/-- An element of `E ⊗ Z` moves every `X` to `X ⊗ Z`: the first factor acts. -/
def elementCoaction {Z : C} (t : 𝟙_ C ⟶ E.obj ⊗ Z) (X : C) : X ⟶ X ⊗ Z :=
  (λ_ X).inv ≫ t ▷ X ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ Z X).hom ≫ (α_ _ _ _).inv ≫
    E.action X ▷ Z

/-- The leg `f ⊗ x ↦ f(L₁ x) L₂`. -/
def fourierLeg (L : 𝟙_ C ⟶ E.obj) (X : C) : (Xᘁ : C) ⊗ X ⟶ E.obj :=
  (Xᘁ : C) ◁ E.elementCoaction (L ≫ E.comul) X ≫ (α_ _ _ _).inv ≫ ε_ X (Xᘁ : C) ▷ E.obj ≫ (λ_ E.obj).hom

theorem elementCoaction_naturality {Z : C} (t : 𝟙_ C ⟶ E.obj ⊗ Z) {X Y : C} (f : X ⟶ Y) :
    f ≫ E.elementCoaction t Y = E.elementCoaction t X ≫ f ▷ Z := by
  simp only [elementCoaction, Category.assoc]
  rw [← comp_whiskerRight, ← E.action_naturality, comp_whiskerRight,
    ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    ← braiding_naturality_right, whiskerLeft_comp_assoc, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

theorem elementCoaction_comp {Z Z' : C} (t : 𝟙_ C ⟶ E.obj ⊗ Z) (h : Z ⟶ Z') (X : C) :
    E.elementCoaction t X ≫ X ◁ h = E.elementCoaction (t ≫ E.obj ◁ h) X := by
  simp only [elementCoaction, Category.assoc, comp_whiskerRight]
  rw [← whisker_exchange, ← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ← braiding_naturality_left, whiskerLeft_comp_assoc, ← associator_naturality_middle_assoc]

/-- The first factor of the coproduct of an element acts on `X`, the second on `Y`. -/
theorem elementCoaction_comul_action (L : 𝟙_ C ⟶ E.obj) (X Y : C) :
    E.elementCoaction (L ≫ E.comul) X ▷ Y ≫ (α_ _ _ _).hom ≫ X ◁ E.action Y =
      E.elementAction L (X ⊗ Y) := by
  rw [elementAction, E.comul_action, MonoidalCategory.tensorHom_def]
  simp only [elementCoaction, tensorμ]
  monoidal

/-- The leg acts by `f ⊗ x ⊗ y ↦ f(L₁ x) L₂ y`. -/
theorem fourierLeg_action (L : 𝟙_ C ⟶ E.obj) (X Y : C) :
    E.fourierLeg L X ▷ Y ≫ E.action Y =
      (α_ _ _ _).hom ≫ (Xᘁ : C) ◁ E.elementAction L (X ⊗ Y) ≫ (α_ _ _ _).inv ≫ ε_ X (Xᘁ : C) ▷ Y ≫
        (λ_ Y).hom := by
  calc E.fourierLeg L X ▷ Y ≫ E.action Y
      = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ E.elementCoaction (L ≫ E.comul) X ▷ Y ⊗≫
          (ε_ X (Xᘁ : C) ▷ (E.obj ⊗ Y) ≫ 𝟙_ C ◁ E.action Y) ⊗≫ 𝟙 _ := by
        simp only [fourierLeg]; monoidal
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ (E.elementCoaction (L ≫ E.comul) X ▷ Y ≫ (α_ _ _ _).hom ≫
          X ◁ E.action Y) ⊗≫ ε_ X (Xᘁ : C) ▷ Y ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [E.elementCoaction_comul_action]; monoidal

/-- An element of `E ⊗ Z` is determined by how it moves the objects. -/
theorem elementCoaction_injective {Z : C} {t t' : 𝟙_ C ⟶ E.obj ⊗ Z}
    (h : ∀ X, E.elementCoaction t X = E.elementCoaction t' X) : t = t' :=
  hom_ext_crossed E.action (fun hh => E.hom_ext_action hh) fun X =>
    (cancel_epi (λ_ X).inv).1 (h X)

/-- A natural family `X ⟶ X ⊗ Z` comes from an element of `E ⊗ Z`. -/
theorem exists_elementCoaction_eq {Z : C} (n : ∀ X : C, X ⟶ X ⊗ Z)
    (hn : ∀ {X Y : C} (f : X ⟶ Y), f ≫ n Y = n X ≫ f ▷ Z) :
    ∃ t : 𝟙_ C ⟶ E.obj ⊗ Z, ∀ X, E.elementCoaction t X = n X := by
  obtain ⟨m, hm⟩ := E.exists_action_eq (M := (Zᘁ : C))
    (fun X => (Zᘁ : C) ◁ (n X ≫ (β_ Z X).inv) ≫ (α_ _ _ _).inv ≫ ε_ Z (Zᘁ : C) ▷ X ≫ (λ_ X).hom)
    fun {X Y} f => by
      calc _ = (Zᘁ : C) ◁ (n X ≫ f ▷ Z ≫ (β_ Z Y).inv) ≫ (α_ _ _ _).inv ≫
            ε_ Z (Zᘁ : C) ▷ Y ≫ (λ_ Y).hom := by
            rw [← whiskerLeft_comp_assoc, reassoc_of% hn f]
        _ = (Zᘁ : C) ◁ (n X ≫ (β_ Z X).inv) ≫ (α_ _ _ _).inv ≫
            ((Zᘁ : C) ⊗ Z) ◁ f ≫ ε_ Z (Zᘁ : C) ▷ Y ≫ (λ_ Y).hom := by
            rw [braiding_inv_naturality_left]; monoidal
        _ = _ := by rw [whisker_exchange_assoc, leftUnitor_naturality]; simp
  refine ⟨η_ Z (Zᘁ : C) ≫ Z ◁ m ≫ (β_ Z E.obj).hom, fun X => ?_⟩
  calc E.elementCoaction (η_ Z (Zᘁ : C) ≫ Z ◁ m ≫ (β_ Z E.obj).hom) X
      = 𝟙 _ ⊗≫ η_ Z (Zᘁ : C) ▷ X ⊗≫ Z ◁ m ▷ X ⊗≫
          ((β_ Z (E.obj ⊗ X)).hom ≫ E.action X ▷ Z) := by
        rw [braiding_tensor_right_hom]; simp only [elementCoaction]; monoidal
    _ = 𝟙 _ ⊗≫ η_ Z (Zᘁ : C) ▷ X ⊗≫ Z ◁ (m ▷ X ≫ E.action X) ⊗≫ (β_ Z X).hom := by
        rw [← braiding_naturality_right]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ Z (Zᘁ : C) ▷ X ≫ (Z ⊗ (Zᘁ : C)) ◁ (n X ≫ (β_ Z X).inv)) ⊗≫
          Z ◁ ε_ Z (Zᘁ : C) ▷ X ⊗≫ (β_ Z X).hom := by
        rw [hm]; monoidal
    _ = (n X ≫ (β_ Z X).inv) ⊗≫ (η_ Z (Zᘁ : C) ▷ Z ⊗≫ Z ◁ ε_ Z (Zᘁ : C)) ▷ X ⊗≫ (β_ Z X).hom := by
        rw [← whisker_exchange]; monoidal
    _ = n X ≫ ((β_ Z X).inv ≫ (β_ Z X).hom) := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
    _ = n X := by rw [Iso.inv_hom_id, Category.comp_id]

/-! ### The antipode and the cointegral -/

variable {E}
variable {l : E.obj ⟶ 𝟙_ C} {L : 𝟙_ C ⟶ E.obj}

/-- A cointegral moves past the antipode: `S(a) L₁ ⊗ L₂ = L₁ ⊗ a L₂`. -/
theorem antipode_mul_comul (hL : E.IsTwoSidedCointegral L) {S : E.obj ⟶ E.obj}
    (hS : E.comul ≫ S ▷ E.obj ≫ E.mul = E.counit ≫ E.one) :
    (ρ_ E.obj).inv ≫ E.obj ◁ (L ≫ E.comul) ≫ (α_ _ _ _).inv ≫ (S ▷ E.obj) ▷ E.obj ≫
        E.mul ▷ E.obj =
      (ρ_ E.obj).inv ≫ E.obj ◁ (L ≫ E.comul) ≫ (α_ _ _ _).inv ≫
        (β_ E.obj E.obj).hom ▷ E.obj ≫ (α_ _ _ _).hom ≫ E.obj ◁ E.mul := by
  rw [TensorCat.comul_integral_translate E.mul_assoc' E.one_mul' E.comul_assoc E.counit_comul
    E.comul_counit hS E.mul_comul hL.2, MonoidalCategory.tensorHom_def']
  simp

/-- The map `a ↦ l(a L₁) L₂`. -/
def antipodeInverse (l : E.obj ⟶ 𝟙_ C) (L : 𝟙_ C ⟶ E.obj) : E.obj ⟶ E.obj :=
  (ρ_ E.obj).inv ≫ E.obj ◁ (L ≫ E.comul) ≫ (α_ _ _ _).inv ≫ (E.mul ≫ l) ▷ E.obj ≫
    (λ_ E.obj).hom

variable (hl : E.IsTwoSidedIntegral l) (hL : E.IsTwoSidedCointegral L) (hLl : L ≫ l = 𝟙 _)

include hl hL hLl in
/-- The antipode has a left inverse. -/
theorem antipode_comp_antipodeInverse {S : E.obj ⟶ E.obj}
    (hS : E.comul ≫ S ▷ E.obj ≫ E.mul = E.counit ≫ E.one) :
    S ≫ antipodeInverse l L = 𝟙 E.obj := by
  have h1 : E.comul ≫ l ▷ E.obj ≫ (λ_ E.obj).hom = l ≫ E.one := hl.2
  calc S ≫ antipodeInverse l L
      = ((ρ_ E.obj).inv ≫ E.obj ◁ (L ≫ E.comul) ≫ (α_ _ _ _).inv ≫ (S ▷ E.obj) ▷ E.obj ≫
          E.mul ▷ E.obj) ≫ l ▷ E.obj ≫ (λ_ E.obj).hom := by
        rw [antipodeInverse, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
          associator_inv_naturality_left_assoc]
        simp
    _ = 𝟙 _ ⊗≫ E.obj ◁ (L ≫ E.comul) ⊗≫ (β_ E.obj E.obj).hom ▷ E.obj ⊗≫
          (E.obj ◁ E.mul ≫ l ▷ E.obj) ⊗≫ 𝟙 _ := by
        rw [antipode_mul_comul hL hS]; monoidal
    _ = 𝟙 _ ⊗≫ E.obj ◁ (L ≫ E.comul) ⊗≫ ((β_ E.obj E.obj).hom ≫ l ▷ E.obj) ▷ E.obj ⊗≫
          E.mul := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ E.obj ◁ (L ≫ E.comul ≫ l ▷ E.obj ≫ (λ_ E.obj).hom) ⊗≫ E.mul := by
        rw [← braiding_naturality_right, braiding_tensorUnit_right]; monoidal
    _ = (ρ_ E.obj).inv ≫ (E.obj ◁ E.one ≫ E.mul) := by
        rw [h1, reassoc_of% hLl]; monoidal
    _ = 𝟙 _ := by rw [E.mul_one', Iso.inv_hom_id]

include hl hLl in
/-- The antipode is `a ↦ L₁ l(a L₂)`. -/
theorem antipode_eq (hL : E.IsTwoSidedCointegral L) {S : E.obj ⟶ E.obj}
    (hS : E.comul ≫ S ▷ E.obj ≫ E.mul = E.counit ≫ E.one) :
    (ρ_ E.obj).inv ≫ E.obj ◁ (L ≫ E.comul) ≫ (α_ _ _ _).inv ≫
      (β_ E.obj E.obj).hom ▷ E.obj ≫ (α_ _ _ _).hom ≫ E.obj ◁ (E.mul ≫ l) ≫ (ρ_ E.obj).hom =
        S := by
  have h1 : E.comul ≫ E.obj ◁ l ≫ (ρ_ E.obj).hom = l ≫ E.one := hl.1
  calc _ = ((ρ_ E.obj).inv ≫ E.obj ◁ (L ≫ E.comul) ≫ (α_ _ _ _).inv ≫
          (β_ E.obj E.obj).hom ▷ E.obj ≫ (α_ _ _ _).hom ≫ E.obj ◁ E.mul) ≫
          E.obj ◁ l ≫ (ρ_ E.obj).hom := by simp
    _ = 𝟙 _ ⊗≫ (E.obj ◁ (L ≫ E.comul) ≫ S ▷ (E.obj ⊗ E.obj)) ⊗≫
          (E.mul ▷ E.obj ≫ E.obj ◁ l) ⊗≫ 𝟙 _ := by
        rw [← antipode_mul_comul hL hS]; monoidal
    _ = S ⊗≫ E.obj ◁ (L ≫ E.comul ≫ E.obj ◁ l ≫ (ρ_ E.obj).hom) ⊗≫ E.mul := by
        rw [whisker_exchange S (L ≫ E.comul), ← whisker_exchange E.mul l]; monoidal
    _ = S ≫ (ρ_ E.obj).inv ≫ (E.obj ◁ E.one ≫ E.mul) := by
        rw [h1, reassoc_of% hLl]; monoidal
    _ = S := by rw [E.mul_one', Iso.inv_hom_id, Category.comp_id]

include hL hLl in
theorem antipodeInverse_cointegral : L ≫ antipodeInverse l L = L := by
  have h1 : (λ_ E.obj).inv ≫ L ▷ E.obj ≫ E.mul = E.counit ≫ L := hL.1
  calc L ≫ antipodeInverse l L
      = 𝟙 _ ⊗≫ (L ▷ 𝟙_ C ≫ E.obj ◁ (L ≫ E.comul)) ⊗≫ (E.mul ≫ l) ▷ E.obj ⊗≫ 𝟙 _ := by
        simp only [antipodeInverse]; monoidal
    _ = 𝟙 _ ⊗≫ (L ≫ E.comul) ⊗≫ (((λ_ E.obj).inv ≫ L ▷ E.obj ≫ E.mul) ≫ l) ▷ E.obj ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ L ≫ (E.comul ≫ E.counit ▷ E.obj ≫ (λ_ E.obj).hom) := by
        rw [h1, Category.assoc, hLl]; monoidal
    _ = L := by rw [E.counit_comul]; monoidal

include hl hLl in
theorem antipodeInverse_one : E.one ≫ antipodeInverse l L = E.one := by
  have h1 : E.comul ≫ l ▷ E.obj ≫ (λ_ E.obj).hom = l ≫ E.one := hl.2
  calc E.one ≫ antipodeInverse l L
      = 𝟙 _ ⊗≫ (E.one ▷ 𝟙_ C ≫ E.obj ◁ (L ≫ E.comul)) ⊗≫ (E.mul ≫ l) ▷ E.obj ⊗≫ 𝟙 _ := by
        simp only [antipodeInverse]; monoidal
    _ = 𝟙 _ ⊗≫ (L ≫ E.comul) ⊗≫ ((E.one ▷ E.obj ≫ E.mul) ≫ l) ▷ E.obj ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = L ≫ (E.comul ≫ l ▷ E.obj ≫ (λ_ E.obj).hom) := by rw [E.one_mul']; monoidal
    _ = E.one := by rw [h1, reassoc_of% hLl]

include hL in
/-- The cointegral kills actions before it. -/
theorem action_comp_elementAction (X : C) :
    E.action X ≫ E.elementAction L X = E.counit ▷ X ≫ (λ_ X).hom ≫ E.elementAction L X := by
  have h1 : (λ_ E.obj).inv ≫ L ▷ E.obj ≫ E.mul = E.counit ≫ L := hL.1
  calc E.action X ≫ E.elementAction L X
      = 𝟙 _ ⊗≫ (𝟙_ C ◁ E.action X ≫ L ▷ X) ≫ E.action X := by
        simp only [elementAction]; monoidal
    _ = 𝟙 _ ⊗≫ L ▷ (E.obj ⊗ X) ⊗≫ ((α_ _ _ _).hom ≫ E.obj ◁ E.action X ≫ E.action X) := by
        rw [whisker_exchange]; monoidal
    _ = ((λ_ E.obj).inv ≫ L ▷ E.obj ≫ E.mul) ▷ X ≫ E.action X := by
        rw [← E.mul_action]; monoidal
    _ = _ := by
        rw [h1]
        simp [elementAction]

include hL in
/-- Following the cointegral on a product by the cointegral on one factor is the cointegral on
both factors. -/
theorem elementAction_tensor (W Y : C) :
    E.elementAction L (W ⊗ Y) ≫ E.elementAction L W ▷ Y =
      (E.elementAction L W ⊗ₘ E.elementAction L Y) := by
  have hc : (L ≫ E.comul) ≫ E.counit ▷ E.obj = (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ L) := by
    rw [id_tensorHom, ← leftUnitor_inv_naturality]
    refine (cancel_mono (λ_ E.obj).hom).1 ?_
    simp only [Category.assoc, E.counit_comul, Category.comp_id, Iso.inv_hom_id]
  conv_lhs => rw [elementAction, E.comul_action]
  simp only [Category.assoc]
  rw [← tensorHom_id (E.elementAction L W) Y, tensorHom_comp_tensorHom, action_comp_elementAction hL, Category.comp_id,
    ← Category.id_comp (E.action Y), ← tensorHom_comp_tensorHom,
    ← id_whiskerRight E.obj Y, ← tensorμ_natural_left_assoc]
  simp only [← comp_whiskerRight_assoc, tensorHom_id]
  rw [← Category.assoc L, hc, comp_whiskerRight, Category.assoc, tensorμ_natural_left_assoc,
    tensorHom_comp_tensorHom, id_whiskerRight, Category.id_comp,
    show L ▷ Y ≫ E.action Y = (λ_ Y).hom ≫ E.elementAction L Y by simp [elementAction],
    ← tensorHom_comp_tensorHom, ← tensor_left_unitality_assoc, Iso.inv_hom_id_assoc]

/-- If an element is fixed by the antipode, its actions on dual objects are mates. -/
theorem elementAction_evaluation {S : E.obj ⟶ E.obj}
    (hS : ∀ X : C, (Xᘁ : C) ◁ (S ▷ X ≫ E.action X) ≫ ε_ X (Xᘁ : C) =
      (α_ _ _ _).inv ≫ ((β_ E.obj (Xᘁ : C)).inv ≫ E.action (Xᘁ : C)) ▷ X ≫ ε_ X (Xᘁ : C))
    (hLS : L ≫ S = L) (X : C) :
    (Xᘁ : C) ◁ E.elementAction L X ≫ ε_ X (Xᘁ : C) = E.elementAction L (Xᘁ : C) ▷ X ≫ ε_ X (Xᘁ : C) := by
  calc _ = (Xᘁ : C) ◁ (λ_ X).inv ≫ (Xᘁ : C) ◁ (L ▷ X) ≫ (Xᘁ : C) ◁ (S ▷ X ≫ E.action X) ≫ ε_ X (Xᘁ : C) := by
        simp only [elementAction, ← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc, hLS]
    _ = 𝟙 _ ⊗≫ (((Xᘁ : C) ◁ L ≫ (β_ E.obj (Xᘁ : C)).inv) ≫ E.action (Xᘁ : C)) ▷ X ⊗≫ ε_ X (Xᘁ : C) := by
        rw [hS]; monoidal
    _ = _ := by
        rw [braiding_inv_naturality_right, braiding_inv_tensorUnit_left]
        simp only [elementAction]; monoidal

/-- If the actions on dual objects are mates, a pairing sees the element alike on either side. -/
theorem elementAction_pairing
    (h : ∀ X, (Xᘁ : C) ◁ E.elementAction L X ≫ ε_ X (Xᘁ : C) = E.elementAction L (Xᘁ : C) ▷ X ≫ ε_ X (Xᘁ : C))
    (U V : C) (p : U ⊗ V ⟶ 𝟙_ C) :
    E.elementAction L U ▷ V ≫ p = U ◁ E.elementAction L V ≫ p := by
  let q : U ⟶ (Vᘁ : C) := 𝟙 _ ⊗≫ U ◁ η_ V (Vᘁ : C) ⊗≫ p ▷ (Vᘁ : C) ⊗≫ 𝟙 _
  have hq : p = q ▷ V ≫ ε_ V (Vᘁ : C) := by
    symm
    calc _ = 𝟙 _ ⊗≫ U ◁ η_ V (Vᘁ : C) ▷ V ⊗≫ (p ▷ (Vᘁ ⊗ V) ≫ 𝟙_ C ◁ ε_ V (Vᘁ : C)) ⊗≫ 𝟙 _ := by
          simp only [q]; monoidal
      _ = 𝟙 _ ⊗≫ U ◁ (η_ V (Vᘁ : C) ▷ V ⊗≫ V ◁ ε_ V (Vᘁ : C)) ⊗≫ p ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = p := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [hq, ← comp_whiskerRight_assoc, ← E.elementAction_naturality, comp_whiskerRight,
    Category.assoc, ← h V, whisker_exchange_assoc]

/-! ### The coend -/

/-- The antipode fixes the unit and the cointegral and has an inverse. -/
theorem exists_antipode_inverse (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [FiniteDimensional k (E.obj ⟶ E.obj)] (hl : E.IsTwoSidedIntegral l)
    (hL : E.IsTwoSidedCointegral L) (hLl : L ≫ l = 𝟙 _) :
    ∃ S : E.obj ⟶ E.obj, E.comul ≫ S ▷ E.obj ≫ E.mul = E.counit ≫ E.one ∧
      (∀ X : C, (Xᘁ : C) ◁ (S ▷ X ≫ E.action X) ≫ ε_ X (Xᘁ : C) =
        (α_ _ _ _).inv ≫ ((β_ E.obj (Xᘁ : C)).inv ≫ E.action (Xᘁ : C)) ▷ X ≫ ε_ X (Xᘁ : C)) ∧
      S ≫ antipodeInverse l L = 𝟙 _ ∧ antipodeInverse l L ≫ S = 𝟙 _ ∧
      E.one ≫ S = E.one ∧ L ≫ S = L := by
  obtain ⟨S, hS, hSev⟩ := E.exists_antipode_evaluation
  have hSg := antipode_comp_antipodeInverse hl hL hLl hS
  obtain ⟨x, hx : x ≫ S = 𝟙 _⟩ := (LinearMap.injective_iff_surjective
    (f := Linear.rightComp k E.obj S)).1 (fun a b hab => by
      have h := congrArg (· ≫ antipodeInverse l L) (show a ≫ S = b ≫ S from hab)
      simpa [hSg] using h) (𝟙 E.obj)
  have hgS : antipodeInverse l L ≫ S = 𝟙 _ := by
    rw [show antipodeInverse l L = x by
      rw [← Category.id_comp (antipodeInverse l L), ← hx, Category.assoc, hSg, Category.comp_id],
      hx]
  refine ⟨S, hS, hSev, hSg, hgS, ?_, ?_⟩
  · conv_lhs => rw [← antipodeInverse_one hl hLl, Category.assoc, hgS, Category.comp_id]
  · conv_lhs => rw [← antipodeInverse_cointegral hL hLl, Category.assoc, hgS, Category.comp_id]

include hl hL hLl in
/-- The end with the legs `f ⊗ x ↦ f(L₁ x) L₂` is the coend of `X* ⊗ X`. -/
theorem isRightDualCoend_fourierLeg {S : E.obj ⟶ E.obj}
    (hS : E.comul ≫ S ▷ E.obj ≫ E.mul = E.counit ≫ E.one)
    (hgS : antipodeInverse l L ≫ S = 𝟙 _) :
    TensorCat.IsRightDualCoend E.obj (E.fourierLeg L) := by
  set g := antipodeInverse l L with hg
  refine ⟨fun X Y f => ?_, fun Z φ hφ => ?_⟩
  · calc (fᘁ) ▷ X ≫ E.fourierLeg L X
        = 𝟙 _ ⊗≫ ((fᘁ) ▷ X ≫ (Xᘁ : C) ◁ E.elementCoaction (L ≫ E.comul) X) ⊗≫
            ε_ X (Xᘁ : C) ▷ E.obj ⊗≫ 𝟙 _ := by simp only [fourierLeg]; monoidal
      _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ E.elementCoaction (L ≫ E.comul) X ⊗≫
            ((fᘁ) ▷ X ≫ ε_ X (Xᘁ : C)) ▷ E.obj ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ (E.elementCoaction (L ≫ E.comul) X ≫ f ▷ E.obj) ⊗≫
            ε_ Y (Yᘁ : C) ▷ E.obj ⊗≫ 𝟙 _ := by
          rw [rightAdjointMate_comp_evaluation]; monoidal
      _ = _ := by rw [← E.elementCoaction_naturality]; simp only [fourierLeg]; monoidal
  let n : ∀ X : C, X ⟶ X ⊗ Z := fun X => 𝟙 _ ⊗≫ η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ φ X
  have hn : ∀ {X Y : C} (f : X ⟶ Y), f ≫ n Y = n X ≫ f ▷ Z := fun {X Y} f => by
    calc f ≫ n Y = 𝟙 _ ⊗≫ (𝟙_ C ◁ f ≫ η_ Y (Yᘁ : C) ▷ Y) ⊗≫ Y ◁ φ Y := by simp only [n]; monoidal
      _ = 𝟙 _ ⊗≫ η_ Y (Yᘁ : C) ▷ X ⊗≫ Y ◁ ((Yᘁ : C) ◁ f ≫ φ Y) := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (η_ Y (Yᘁ : C) ≫ Y ◁ rightAdjointMate f) ▷ X ⊗≫ Y ◁ φ X := by
          rw [← hφ f]; monoidal
      _ = 𝟙 _ ⊗≫ η_ X (Xᘁ : C) ▷ X ⊗≫ (f ▷ (Xᘁ ⊗ X) ≫ Y ◁ φ X) := by
          rw [coevaluation_comp_rightAdjointMate]; monoidal
      _ = _ := by rw [← whisker_exchange]; simp only [n]; monoidal
  -- a morphism out of the end, read on the legs
  have key : ∀ (h : E.obj ⟶ Z) (X : C), E.fourierLeg L X ≫ h =
      (Xᘁ : C) ◁ E.elementCoaction ((L ≫ E.comul) ≫ E.obj ◁ h) X ≫ (α_ _ _ _).inv ≫
        ε_ X (Xᘁ : C) ▷ Z ≫ (λ_ Z).hom := fun h X => by
    rw [← E.elementCoaction_comp, fourierLeg]
    simp only [Category.assoc, whiskerLeft_comp, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc, leftUnitor_naturality]
  have hzig : ∀ (X : C) (a : X ⟶ X ⊗ Z), 𝟙 _ ⊗≫ η_ X (Xᘁ : C) ▷ X ⊗≫
      X ◁ (Xᘁ ◁ a ≫ (α_ _ _ _).inv ≫ ε_ X (Xᘁ : C) ▷ Z ≫ (λ_ Z).hom) = a := fun X a => by
    calc _ = 𝟙 _ ⊗≫ (η_ X (Xᘁ : C) ▷ X ≫ (X ⊗ (Xᘁ : C)) ◁ a) ⊗≫ X ◁ ε_ X (Xᘁ : C) ▷ Z ⊗≫ 𝟙 _ := by monoidal
      _ = a ⊗≫ (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ▷ Z ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = a := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  obtain ⟨t, ht⟩ := E.exists_elementCoaction_eq n hn
  let h : E.obj ⟶ Z := (ρ_ E.obj).inv ≫ E.obj ◁ t ≫ (α_ _ _ _).inv ≫
    ((β_ E.obj E.obj).inv ≫ g ▷ E.obj ≫ E.mul ≫ l) ▷ Z ≫ (λ_ Z).hom
  have hth : (L ≫ E.comul) ≫ E.obj ◁ h = t := by
    have hflip : (λ_ E.obj).inv ≫ (L ≫ E.comul) ▷ E.obj ≫ (α_ _ _ _).hom ≫
        E.obj ◁ (β_ E.obj E.obj).inv = (ρ_ E.obj).inv ≫ E.obj ◁ (L ≫ E.comul) ≫
          (α_ _ _ _).inv ≫ (β_ E.obj E.obj).hom ▷ E.obj ≫ (α_ _ _ _).hom := by
      have := braiding_naturality_right E.obj (L ≫ E.comul)
      rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at this
      rw [← cancel_mono (E.obj ◁ (β_ E.obj E.obj).hom ≫ (α_ _ _ _).inv)]
      simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id, Category.comp_id]
      rw [this]
      simp
    calc (L ≫ E.comul) ≫ E.obj ◁ h
        = 𝟙 _ ⊗≫ ((L ≫ E.comul) ▷ 𝟙_ C ≫ (E.obj ⊗ E.obj) ◁ t) ⊗≫
            E.obj ◁ ((β_ E.obj E.obj).inv ≫ g ▷ E.obj ≫ E.mul ≫ l) ▷ Z ⊗≫ 𝟙 _ := by
          simp only [h]; monoidal
      _ = t ≫ (((λ_ E.obj).inv ≫ (L ≫ E.comul) ▷ E.obj ≫ (α_ _ _ _).hom ≫
            E.obj ◁ (β_ E.obj E.obj).inv) ≫ E.obj ◁ (g ▷ E.obj ≫ E.mul ≫ l) ≫
              (ρ_ E.obj).hom) ▷ Z := by
          rw [← whisker_exchange]; monoidal
      _ = t ≫ (g ≫ S) ▷ Z := by
          congr 2
          rw [hflip]
          calc _ = 𝟙 _ ⊗≫ E.obj ◁ (L ≫ E.comul) ⊗≫
                ((β_ E.obj E.obj).hom ≫ E.obj ◁ g) ▷ E.obj ⊗≫ E.obj ◁ (E.mul ≫ l) ⊗≫ 𝟙 _ := by
                monoidal
            _ = 𝟙 _ ⊗≫ (E.obj ◁ (L ≫ E.comul) ≫ g ▷ (E.obj ⊗ E.obj)) ⊗≫
                (β_ E.obj E.obj).hom ▷ E.obj ⊗≫ E.obj ◁ (E.mul ≫ l) ⊗≫ 𝟙 _ := by
                rw [← braiding_naturality_left]; monoidal
            _ = g ≫ ((ρ_ E.obj).inv ≫ E.obj ◁ (L ≫ E.comul) ≫ (α_ _ _ _).inv ≫
                (β_ E.obj E.obj).hom ▷ E.obj ≫ (α_ _ _ _).hom ≫ E.obj ◁ (E.mul ≫ l) ≫
                  (ρ_ E.obj).hom) := by
                rw [whisker_exchange]; monoidal
            _ = g ≫ S := by rw [antipode_eq hl hLl hL hS]
      _ = t := by rw [hgS]; simp
  refine ⟨h, fun X => ?_, fun h' hh' => ?_⟩
  · rw [key h X, hth, ht]
    calc _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ η_ X (Xᘁ : C) ▷ X ⊗≫
          ((Xᘁ ⊗ X) ◁ φ X ≫ ε_ X (Xᘁ : C) ▷ Z) ⊗≫ 𝟙 _ := by simp only [n]; monoidal
      _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫ ε_ X (Xᘁ : C) ▷ (Xᘁ : C)) ▷ X ⊗≫ φ X := by
          rw [whisker_exchange]; monoidal
      _ = φ X := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  · have e : (L ≫ E.comul) ≫ E.obj ◁ h' = (L ≫ E.comul) ≫ E.obj ◁ h := by
      refine E.elementCoaction_injective fun X => ?_
      rw [hth, ht, ← hzig X (E.elementCoaction _ X), ← key h' X, hh' X]
    have hgh : ∀ f : E.obj ⟶ Z, g ≫ f = (ρ_ E.obj).inv ≫
        E.obj ◁ ((L ≫ E.comul) ≫ E.obj ◁ f) ≫ (α_ _ _ _).inv ≫ (E.mul ≫ l) ▷ Z ≫
          (λ_ Z).hom := fun f => by
      simp only [hg, antipodeInverse, Category.assoc, ← leftUnitor_naturality,
        ← whisker_exchange_assoc, whiskerLeft_comp, associator_inv_naturality_right_assoc]
    rw [← Category.id_comp h', ← Category.id_comp h,
      ← antipode_comp_antipodeInverse hl hL hLl hS, Category.assoc, Category.assoc, hgh, hgh, e]

end CategoryTheory.RibbonCategory.LyubashenkoEnd
