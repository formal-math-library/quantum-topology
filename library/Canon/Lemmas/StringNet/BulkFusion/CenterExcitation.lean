/-
The bulk excitation of an object of the Drinfeld centre.
-/
import Canon.Lemmas.DrinfeldCenter.Dual
import Canon.StringNet.BulkStrips
import Canon.TensorCat.DrinfeldCenter
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Objects of the centre as excitations on the trivial wall

An object `Z` of the Drinfeld centre is the excitation with spaces `Hom(a, b ⊗ Z)`: strings from
the left pass it by the associativity constraint, strings from the right by its half-braiding.

* `StringNet.BulkFusion.passage`: a pair of strings passing `Z`.
* `StringNet.BulkFusion.centerExcitation`: the excitation of `Z`.
* `StringNet.BulkFusion.centerExcitationFunctor`: the functor it gives on the centre.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

noncomputable section

namespace StringNet.BulkFusion

attribute [local instance] twoSidedLeftAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (Z : DrinfeldCenter C)

/-- The pair of strings `x`, `y` passing `Z` next to the label `b`. -/
def passage (x y b : C) :
    (x ⊗ b ⊗ (DrinfeldCenter.forget C).obj Z) ⊗ y ⟶
      ((x ⊗ b) ⊗ y) ⊗ (DrinfeldCenter.forget C).obj Z :=
  (α_ x b _).inv ▷ y ≫ (α_ (x ⊗ b) _ y).hom ≫
    (x ⊗ b) ◁ (DrinfeldCenter.halfBraiding Z y).hom ≫ (α_ (x ⊗ b) y _).inv

@[reassoc]
theorem passage_natural_label (x y : C) {b b' : C} (g : b ⟶ b') :
    (x ◁ g ▷ (DrinfeldCenter.forget C).obj Z) ▷ y ≫ passage Z x y b' =
      passage Z x y b ≫ ((x ◁ g) ▷ y) ▷ (DrinfeldCenter.forget C).obj Z := by
  rw [passage, passage]
  calc _ = 𝟙 _ ⊗≫ ((x ◁ g) ▷ _ ≫ (x ⊗ b') ◁ (DrinfeldCenter.halfBraiding Z y).hom) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((x ⊗ b) ◁ (DrinfeldCenter.halfBraiding Z y).hom ≫ (x ◁ g) ▷ _) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by monoidal

@[reassoc]
theorem passage_natural_left {x x' : C} (f : x ⟶ x') (y b : C) :
    (f ▷ (b ⊗ (DrinfeldCenter.forget C).obj Z)) ▷ y ≫ passage Z x' y b =
      passage Z x y b ≫ ((f ▷ b) ▷ y) ▷ (DrinfeldCenter.forget C).obj Z := by
  rw [passage, passage]
  calc _ = 𝟙 _ ⊗≫ ((f ▷ b) ▷ _ ≫ (x' ⊗ b) ◁ (DrinfeldCenter.halfBraiding Z y).hom) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((x ⊗ b) ◁ (DrinfeldCenter.halfBraiding Z y).hom ≫ (f ▷ b) ▷ _) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by monoidal

@[reassoc]
theorem passage_natural_right (x : C) {y y' : C} (g : y ⟶ y') (b : C) :
    (x ⊗ b ⊗ (DrinfeldCenter.forget C).obj Z) ◁ g ≫ passage Z x y' b =
      passage Z x y b ≫ ((x ⊗ b) ◁ g) ▷ (DrinfeldCenter.forget C).obj Z := by
  rw [passage, passage]
  calc _ = 𝟙 _ ⊗≫ ((x ⊗ b) ◁ ((DrinfeldCenter.forget C).obj Z ◁ g ≫
        (DrinfeldCenter.halfBraiding Z y').hom)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((x ⊗ b) ◁ ((DrinfeldCenter.halfBraiding Z y).hom ≫
        g ▷ (DrinfeldCenter.forget C).obj Z)) ⊗≫ 𝟙 _ := by
        rw [DrinfeldCenter.halfBraiding_naturality]
    _ = _ := by monoidal

theorem halfBraiding_tensorUnit :
    (DrinfeldCenter.halfBraiding Z (𝟙_ C)).hom =
      (ρ_ ((DrinfeldCenter.forget C).obj Z)).hom ≫ (λ_ _).inv :=
  HalfBraiding.β_tensorUnit_hom_eq (Sigma.snd (show Center C from Z))

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsLocallyFinite k C]

/-- The excitation of an object `Z` of the centre: the spaces `Hom(a, b ⊗ Z)`. -/
def centerExcitation : BoundaryExcitation k (C × Cᴹᵒᵖ) C where
  obj a b := ModuleCat.of k (a ⟶ b ⊗ (DrinfeldCenter.forget C).obj Z)
  finite _ _ := IsLocallyFinite.finite_hom _ _
  mapLeft {a a'} b :=
    LinearMap.mk₂ k (fun (f : a' ⟶ a) (e : a ⟶ b ⊗ (DrinfeldCenter.forget C).obj Z) => f ≫ e)
      (by simp) (by simp) (by simp) (by simp)
  mapRight a {b b'} :=
    LinearMap.mk₂ k (fun (g : b ⟶ b') (e : a ⟶ b ⊗ (DrinfeldCenter.forget C).obj Z) =>
      e ≫ g ▷ (DrinfeldCenter.forget C).obj Z) (by simp) (by simp) (by simp) (by simp)
  strip p a b :=
    { toFun := fun e : a ⟶ b ⊗ (DrinfeldCenter.forget C).obj Z =>
        (p.1 ◁ e) ▷ p.2.unmop ≫ passage Z p.1 p.2.unmop b
      map_add' := fun e e' => by simp
      map_smul' := fun r e => by simp }
  mapLeft_id _ _ e := Category.id_comp e
  mapLeft_comp _ f g e := Category.assoc f g e
  mapRight_id a b := fun (e : a ⟶ b ⊗ (DrinfeldCenter.forget C).obj Z) => by
    change e ≫ 𝟙 b ▷ _ = e
    simp
  mapRight_comp a {b b' b''} f g := fun (e : a ⟶ b ⊗ (DrinfeldCenter.forget C).obj Z) => by
    change e ≫ (f ≫ g) ▷ _ = (e ≫ f ▷ _) ≫ g ▷ _
    simp
  mapRight_mapLeft f g e := Category.assoc f e _
  strip_mapLeft p {a a'} b f := fun (e : a ⟶ b ⊗ (DrinfeldCenter.forget C).obj Z) => by
    change (p.1 ◁ (f ≫ e)) ▷ p.2.unmop ≫ passage Z p.1 p.2.unmop b =
      (p.1 ◁ f) ▷ p.2.unmop ≫ (p.1 ◁ e) ▷ p.2.unmop ≫ passage Z p.1 p.2.unmop b
    simp
  strip_mapRight p a {b b'} g := fun (e : a ⟶ b ⊗ (DrinfeldCenter.forget C).obj Z) => by
    change (p.1 ◁ (e ≫ g ▷ _)) ▷ p.2.unmop ≫ passage Z p.1 p.2.unmop b' =
      ((p.1 ◁ e) ▷ p.2.unmop ≫ passage Z p.1 p.2.unmop b) ≫ ((p.1 ◁ g) ▷ p.2.unmop) ▷ _
    rw [Category.assoc, ← passage_natural_label]
    simp
  strip_slide {p q} t a b := fun (e : a ⟶ b ⊗ (DrinfeldCenter.forget C).obj Z) => by
    change ((p.1 ◁ e) ▷ p.2.unmop ≫ passage Z p.1 p.2.unmop b) ≫
        ((t.1 ▷ b) ⊗ₘ t.2.unmop) ▷ _ =
      ((t.1 ▷ a) ⊗ₘ t.2.unmop) ≫ (q.1 ◁ e) ▷ q.2.unmop ≫ passage Z q.1 q.2.unmop b
    rw [tensorHom_def, tensorHom_def, comp_whiskerRight, Category.assoc,
      ← passage_natural_left_assoc, ← passage_natural_right, ← comp_whiskerRight_assoc,
      whisker_exchange, comp_whiskerRight_assoc, Category.assoc,
      ← whisker_exchange_assoc ((q.1 ◁ e))]
  strip_tensor p q a b := fun (e : a ⟶ b ⊗ (DrinfeldCenter.forget C).obj Z) => by
    change ((p.1 ⊗ q.1) ◁ e) ▷ (q.2.unmop ⊗ p.2.unmop) ≫
        passage Z (p.1 ⊗ q.1) (q.2.unmop ⊗ p.2.unmop) b =
      ((α_ ((p.1 ⊗ q.1) ⊗ a) q.2.unmop p.2.unmop).inv ≫
          ((α_ p.1 q.1 a).hom ▷ q.2.unmop ≫ (α_ p.1 (q.1 ⊗ a) q.2.unmop).hom) ▷ p.2.unmop) ≫
        (((p.1 ◁ ((q.1 ◁ e) ▷ q.2.unmop ≫ passage Z q.1 q.2.unmop b)) ▷ p.2.unmop ≫
          passage Z p.1 p.2.unmop ((q.1 ⊗ b) ⊗ q.2.unmop)) ≫
        ((((α_ p.1 (q.1 ⊗ b) q.2.unmop).inv ≫ (α_ p.1 q.1 b).inv ▷ q.2.unmop) ▷ p.2.unmop ≫
          (α_ ((p.1 ⊗ q.1) ⊗ b) q.2.unmop p.2.unmop).hom) ▷ _))
    simp only [passage, DrinfeldCenter.halfBraiding_tensor]
    monoidal
  strip_unit a b := fun (e : a ⟶ b ⊗ (DrinfeldCenter.forget C).obj Z) => by
    change (𝟙_ C ◁ e) ▷ 𝟙_ C ≫ passage Z (𝟙_ C) (𝟙_ C) b =
      ((ρ_ (𝟙_ C ⊗ a)).hom ≫ (λ_ a).hom) ≫
        e ≫ ((λ_ b).inv ≫ (ρ_ (𝟙_ C ⊗ b)).inv) ▷ _
    simp only [passage, halfBraiding_tensorUnit]
    monoidal

/-- A string from the left passes an object of the centre by the associativity constraint. -/
theorem stripLeft_centerExcitation (x a b : C)
    (e : a ⟶ b ⊗ (DrinfeldCenter.forget C).obj Z) :
    stripLeft (centerExcitation Z k) x a b e = x ◁ e ≫ (α_ x b _).inv := by
  change ((ρ_ (x ⊗ a)).inv ≫ (x ◁ e) ▷ 𝟙_ C ≫ passage Z x (𝟙_ C) b) ≫
      (ρ_ (x ⊗ b)).hom ▷ _ = _
  simp only [passage, halfBraiding_tensorUnit]
  monoidal

/-- A string from the right passes an object of the centre by its half-braiding. -/
theorem stripRight_centerExcitation (y a b : C)
    (e : a ⟶ b ⊗ (DrinfeldCenter.forget C).obj Z) :
    stripRight (centerExcitation Z k) y a b e =
      e ▷ y ≫ (α_ b _ y).hom ≫ b ◁ (DrinfeldCenter.halfBraiding Z y).hom ≫ (α_ b y _).inv := by
  change ((λ_ a).inv ▷ y ≫ (𝟙_ C ◁ e) ▷ y ≫ passage Z (𝟙_ C) y b) ≫
      ((λ_ b).hom ▷ y) ▷ _ = _
  simp only [passage]
  monoidal

variable (C) in
/-- The objects of the centre read as excitations. -/
def centerExcitationFunctor : DrinfeldCenter C ⥤ BoundaryExcitation k (C × Cᴹᵒᵖ) C where
  obj Z := centerExcitation Z k
  map {Z Z'} h :=
    { app := fun a b =>
        { toFun := fun e : a ⟶ b ⊗ (DrinfeldCenter.forget C).obj Z =>
            e ≫ b ◁ (DrinfeldCenter.forget C).map h
          map_add' := fun e e' => Preadditive.add_comp _ _ _ e e' _
          map_smul' := fun r e => Linear.smul_comp _ _ _ r e _ }
      mapLeft_app := fun _ f e => Category.assoc f e _
      mapRight_app := fun a b b' g => fun (e : a ⟶ b ⊗ (DrinfeldCenter.forget C).obj Z) => by
        change (e ≫ g ▷ _) ≫ b' ◁ _ = (e ≫ b ◁ _) ≫ g ▷ _
        rw [Category.assoc, Category.assoc, ← whisker_exchange]
      strip_app := fun p a b => fun (e : a ⟶ b ⊗ (DrinfeldCenter.forget C).obj Z) => by
        change ((p.1 ◁ e) ▷ p.2.unmop ≫ passage Z p.1 p.2.unmop b) ≫
            ((p.1 ⊗ b) ⊗ p.2.unmop) ◁ (DrinfeldCenter.forget C).map h =
          (p.1 ◁ (e ≫ b ◁ (DrinfeldCenter.forget C).map h)) ▷ p.2.unmop ≫
            passage Z' p.1 p.2.unmop b
        rw [passage, passage]
        calc _ = (p.1 ◁ e) ▷ p.2.unmop ≫ (𝟙 _ ⊗≫ ((p.1 ⊗ b) ◁
              ((DrinfeldCenter.halfBraiding Z p.2.unmop).hom ≫
                p.2.unmop ◁ (DrinfeldCenter.forget C).map h)) ⊗≫ 𝟙 _) := by monoidal
          _ = (p.1 ◁ e) ▷ p.2.unmop ≫ (𝟙 _ ⊗≫ ((p.1 ⊗ b) ◁
              ((DrinfeldCenter.forget C).map h ▷ p.2.unmop ≫
                (DrinfeldCenter.halfBraiding Z' p.2.unmop).hom)) ⊗≫ 𝟙 _) := by
              rw [DrinfeldCenter.halfBraiding_comm]
          _ = _ := by monoidal }
  map_id Z := BoundaryExcitation.Hom.ext (funext₂ fun a b => LinearMap.ext fun
    (e : a ⟶ b ⊗ (DrinfeldCenter.forget C).obj Z) => by
      change e ≫ b ◁ (DrinfeldCenter.forget C).map (𝟙 Z) = e
      simp)
  map_comp {Z Z' Z''} h h' := BoundaryExcitation.Hom.ext (funext₂ fun a b => LinearMap.ext fun
    (e : a ⟶ b ⊗ (DrinfeldCenter.forget C).obj Z) => by
      change e ≫ b ◁ (DrinfeldCenter.forget C).map (h ≫ h') =
        (e ≫ b ◁ (DrinfeldCenter.forget C).map h) ≫ b ◁ (DrinfeldCenter.forget C).map h'
      simp)

end StringNet.BulkFusion
