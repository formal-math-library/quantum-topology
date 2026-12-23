/-
The monoidal category of discs with loops.
-/
import Canon.Lemmas.Supplements.AnnulusCategory.LoopCategory

/-!
# The tensor product of discs with loops

The category of discs with loops is monoidal: a further disc on the left or on the right stands
still while a disc goes round the annulus.

* `Supplements.Loops.mulLeft`, `Supplements.Loops.mulRight`: a further disc on the left, and on
  the right.
* `Supplements.Loops.exchange`: morphisms of discs side by side commute.
-/

open CategoryTheory MonoidalCategory

namespace Supplements.Loops

universe v u

variable {X : Type u} [Category.{v} X] [MonoidalCategory X] [BraidedCategory X]

/-- An object of `X`, as an object of the category of discs with loops. -/
abbrev point (x : X) : LoopCategory X := ⟨x⟩

/-- The underlying object of `X`. -/
abbrev base (k : LoopCategory X) : X := k.as

/-- A morphism of `X`, as a morphism of discs. -/
abbrev disc {x y : X} (f : x ⟶ y) : point x ⟶ point y := (universal X).functor.map f

/-- The disc `y` beside `x` goes once round the annulus. -/
abbrev loop (x y : X) : point (x ⊗ y) ⟶ point (x ⊗ y) := ((universal X).loop x y).hom

@[reassoc]
theorem disc_comp {x y z : X} (f : x ⟶ y) (g : y ⟶ z) : disc (f ≫ g) = disc f ≫ disc g :=
  (universal X).functor.map_comp f g

theorem disc_id (x : X) : disc (𝟙 x) = 𝟙 (point x) :=
  (universal X).functor.map_id x

@[reassoc]
theorem loop_left {x x' : X} (f : x ⟶ x') (y : X) :
    disc (f ▷ y) ≫ loop x' y = loop x y ≫ disc (f ▷ y) :=
  (universal X).loop_left f y

@[reassoc]
theorem loop_right (x : X) {y y' : X} (g : y ⟶ y') :
    disc (x ◁ g) ≫ loop x y' = loop x y ≫ disc (x ◁ g) :=
  (universal X).loop_right x g

/-- A morphism of discs with the disc `x` on the left. -/
def mulLeft (x : X) {k l : LoopCategory X} (f : k ⟶ l) : point (x ⊗ base k) ⟶ point (x ⊗ base l) :=
  (lift ((universal X).left x)).map f

/-- A morphism of discs with the disc `x` on the right. -/
def mulRight {k l : LoopCategory X} (f : k ⟶ l) (x : X) :
    point (base k ⊗ x) ⟶ point (base l ⊗ x) :=
  (lift ((universal X).right x)).map f

@[simp]
theorem mulLeft_id (x : X) (k : LoopCategory X) : mulLeft x (𝟙 k) = 𝟙 _ :=
  (lift ((universal X).left x)).map_id k

theorem mulLeft_comp (x : X) {k l m : LoopCategory X} (f : k ⟶ l) (g : l ⟶ m) :
    mulLeft x (f ≫ g) = mulLeft x f ≫ mulLeft x g :=
  (lift ((universal X).left x)).map_comp f g

@[simp]
theorem mulRight_id (k : LoopCategory X) (x : X) : mulRight (𝟙 k) x = 𝟙 _ :=
  (lift ((universal X).right x)).map_id k

theorem mulRight_comp {k l m : LoopCategory X} (f : k ⟶ l) (g : l ⟶ m) (x : X) :
    mulRight (f ≫ g) x = mulRight f x ≫ mulRight g x :=
  (lift ((universal X).right x)).map_comp f g

theorem mulLeft_disc (w : X) {x y : X} (f : x ⟶ y) : mulLeft w (disc f) = disc (w ◁ f) :=
  lift_map _ f

theorem mulLeft_loop (w x y : X) : mulLeft w (loop x y) =
    disc (α_ w x y).inv ≫ loop (w ⊗ x) y ≫ disc (α_ w x y).hom :=
  lift_loop _ x y

theorem mulRight_disc {x y : X} (f : x ⟶ y) (w : X) : mulRight (disc f) w = disc (f ▷ w) :=
  lift_map _ f

theorem mulRight_loop (x y w : X) : mulRight (loop x y) w =
    disc (cross x y w).hom ≫ loop (x ⊗ w) y ≫ disc (cross x w y).hom :=
  lift_loop _ x y

theorem mulRight_disc_exchange {k l : LoopCategory X} (f : k ⟶ l) {x y : X} (g : x ⟶ y) :
    mulRight f x ≫ disc (base l ◁ g) = disc (base k ◁ g) ≫ mulRight f y := by
  let τ : lift ((universal X).right x) ⟶ lift ((universal X).right y) := natTrans
    { app w := disc (w ◁ g)
      naturality w w' h := by
        change mulRight (disc h) x ≫ disc _ = disc _ ≫ mulRight (disc h) y
        rw [mulRight_disc, mulRight_disc, ← disc_comp, ← disc_comp, whisker_exchange] }
    (fun w w' => by
      change mulRight (loop w w') x ≫ disc ((w ⊗ w') ◁ g) =
        disc ((w ⊗ w') ◁ g) ≫ mulRight (loop w w') y
      rw [mulRight_loop, mulRight_loop, ← disc_comp_assoc, cross_naturality_right, disc_comp_assoc,
        loop_left_assoc, ← disc_comp, cross_naturality_middle]
      simp only [disc_comp, Category.assoc])
  exact τ.naturality f

theorem mulRight_loop_exchange {k l : LoopCategory X} (f : k ⟶ l) (x y : X) :
    mulRight f (x ⊗ y) ≫ mulLeft (base l) (loop x y) =
      mulLeft (base k) (loop x y) ≫ mulRight f (x ⊗ y) := by
  let τ : lift ((universal X).right (x ⊗ y)) ⟶ lift ((universal X).right (x ⊗ y)) := natTrans
    { app w := mulLeft w (loop x y)
      naturality w w' h := by
        change mulRight (disc h) (x ⊗ y) ≫ mulLeft w' (loop x y) =
          mulLeft w (loop x y) ≫ mulRight (disc h) (x ⊗ y)
        rw [mulRight_disc, mulLeft_loop, mulLeft_loop, ← disc_comp_assoc,
          associator_inv_naturality_left, disc_comp_assoc, loop_left_assoc, ← disc_comp,
          associator_naturality_left]
        simp only [disc_comp, Category.assoc] }
    (fun a b => by
      change mulRight (loop a b) (x ⊗ y) ≫ mulLeft (a ⊗ b) (loop x y) =
        mulLeft (a ⊗ b) (loop x y) ≫ mulRight (loop a b) (x ⊗ y)
      have h : loop ((a ⊗ x) ⊗ b) y ≫ disc (cross (a ⊗ x) b y).hom ≫ loop ((a ⊗ x) ⊗ y) b ≫
          disc (cross (a ⊗ x) y b).hom = disc (cross (a ⊗ x) b y).hom ≫ loop ((a ⊗ x) ⊗ y) b ≫
            disc (cross (a ⊗ x) y b).hom ≫ loop ((a ⊗ x) ⊗ b) y :=
        (universal X).reflection (a ⊗ x) b y
      have e₁ : disc (cross a b (x ⊗ y)).hom = disc (α_ (a ⊗ b) x y).inv ≫
          disc ((cross a b x).hom ▷ y) ≫ disc (cross (a ⊗ x) b y).hom ≫
            disc ((α_ a x y).hom ▷ b) := by
        rw [cross_tensor_right]
        simp only [disc_comp]
      have e₂ : disc (cross a (x ⊗ y) b).hom = disc ((α_ a x y).inv ▷ b) ≫
          disc (cross (a ⊗ x) y b).hom ≫ disc ((cross a x b).hom ▷ y) ≫
            disc (α_ (a ⊗ b) x y).hom := by
        rw [cross_tensor_middle]
        simp only [disc_comp]
      have e₃ : disc (α_ (a ⊗ b) x y).hom ≫ disc (α_ (a ⊗ b) x y).inv = 𝟙 _ := by
        rw [← disc_comp, Iso.hom_inv_id, disc_id]
      have e₄ : disc ((α_ a x y).hom ▷ b) ≫ disc ((α_ a x y).inv ▷ b) = 𝟙 _ := by
        rw [← disc_comp, hom_inv_whiskerRight, disc_id]
      have n₁ := loop_left (α_ a x y).hom b
      have n₂ := loop_left (cross a x b).hom y
      have n₃ := loop_left (cross a b x).hom y
      rw [mulRight_loop, mulLeft_loop, e₁, e₂]
      simp only [Category.assoc]
      rw [reassoc_of% e₃, reassoc_of% e₃, reassoc_of% n₁, reassoc_of% e₄, reassoc_of% n₂,
        ← reassoc_of% h, ← reassoc_of% n₃, reassoc_of% n₁, reassoc_of% e₄])
  exact τ.naturality f

/-- Morphisms of discs side by side commute. -/
theorem exchange {k l k' l' : LoopCategory X} (f : k ⟶ l) (g : k' ⟶ l') :
    mulLeft (base k) g ≫ mulRight f (base l') = mulRight f (base k') ≫ mulLeft (base l) g := by
  let τ : lift ((universal X).left (base k)) ⟶ lift ((universal X).left (base l)) := natTrans
    { app w := mulRight f w
      naturality w w' h := by
        change mulLeft (base k) (disc h) ≫ mulRight f w' = mulRight f w ≫ mulLeft (base l) (disc h)
        rw [mulLeft_disc, mulLeft_disc, mulRight_disc_exchange] }
    (fun a b => (mulRight_loop_exchange f a b).symm)
  exact τ.naturality g

theorem associator_naturality_left {k l : LoopCategory X} (f : k ⟶ l) (x y : X) :
    mulRight (mulRight f x) y ≫ disc (α_ (base l) x y).hom =
      disc (α_ (base k) x y).hom ≫ mulRight f (x ⊗ y) := by
  let τ : lift ((universal X).right x) ⋙ lift ((universal X).right y) ⟶
      lift ((universal X).right (x ⊗ y)) := natTrans
    { app w := disc (α_ w x y).hom
      naturality w w' h := by
        change mulRight (mulRight (disc h) x) y ≫ disc _ = disc _ ≫ mulRight (disc h) (x ⊗ y)
        rw [mulRight_disc, mulRight_disc, mulRight_disc, ← disc_comp, ← disc_comp,
          MonoidalCategory.associator_naturality_left] }
    (fun a b => by
      change mulRight (mulRight (loop a b) x) y ≫ disc (α_ (a ⊗ b) x y).hom =
        disc (α_ (a ⊗ b) x y).hom ≫ mulRight (loop a b) (x ⊗ y)
      have h₁ : (α_ (a ⊗ b) x y).hom ≫ (cross a b (x ⊗ y)).hom =
          (cross a b x).hom ▷ y ≫ (cross (a ⊗ x) b y).hom ≫ (α_ a x y).hom ▷ b := by
        rw [cross_tensor_right, Iso.hom_inv_id_assoc]
      have h₂ : (α_ a x y).hom ▷ b ≫ (cross a (x ⊗ y) b).hom =
          (cross (a ⊗ x) y b).hom ≫ (cross a x b).hom ▷ y ≫ (α_ (a ⊗ b) x y).hom := by
        rw [cross_tensor_middle, hom_inv_whiskerRight_assoc]
      rw [mulRight_loop, mulRight_comp, mulRight_comp, mulRight_disc, mulRight_disc, mulRight_loop,
        mulRight_loop]
      have e₁ := congrArg disc h₁
      have e₂ := congrArg disc h₂
      simp only [disc_comp, Category.assoc] at e₁ e₂ ⊢
      rw [reassoc_of% e₁, loop_left_assoc, e₂])
  exact τ.naturality f

theorem associator_naturality_middle (x : X) {k l : LoopCategory X} (f : k ⟶ l) (y : X) :
    mulRight (mulLeft x f) y ≫ disc (α_ x (base l) y).hom =
      disc (α_ x (base k) y).hom ≫ mulLeft x (mulRight f y) := by
  let τ : lift ((universal X).left x) ⋙ lift ((universal X).right y) ⟶
      lift ((universal X).right y) ⋙ lift ((universal X).left x) := natTrans
    { app w := disc (α_ x w y).hom
      naturality w w' h := by
        change mulRight (mulLeft x (disc h)) y ≫ disc _ = disc _ ≫ mulLeft x (mulRight (disc h) y)
        rw [mulRight_disc, mulLeft_disc, mulRight_disc, mulLeft_disc, ← disc_comp, ← disc_comp,
          MonoidalCategory.associator_naturality_middle] }
    (fun a b => by
      change mulRight (mulLeft x (loop a b)) y ≫ disc (α_ x (a ⊗ b) y).hom =
        disc (α_ x (a ⊗ b) y).hom ≫ mulLeft x (mulRight (loop a b) y)
      have h₁ : (α_ x (a ⊗ b) y).hom ≫ x ◁ (cross a b y).hom ≫ (α_ x (a ⊗ y) b).inv =
          (α_ x a b).inv ▷ y ≫ (cross (x ⊗ a) b y).hom ≫ (α_ x a y).hom ▷ b := by
        simp only [cross_hom]
        monoidal
      have h₂ : (α_ x a y).hom ▷ b ≫ (α_ x (a ⊗ y) b).hom ≫ x ◁ (cross a y b).hom =
          (cross (x ⊗ a) y b).hom ≫ (α_ x a b).hom ▷ y ≫ (α_ x (a ⊗ b) y).hom := by
        simp only [cross_hom]
        monoidal
      rw [mulRight_loop, mulLeft_comp, mulLeft_comp, mulLeft_disc, mulLeft_disc, mulLeft_loop,
        mulLeft_loop, mulRight_comp, mulRight_comp, mulRight_disc, mulRight_disc, mulRight_loop]
      have e₁ := congrArg disc h₁
      have e₂ := congrArg disc h₂
      simp only [disc_comp, Category.assoc] at e₁ e₂ ⊢
      rw [reassoc_of% e₁, loop_left_assoc, e₂])
  exact τ.naturality f

theorem associator_naturality_right (x y : X) {k l : LoopCategory X} (f : k ⟶ l) :
    mulLeft (x ⊗ y) f ≫ disc (α_ x y (base l)).hom =
      disc (α_ x y (base k)).hom ≫ mulLeft x (mulLeft y f) := by
  let τ : lift ((universal X).left (x ⊗ y)) ⟶
      lift ((universal X).left y) ⋙ lift ((universal X).left x) := natTrans
    { app w := disc (α_ x y w).hom
      naturality w w' h := by
        change mulLeft (x ⊗ y) (disc h) ≫ disc _ = disc _ ≫ mulLeft x (mulLeft y (disc h))
        rw [mulLeft_disc, mulLeft_disc, mulLeft_disc, ← disc_comp, ← disc_comp,
          MonoidalCategory.associator_naturality_right] }
    (fun a b => by
      change mulLeft (x ⊗ y) (loop a b) ≫ disc (α_ x y (a ⊗ b)).hom =
        disc (α_ x y (a ⊗ b)).hom ≫ mulLeft x (mulLeft y (loop a b))
      have h₁ : (α_ x y (a ⊗ b)).hom ≫ x ◁ (α_ y a b).inv ≫ (α_ x (y ⊗ a) b).inv =
          (α_ (x ⊗ y) a b).inv ≫ (α_ x y a).hom ▷ b := by
        monoidal
      have h₂ : (α_ x y a).hom ▷ b ≫ (α_ x (y ⊗ a) b).hom ≫ x ◁ (α_ y a b).hom =
          (α_ (x ⊗ y) a b).hom ≫ (α_ x y (a ⊗ b)).hom := by
        monoidal
      have e₁ := congrArg disc h₁
      have e₂ := congrArg disc h₂
      rw [mulLeft_loop, mulLeft_loop, mulLeft_comp, mulLeft_comp, mulLeft_disc, mulLeft_disc,
        mulLeft_loop]
      simp only [disc_comp, Category.assoc] at e₁ e₂ ⊢
      rw [reassoc_of% e₁, loop_left_assoc, e₂])
  exact τ.naturality f

theorem leftUnitor_naturality {k l : LoopCategory X} (f : k ⟶ l) :
    mulLeft (𝟙_ X) f ≫ disc (λ_ (base l)).hom = disc (λ_ (base k)).hom ≫ f := by
  let τ : lift ((universal X).left (𝟙_ X)) ⟶ 𝟭 (LoopCategory X) := natTrans
    { app w := disc (λ_ w).hom
      naturality w w' h := by
        change mulLeft (𝟙_ X) (disc h) ≫ disc _ = disc _ ≫ disc h
        rw [mulLeft_disc, ← disc_comp, ← disc_comp, MonoidalCategory.leftUnitor_naturality] }
    (fun a b => by
      change mulLeft (𝟙_ X) (loop a b) ≫ disc (λ_ (a ⊗ b)).hom = disc (λ_ (a ⊗ b)).hom ≫ loop a b
      have h : (λ_ (a ⊗ b)).hom = (α_ (𝟙_ X) a b).inv ≫ (λ_ a).hom ▷ b := by monoidal
      rw [mulLeft_loop, h, disc_comp_assoc, loop_left, Category.assoc, Category.assoc, ← disc_comp,
        Iso.hom_inv_id_assoc])
  exact τ.naturality f

theorem rightUnitor_naturality {k l : LoopCategory X} (f : k ⟶ l) :
    mulRight f (𝟙_ X) ≫ disc (ρ_ (base l)).hom = disc (ρ_ (base k)).hom ≫ f := by
  let τ : lift ((universal X).right (𝟙_ X)) ⟶ 𝟭 (LoopCategory X) := natTrans
    { app w := disc (ρ_ w).hom
      naturality w w' h := by
        change mulRight (disc h) (𝟙_ X) ≫ disc _ = disc _ ≫ disc h
        rw [mulRight_disc, ← disc_comp, ← disc_comp, MonoidalCategory.rightUnitor_naturality] }
    (fun a b => by
      change mulRight (loop a b) (𝟙_ X) ≫ disc (ρ_ (a ⊗ b)).hom = disc (ρ_ (a ⊗ b)).hom ≫ loop a b
      have h₁ : (ρ_ (a ⊗ b)).hom = (cross a b (𝟙_ X)).hom ≫ (ρ_ a).hom ▷ b := by
        simp [cross_hom]
      have h₂ : (cross a (𝟙_ X) b).hom ≫ (ρ_ (a ⊗ b)).hom = (ρ_ a).hom ▷ b := by
        simp [cross_hom]
      rw [mulRight_loop, Category.assoc, Category.assoc, ← disc_comp, h₂, h₁, disc_comp_assoc,
        loop_left])
  exact τ.naturality f

instance : MonoidalCategoryStruct (LoopCategory X) where
  tensorObj k l := point (base k ⊗ base l)
  whiskerLeft k _ _ g := mulLeft (base k) g
  whiskerRight f l := mulRight f (base l)
  tensorUnit := point (𝟙_ X)
  associator k l m := (universal X).functor.mapIso (α_ (base k) (base l) (base m))
  leftUnitor k := (universal X).functor.mapIso (λ_ (base k))
  rightUnitor k := (universal X).functor.mapIso (ρ_ (base k))

instance : MonoidalCategory (LoopCategory X) where
  id_tensorHom_id k l := by
    change mulRight (𝟙 k) _ ≫ mulLeft _ (𝟙 l) = 𝟙 _
    rw [mulRight_id, mulLeft_id]
    exact Category.comp_id _
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    change (mulRight f₁ _ ≫ mulLeft _ f₂) ≫ mulRight g₁ _ ≫ mulLeft _ g₂ =
      mulRight (f₁ ≫ g₁) _ ≫ mulLeft _ (f₂ ≫ g₂)
    have h := exchange g₁ f₂
    rw [mulRight_comp, mulLeft_comp, Category.assoc, Category.assoc, reassoc_of% h]
  whiskerLeft_id k l := mulLeft_id _ _
  id_whiskerRight k l := mulRight_id _ _
  associator_naturality {k₁ k₂ k₃ l₁ l₂ l₃} f₁ f₂ f₃ := by
    change (mulRight (mulRight f₁ (base k₂) ≫ mulLeft (base l₁) f₂) (base k₃) ≫
      mulLeft (base l₁ ⊗ base l₂) f₃) ≫ disc (α_ (base l₁) (base l₂) (base l₃)).hom =
        disc (α_ (base k₁) (base k₂) (base k₃)).hom ≫ mulRight f₁ (base k₂ ⊗ base k₃) ≫
          mulLeft (base l₁) (mulRight f₂ (base k₃) ≫ mulLeft (base l₂) f₃)
    have h₁ := associator_naturality_left f₁ (base k₂) (base k₃)
    have h₂ := associator_naturality_middle (base l₁) f₂ (base k₃)
    rw [mulRight_comp, mulLeft_comp, Category.assoc, Category.assoc, associator_naturality_right,
      reassoc_of% h₂, reassoc_of% h₁]
  leftUnitor_naturality f := leftUnitor_naturality f
  rightUnitor_naturality f := rightUnitor_naturality f
  pentagon k l m n := by
    have h := congrArg disc (MonoidalCategory.pentagon (base k) (base l) (base m) (base n))
    rw [disc_comp, disc_comp, disc_comp, ← mulRight_disc, ← mulLeft_disc] at h
    exact h
  triangle k l := by
    have h := congrArg disc (MonoidalCategory.triangle (base k) (base l))
    rw [disc_comp, ← mulRight_disc, ← mulLeft_disc] at h
    exact h

end Supplements.Loops
