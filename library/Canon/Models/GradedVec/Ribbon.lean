import Canon.CategoryTheory.Monoidal.Ribbon.Coend
import Canon.Models.GradedVec.Braided

open CategoryTheory MonoidalCategory TensorProduct

namespace CategoryTheory.GradedVec

section

variable {k : Type} [Field k] {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {β : Bichar k A}

namespace RibbonAux

omit [Fintype A] [DecidableEq A] in
/-- `homMk f` on the fibre `a` is `f a`. -/
@[simp] theorem homMk_app {X Y : GrVec k A β} (f : ∀ a, fib X a →ₗ[k] fib Y a) (a : A) :
    ((homMk f : X ⟶ Y) a).hom.hom = f a := rfl

omit [Fintype A] [DecidableEq A] in
/-- A composite on the fibre `a`. -/
@[simp] theorem comp_app {X Y Z : GrVec k A β} (f : X ⟶ Y) (g : Y ⟶ Z) (a : A) :
    ((f ≫ g) a).hom.hom = (g a).hom.hom ∘ₗ (f a).hom.hom := rfl

omit [Fintype A] [DecidableEq A] in
/-- The identity on the fibre `a`. -/
@[simp] theorem id_app (X : GrVec k A β) (a : A) :
    ((𝟙 X : X ⟶ X) a).hom.hom = LinearMap.id := rfl

/-- The braiding on the fibre `g` is `braidFib`. -/
@[simp] theorem braiding_app (X Y : GrVec k A β) (g : A) :
    ((β_ X Y).hom g).hom.hom = braidFib β.toFun (fib X) (fib Y) g := rfl

/-- `f ⊗ f'` on the fibre `g` is `tensorHomFib`. -/
@[simp] theorem tensorHom_app {X X' Y Y' : GrVec k A β} (f : X ⟶ X') (f' : Y ⟶ Y') (g : A) :
    ((f ⊗ₘ f') g).hom.hom = tensorHomFib (X := fib X) (Y := fib Y) f f' g := rfl

/-- `f ▷ Y` on the fibre `g`. -/
@[simp] theorem whiskerRight_app {X X' : GrVec k A β} (f : X ⟶ X') (Y : GrVec k A β) (g : A) :
    ((f ▷ Y) g).hom.hom =
      tensorHomFib (X := fib X) (Y := fib Y) (Y' := fib Y) f (fun a => 𝟙 (fib Y a)) g := rfl

/-- `X ◁ f` on the fibre `g`. -/
@[simp] theorem whiskerLeft_app (X : GrVec k A β) {Y Y' : GrVec k A β} (f : Y ⟶ Y') (g : A) :
    ((X ◁ f) g).hom.hom =
      tensorHomFib (X := fib X) (X' := fib X) (Y := fib Y) (fun a => 𝟙 (fib X a)) f g := rfl

/-- The right coevaluation `𝟙 → X ⊗ Xᘁ` on the fibre `g` is `coevRightFib`. -/
@[simp] theorem coevaluation_app (X : GrVec k A β) (g : A) :
    ((η_ X Xᘁ) g).hom.hom = coevRightFib (fib X) g := rfl

attribute [simp] MonoidalAux.tensorHomFib_apply

omit [DecidableEq A] in
/-- `braidFib` in the component `a`. -/
@[simp] theorem braidFib_apply (b : A → A → k) (X Y : A → FGModuleCat.{0} k) (g : A)
    (v : tensorFib X Y g) (a : A) :
    braidFib b X Y g v a = b (g - a) a •
      TensorProduct.map (tr Y (sub_sub_cancel g a)) LinearMap.id
        (TensorProduct.comm k _ _ (v (g - a))) := rfl

omit [Fintype A] [DecidableEq A] in
/-- Transporting the component `c` of a fibre of `X ⊗ Y` along `c = a` gives the component
`a`. -/
theorem map_tr_tr (X Y : A → FGModuleCat.{0} k) (g : A) (v : ∀ a, X a ⊗[k] Y (g - a))
    {c a : A} (h : c = a) (h' : g - c = g - a) :
    TensorProduct.map (tr X h) (tr Y h') (v c) = v a := by
  subst h; simp [tr_self]

/-- Two swaps around two maps on one side give the tensor product of the maps. -/
theorem comm_map_comm {U V U' V' : Type} [AddCommGroup U] [Module k U] [AddCommGroup V]
    [Module k V] [AddCommGroup U'] [Module k U'] [AddCommGroup V'] [Module k V']
    (f : U →ₗ[k] U') (f' : V →ₗ[k] V') (w : U ⊗[k] V) :
    TensorProduct.map f LinearMap.id (TensorProduct.comm k _ _
      (TensorProduct.map f' LinearMap.id (TensorProduct.comm k _ _ w))) =
      TensorProduct.map f f' w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Fintype A] [DecidableEq A] in
/-- `β(a, a) β(a, -a) = 1`. -/
theorem diag_mul_neg (β : Bichar k A) (a : A) : β.toFun a a * β.toFun a (-a) = 1 := by
  rw [← β.map_add_right, add_neg_cancel, β.map_zero_right]

omit [Fintype A] [DecidableEq A] in
/-- `β(a, a) ≠ 0`. -/
theorem diag_ne_zero (β : Bichar k A) (a : A) : β.toFun a a ≠ 0 :=
  left_ne_zero_of_mul_eq_one (diag_mul_neg β a)

omit [Fintype A] [DecidableEq A] in
/-- `β(-a, -a) = β(a, a)`. -/
theorem diag_neg (β : Bichar k A) (a : A) : β.toFun (-a) (-a) = β.toFun a a := by
  have h1 : β.toFun (-a) (-a) * β.toFun a (-a) = 1 := by
    rw [← β.map_add_left, neg_add_cancel, β.map_zero_left]
  have h2 := diag_mul_neg β a
  calc β.toFun (-a) (-a) = β.toFun (-a) (-a) * (β.toFun a (-a) * β.toFun a a) := by
        rw [mul_comm (β.toFun a (-a)), h2, mul_one]
    _ = β.toFun a a := by rw [← mul_assoc, h1, one_mul]

omit [Fintype A] [DecidableEq A] in
/-- `β(a + b, a + b) = β(b, a) β(a, a) β(b, b) β(a, b)`. -/
theorem diag_add (β : Bichar k A) (a b g : A) (h : g = a + b) :
    β.toFun g g = β.toFun b a * (β.toFun a a * β.toFun b b * β.toFun a b) := by
  subst h; rw [β.map_add_left, β.map_add_right, β.map_add_right]; ring

omit [DecidableEq A] in
/-- The balance equation in the component `a` of the fibre `g` of `X ⊗ Y`. -/
theorem twist_tensor_fib (X Y : A → FGModuleCat.{0} k) (g : A) (v : tensorFib X Y g) (a : A) :
    β.toFun g g • v a = TensorProduct.map (β.toFun a a • LinearMap.id)
      (β.toFun (g - a) (g - a) • LinearMap.id)
      (braidFib β.toFun Y X g (braidFib β.toFun X Y g v) a) := by
  rw [braidFib_apply, LinearMap.map_smul, braidFib_apply]
  simp only [map_smul, comm_map_comm, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
    TensorProduct.map_id, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
  rw [map_tr_tr X Y g v (sub_sub_cancel g a)]
  congr 1
  rw [sub_sub_cancel, diag_add β a (g - a) g (by abel)]
  ring

/-- In a right rigid category, `fᘁ` is the unique `g` with `η ≫ f ▷ Xᘁ = η ≫ X ◁ g`. -/
theorem rightAdjointMate_eq_of_coevaluation {C : Type*} [Category C] [MonoidalCategory C]
    {X : C} [HasRightDual X] (f : X ⟶ X) (g : Xᘁ ⟶ Xᘁ)
    (h : η_ X Xᘁ ≫ f ▷ Xᘁ = η_ X Xᘁ ≫ X ◁ g) : fᘁ = g := by
  have hρ : tensorLeftHomEquiv (𝟙_ C) X Xᘁ Xᘁ (ρ_ Xᘁ).hom = η_ X Xᘁ := by
    have := tensorLeftHomEquiv_symm_coevaluation_comp_whiskerRight (𝟙 X)
    simp only [MonoidalCategory.id_whiskerRight, Category.comp_id, rightAdjointMate_id] at this
    rw [← this, Equiv.apply_symm_apply]
  have key : ∀ g' : Xᘁ ⟶ Xᘁ,
      η_ X Xᘁ ≫ X ◁ g' = tensorLeftHomEquiv (𝟙_ C) X Xᘁ Xᘁ ((ρ_ Xᘁ).hom ≫ g') := by
    intro g'; rw [tensorLeftHomEquiv_naturality, hρ]
  have h2 := (coevaluation_comp_rightAdjointMate f).trans h
  rw [key, key] at h2
  exact (cancel_epi (ρ_ Xᘁ).hom).1 ((tensorLeftHomEquiv _ _ _ _).injective h2)

/-- On the fibre `g` of the right coevaluation, `θ_X ⊗ 1` and `1 ⊗ θ_{Xᘁ}` agree. -/
theorem coevRightFib_twist (β : Bichar k A) (X : A → FGModuleCat.{0} k) (g : A)
    (u : Z0 g → k) (c : A) :
    tensorHomFib (fun a => FGModuleCat.ofHom (twistFib β.toFun X a))
      (fun a => 𝟙 (dualObj X a)) g (coevRightFib X g u) c =
    tensorHomFib (fun a => 𝟙 (X a))
      (fun a => FGModuleCat.ofHom (twistFib β.toFun (dualObj X) a)) g (coevRightFib X g u) c := by
  rw [MonoidalAux.tensorHomFib_apply, MonoidalAux.tensorHomFib_apply]
  simp only [twistFib, FGModuleCat.hom_hom_id, ofHom_hom_hom, TensorProduct.map_smul_left,
    TensorProduct.map_smul_right, TensorProduct.map_id, LinearMap.smul_apply, LinearMap.id_apply]
  by_cases h : g = 0
  · subst h; simp only [zero_sub, diag_neg]
  · have : coevRightFib X g u c = 0 := by simp [coevRightFib, h]
    rw [this, smul_zero, smul_zero]

/-- The twists of `X` and of `Xᘁ` agree on the right coevaluation `𝟙 → X ⊗ Xᘁ`. -/
theorem coevaluation_twist (X : GrVec k A β) :
    η_ X Xᘁ ≫ homMk (fun a => twistFib β.toFun (fib X) a) ▷ Xᘁ =
      η_ X Xᘁ ≫ X ◁ homMk (fun a => twistFib β.toFun (fib Xᘁ) a) :=
  hom_ext fun g => by
    ext u
    funext c
    simp only [comp_app, LinearMap.comp_apply, whiskerRight_app, whiskerLeft_app,
      coevaluation_app]
    exact coevRightFib_twist β (fib X) g u c

end RibbonAux

omit [Fintype A] [DecidableEq A] in
/-- The twist followed by its inverse is the identity. -/
theorem twist_hom_inv_id (X : GrVec k A β) :
    homMk (fun a => twistFib β.toFun (fib X) a) ≫
      homMk (fun a => (β.toFun a a)⁻¹ • LinearMap.id) = 𝟙 X :=
  hom_ext fun a => by
    ext v; simp [twistFib, smul_smul, inv_mul_cancel₀ (RibbonAux.diag_ne_zero β a)]

omit [Fintype A] [DecidableEq A] in
/-- The inverse twist followed by the twist is the identity. -/
theorem twist_inv_hom_id (X : GrVec k A β) :
    homMk (fun a => (β.toFun a a)⁻¹ • LinearMap.id) ≫
      homMk (fun a => twistFib β.toFun (fib X) a) = 𝟙 X :=
  hom_ext fun a => by
    ext v; simp [twistFib, smul_smul, mul_inv_cancel₀ (RibbonAux.diag_ne_zero β a)]

omit [Fintype A] [DecidableEq A] in
/-- The twist is natural: it is a scalar on each fibre. -/
theorem twist_naturality {X Y : GrVec k A β} (f : X ⟶ Y) :
    f ≫ homMk (fun a => twistFib β.toFun (fib Y) a) =
      homMk (fun a => twistFib β.toFun (fib X) a) ≫ f :=
  hom_ext fun a => by ext v; simp [twistFib]

/-- The balance equation `θ_{X ⊗ Y} = c_{X,Y} ≫ c_{Y,X} ≫ (θ_X ⊗ θ_Y)`. -/
theorem twist_tensor (X Y : GrVec k A β) :
    homMk (fun a => twistFib β.toFun (fib (X ⊗ Y)) a) =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫
        (homMk (fun a => twistFib β.toFun (fib X) a) ⊗ₘ
          homMk (fun a => twistFib β.toFun (fib Y) a)) :=
  hom_ext fun g => by
    ext v
    funext a
    simp only [RibbonAux.homMk_app, RibbonAux.comp_app, LinearMap.comp_apply, twistFib,
      RibbonAux.tensorHom_app, RibbonAux.braiding_app]
    exact RibbonAux.twist_tensor_fib (fib X) (fib Y) g v a

/-- The ribbon condition `θ_{Xᘁ} = (θ_X)ᘁ`. -/
theorem twist_rightDual (X : GrVec k A β) :
    homMk (fun a => twistFib β.toFun (fib Xᘁ) a) =
      (homMk (fun a => twistFib β.toFun (fib X) a) : X ⟶ X)ᘁ :=
  (RibbonAux.rightAdjointMate_eq_of_coevaluation _ _ (RibbonAux.coevaluation_twist X)).symm

end

section

variable {k : Type} [Field k] {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {β : Bichar k A}

/-- The ribbon structure of `GrVec k A β`: the twist is `β(a, a)` in degree `a`. -/
noncomputable instance : RibbonCategory (GrVec k A β) where
  twist X :=
    { hom := homMk fun a => twistFib β.toFun (fib X) a
      inv := homMk fun a => (β.toFun a a)⁻¹ • LinearMap.id
      hom_inv_id := twist_hom_inv_id X
      inv_hom_id := twist_inv_hom_id X }
  twist_naturality := twist_naturality
  twist_tensor := twist_tensor
  twist_rightDual := twist_rightDual

end

end CategoryTheory.GradedVec
