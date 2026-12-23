import Canon.Lemmas.TensorCat.GCrossed.ActionCrossing
import Canon.TensorCat.GCrossed

/-!
# Crossed braidings in the form of Turaev and Virelizier

A braided `G`-crossed category exchanges `X ⊗ Y` with `T_g Y ⊗ X` for `X` of degree `g`.  Turaev and
Virelizier let the second factor act instead: for `Y` of degree `β` their braiding goes from `X ⊗ Y`
to `Y ⊗ φ_β X`, with a crossing `φ` such that `φ_α φ_β ≅ φ_{βα}`.  The two forms are the same
structure: `φ_α = T_{α⁻¹}`, and each braiding is inverse to the other.

* `TensorCat.GBraiding k γ φ`: a braiding in their form of a graded category with the crossing `φ`.
* `TensorCat.BraidedGCrossed.gBraiding`: the one of a braided `G`-crossed category.
* `TensorCat.BraidedGCrossed.bijective_gBraiding`: this is a bijection.
-/

open CategoryTheory MonoidalCategory MulOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

noncomputable section

namespace TensorCat

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]

variable (k) in
/-- A `G`-braiding in the form of Turaev and Virelizier, of a category graded by `G` with a crossing
`φ`: the functors `φ_α`, for which `φ_α φ_β ≅ φ_{βα}`, are linear and send `C_β` to `C_{α⁻¹βα}`; for
every `X` and every `Y` of degree `β` there is an isomorphism `τ_{X,Y} : X ⊗ Y ≅ Y ⊗ φ_β X`, natural
in both, that is compatible with tensor products in the first and in the second factor and with the
crossing.

See more: turaev-virelizier-3-dimensional-homotopy p.5
See more: turaev-virelizier-3-dimensional-homotopy p.6
Convention: the functors of the crossing are monoidal; pivotality is a separate condition. -/
structure GBraiding (γ : Grading G C) (φ : GroupAction Gᵐᵒᵖ C) where
  /-- The functors of the crossing are additive. -/
  map_add (α : G) {X Y : C} (f f' : X ⟶ Y) :
    (φ.F (op α)).map (f + f') = (φ.F (op α)).map f + (φ.F (op α)).map f'
  /-- The functors of the crossing are linear over `k`. -/
  map_smul (α : G) (a : k) {X Y : C} (f : X ⟶ Y) :
    (φ.F (op α)).map (a • f) = a • (φ.F (op α)).map f
  /-- The functor `φ_α` sends objects of degree `β` to objects of degree `α⁻¹ * β * α`. -/
  map_component (α β : G) (X : C) (hX : γ.component β X) :
    γ.component (α⁻¹ * β * α) ((φ.F (op α)).obj X)
  /-- The braiding `τ_{X,Y}`, for `Y` homogeneous of degree `β`. -/
  τ (β : G) (X Y : C) (hY : γ.component β Y) : X ⊗ Y ≅ Y ⊗ (φ.F (op β)).obj X
  /-- The braiding is natural in its first argument. -/
  naturality_left (β : G) {X X' : C} (f : X ⟶ X') (Y : C) (hY : γ.component β Y) :
    f ▷ Y ≫ (τ β X' Y hY).hom = (τ β X Y hY).hom ≫ Y ◁ (φ.F (op β)).map f
  /-- The braiding is natural in its second argument. -/
  naturality_right (β : G) (X : C) {Y Y' : C} (hY : γ.component β Y) (hY' : γ.component β Y')
    (f : Y ⟶ Y') :
    X ◁ f ≫ (τ β X Y' hY').hom = (τ β X Y hY).hom ≫ f ▷ (φ.F (op β)).obj X
  /-- The braiding with a tensor product in the first argument. -/
  tensor_left (β : G) (X Y Z : C) (hZ : γ.component β Z) :
    (τ β (X ⊗ Y) Z hZ).hom =
      (α_ X Y Z).hom ≫ X ◁ (τ β Y Z hZ).hom ≫ (α_ X Z _).inv ≫ (τ β X Z hZ).hom ▷ _ ≫
        (α_ Z _ _).hom ≫ Z ◁ μ (φ.F (op β)) X Y
  /-- The braiding with a tensor product in the second argument. -/
  tensor_right (β β' : G) (X Y Z : C) (hY : γ.component β Y) (hZ : γ.component β' Z) :
    (τ (β * β') X (Y ⊗ Z) (γ.tensor_mem hY hZ)).hom =
      (α_ X Y Z).inv ≫ (τ β X Y hY).hom ▷ Z ≫ (α_ Y _ Z).hom ≫
        Y ◁ (τ β' ((φ.F (op β)).obj X) Z hZ).hom ≫ (α_ Y Z _).inv ≫
          (Y ⊗ Z) ◁ (φ.γ (op β') (op β)).hom.app X
  /-- The braiding is compatible with the crossing. -/
  map_τ (α β : G) (X Y : C) (hY : γ.component β Y) :
    μ (φ.F (op α)) X Y ≫ (φ.F (op α)).map (τ β X Y hY).hom ≫
        δ (φ.F (op α)) Y ((φ.F (op β)).obj X) ≫
          (φ.F (op α)).obj Y ◁ (φ.γ (op α) (op β)).hom.app X =
      (τ (α⁻¹ * β * α) ((φ.F (op α)).obj X) ((φ.F (op α)).obj Y)
          (map_component α β Y hY)).hom ≫
        (φ.F (op α)).obj Y ◁ ((φ.γ (op (α⁻¹ * β * α)) (op α)).hom.app X ≫
          eqToHom (congrArg (fun m => (φ.F (op m)).obj X)
            (by simp [mul_assoc] : α * (α⁻¹ * β * α) = β * α)))

namespace BraidedGCrossed

variable (S : BraidedGCrossed k G C)

/-- The compatibility of the braiding with the action, with products named. -/
theorem braiding_action' {g h p q : G} (hq : g * h = q) (hp : p * g = q) (X : C)
    (hX : S.grading.component h X) (hX' : S.grading.component p ((S.action.F g).obj X)) (Y : C) :
    (S.action.F g).map (S.braiding h X hX Y).hom ≫ δ (S.action.F g) ((S.action.F h).obj Y) X ≫
        (S.action.mulIso hq).hom.app Y ▷ (S.action.F g).obj X =
      δ (S.action.F g) X Y ≫
        (S.braiding p ((S.action.F g).obj X) hX' ((S.action.F g).obj Y)).hom ≫
          (S.action.mulIso hp).hom.app Y ▷ (S.action.F g).obj X := by
  subst hq
  obtain rfl : p = g * h * g⁻¹ := by rw [← hp]; simp
  rw [GroupAction.mulIso_rfl, S.braiding_action g h X hX Y]
  simp only [GroupAction.mulIso, Iso.trans_hom, NatTrans.comp_app, GroupAction.congrIso_hom_app]

/-- The isomorphism `Y ⊗ φ_β X ≅ X ⊗ Y` of the crossed braiding of `Y` with `φ_β X = T_{β⁻¹} X`; its
inverse is the braiding of Turaev and Virelizier. -/
def unexchange (β : G) (X Y : C) (hY : S.grading.component β Y) :
    Y ⊗ (S.action.F β⁻¹).obj X ≅ X ⊗ Y :=
  S.braiding β Y hY ((S.action.F β⁻¹).obj X) ≪≫
    whiskerRightIso ((S.action.cancelIso (mul_inv_cancel β)).app X) Y

theorem unexchange_naturality_left (β : G) {X X' : C} (f : X ⟶ X') (Y : C)
    (hY : S.grading.component β Y) :
    Y ◁ (S.action.F β⁻¹).map f ≫ (S.unexchange β X' Y hY).hom =
      (S.unexchange β X Y hY).hom ≫ f ▷ Y := by
  have h₁ := S.braiding_naturality_right β Y hY ((S.action.F β⁻¹).map f)
  have h₂ := (S.action.cancelIso (mul_inv_cancel β)).hom.naturality f
  simp only [Functor.comp_map, Functor.id_map] at h₂
  simp only [unexchange, Iso.trans_hom, whiskerRightIso_hom, Iso.app_hom, Category.assoc]
  rw [reassoc_of% h₁, ← comp_whiskerRight, h₂, comp_whiskerRight]

theorem unexchange_naturality_right (β : G) (X : C) {Y Y' : C} (hY : S.grading.component β Y)
    (hY' : S.grading.component β Y') (f : Y ⟶ Y') :
    f ▷ (S.action.F β⁻¹).obj X ≫ (S.unexchange β X Y' hY').hom =
      (S.unexchange β X Y hY).hom ≫ X ◁ f := by
  have h₁ := S.braiding_naturality_left β hY hY' f ((S.action.F β⁻¹).obj X)
  simp only [unexchange, Iso.trans_hom, whiskerRightIso_hom, Iso.app_hom, Category.assoc]
  rw [reassoc_of% h₁, whisker_exchange]
  rfl

theorem unexchange_tensor_left (β : G) (X Y Z : C) (hZ : S.grading.component β Z) :
    Z ◁ μ (S.action.F β⁻¹) X Y ≫ (S.unexchange β (X ⊗ Y) Z hZ).hom =
      (α_ Z _ _).inv ≫ (S.unexchange β X Z hZ).hom ▷ _ ≫ (α_ X Z _).hom ≫
        X ◁ (S.unexchange β Y Z hZ).hom ≫ (α_ X Y Z).inv := by
  have h₁ := S.braiding_naturality_right β Z hZ (μ (S.action.F β⁻¹) X Y)
  have h₂ := S.action.map_μ_cancelIso (mul_inv_cancel β) X Y
  have h₃ := S.hexagon_forward β Z hZ ((S.action.F β⁻¹).obj X) ((S.action.F β⁻¹).obj Y)
  have h₄ : (S.braiding β Z hZ ((S.action.F β⁻¹).obj X ⊗ (S.action.F β⁻¹).obj Y)).hom ≫
      δ (S.action.F β) ((S.action.F β⁻¹).obj X) ((S.action.F β⁻¹).obj Y) ▷ Z =
        (α_ _ _ _).inv ≫ (S.braiding β Z hZ ((S.action.F β⁻¹).obj X)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          _ ◁ (S.braiding β Z hZ ((S.action.F β⁻¹).obj Y)).hom ≫ (α_ _ _ _).inv := by
    rw [← cancel_epi (α_ Z ((S.action.F β⁻¹).obj X) ((S.action.F β⁻¹).obj Y)).hom,
      ← cancel_mono (α_ ((S.action.F β).obj ((S.action.F β⁻¹).obj X))
        ((S.action.F β).obj ((S.action.F β⁻¹).obj Y)) Z).hom]
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] using h₃
  simp only [unexchange, Iso.trans_hom, whiskerRightIso_hom, Iso.app_hom]
  rw [reassoc_of% h₁, ← comp_whiskerRight, h₂, comp_whiskerRight, reassoc_of% h₄]
  generalize (S.action.cancelIso (mul_inv_cancel β)).hom.app X = e
  generalize (S.action.cancelIso (mul_inv_cancel β)).hom.app Y = e'
  generalize (S.braiding β Z hZ ((S.action.F β⁻¹).obj X)).hom = c
  generalize (S.braiding β Z hZ ((S.action.F β⁻¹).obj Y)).hom = c'
  simp only [Functor.id_obj, Functor.comp_obj] at e e' ⊢
  calc
    _ = (α_ _ _ _).inv ≫ c ▷ _ ≫ (α_ _ _ _).hom ≫ (_ ◁ c' ≫ e ▷ _) ≫ X ◁ e' ▷ Z ≫
        (α_ _ _ _).inv := by
      rw [MonoidalCategory.tensorHom_def]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

theorem unexchange_tensor_right (β β' : G) (X Y Z : C) (hY : S.grading.component β Y)
    (hZ : S.grading.component β' Z) :
    (Y ⊗ Z) ◁ (S.action.mulIso (mul_inv_rev β β').symm).hom.app X ≫
        (S.unexchange (β * β') X (Y ⊗ Z) (S.grading.tensor_mem hY hZ)).hom =
      (α_ Y Z _).hom ≫ Y ◁ (S.unexchange β' ((S.action.F β⁻¹).obj X) Z hZ).hom ≫ (α_ Y _ Z).inv ≫
        (S.unexchange β X Y hY).hom ▷ Z ≫ (α_ X Y Z).hom := by
  have h₁ := S.braiding_naturality_right (β * β') (Y ⊗ Z) (S.grading.tensor_mem hY hZ)
    ((S.action.mulIso (mul_inv_rev β β').symm).hom.app X)
  have h₂ : (S.action.F (β * β')).map ((S.action.mulIso (mul_inv_rev β β').symm).hom.app X) ≫
      (S.action.cancelIso (mul_inv_cancel (β * β'))).hom.app X =
        (S.action.γ β β').inv.app _ ≫ (S.action.F β).map
          ((S.action.cancelIso (mul_inv_cancel β')).hom.app ((S.action.F β⁻¹).obj X)) ≫
            (S.action.cancelIso (mul_inv_cancel β)).hom.app X := by
    rw [← S.action.mulIso_cancelIso (b := β'⁻¹) (p := β) (by simp) (mul_inv_cancel β),
      S.action.map_cancelIso (mul_inv_cancel β') (rfl : β * β' = β * β') (by simp),
      GroupAction.mulIso_rfl, Category.assoc, Iso.inv_hom_id_app_assoc]
  have h₃ := S.hexagon_reverse β β' Y Z hY hZ ((S.action.F β'⁻¹).obj ((S.action.F β⁻¹).obj X))
  have h₅ := S.braiding_naturality_right β Y hY
    ((S.action.cancelIso (mul_inv_cancel β')).hom.app ((S.action.F β⁻¹).obj X))
  set W := (S.action.F β'⁻¹).obj ((S.action.F β⁻¹).obj X) with hW
  let e : (S.action.F β').obj W ⟶ (S.action.F β⁻¹).obj X :=
    (S.action.cancelIso (mul_inv_cancel β')).hom.app ((S.action.F β⁻¹).obj X)
  let e' : (S.action.F β).obj ((S.action.F β⁻¹).obj X) ⟶ X :=
    (S.action.cancelIso (mul_inv_cancel β)).hom.app X
  let r : (S.action.F (β * β')).obj W ⟶ (S.action.F β).obj ((S.action.F β').obj W) :=
    (S.action.γ β β').inv.app W
  have h₄ : (S.braiding (β * β') (Y ⊗ Z) (S.grading.tensor_mem hY hZ) W).hom ≫ r ▷ (Y ⊗ Z) =
      (α_ _ _ _).hom ≫ Y ◁ (S.braiding β' Z hZ W).hom ≫ (α_ _ _ _).inv ≫
        (S.braiding β Y hY _).hom ▷ Z ≫ (α_ _ _ _).hom := by
    rw [← cancel_epi (α_ Y Z W).inv,
      ← cancel_mono (α_ ((S.action.F β).obj ((S.action.F β').obj W)) Y Z).inv]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h₃
  simp only [unexchange, Iso.trans_hom, whiskerRightIso_hom, Iso.app_hom]
  rw [reassoc_of% h₁, ← comp_whiskerRight, h₂, comp_whiskerRight, comp_whiskerRight]
  change (S.braiding (β * β') (Y ⊗ Z) _ W).hom ≫ r ▷ (Y ⊗ Z) ≫ (S.action.F β).map e ▷ (Y ⊗ Z) ≫
    e' ▷ (Y ⊗ Z) = (α_ Y Z W).hom ≫ Y ◁ ((S.braiding β' Z hZ W).hom ≫ e ▷ Z) ≫ (α_ _ _ _).inv ≫
      ((S.braiding β Y hY _).hom ≫ e' ▷ Y) ▷ Z ≫ (α_ X Y Z).hom
  rw [reassoc_of% h₄]
  calc
    _ = (α_ _ _ _).hom ≫ Y ◁ (S.braiding β' Z hZ W).hom ≫ (α_ _ _ _).inv ≫
        ((S.braiding β Y hY _).hom ≫ (S.action.F β).map e ▷ Y) ▷ Z ≫ e' ▷ Y ▷ Z ≫
          (α_ _ _ _).hom := by
      monoidal
    _ = _ := by
      rw [← S.braiding_naturality_right β Y hY e]
      monoidal

theorem unexchange_action {a β p q : G} (hp : p * a = a * β) (hq : a * β⁻¹ = q)
    (hq' : p⁻¹ * a = q) (X Y : C) (hY : S.grading.component β Y)
    (hY' : S.grading.component p ((S.action.F a).obj Y)) :
    δ (S.action.F a) Y ((S.action.F β⁻¹).obj X) ≫
        (S.action.F a).obj Y ◁ ((S.action.mulIso hq).hom.app X ≫
          (S.action.mulIso hq').inv.app X) ≫
            (S.unexchange p ((S.action.F a).obj X) ((S.action.F a).obj Y) hY').hom =
      (S.action.F a).map (S.unexchange β X Y hY).hom ≫ δ (S.action.F a) X Y := by
  have h₁ := S.braiding_action' (rfl : a * β = a * β) hp Y hY hY' ((S.action.F β⁻¹).obj X)
  have h₂ : (S.action.F p).map ((S.action.mulIso hq).hom.app X ≫
      (S.action.mulIso hq').inv.app X) ≫
        (S.action.cancelIso (mul_inv_cancel p)).hom.app ((S.action.F a).obj X) =
      (S.action.mulIso hp).hom.app ((S.action.F β⁻¹).obj X) ≫
        (S.action.mulIso (rfl : a * β = a * β)).inv.app ((S.action.F β⁻¹).obj X) ≫
          (S.action.F a).map ((S.action.cancelIso (mul_inv_cancel β)).hom.app X) := by
    have hpq : p * q = a := by rw [← hq', mul_inv_cancel_left]
    rw [S.action.map_cancelIso (mul_inv_cancel β) (rfl : a * β = a * β) (by simp),
      Iso.inv_hom_id_app_assoc, S.action.mulIso_assoc hp (by simp) hq hpq,
      S.action.cancelIso_app_F (mul_inv_cancel p) hq' hpq, Functor.map_comp, Category.assoc,
      ← Functor.map_comp_assoc (S.action.F p) ((S.action.mulIso hq').inv.app X),
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  have h₃ := S.braiding_naturality_right p ((S.action.F a).obj Y) hY'
    ((S.action.mulIso hq).hom.app X ≫ (S.action.mulIso hq').inv.app X)
  have h₄ := δ_natural_left (S.action.F a)
    ((S.action.cancelIso (mul_inv_cancel β)).hom.app X) Y
  simp only [unexchange, Iso.trans_hom, whiskerRightIso_hom, Iso.app_hom, Functor.map_comp,
    Category.assoc]
  simp only [Functor.comp_obj, Functor.id_obj] at h₁ h₂ h₃ h₄ ⊢
  rw [reassoc_of% h₃, ← comp_whiskerRight, h₂, comp_whiskerRight, comp_whiskerRight,
    ← reassoc_of% h₁, ← h₄, ← comp_whiskerRight_assoc, Iso.hom_inv_id_app]
  simp only [Functor.comp_obj, id_whiskerRight, Category.id_comp]

theorem unexchange_inv_tensor_left (β : G) (X Y Z : C) (hZ : S.grading.component β Z) :
    (S.unexchange β (X ⊗ Y) Z hZ).inv =
      (α_ X Y Z).hom ≫ X ◁ (S.unexchange β Y Z hZ).inv ≫ (α_ X Z _).inv ≫
        (S.unexchange β X Z hZ).inv ▷ _ ≫ (α_ Z _ _).hom ≫ Z ◁ μ (S.action.F β⁻¹) X Y := by
  rw [← cancel_mono (S.unexchange β (X ⊗ Y) Z hZ).hom, Iso.inv_hom_id]
  simp only [Category.assoc]
  rw [S.unexchange_tensor_left]
  simp

theorem unexchange_inv_tensor_right (β β' : G) (X Y Z : C) (hY : S.grading.component β Y)
    (hZ : S.grading.component β' Z) :
    (S.unexchange (β * β') X (Y ⊗ Z) (S.grading.tensor_mem hY hZ)).inv =
      (α_ X Y Z).inv ≫ (S.unexchange β X Y hY).inv ▷ Z ≫ (α_ Y _ Z).hom ≫
        Y ◁ (S.unexchange β' ((S.action.F β⁻¹).obj X) Z hZ).inv ≫ (α_ Y Z _).inv ≫
          (Y ⊗ Z) ◁ (S.action.mulIso (mul_inv_rev β β').symm).hom.app X := by
  rw [← cancel_mono (S.unexchange (β * β') X (Y ⊗ Z) (S.grading.tensor_mem hY hZ)).hom,
    Iso.inv_hom_id]
  simp only [Category.assoc]
  rw [S.unexchange_tensor_right β β' X Y Z hY hZ]
  simp

theorem map_unexchange_inv {a β p q : G} (hp : p * a = a * β) (hq : a * β⁻¹ = q)
    (hq' : p⁻¹ * a = q) (X Y : C) (hY : S.grading.component β Y)
    (hY' : S.grading.component p ((S.action.F a).obj Y)) :
    μ (S.action.F a) X Y ≫ (S.action.F a).map (S.unexchange β X Y hY).inv ≫
        δ (S.action.F a) Y ((S.action.F β⁻¹).obj X) ≫
          (S.action.F a).obj Y ◁ (S.action.mulIso hq).hom.app X =
      (S.unexchange p ((S.action.F a).obj X) ((S.action.F a).obj Y) hY').inv ≫
        (S.action.F a).obj Y ◁ (S.action.mulIso hq').hom.app X := by
  have h := S.unexchange_action hp hq hq' X Y hY hY'
  rw [← cancel_mono ((S.action.F a).obj Y ◁ (S.action.mulIso hq').inv.app X),
    ← cancel_mono (S.unexchange p ((S.action.F a).obj X) ((S.action.F a).obj Y) hY').hom]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [h, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.hom_inv_id_app]
  simp

/-- The braiding in the form of Turaev and Virelizier: `τ_{X,Y} : X ⊗ Y ≅ Y ⊗ T_{β⁻¹} X`, for `Y` of
degree `β`, is inverse to the crossed braiding of `Y` with `T_{β⁻¹} X`. -/
def gBraiding : GBraiding k S.grading S.action.crossing where
  map_add α := S.map_add α⁻¹
  map_smul α := S.map_smul α⁻¹
  map_component α β X hX := by
    have h := S.map_component α⁻¹ β X hX
    rwa [inv_inv] at h
  τ β X Y hY := (S.unexchange β X Y hY).symm
  naturality_left β X X' f Y hY := (Iso.comp_inv_eq _).2 (((Iso.inv_comp_eq _).2
    (S.unexchange_naturality_left β f Y hY)).symm.trans (Category.assoc _ _ _).symm)
  naturality_right β X Y Y' hY hY' f := (Iso.comp_inv_eq _).2 (((Iso.inv_comp_eq _).2
    (S.unexchange_naturality_right β X hY hY' f)).symm.trans (Category.assoc _ _ _).symm)
  tensor_left := S.unexchange_inv_tensor_left
  tensor_right := S.unexchange_inv_tensor_right
  map_τ α β X Y hY := by
    have hq : α⁻¹ * β⁻¹ = (β * α)⁻¹ := (mul_inv_rev β α).symm
    have hp : α⁻¹ * β * α * α⁻¹ = α⁻¹ * β := mul_inv_cancel_right _ _
    have hq' : (α⁻¹ * β * α)⁻¹ * α⁻¹ = (β * α)⁻¹ := by group
    have hY' : S.grading.component (α⁻¹ * β * α) ((S.action.F α⁻¹).obj Y) := by
      have h := S.map_component α⁻¹ β Y hY
      rwa [inv_inv] at h
    refine (S.map_unexchange_inv hp hq hq' X Y hY hY').trans (congrArg _ (congrArg _ ?_))
    exact (S.action.mulIso_comp_eqToHom (mul_inv_rev _ _).symm (by group) hq' X).symm

end BraidedGCrossed

namespace GBraiding

variable {γ : Grading G C} {T : GroupAction G C} (B : GBraiding k γ T.crossing)

/-- The inverse of the braiding, `Y ⊗ T_{β⁻¹} X ≅ X ⊗ Y`. -/
def unbraid (β : G) (X Y : C) (hY : γ.component β Y) : Y ⊗ (T.F β⁻¹).obj X ≅ X ⊗ Y :=
  (B.τ β X Y hY).symm

theorem unbraid_naturality_left (β : G) {X X' : C} (f : X ⟶ X') (Y : C) (hY : γ.component β Y) :
    Y ◁ (T.F β⁻¹).map f ≫ (B.unbraid β X' Y hY).hom = (B.unbraid β X Y hY).hom ≫ f ▷ Y := by
  have h : f ▷ Y ≫ (B.unbraid β X' Y hY).inv =
      (B.unbraid β X Y hY).inv ≫ Y ◁ (T.F β⁻¹).map f := B.naturality_left β f Y hY
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem unbraid_naturality_right (β : G) (X : C) {Y Y' : C} (hY : γ.component β Y)
    (hY' : γ.component β Y') (f : Y ⟶ Y') :
    f ▷ (T.F β⁻¹).obj X ≫ (B.unbraid β X Y' hY').hom = (B.unbraid β X Y hY).hom ≫ X ◁ f := by
  have h : X ◁ f ≫ (B.unbraid β X Y' hY').inv =
      (B.unbraid β X Y hY).inv ≫ f ▷ (T.F β⁻¹).obj X := B.naturality_right β X hY hY' f
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem unbraid_tensor_left (β : G) (X Y Z : C) (hZ : γ.component β Z) :
    Z ◁ μ (T.F β⁻¹) X Y ≫ (B.unbraid β (X ⊗ Y) Z hZ).hom =
      (α_ Z _ _).inv ≫ (B.unbraid β X Z hZ).hom ▷ _ ≫ (α_ X Z _).hom ≫
        X ◁ (B.unbraid β Y Z hZ).hom ≫ (α_ X Y Z).inv := by
  have h : (B.unbraid β (X ⊗ Y) Z hZ).inv =
      (α_ X Y Z).hom ≫ X ◁ (B.unbraid β Y Z hZ).inv ≫ (α_ X Z _).inv ≫
        (B.unbraid β X Z hZ).inv ▷ _ ≫ (α_ Z _ _).hom ≫ Z ◁ μ (T.F β⁻¹) X Y :=
    B.tensor_left β X Y Z hZ
  rw [← cancel_mono (B.unbraid β (X ⊗ Y) Z hZ).inv, Category.assoc, Iso.hom_inv_id, h]
  simp

theorem unbraid_tensor_right (β β' : G) (X Y Z : C) (hY : γ.component β Y)
    (hZ : γ.component β' Z) :
    (Y ⊗ Z) ◁ (T.mulIso (mul_inv_rev β β').symm).hom.app X ≫
        (B.unbraid (β * β') X (Y ⊗ Z) (γ.tensor_mem hY hZ)).hom =
      (α_ Y Z _).hom ≫ Y ◁ (B.unbraid β' ((T.F β⁻¹).obj X) Z hZ).hom ≫ (α_ Y _ Z).inv ≫
        (B.unbraid β X Y hY).hom ▷ Z ≫ (α_ X Y Z).hom := by
  have h : (B.unbraid (β * β') X (Y ⊗ Z) (γ.tensor_mem hY hZ)).inv =
      (α_ X Y Z).inv ≫ (B.unbraid β X Y hY).inv ▷ Z ≫ (α_ Y _ Z).hom ≫
        Y ◁ (B.unbraid β' ((T.F β⁻¹).obj X) Z hZ).inv ≫ (α_ Y Z _).inv ≫
          (Y ⊗ Z) ◁ (T.mulIso (mul_inv_rev β β').symm).hom.app X :=
    B.tensor_right β β' X Y Z hY hZ
  rw [← cancel_mono (B.unbraid (β * β') X (Y ⊗ Z) (γ.tensor_mem hY hZ)).inv, Category.assoc,
    Iso.hom_inv_id, h]
  simp

theorem map_unbraid {a β p q : G} (hp : p * a = a * β) (hq : a * β⁻¹ = q) (hq' : p⁻¹ * a = q)
    (X Y : C) (hY : γ.component β Y) (hY' : γ.component p ((T.F a).obj Y)) :
    δ (T.F a) Y ((T.F β⁻¹).obj X) ≫
        (T.F a).obj Y ◁ ((T.mulIso hq).hom.app X ≫ (T.mulIso hq').inv.app X) ≫
          (B.unbraid p ((T.F a).obj X) ((T.F a).obj Y) hY').hom =
      (T.F a).map (B.unbraid β X Y hY).hom ≫ δ (T.F a) X Y := by
  obtain ⟨α, rfl⟩ : ∃ α, a = α⁻¹ := ⟨a⁻¹, (inv_inv a).symm⟩
  obtain rfl : p = α⁻¹ * β * α := by rw [← hp]; simp
  obtain rfl : q = (β * α)⁻¹ := by rw [← hq]; simp
  have h : μ (T.F α⁻¹) X Y ≫ (T.F α⁻¹).map (B.unbraid β X Y hY).inv ≫
      δ (T.F α⁻¹) Y ((T.F β⁻¹).obj X) ≫ (T.F α⁻¹).obj Y ◁ (T.mulIso hq).hom.app X =
        (B.unbraid (α⁻¹ * β * α) ((T.F α⁻¹).obj X) ((T.F α⁻¹).obj Y) hY').inv ≫
          (T.F α⁻¹).obj Y ◁ (T.mulIso hq').hom.app X :=
    (B.map_τ α β X Y hY).trans (congrArg _ (congrArg _
      (T.mulIso_comp_eqToHom (mul_inv_rev _ _).symm (by group) hq' X)))
  rw [← cancel_epi (μ (T.F α⁻¹) X Y ≫ (T.F α⁻¹).map (B.unbraid β X Y hY).inv)]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_app,
    ← Functor.map_comp_assoc, Iso.inv_hom_id]
  simp

include B in
theorem component_act (g h : G) (X : C) (hX : γ.component h X) :
    γ.component (g * h * g⁻¹) ((T.F g).obj X) := by
  obtain ⟨α, rfl⟩ : ∃ α, g = α⁻¹ := ⟨g⁻¹, (inv_inv g).symm⟩
  rw [inv_inv]
  exact B.map_component α h X hX

/-- The crossed braiding `X ⊗ Y ≅ T_g Y ⊗ X`, for `X` of degree `g`. -/
def exchange (g : G) (X : C) (hX : γ.component g X) (Y : C) : X ⊗ Y ≅ (T.F g).obj Y ⊗ X :=
  whiskerLeftIso X ((T.cancelIso (inv_mul_cancel g)).app Y).symm ≪≫
    B.unbraid g ((T.F g).obj Y) X hX

theorem exchange_naturality_left (g : G) {X X' : C} (hX : γ.component g X)
    (hX' : γ.component g X') (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ (B.exchange g X' hX' Y).hom = (B.exchange g X hX Y).hom ≫ (T.F g).obj Y ◁ f := by
  have h := B.unbraid_naturality_right g ((T.F g).obj Y) hX hX' f
  simp only [exchange, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.app_inv,
    Category.assoc]
  rw [← h]
  exact (whisker_exchange_assoc f _ _).symm

theorem exchange_naturality_right (g : G) (X : C) (hX : γ.component g X) {Y Y' : C}
    (f : Y ⟶ Y') :
    X ◁ f ≫ (B.exchange g X hX Y').hom = (B.exchange g X hX Y).hom ≫ (T.F g).map f ▷ X := by
  have h₁ := B.unbraid_naturality_left g ((T.F g).map f) X hX
  have h₂ := (T.cancelIso (inv_mul_cancel g)).inv.naturality f
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h₂
  simp only [exchange, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.app_inv,
    Category.assoc]
  rw [← h₁, ← MonoidalCategory.whiskerLeft_comp_assoc, h₂, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]

theorem exchange_forward (g : G) (X : C) (hX : γ.component g X) (Y Z : C) :
    (α_ X Y Z).hom ≫ (B.exchange g X hX (Y ⊗ Z)).hom ≫ δ (T.F g) Y Z ▷ X ≫
        (α_ ((T.F g).obj Y) ((T.F g).obj Z) X).hom =
      (B.exchange g X hX Y).hom ▷ Z ≫ (α_ ((T.F g).obj Y) X Z).hom ≫
        (T.F g).obj Y ◁ (B.exchange g X hX Z).hom := by
  have h₁ := B.unbraid_naturality_left g (δ (T.F g) Y Z) X hX
  have h₂ := B.unbraid_tensor_left g ((T.F g).obj Y) ((T.F g).obj Z) X hX
  have h₃ := T.inv_cancelIso_map_δ (inv_mul_cancel g) Y Z
  let e : Y ⟶ (T.F g⁻¹).obj ((T.F g).obj Y) := (T.cancelIso (inv_mul_cancel g)).inv.app Y
  let e' : Z ⟶ (T.F g⁻¹).obj ((T.F g).obj Z) := (T.cancelIso (inv_mul_cancel g)).inv.app Z
  simp only [exchange, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.app_inv,
    Category.assoc]
  rw [← reassoc_of% h₁, ← MonoidalCategory.whiskerLeft_comp_assoc, h₃,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% h₂]
  let b : X ⊗ (T.F g⁻¹).obj ((T.F g).obj Y) ⟶ (T.F g).obj Y ⊗ X := (B.unbraid g _ X hX).hom
  let b' : X ⊗ (T.F g⁻¹).obj ((T.F g).obj Z) ⟶ (T.F g).obj Z ⊗ X := (B.unbraid g _ X hX).hom
  change (α_ X Y Z).hom ≫ X ◁ (e ⊗ₘ e') ≫ (α_ _ _ _).inv ≫ b ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ b' ≫
      (α_ _ _ _).inv ≫ (α_ _ _ _).hom =
    (X ◁ e ≫ b) ▷ Z ≫ (α_ _ _ _).hom ≫ (T.F g).obj Y ◁ (X ◁ e' ≫ b')
  calc
    _ = 𝟙 _ ⊗≫ X ◁ e ▷ Z ⊗≫ (_ ◁ e' ≫ b ▷ _) ⊗≫ (T.F g).obj Y ◁ b' := by
      rw [MonoidalCategory.tensorHom_def]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

theorem exchange_reverse (g h : G) (X Y : C) (hX : γ.component g X) (hY : γ.component h Y)
    (Z : C) :
    (α_ X Y Z).inv ≫ (B.exchange (g * h) (X ⊗ Y) (γ.tensor_mem hX hY) Z).hom ≫
        (T.γ g h).inv.app Z ▷ (X ⊗ Y) ≫ (α_ ((T.F g).obj ((T.F h).obj Z)) X Y).inv =
      X ◁ (B.exchange h Y hY Z).hom ≫ (α_ X ((T.F h).obj Z) Y).inv ≫
        (B.exchange g X hX ((T.F h).obj Z)).hom ▷ Y := by
  have h₁ := B.unbraid_naturality_left (g * h) ((T.γ g h).inv.app Z) (X ⊗ Y) (γ.tensor_mem hX hY)
  have h₂ := B.unbraid_tensor_right g h ((T.F g).obj ((T.F h).obj Z)) X Y hX hY
  have h₃ : (T.cancelIso (inv_mul_cancel (g * h))).inv.app Z ≫
      (T.F (g * h)⁻¹).map ((T.γ g h).inv.app Z) =
        (T.cancelIso (inv_mul_cancel h)).inv.app Z ≫
          (T.F h⁻¹).map ((T.cancelIso (inv_mul_cancel g)).inv.app ((T.F h).obj Z)) ≫
            (T.mulIso (mul_inv_rev g h).symm).hom.app ((T.F g).obj ((T.F h).obj Z)) := by
    have k₁ := T.mulIso_cancelIso (a := (g * h)⁻¹) (b := g) (c := h) (p := h⁻¹) (q := g * h)
      (by simp) (inv_mul_cancel h) rfl (inv_mul_cancel _) Z
    have k₂ := T.map_cancelIso (a := h⁻¹) (b := g⁻¹) (c := g) (p := (g * h)⁻¹)
      (inv_mul_cancel g) (mul_inv_rev g h).symm (by simp) ((T.F h).obj Z)
    rw [GroupAction.mulIso_rfl] at k₁
    have l₁ : ((T.cancelIso (inv_mul_cancel (g * h))).inv.app Z ≫
        (T.F (g * h)⁻¹).map ((T.γ g h).inv.app Z)) ≫ (T.F (g * h)⁻¹).map ((T.γ g h).hom.app Z) ≫
          (T.cancelIso (inv_mul_cancel (g * h))).hom.app Z = 𝟙 _ := by
      rw [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
        CategoryTheory.Functor.map_id, Category.id_comp]
      exact (T.cancelIso _).inv_hom_id_app Z
    rw [← cancel_mono ((T.F (g * h)⁻¹).map ((T.γ g h).hom.app Z) ≫
      (T.cancelIso (inv_mul_cancel (g * h))).hom.app Z), l₁, ← k₁]
    simp only [Category.assoc]
    rw [← reassoc_of% k₂, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
    simp
  have h₄ := B.unbraid_naturality_left h
    ((T.cancelIso (inv_mul_cancel g)).inv.app ((T.F h).obj Z)) Y hY
  let u : Z ⟶ (T.F h⁻¹).obj ((T.F h).obj Z) := (T.cancelIso (inv_mul_cancel h)).inv.app Z
  let v : (T.F h).obj Z ⟶ (T.F g⁻¹).obj ((T.F g).obj ((T.F h).obj Z)) :=
    (T.cancelIso (inv_mul_cancel g)).inv.app ((T.F h).obj Z)
  simp only [exchange, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.app_inv,
    Category.assoc]
  simp only [Functor.comp_obj, Functor.id_obj] at h₁ h₂ h₃ h₄ ⊢
  rw [← reassoc_of% h₁, ← MonoidalCategory.whiskerLeft_comp_assoc, h₃,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, reassoc_of% h₂]
  calc
    _ = X ◁ Y ◁ u ≫ X ◁ (Y ◁ (T.F h⁻¹).map v ≫ (B.unbraid h _ Y hY).hom) ≫ (α_ _ _ _).inv ≫
        (B.unbraid g _ X hX).hom ▷ Y := by
      monoidal
    _ = _ := by
      rw [h₄]
      monoidal

theorem map_exchange {g h p q : G} (hq : g * h = q) (hp : p * g = q) (X : C)
    (hX : γ.component h X) (hX' : γ.component p ((T.F g).obj X)) (Y : C) :
    (T.F g).map (B.exchange h X hX Y).hom ≫ δ (T.F g) ((T.F h).obj Y) X ≫
        (T.mulIso hq).hom.app Y ▷ (T.F g).obj X =
      δ (T.F g) X Y ≫ (B.exchange p ((T.F g).obj X) hX' ((T.F g).obj Y)).hom ≫
        (T.mulIso hp).hom.app Y ▷ (T.F g).obj X := by
  have hr : p⁻¹ * g = g * h⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hp, ← hq, mul_inv_cancel_right]
  have hM : p⁻¹ * q = g := by rw [← hp, inv_mul_cancel_left]
  have h₁ := B.map_unbraid (hp.trans hq.symm) rfl hr ((T.F h).obj Y) X hX hX'
  have h₂ : (T.F g).map ((T.cancelIso (inv_mul_cancel h)).inv.app Y) ≫
      ((T.mulIso (rfl : g * h⁻¹ = g * h⁻¹)).hom.app ((T.F h).obj Y) ≫
        (T.mulIso hr).inv.app ((T.F h).obj Y)) ≫ (T.F p⁻¹).map ((T.mulIso hq).hom.app Y) =
          (T.cancelIso (inv_mul_cancel p)).inv.app ((T.F g).obj Y) ≫
            (T.F p⁻¹).map ((T.mulIso hp).hom.app Y) := by
    have k₁ := T.cancelIso_app_F (inv_mul_cancel p) hp hM Y
    have k₂ := T.mulIso_assoc hr (by simp : g * h⁻¹ * h = g) hq hM Y
    have k₃ := T.map_cancelIso (inv_mul_cancel h) (rfl : g * h⁻¹ = g * h⁻¹) (by simp) Y
    rw [← cancel_mono ((T.mulIso hM).hom.app Y)]
    simp only [Category.assoc]
    rw [← k₁, ← k₂, Iso.inv_hom_id_app_assoc, ← k₃, ← Functor.map_comp, Iso.inv_hom_id_app,
      Iso.inv_hom_id_app]
    simp
  have h₃ := B.unbraid_naturality_left p ((T.mulIso hq).hom.app Y) ((T.F g).obj X) hX'
  have h₄ := B.unbraid_naturality_left p ((T.mulIso hp).hom.app Y) ((T.F g).obj X) hX'
  have h₅ := δ_natural_right (T.F g) X ((T.cancelIso (inv_mul_cancel h)).inv.app Y)
  simp only [exchange, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.app_inv,
    Category.assoc, Functor.map_comp]
  simp only [Functor.comp_obj, Functor.id_obj] at h₁ h₂ h₃ h₄ h₅ ⊢
  rw [← h₄, ← MonoidalCategory.whiskerLeft_comp_assoc, ← h₂, ← reassoc_of% h₁, ← h₃,
    ← reassoc_of% h₅]
  simp

/-- The braided `G`-crossed category of a braiding in the form of Turaev and Virelizier. -/
def toBraidedGCrossed : BraidedGCrossed k G C where
  grading := γ
  action := T
  braiding := B.exchange
  map_add g := by
    obtain ⟨α, rfl⟩ : ∃ α, g = α⁻¹ := ⟨g⁻¹, (inv_inv g).symm⟩
    exact B.map_add α
  map_smul g := by
    obtain ⟨α, rfl⟩ : ∃ α, g = α⁻¹ := ⟨g⁻¹, (inv_inv g).symm⟩
    exact B.map_smul α
  map_component g h X hX := B.component_act g h X hX
  braiding_naturality_left := B.exchange_naturality_left
  braiding_naturality_right := B.exchange_naturality_right
  hexagon_forward := B.exchange_forward
  hexagon_reverse := B.exchange_reverse
  braiding_action g h X hX Y := by
    have k := B.map_exchange (rfl : g * h = g * h) (inv_mul_cancel_right (g * h) g) X hX
      (B.component_act g h X hX) Y
    rw [GroupAction.mulIso_rfl] at k
    refine k.trans (congrArg _ (congrArg _ (congrArg (· ▷ _) ?_)))
    simp only [GroupAction.mulIso, Iso.trans_hom, NatTrans.comp_app, GroupAction.congrIso_hom_app]

/-- The crossed braiding of the braiding made from a crossed braiding is the given one. -/
theorem exchange_gBraiding (S : BraidedGCrossed k G C) : S.gBraiding.exchange = S.braiding := by
  funext g X hX Y
  ext
  have h₁ := S.braiding_naturality_right g X hX
    ((S.action.cancelIso (inv_mul_cancel g)).inv.app Y)
  have h₂ := S.action.map_cancelIso_inv (inv_mul_cancel g) (mul_inv_cancel g) Y
  change X ◁ (S.action.cancelIso (inv_mul_cancel g)).inv.app Y ≫
    (S.braiding g X hX _).hom ≫ (S.action.cancelIso (mul_inv_cancel g)).hom.app _ ▷ X = _
  simp only [Functor.comp_obj, Functor.id_obj] at h₁ h₂ ⊢
  rw [reassoc_of% h₁, ← h₂, ← comp_whiskerRight, ← Functor.map_comp, Iso.inv_hom_id_app]
  simp

/-- The crossed braiding made from a braiding gives it back. -/
theorem unexchange_toBraidedGCrossed (β : G) (X Y : C) (hY : γ.component β Y) :
    B.toBraidedGCrossed.unexchange β X Y hY = B.unbraid β X Y hY := by
  ext
  have h₁ := B.unbraid_naturality_left β
    ((T.cancelIso (mul_inv_cancel β)).hom.app X) Y hY
  have h₂ := T.map_cancelIso_inv (mul_inv_cancel β) (inv_mul_cancel β) X
  change (Y ◁ (T.cancelIso (inv_mul_cancel β)).inv.app ((T.F β⁻¹).obj X) ≫
    (B.unbraid β _ Y hY).hom) ≫ (T.cancelIso (mul_inv_cancel β)).hom.app X ▷ Y = _
  simp only [Functor.comp_obj, Functor.id_obj] at h₁ h₂ ⊢
  rw [Category.assoc, ← h₁, h₂, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id_app]
  simp

/-- Every braided `G`-crossed category is that of its braiding. -/
theorem toBraidedGCrossed_gBraiding (S : BraidedGCrossed k G C) :
    S.gBraiding.toBraidedGCrossed = S := by
  have h := exchange_gBraiding S
  cases S
  unfold toBraidedGCrossed
  congr 1

/-- Every braiding is that of its braided `G`-crossed category. -/
theorem gBraiding_toBraidedGCrossed : B.toBraidedGCrossed.gBraiding = B := by
  have h : B.toBraidedGCrossed.gBraiding.τ = B.τ := by
    funext β X Y hY
    exact congrArg Iso.symm (B.unexchange_toBraidedGCrossed β X Y hY)
  cases B
  unfold BraidedGCrossed.gBraiding
  congr 1

theorem toBraidedGCrossed_congr {γ' : Grading G C} {T' : GroupAction G C}
    {B : GBraiding k γ T.crossing} {B' : GBraiding k γ' T'.crossing}
    (h : (⟨γ, T.crossing, B⟩ : Σ (γ : Grading G C) (φ : GroupAction Gᵐᵒᵖ C), GBraiding k γ φ) =
      ⟨γ', T'.crossing, B'⟩) : B.toBraidedGCrossed = B'.toBraidedGCrossed := by
  obtain rfl : γ = γ' := congrArg Sigma.fst h
  have h₂ := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  obtain rfl : T = T' := GroupAction.bijective_crossing.1 (congrArg Sigma.fst h₂)
  rw [eq_of_heq (Sigma.mk.inj_iff.1 h₂).2]

end GBraiding

namespace BraidedGCrossed

/-- **The two forms of a crossed braiding agree**: a braided `G`-crossed category is the same as a
category graded by `G` with a crossing `φ` and a braiding `τ` in the form of Turaev and Virelizier.
Here `φ_α = T_{α⁻¹}`, and `τ_{X,Y}` is inverse to the crossed braiding of `Y` with `φ_β X`, for
`Y` of degree `β`. -/
theorem bijective_gBraiding : Function.Bijective fun S : BraidedGCrossed k G C =>
    (⟨S.grading, S.action.crossing, S.gBraiding⟩ :
      Σ (γ : Grading G C) (φ : GroupAction Gᵐᵒᵖ C), GBraiding k γ φ) := by
  refine ⟨fun S S' h => ?_, fun ⟨γ, φ, B⟩ => ?_⟩
  · rw [← GBraiding.toBraidedGCrossed_gBraiding S, ← GBraiding.toBraidedGCrossed_gBraiding S']
    exact GBraiding.toBraidedGCrossed_congr h
  · obtain ⟨T, rfl⟩ := GroupAction.bijective_crossing.2 φ
    exact ⟨B.toBraidedGCrossed, congrArg (fun B' : GBraiding k γ T.crossing =>
      (⟨γ, T.crossing, B'⟩ : Σ (γ : Grading G C) (φ : GroupAction Gᵐᵒᵖ C), GBraiding k γ φ))
        B.gBraiding_toBraidedGCrossed⟩

end BraidedGCrossed

end TensorCat
