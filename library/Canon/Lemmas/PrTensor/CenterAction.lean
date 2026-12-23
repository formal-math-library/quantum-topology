/-
The action of the Drinfeld centre of a monoidal category on the category, as a monoidal
functor of two variables.
-/
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The action of the Drinfeld centre

For a monoidal category `M`, the functor `(m, z) ↦ m ⊗ z` from `M × Center M` to `M` is
monoidal for the componentwise tensor product: its tensor constraint
`(m ⊗ z) ⊗ (m' ⊗ z') ⟶ (m ⊗ m') ⊗ (z ⊗ z')` moves `z` across `m'` with the half-braiding
of `z`. Hence a monoidal functor `Ρ : A ⥤ Center M` makes `A` act on `M` from the right by
`m ⊙ᵣ a = m ⊗ Ρ a`, and the action functor `M × A → M` is monoidal.

* `PrTensorLemmas.actCenter M`, `PrTensorLemmas.actCenterMonoidal M`: the functor and its
  monoidal structure.
* `PrTensorLemmas.centralRightAction Ρ`: the right action `m ⊙ᵣ a = m ⊗ Ρ a`.
* `PrTensorLemmas.actFunctorMonoidal Ρ`: the monoidal structure of the action functor
  `(m, a) ↦ m ⊙ᵣ a`, with formulas for its constraints.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalRightAction

universe v₁ v₂ u₁ u₂

section CenterAction

variable (M : Type u₁) [Category.{v₁} M] [MonoidalCategory M]

/-- The functor `(m, z) ↦ m ⊗ z` from `M × Center M` to `M`. -/
def actCenter : M × Center M ⥤ M :=
  (𝟭 M).prod (Center.forget M) ⋙ tensor M

variable {M}

/-- The tensor constraint `(m ⊗ z) ⊗ (m' ⊗ z') ⟶ (m ⊗ m') ⊗ (z ⊗ z')` of the action of the
Drinfeld centre: the half-braiding of `z` moves it across `m'`. -/
def actCenterμ (m : M) (z : Center M) (m' : M) (z' : Center M) :
    (m ⊗ z.1) ⊗ (m' ⊗ z'.1) ⟶ (m ⊗ m') ⊗ (z.1 ⊗ z'.1) :=
  (α_ m z.1 (m' ⊗ z'.1)).hom ≫ (m ◁ (α_ z.1 m' z'.1).inv) ≫
    (m ◁ (z.2.β m').hom ▷ z'.1) ≫ (m ◁ (α_ m' z.1 z'.1).hom) ≫ (α_ m m' (z.1 ⊗ z'.1)).inv

/-- The inverse of `actCenterμ`. -/
def actCenterδ (m : M) (z : Center M) (m' : M) (z' : Center M) :
    (m ⊗ m') ⊗ (z.1 ⊗ z'.1) ⟶ (m ⊗ z.1) ⊗ (m' ⊗ z'.1) :=
  (α_ m m' (z.1 ⊗ z'.1)).hom ≫ (m ◁ (α_ m' z.1 z'.1).inv) ≫
    (m ◁ (z.2.β m').inv ▷ z'.1) ≫ (m ◁ (α_ z.1 m' z'.1).hom) ≫ (α_ m z.1 (m' ⊗ z'.1)).inv

/-- `actCenterμ` followed by `actCenterδ` is the identity. -/
theorem actCenterμ_actCenterδ (m : M) (z : Center M) (m' : M) (z' : Center M) :
    actCenterμ m z m' z' ≫ actCenterδ m z m' z' = 𝟙 _ := by
  simp only [actCenterμ, ← whiskerLeft_comp_assoc, actCenterδ, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id,
    whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

/-- `actCenterδ` followed by `actCenterμ` is the identity. -/
theorem actCenterδ_actCenterμ (m : M) (z : Center M) (m' : M) (z' : Center M) :
    actCenterδ m z m' z' ≫ actCenterμ m z m' z' = 𝟙 _ := by
  simp only [actCenterδ, ← whiskerLeft_comp_assoc, actCenterμ, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
    whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

/-- The half-braiding is natural in both the object of the centre and the object of `M`. -/
theorem halfBraiding_natural {z₁ z₂ : Center M} {m₁ m₂ : M} (g : z₁ ⟶ z₂) (f : m₁ ⟶ m₂) :
    (g.f ⊗ₘ f) ≫ (z₂.2.β m₂).hom = (z₁.2.β m₁).hom ≫ (f ⊗ₘ g.f) := by
  rw [tensorHom_def, Category.assoc, HalfBraiding.naturality, Center.Hom.comm_assoc,
    tensorHom_def']

/-- Naturality of `actCenterμ` in its four arguments. -/
theorem actCenterμ_natural {m₁ m₂ m₁' m₂' : M} {z₁ z₂ z₁' z₂' : Center M} (f : m₁ ⟶ m₂)
    (g : z₁ ⟶ z₂) (f' : m₁' ⟶ m₂') (g' : z₁' ⟶ z₂') :
    ((f ⊗ₘ g.f) ⊗ₘ (f' ⊗ₘ g'.f)) ≫ actCenterμ m₂ z₂ m₂' z₂' =
      actCenterμ m₁ z₁ m₁' z₁' ≫ ((f ⊗ₘ f') ⊗ₘ (g.f ⊗ₘ g'.f)) := by
  dsimp only [actCenterμ]
  simp_rw [← id_tensorHom, ← tensorHom_id]
  slice_lhs 1 2 => rw [associator_naturality]
  slice_lhs 2 3 =>
    rw [tensorHom_comp_tensorHom, Category.comp_id f, ← Category.id_comp f,
      associator_inv_naturality, ← tensorHom_comp_tensorHom]
  slice_lhs 3 4 =>
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id f,
      ← Category.id_comp f, Category.comp_id g'.f, ← Category.id_comp g'.f,
      halfBraiding_natural, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
  slice_lhs 4 5 =>
    rw [tensorHom_comp_tensorHom, Category.comp_id f, ← Category.id_comp f,
      associator_naturality, ← tensorHom_comp_tensorHom]
  slice_lhs 5 6 => rw [associator_inv_naturality]
  simp only [Category.assoc]

/-- Naturality of `actCenterμ` in its first two arguments. -/
theorem actCenterμ_natural_left {m₁ m₂ : M} {z₁ z₂ : Center M} (f : m₁ ⟶ m₂) (g : z₁ ⟶ z₂)
    (m' : M) (z' : Center M) :
    (f ⊗ₘ g.f) ▷ (m' ⊗ z'.1) ≫ actCenterμ m₂ z₂ m' z' =
      actCenterμ m₁ z₁ m' z' ≫ (f ▷ m' ⊗ₘ g.f ▷ z'.1) := by
  simpa using actCenterμ_natural f g (𝟙 m') (𝟙 z')

/-- Naturality of `actCenterμ` in its last two arguments. -/
theorem actCenterμ_natural_right (m : M) (z : Center M) {m₁' m₂' : M} {z₁' z₂' : Center M}
    (f' : m₁' ⟶ m₂') (g' : z₁' ⟶ z₂') :
    (m ⊗ z.1) ◁ (f' ⊗ₘ g'.f) ≫ actCenterμ m z m₂' z₂' =
      actCenterμ m z m₁' z₁' ≫ (m ◁ f' ⊗ₘ z.1 ◁ g'.f) := by
  simpa using actCenterμ_natural (𝟙 m) (𝟙 z) f' g'

/-- The associativity constraint of the action of the Drinfeld centre. -/
theorem actCenter_associativity (m₁ : M) (z₁ : Center M) (m₂ : M) (z₂ : Center M) (m₃ : M)
    (z₃ : Center M) :
    (actCenterμ m₁ z₁ m₂ z₂ ▷ (m₃ ⊗ z₃.1)) ≫
        actCenterμ (m₁ ⊗ m₂) (z₁ ⊗ z₂) m₃ z₃ ≫
          ((α_ m₁ m₂ m₃).hom ⊗ₘ (α_ z₁.1 z₂.1 z₃.1).hom) =
      (α_ (m₁ ⊗ z₁.1) (m₂ ⊗ z₂.1) (m₃ ⊗ z₃.1)).hom ≫
        ((m₁ ⊗ z₁.1) ◁ actCenterμ m₂ z₂ m₃ z₃) ≫ actCenterμ m₁ z₁ (m₂ ⊗ m₃) (z₂ ⊗ z₃) := by
  dsimp only [actCenterμ, Center.tensor_fst]
  simp only [Center.tensor_β, HalfBraiding.monoidal, Iso.trans_hom, whiskerLeftIso_hom,
    Iso.symm_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫
      m₁ ◁ ((z₁.2.β m₂).hom ▷ (z₂.1 ⊗ m₃) ≫ (m₂ ⊗ z₁.1) ◁ (z₂.2.β m₃).hom) ▷ z₃.1 ⊗≫
        m₁ ◁ m₂ ◁ (z₁.2.β m₃).hom ▷ z₂.1 ▷ z₃.1 ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The half-braiding of an object of the Drinfeld centre with the unit object is the
composite of the unitors. -/
theorem halfBraiding_tensorUnit_comp_leftUnitor (z : Center M) :
    (z.2.β (𝟙_ M)).hom ≫ (λ_ z.1).hom = (ρ_ z.1).hom := by
  have h := z.2.naturality (λ_ (𝟙_ M)).hom
  rw [HalfBraiding.monoidal] at h
  have h' : z.1 ◁ (λ_ (𝟙_ M)).hom =
      (α_ z.1 (𝟙_ M) (𝟙_ M)).inv ≫ (z.2.β (𝟙_ M)).hom ▷ 𝟙_ M ≫ (α_ (𝟙_ M) z.1 (𝟙_ M)).hom ≫
        (λ_ (z.1 ⊗ 𝟙_ M)).hom := by
    rw [← cancel_mono (z.2.β (𝟙_ M)).hom, h]
    monoidal
  rw [← whiskerRight_iff, comp_whiskerRight]
  calc
    _ = (α_ z.1 (𝟙_ M) (𝟙_ M)).hom ≫ ((α_ z.1 (𝟙_ M) (𝟙_ M)).inv ≫
          (z.2.β (𝟙_ M)).hom ▷ 𝟙_ M ≫ (α_ (𝟙_ M) z.1 (𝟙_ M)).hom ≫
            (λ_ (z.1 ⊗ 𝟙_ M)).hom) := by monoidal
    _ = _ := by rw [← h']; monoidal

/-- The half-braiding of an object of the Drinfeld centre with the unit object. -/
theorem halfBraiding_tensorUnit (z : Center M) :
    (z.2.β (𝟙_ M)).hom = (ρ_ z.1).hom ≫ (λ_ z.1).inv := by
  rw [← halfBraiding_tensorUnit_comp_leftUnitor, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The left unit constraint of the action of the Drinfeld centre. -/
theorem actCenter_left_unitality (m : M) (z : Center M) :
    (λ_ (m ⊗ z.1)).hom =
      ((λ_ (𝟙_ M)).inv ▷ (m ⊗ z.1)) ≫
        actCenterμ (𝟙_ M) (𝟙_ (Center M)) m z ≫ ((λ_ m).hom ⊗ₘ (λ_ z.1).hom) := by
  dsimp only [actCenterμ]
  simp only [Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom]
  monoidal

/-- The right unit constraint of the action of the Drinfeld centre. -/
theorem actCenter_right_unitality (m : M) (z : Center M) :
    (ρ_ (m ⊗ z.1)).hom =
      ((m ⊗ z.1) ◁ (λ_ (𝟙_ M)).inv) ≫
        actCenterμ m z (𝟙_ M) (𝟙_ (Center M)) ≫ ((ρ_ m).hom ⊗ₘ (ρ_ z.1).hom) := by
  dsimp only [actCenterμ]
  rw [halfBraiding_tensorUnit]
  monoidal

variable (M)

/-- The functor `(m, z) ↦ m ⊗ z` from `M × Center M` to `M` is monoidal: the tensor
constraint is `actCenterμ` and the unit constraint is the inverse of the unitor of the unit
object. -/
@[instance_reducible]
noncomputable def actCenterMonoidal : (actCenter M).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (λ_ (𝟙_ M)).symm
      μIso := fun X Y =>
        { hom := actCenterμ X.1 X.2 Y.1 Y.2
          inv := actCenterδ X.1 X.2 Y.1 Y.2
          hom_inv_id := actCenterμ_actCenterδ X.1 X.2 Y.1 Y.2
          inv_hom_id := actCenterδ_actCenterμ X.1 X.2 Y.1 Y.2 }
      μIso_hom_natural_left := fun f Z => actCenterμ_natural_left f.1 f.2 Z.1 Z.2
      μIso_hom_natural_right := fun Z f => actCenterμ_natural_right Z.1 Z.2 f.1 f.2
      associativity := fun X Y Z => actCenter_associativity X.1 X.2 Y.1 Y.2 Z.1 Z.2
      left_unitality := fun X => actCenter_left_unitality X.1 X.2
      right_unitality := fun X => actCenter_right_unitality X.1 X.2 }

attribute [local instance] actCenterMonoidal

/-- The unit comparison of the action functor `actCenter M` is the inverse of the left unitor of
the unit object. -/
theorem actCenter_ε : ε (actCenter M) = (λ_ (𝟙_ M)).inv :=
  rfl

/-- The counit comparison of the action functor `actCenter M` is the left unitor of the unit
object. -/
theorem actCenter_η : η (actCenter M) = (λ_ (𝟙_ M)).hom :=
  rfl

/-- The tensor comparison of the action functor `actCenter M` is `actCenterμ`. -/
theorem actCenter_μ (X Y : M × Center M) :
    μ (actCenter M) X Y = actCenterμ X.1 X.2 Y.1 Y.2 :=
  rfl

/-- The inverse tensor comparison of the action functor `actCenter M` is `actCenterδ`. -/
theorem actCenter_δ (X Y : M × Center M) :
    δ (actCenter M) X Y = actCenterδ X.1 X.2 Y.1 Y.2 :=
  rfl

end CenterAction

section CentralAction

variable {A : Type u₂} [Category.{v₂} A] [MonoidalCategory A]
  {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M] (Ρ : A ⥤ Center M) [Ρ.Monoidal]

attribute [local instance] endofunctorMonoidalCategory actCenterMonoidal

/-- The right action of `A` on `M` through a monoidal functor `Ρ` from `A` to the Drinfeld
centre of `M`: `m ⊙ᵣ a = m ⊗ Ρ a`. -/
@[instance_reducible]
noncomputable def centralRightAction : MonoidalRightAction A M :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    ((Ρ ⋙ Center.forget M) ⋙ MonoidalRightAction.curriedAction M M)

/-- The action functor `(m, a) ↦ m ⊙ᵣ a` of the right action through `Ρ` is the functor
`(m, a) ↦ m ⊗ Ρ a`. -/
noncomputable def actFunctorIso :
    letI := centralRightAction Ρ
    (𝟭 M).prod Ρ ⋙ actCenter M ≅
      Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip :=
  letI := centralRightAction Ρ
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    change (f.1 ⊗ₘ (Ρ.map f.2).f) ≫ 𝟙 _ = 𝟙 _ ≫ f.1 ▷ (Ρ.obj X.2).1 ≫ Y.1 ◁ (Ρ.map f.2).f
    rw [Category.comp_id, Category.id_comp, tensorHom_def])

/-- The action functor `(m, a) ↦ m ⊙ᵣ a = m ⊗ Ρ a` of the right action through a monoidal
functor `Ρ` to the Drinfeld centre is monoidal for the componentwise tensor product. -/
@[instance_reducible]
noncomputable def actFunctorMonoidal :
    letI := centralRightAction Ρ
    (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip).Monoidal :=
  Functor.Monoidal.transport (actFunctorIso Ρ)

/-- The tensor constraint of the action functor: move `Ρ a` across `m'` with its
half-braiding, then apply the tensor constraint of `Ρ`. -/
theorem actFunctorMonoidal_μ (m : M) (a : A) (m' : M) (a' : A) :
    letI := centralRightAction Ρ
    letI := actFunctorMonoidal Ρ
    μ (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip) (m, a) (m', a') =
      actCenterμ m (Ρ.obj a) m' (Ρ.obj a') ≫ ((m ⊗ m') ◁ (μ Ρ a a').f) := by
  let _ := centralRightAction Ρ
  refine (Functor.Monoidal.transport_μ (actFunctorIso Ρ) (m, a) (m', a')).trans ?_
  change (𝟙 _ ⊗ₘ 𝟙 _) ≫ (actCenterμ m (Ρ.obj a) m' (Ρ.obj a') ≫
    (𝟙 (m ⊗ m') ⊗ₘ (μ Ρ a a').f)) ≫ 𝟙 _ = _
  rw [tensorHom_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  exact congrArg (actCenterμ m (Ρ.obj a) m' (Ρ.obj a') ≫ ·) (id_tensorHom _ _)

/-- The inverse tensor constraint of the action functor. -/
theorem actFunctorMonoidal_δ (m : M) (a : A) (m' : M) (a' : A) :
    letI := centralRightAction Ρ
    letI := actFunctorMonoidal Ρ
    δ (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip) (m, a) (m', a') =
      ((m ⊗ m') ◁ (δ Ρ a a').f) ≫ actCenterδ m (Ρ.obj a) m' (Ρ.obj a') := by
  let _ := centralRightAction Ρ
  refine (Functor.Monoidal.transport_δ (actFunctorIso Ρ) (m, a) (m', a')).trans ?_
  change 𝟙 _ ≫ ((𝟙 (m ⊗ m') ⊗ₘ (δ Ρ a a').f) ≫ actCenterδ m (Ρ.obj a) m' (Ρ.obj a')) ≫
    (𝟙 _ ⊗ₘ 𝟙 _) = _
  rw [tensorHom_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  exact congrArg (· ≫ actCenterδ m (Ρ.obj a) m' (Ρ.obj a')) (id_tensorHom _ _)

/-- The unit constraint of the action functor. -/
theorem actFunctorMonoidal_ε :
    letI := centralRightAction Ρ
    letI := actFunctorMonoidal Ρ
    ε (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip) =
      (λ_ (𝟙_ M)).inv ≫ (𝟙_ M ◁ (ε Ρ).f) := by
  let _ := centralRightAction Ρ
  refine (Functor.Monoidal.transport_ε (actFunctorIso Ρ)).trans ?_
  change ((λ_ (𝟙_ M)).inv ≫ (𝟙 (𝟙_ M) ⊗ₘ (ε Ρ).f)) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  exact congrArg ((λ_ (𝟙_ M)).inv ≫ ·) (id_tensorHom _ _)

end CentralAction

end PrTensorLemmas
