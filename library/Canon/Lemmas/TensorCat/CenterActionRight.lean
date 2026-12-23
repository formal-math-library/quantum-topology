/-
The Drinfeld centre of a monoidal category acts on every right module category by module
endofunctors.
-/
import Canon.Lemmas.TensorCat.ActionUnit
import Canon.Lemmas.TensorCat.CenterAction

/-!
# Central objects act on right module categories by module endofunctors

Let `C` be a monoidal category acting on a category `M` on the right. For an object `Z` of
the Drinfeld centre of `C`, with half-braiding `β c : Z ⊗ c ≅ c ⊗ Z`, the functor
`- ⊙ᵣ Z : M ⥤ M` commutes with the right action through the half-braiding,
`(m ⊙ᵣ Z) ⊙ᵣ c ≅ m ⊙ᵣ (Z ⊗ c) ≅ m ⊙ᵣ (c ⊗ Z) ≅ (m ⊙ᵣ c) ⊙ᵣ Z`. This is the mirror image of
`Canon.Lemmas.TensorCat.CenterAction`.

## Main declarations

* `TensorCat.rightLinearOfIso`: a module structure, for a right action, on a functor from a
  coherent family of isomorphisms.
* `TensorCat.centerActionRight`: the isomorphism `(m ⊙ᵣ Z) ⊙ᵣ c ≅ (m ⊙ᵣ c) ⊙ᵣ Z` of the
  half-braiding.
* `TensorCat.centerRightLinear`: the module structure of `- ⊙ᵣ Z` that it gives.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction

universe v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction C M]

/-- A module structure, for a right action, on a functor from a family of isomorphisms
`F m ⊙ᵣ c ≅ F (m ⊙ᵣ c)` that is natural in both variables and compatible with the
associativity and unit constraints. -/
@[instance_reducible]
def rightLinearOfIso (F : M ⥤ M) (e : ∀ (m : M) (c : C), F.obj m ⊙ᵣ c ≅ F.obj (m ⊙ᵣ c))
    (naturality_right : ∀ (m : M) {c c' : C} (f : c ⟶ c'),
      F.obj m ⊴ᵣ f ≫ (e m c').hom = (e m c).hom ≫ F.map (m ⊴ᵣ f))
    (naturality_left : ∀ {m m' : M} (f : m ⟶ m') (c : C),
      F.map f ⊵ᵣ c ≫ (e m' c).hom = (e m c).hom ≫ F.map (f ⊵ᵣ c))
    (associativity : ∀ (m : M) (c c' : C),
      (e m (c ⊗ c')).hom ≫ F.map (αᵣ m c c').hom =
        (αᵣ (F.obj m) c c').hom ≫ (e m c).hom ⊵ᵣ c' ≫ (e (m ⊙ᵣ c) c').hom)
    (unitality : ∀ m : M, (ρᵣ (F.obj m)).hom = (e m (𝟙_ C)).hom ≫ F.map (ρᵣ m).hom) :
    F.RightLinear C where
  μᵣ m c := (e m c).hom
  δᵣ m c := (e m c).inv
  μᵣ_naturality_right := naturality_right
  μᵣ_naturality_left := naturality_left
  μᵣ_associativity := associativity
  μᵣ_unitality := unitality
  δᵣ_naturality_right := by
    intro m c c' f
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality_right]
  δᵣ_naturality_left := by
    intro m m' f c
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality_left]
  δᵣ_associativity := by
    intro m c c'
    rw [Iso.inv_comp_eq, reassoc_of% associativity m c c', Iso.hom_inv_id_assoc,
      ← comp_actionHomLeft, Iso.hom_inv_id, id_actionHomLeft, Category.comp_id]
  δᵣ_unitality_inv := by
    intro m
    apply Iso.inv_ext
    rw [unitality m, Category.assoc, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id,
      Category.id_comp, Iso.hom_inv_id]
  μᵣ_comp_δᵣ := by intros; simp
  δᵣ_comp_μᵣ := by intros; simp

/-- The isomorphism `(m ⊙ᵣ Z) ⊙ᵣ c ≅ (m ⊙ᵣ c) ⊙ᵣ Z` given by the half-braiding of a central
object `Z`. -/
def centerActionRight (Z : Center C) (m : M) (c : C) : (m ⊙ᵣ Z.1) ⊙ᵣ c ≅ (m ⊙ᵣ c) ⊙ᵣ Z.1 where
  hom := (αᵣ m Z.1 c).inv ≫ m ⊴ᵣ (Z.2.β c).hom ≫ (αᵣ m c Z.1).hom
  inv := (αᵣ m c Z.1).inv ≫ m ⊴ᵣ (Z.2.β c).inv ≫ (αᵣ m Z.1 c).hom
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- The isomorphism of the half-braiding, unfolded. -/
theorem centerActionRight_hom (Z : Center C) (m : M) (c : C) :
    (centerActionRight Z m c).hom =
      (αᵣ m Z.1 c).inv ≫ m ⊴ᵣ (Z.2.β c).hom ≫ (αᵣ m c Z.1).hom := rfl

/-- The inverse of the isomorphism of the half-braiding, unfolded. -/
theorem centerActionRight_inv (Z : Center C) (m : M) (c : C) :
    (centerActionRight Z m c).inv =
      (αᵣ m c Z.1).inv ≫ m ⊴ᵣ (Z.2.β c).inv ≫ (αᵣ m Z.1 c).hom := rfl

/-- The isomorphism of the half-braiding is natural in the object that is moved past. -/
theorem centerActionRight_naturality_right (Z : Center C) (m : M) {c c' : C} (f : c ⟶ c') :
    (m ⊙ᵣ Z.1) ⊴ᵣ f ≫ (centerActionRight Z m c').hom =
      (centerActionRight Z m c).hom ≫ (m ⊴ᵣ f) ⊵ᵣ Z.1 := by
  rw [centerActionRight_hom, centerActionRight_hom, action_actionHomRight]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← actionHomRight_comp_assoc, Z.2.naturality, actionHomRight_comp_assoc,
    actionHomRight_whiskerRight]
  simp

/-- The isomorphism of the half-braiding is natural in the object of the module category. -/
theorem centerActionRight_naturality_left (Z : Center C) {m m' : M} (f : m ⟶ m') (c : C) :
    (f ⊵ᵣ Z.1) ⊵ᵣ c ≫ (centerActionRight Z m' c).hom =
      (centerActionRight Z m c).hom ≫ (f ⊵ᵣ c) ⊵ᵣ Z.1 := by
  have h1 : (f ⊵ᵣ Z.1) ⊵ᵣ c ≫ (αᵣ m' Z.1 c).inv = (αᵣ m Z.1 c).inv ≫ f ⊵ᵣ (Z.1 ⊗ c) := by simp
  have h2 : (αᵣ m c Z.1).hom ≫ (f ⊵ᵣ c) ⊵ᵣ Z.1 = f ⊵ᵣ (c ⊗ Z.1) ≫ (αᵣ m' c Z.1).hom := by simp
  rw [centerActionRight_hom, centerActionRight_hom, reassoc_of% h1, Category.assoc,
    Category.assoc, h2, action_exchange_assoc]

/-- An associator of `C` acting on the right on `m`, in terms of the associators of the
action. -/
theorem actionHomRight_associator_hom (m : M) (c₁ c₂ c₃ : C) :
    m ⊴ᵣ (α_ c₁ c₂ c₃).hom = (αᵣ m (c₁ ⊗ c₂) c₃).hom ≫ (αᵣ m c₁ c₂).hom ⊵ᵣ c₃ ≫
      (αᵣ (m ⊙ᵣ c₁) c₂ c₃).inv ≫ (αᵣ m c₁ (c₂ ⊗ c₃)).inv := by
  have h := actionHom_associator c₁ c₂ c₃ m
  rw [← reassoc_of% h]
  simp

/-- The isomorphism of the half-braiding for a tensor product `c ⊗ c'`. -/
theorem centerActionRight_associativity (Z : Center C) (m : M) (c c' : C) :
    (centerActionRight Z m (c ⊗ c')).hom ≫ (αᵣ m c c').hom ⊵ᵣ Z.1 =
      (αᵣ (m ⊙ᵣ Z.1) c c').hom ≫ (centerActionRight Z m c).hom ⊵ᵣ c' ≫
        (centerActionRight Z (m ⊙ᵣ c) c').hom := by
  simp [centerActionRight_hom, Z.2.monoidal, actionHomRight_associator_hom,
    MonoidalRightAction.actionHomRight_associator_inv]

/-- The isomorphism of the half-braiding for the unit object is the unit constraint. -/
theorem centerActionRight_unitality (Z : Center C) (m : M) :
    (ρᵣ (m ⊙ᵣ Z.1)).hom = (centerActionRight Z m (𝟙_ C)).hom ≫ (ρᵣ m).hom ⊵ᵣ Z.1 := by
  have h : m ⊴ᵣ (λ_ Z.1).inv ≫ (αᵣ m (𝟙_ C) Z.1).hom ≫ (ρᵣ m).hom ⊵ᵣ Z.1 = 𝟙 _ := by
    rw [← actionHom_leftUnitor, actionHomRight_inv_hom]
  simp [centerActionRight_hom, Center.β_unit_hom, h]

/-- The isomorphism of the half-braiding is natural in the central object. -/
theorem centerActionRight_naturality_middle (m : M) {Z Z' : Center C} (f : Z ⟶ Z') (c : C) :
    (m ⊴ᵣ f.f) ⊵ᵣ c ≫ (centerActionRight Z' m c).hom =
      (centerActionRight Z m c).hom ≫ (m ⊙ᵣ c) ⊴ᵣ f.f := by
  have h1 : (m ⊴ᵣ f.f) ⊵ᵣ c ≫ (αᵣ m Z'.1 c).inv = (αᵣ m Z.1 c).inv ≫ m ⊴ᵣ (f.f ▷ c) := by simp
  rw [centerActionRight_hom, centerActionRight_hom, reassoc_of% h1, ← actionHomRight_comp_assoc,
    f.comm, actionHomRight_comp_assoc, action_actionHomRight]
  simp

/-- The module structure, for the right action, on the functor `- ⊙ᵣ Z` given by the
half-braiding of `Z`. -/
@[instance_reducible]
def centerRightLinear (Z : Center C) : (actionRight M Z.1).RightLinear C :=
  rightLinearOfIso (actionRight M Z.1) (fun m c => centerActionRight Z m c)
    (fun m _ _ f => centerActionRight_naturality_right Z m f)
    (fun f c => centerActionRight_naturality_left Z f c)
    (fun m c c' => centerActionRight_associativity Z m c c')
    (fun m => centerActionRight_unitality Z m)

end TensorCat
