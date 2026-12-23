/-
Comparing the monoidal functor that an action defines with a given one.
-/
import Canon.Lemmas.Published5.UnitAction
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Actions that come from a monoidal functor

Let `A` act on the monoidal category `D`, the action commuting with the tensor product of `D`, and
let `J : D ⥤ E` and `F : A ⥤ E` be monoidal functors with `J (c ⊙ X) ≅ F c ⊗ J X`. Then the monoidal
functor `c ↦ c ⊙ 𝟙` from `A` to `D`, followed by `J`, is isomorphic to `F`.

* `Published5.CommutingAction.Comparison`: the isomorphisms `J (c ⊙ X) ≅ F c ⊗ J X`.
* `Published5.CommutingAction.Comparison.natIso`: the isomorphism of functors.
* `Published5.CommutingAction.Comparison.μ_tensorator`: it respects the tensorators.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory MonoidalLeftAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {A D E : Type*} [Category* A] [MonoidalCategory A] [Category* D] [MonoidalCategory D]
  [Category* E] [MonoidalCategory E] [MonoidalLeftAction A D]

/-- Isomorphisms `J (c ⊙ X) ≅ F c ⊗ J X` that carry the constraints of an action commuting with the
tensor product to those of `E`. -/
structure CommutingAction.Comparison (t : CommutingAction A D) (J : D ⥤ E) [J.Monoidal] (F : A ⥤ E)
    [F.Monoidal] where
  /-- The isomorphisms. -/
  iso (c : A) (X : D) : J.obj (c ⊙ₗ X) ≅ F.obj c ⊗ J.obj X
  /-- They are natural in the acting object. -/
  iso_left {c c' : A} (f : c ⟶ c') (X : D) :
    J.map (f ⊵ₗ X) ≫ (iso c' X).hom = (iso c X).hom ≫ F.map f ▷ J.obj X
  /-- They are natural in the second object. -/
  iso_right (c : A) {X X' : D} (f : X ⟶ X') :
    J.map (c ⊴ₗ f) ≫ (iso c X').hom = (iso c X).hom ≫ F.obj c ◁ J.map f
  /-- They carry the associativity of the action to the associator. -/
  iso_assoc (c d : A) (X : D) :
    J.map (αₗ c d X).hom ≫ (iso c (d ⊙ₗ X)).hom ≫ F.obj c ◁ (iso d X).hom =
      (iso (c ⊗ d) X).hom ≫ δ F c d ▷ J.obj X ≫ (α_ (F.obj c) (F.obj d) (J.obj X)).hom
  /-- They carry the isomorphisms `(c ⊙ X) ⊗ Y ≅ c ⊙ (X ⊗ Y)` to the associator. -/
  iso_tensor (c : A) (X Y : D) :
    μ J (c ⊙ₗ X) Y ≫ J.map (t.iso c X Y).hom ≫ (iso c (X ⊗ Y)).hom =
      (iso c X).hom ▷ J.obj Y ≫ (α_ (F.obj c) (J.obj X) (J.obj Y)).hom ≫ F.obj c ◁ μ J X Y
  /-- They carry the unit constraint of the action to that of `E`. -/
  iso_unit (X : D) :
    (iso (𝟙_ A) X).hom ≫ η F ▷ J.obj X ≫ (λ_ (J.obj X)).hom = J.map (λₗ X).hom

namespace CommutingAction.Comparison

variable {t : CommutingAction A D} {J : D ⥤ E} [J.Monoidal] {F : A ⥤ E} [F.Monoidal]
  (a : t.Comparison J F)

attribute [reassoc] iso_left iso_right iso_assoc iso_tensor iso_unit

/-- The isomorphism `J (c ⊙ 𝟙) ≅ F c`. -/
def objIso (c : A) : J.obj (c ⊙ₗ 𝟙_ D) ≅ F.obj c :=
  a.iso c (𝟙_ D) ≪≫ whiskerLeftIso (F.obj c) (Functor.Monoidal.εIso J).symm ≪≫ ρ_ (F.obj c)

theorem objIso_hom (c : A) :
    (a.objIso c).hom = (a.iso c (𝟙_ D)).hom ≫ F.obj c ◁ η J ≫ (ρ_ (F.obj c)).hom :=
  rfl

@[reassoc]
theorem objIso_naturality {c c' : A} (f : c ⟶ c') :
    J.map (f ⊵ₗ 𝟙_ D) ≫ (a.objIso c').hom = (a.objIso c).hom ≫ F.map f := by
  rw [objIso_hom, objIso_hom, iso_left_assoc, Category.assoc, Category.assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality]

/-- The multiplication by `c ⊙ 𝟙` is the action. -/
@[reassoc]
theorem μ_actIso (c : A) (X : D) :
    μ J (c ⊙ₗ 𝟙_ D) X ≫ J.map (t.actIso c X).hom ≫ (a.iso c X).hom =
      (a.objIso c).hom ▷ J.obj X := by
  have h : μ J (𝟙_ D) X ≫ J.map (λ_ X).hom = η J ▷ J.obj X ≫ (λ_ (J.obj X)).hom := by
    rw [Functor.LaxMonoidal.left_unitality, ← comp_whiskerRight_assoc, Functor.Monoidal.η_ε,
      id_whiskerRight, Category.id_comp]
  rw [actIso_hom, Functor.map_comp, Category.assoc, iso_right, iso_tensor_assoc,
    ← MonoidalCategory.whiskerLeft_comp, h, objIso_hom, MonoidalCategory.whiskerLeft_comp,
    ← associator_naturality_middle_assoc, triangle, comp_whiskerRight, comp_whiskerRight]

theorem map_objIso (c d : A) :
    J.map (αₗ c d (𝟙_ D)).hom ≫ (a.iso c (d ⊙ₗ 𝟙_ D)).hom ≫ F.obj c ◁ (a.objIso d).hom =
      (a.objIso (c ⊗ d)).hom ≫ δ F c d := by
  rw [objIso_hom, objIso_hom, MonoidalCategory.whiskerLeft_comp, iso_assoc_assoc, Category.assoc,
    Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc, rightUnitor_tensor_hom,
    associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp]

/-- The isomorphisms `J (c ⊙ 𝟙) ≅ F c` respect the tensorators. -/
theorem μ_tensorator (c d : A) :
    μ J (c ⊙ₗ 𝟙_ D) (d ⊙ₗ 𝟙_ D) ≫ J.map (t.tensorator c d).hom ≫ (a.objIso (c ⊗ d)).hom =
      ((a.objIso c).hom ⊗ₘ (a.objIso d).hom) ≫ μ F c d := by
  have h : J.map (αₗ c d (𝟙_ D)).inv ≫ (a.objIso (c ⊗ d)).hom =
      (a.iso c (d ⊙ₗ 𝟙_ D)).hom ≫ F.obj c ◁ (a.objIso d).hom ≫ μ F c d := by
    rw [← cancel_epi (J.map (αₗ c d (𝟙_ D)).hom), ← Functor.map_comp_assoc, Iso.hom_inv_id,
      Functor.map_id, Category.id_comp, ← cancel_mono (δ F c d)]
    simpa using (a.map_objIso c d).symm
  rw [tensorator, Iso.trans_hom, Functor.map_comp_assoc, Iso.symm_hom, h, a.μ_actIso_assoc,
    tensorHom_def_assoc]

/-- The isomorphism `J (𝟙 ⊙ 𝟙) ≅ F 𝟙` respects the unit isomorphisms. -/
theorem ε_objIso :
    ε J ≫ J.map (λₗ (𝟙_ D) : 𝟙_ A ⊙ₗ 𝟙_ D ≅ 𝟙_ D).inv ≫ (a.objIso (𝟙_ A)).hom = ε F := by
  have h : J.map (λₗ (𝟙_ D) : 𝟙_ A ⊙ₗ 𝟙_ D ≅ 𝟙_ D).inv ≫ (a.iso (𝟙_ A) (𝟙_ D)).hom =
      (λ_ (J.obj (𝟙_ D))).inv ≫ ε F ▷ J.obj (𝟙_ D) := by
    rw [← cancel_epi (J.map (λₗ (𝟙_ D) : 𝟙_ A ⊙ₗ 𝟙_ D ≅ 𝟙_ D).hom), ← Functor.map_comp_assoc,
      Iso.hom_inv_id, Functor.map_id, Category.id_comp, ← a.iso_unit]
    simp [← comp_whiskerRight]
  rw [objIso_hom, reassoc_of% h, leftUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.ε_η,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, rightUnitor_naturality, ← unitors_equal,
    Iso.inv_hom_id_assoc]

/-- The functor `c ↦ c ⊙ 𝟙`, followed by `J`, is isomorphic to `F`. -/
def natIso : (curriedAction A D).flip.obj (𝟙_ D) ⋙ J ≅ F :=
  NatIso.ofComponents a.objIso fun f => a.objIso_naturality f

theorem isMonoidal_natIso :
    letI := t.unitalTensorator.coreMonoidal.toMonoidal
    NatTrans.IsMonoidal a.natIso.hom :=
  letI := t.unitalTensorator.coreMonoidal.toMonoidal
  { unit := (Category.assoc _ _ _).trans a.ε_objIso
    tensor c d := (Category.assoc _ _ _).trans (a.μ_tensorator c d) }

end CommutingAction.Comparison

end Published5

end
