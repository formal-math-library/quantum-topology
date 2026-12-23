/-
The retraction generator of functors over the Drinfeld centre given by an induction section.
-/
import Canon.Lemmas.TensorCat.MoritaCentre.ModFunctor.Action
import Canon.Lemmas.TensorCat.MoritaCentre.InductionSection
import Canon.Lemmas.TensorCat.MoritaCentre.RetractGenerator

/-!
# Every functor over the centre is a retract of a free one

Let `S` be an induction section of `D`. The functor `x ↦ P (J x)` is a functor over the centre,
`TensorCat.ModFunctor.free S`, and every functor `G` over the centre is a retract of
`G 𝟙 ⊙ₗ free S`, naturally and compatibly with the action: `G x` is a retract of `G (J x)` by
`η` and `κ`, and `G (J x) ≅ G 𝟙 ⊗ P (J x)`.

* `TensorCat.ModFunctor.centralValue G W`: the isomorphism `G W ≅ G 𝟙 ⊗ P W` at central objects;
* `TensorCat.ModFunctor.retractGenerator S`: the retraction generator.
-/

universe w v₁ u₁ v₂ u₂

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory DrinfeldCenter Functor.LaxMonoidal Functor.OplaxMonoidal
open MonoidalLeftAction
open MoritaCentre (InductionSection)

namespace ModFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D]
  [MonoidalPreadditive C] [MonoidalPreadditive D]
  {k : Type w} [Ring k] [Linear k C] [Linear k D] [MonoidalLinear k C] [MonoidalLinear k D]
  {P : DrinfeldCenter D ⥤ DrinfeldCenter C} [P.Monoidal]

/-- The underlying functor of the values is additive. -/
instance value_additive [P.Additive] : (value P).Additive :=
  inferInstanceAs (P ⋙ forget C).Additive

/-- The underlying functor of the values is linear. -/
instance value_linear [P.Linear k] : (value P).Linear k :=
  inferInstanceAs ((P ⋙ forget C).Linear k)

section Central

omit [MonoidalPreadditive C] [MonoidalPreadditive D] [MonoidalLinear k C] [MonoidalLinear k D]

variable (G : ModFunctor k P)

/-- The value of a functor over the centre at a central object is its value at the unit moved
by that object. -/
def centralIso (W : DrinfeldCenter D) :
    (value P).obj W ⊗ G.toFunctor.obj (𝟙_ D) ≅ G.toFunctor.obj ((forget D).obj W) :=
  G.iso W (𝟙_ D) ≪≫ G.toFunctor.mapIso (ρ_ ((forget D).obj W))

/-- The forward map of the comparison at a central object. -/
theorem centralIso_hom (W : DrinfeldCenter D) :
    (centralIso G W).hom =
      (G.iso W (𝟙_ D)).hom ≫ G.toFunctor.map (ρ_ ((forget D).obj W)).hom := rfl

/-- The comparison at central objects is natural. -/
@[reassoc]
theorem centralIso_naturality {W W' : DrinfeldCenter D} (f : W ⟶ W') :
    (value P).map f ▷ G.toFunctor.obj (𝟙_ D) ≫ (centralIso G W').hom =
      (centralIso G W).hom ≫ G.toFunctor.map ((forget D).map f) := by
  simp only [centralIso_hom, Category.assoc]
  rw [reassoc_of% G.iso_naturality_left f (𝟙_ D), ← G.toFunctor.map_comp,
    ← G.toFunctor.map_comp, rightUnitor_naturality]

/-- The isomorphism at a product of central objects. -/
theorem centralIso_tensor (Z W : DrinfeldCenter D) :
    μ (value P) Z W ▷ G.toFunctor.obj (𝟙_ D) ≫ (centralIso G (Z ⊗ W)).hom =
      (α_ _ _ _).hom ≫ (value P).obj Z ◁ (centralIso G W).hom ≫
        (G.iso Z ((forget D).obj W)).hom := by
  have hρ : (ρ_ ((forget D).obj (Z ⊗ W))).hom =
      (forgetAssoc Z W (𝟙_ D)).hom ≫ (forget D).obj Z ◁ (ρ_ ((forget D).obj W)).hom := by
    change (ρ_ ((forget D).obj Z ⊗ (forget D).obj W)).hom =
      (α_ ((forget D).obj Z) ((forget D).obj W) (𝟙_ D)).hom ≫ _
    monoidal
  simp only [centralIso_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [G.iso_naturality_right Z (ρ_ ((forget D).obj W)).hom,
    ← reassoc_of% G.iso_assoc Z W (𝟙_ D), ← G.toFunctor.map_comp]
  exact congrArg (fun t => _ ≫ _ ≫ G.toFunctor.map t) hρ

/-- The value of a functor over the centre at a central object, with the value at the unit on
the left. -/
def centralValue (W : DrinfeldCenter D) :
    G.toFunctor.obj ((forget D).obj W) ≅ G.toFunctor.obj (𝟙_ D) ⊗ (value P).obj W :=
  (centralIso G W).symm ≪≫ swap P W (G.toFunctor.obj (𝟙_ D))

/-- The forward map of the isomorphism `G W ≅ G 𝟙 ⊗ P W`. -/
theorem centralValue_hom (W : DrinfeldCenter D) :
    (centralValue G W).hom =
      (centralIso G W).inv ≫ (swap P W (G.toFunctor.obj (𝟙_ D))).hom := rfl

/-- The isomorphism `G W ≅ G 𝟙 ⊗ P W` is natural in `W`. -/
@[reassoc]
theorem centralValue_naturality {W W' : DrinfeldCenter D} (f : W ⟶ W') :
    G.toFunctor.map ((forget D).map f) ≫ (centralValue G W').hom =
      (centralValue G W).hom ≫ G.toFunctor.obj (𝟙_ D) ◁ (value P).map f := by
  rw [centralValue_hom, centralValue_hom, Category.assoc, ← swap_naturality_left,
    ← cancel_epi (centralIso G W).hom, ← centralIso_naturality_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism at a product of central objects, with the value at the unit on the left. -/
theorem centralValue_tensor (Z W : DrinfeldCenter D) :
    (G.iso Z ((forget D).obj W)).hom ≫ (centralValue G (Z ⊗ W)).hom =
      (value P).obj Z ◁ (centralValue G W).hom ≫ (α_ _ _ _).inv ≫
        (swap P Z (G.toFunctor.obj (𝟙_ D))).hom ▷ (value P).obj W ≫ (α_ _ _ _).hom ≫
          G.toFunctor.obj (𝟙_ D) ◁ μ (value P) Z W := by
  rw [centralValue_hom, centralValue_hom,
    ← cancel_epi ((α_ _ _ _).hom ≫ (value P).obj Z ◁ (centralIso G W).hom)]
  have h := centralIso_tensor G Z W
  calc _ = (μ (value P) Z W ▷ G.toFunctor.obj (𝟙_ D) ≫ (centralIso G (Z ⊗ W)).hom) ≫
          (centralIso G (Z ⊗ W)).inv ≫ (swap P (Z ⊗ W) (G.toFunctor.obj (𝟙_ D))).hom := by
        rw [h]
        simp only [Category.assoc]
    _ = μ (value P) Z W ▷ G.toFunctor.obj (𝟙_ D) ≫
          (swap P (Z ⊗ W) (G.toFunctor.obj (𝟙_ D))).hom := by
        rw [Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by
        rw [swap_tensor_left]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
          whiskerLeft_hom_inv_assoc]

end Central

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- Morphisms commute with the isomorphisms at central objects. -/
@[reassoc]
theorem centralIso_app {G G' : ModFunctor k P} (f : G ⟶ G') (W : DrinfeldCenter D) :
    (centralIso G W).hom ≫ app f ((forget D).obj W) =
      (value P).obj W ◁ app f (𝟙_ D) ≫ (centralIso G' W).hom := by
  simp only [centralIso_hom, Category.assoc, app_comm_assoc, app_naturality]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- Morphisms commute with the isomorphisms at central objects. -/
@[reassoc]
theorem centralValue_app {G G' : ModFunctor k P} (f : G ⟶ G') (W : DrinfeldCenter D) :
    app f ((forget D).obj W) ≫ (centralValue G' W).hom =
      (centralValue G W).hom ≫ app f (𝟙_ D) ▷ (value P).obj W := by
  rw [centralValue_hom, centralValue_hom, Category.assoc, ← swap_naturality_right,
    ← cancel_epi (centralIso G W).hom, centralIso_app_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc]

variable (S : InductionSection k D)

instance : S.J.Additive := S.J_additive
instance : S.J.Linear k := S.J_linear

section Free

variable [P.Additive] [P.Linear k]

/-- The functor `x ↦ P (J x)` over the centre. -/
def free : ModFunctor k P where
  toFunctor := S.J ⋙ value P
  additive := inferInstance
  linear := inferInstance
  iso Z x := Functor.Monoidal.μIso (value P) Z (S.J.obj x) ≪≫ (value P).mapIso (S.θ Z x).symm
  iso_naturality_left {Z Z'} f x := by
    simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom, Functor.Monoidal.μIso_hom, Category.assoc, μ_natural_left_assoc]
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 2
    rw [Iso.comp_inv_eq, Category.assoc, S.θ_naturality_left, Iso.inv_hom_id_assoc]
  iso_naturality_right Z {x x'} f := by
    simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom, Functor.Monoidal.μIso_hom, Category.assoc, μ_natural_right_assoc]
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 2
    rw [Iso.comp_inv_eq, Category.assoc, S.θ_naturality_right, Iso.inv_hom_id_assoc]
  iso_assoc Z Z' x := by
    simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom, Functor.Monoidal.μIso_hom, Category.assoc,
      MonoidalCategory.whiskerLeft_comp, μ_natural_right_assoc]
    have key : (S.θ (Z ⊗ Z') x).inv ≫ S.J.map (forgetAssoc Z Z' x).hom =
        (α_ Z Z' (S.J.obj x)).hom ≫ Z ◁ (S.θ Z' x).inv ≫
          (S.θ Z ((forget D).obj Z' ⊗ x)).inv := by
      rw [Iso.inv_comp_eq]
      have h : (S.θ (Z ⊗ Z') x).hom = S.J.map (forgetAssoc Z Z' x).hom ≫
          (S.θ Z ((forget D).obj Z' ⊗ x)).hom ≫ Z ◁ (S.θ Z' x).hom ≫
            (α_ Z Z' (S.J.obj x)).inv := S.θ_tensor Z Z' x
      rw [h]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc,
        Iso.hom_inv_id, Category.comp_id]
    rw [← Functor.map_comp, key, Functor.map_comp, Functor.map_comp,
      Functor.LaxMonoidal.associativity_assoc]
  iso_unit x := by
    simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom, Functor.Monoidal.μIso_hom, Category.assoc]
    have key : (S.θ (𝟙_ (DrinfeldCenter D)) x).inv ≫ S.J.map (forgetUnitor x).hom =
        (λ_ (S.J.obj x)).hom := by
      rw [Iso.inv_comp_eq]
      have h : (S.θ (𝟙_ (DrinfeldCenter D)) x).hom =
          S.J.map (forgetUnitor x).hom ≫ (λ_ (S.J.obj x)).inv := S.θ_unit x
      rw [h]
      simp
    rw [← Functor.map_comp, key, ← Functor.LaxMonoidal.left_unitality]

/-- The free functor is `x ↦ P (J x)`. -/
@[simp]
theorem free_toFunctor : (free (P := P) S).toFunctor = S.J ⋙ value P := rfl

/-- The action map of the free functor, written out. -/
theorem free_iso_hom (Z : DrinfeldCenter D) (x : D) :
    ((free (P := P) S).iso Z x).hom =
      μ (value P) Z (S.J.obj x) ≫ (value P).map (S.θ Z x).inv := rfl

/-- The evaluation of functors over the centre at the unit object. -/
def evalUnit : ModFunctor k P ⥤ C where
  obj G := G.toFunctor.obj (𝟙_ D)
  map f := app f (𝟙_ D)

instance : (evalUnit (k := k) (P := P)).Additive where
  map_add := rfl

instance : (evalUnit (k := k) (P := P)).Linear k where
  map_smul _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- A functor over the centre is included in a free one. -/
def freeIncl (G : ModFunctor k P) : G ⟶ G.toFunctor.obj (𝟙_ D) ⊙ₗ free S :=
  homMk (fun x => G.toFunctor.map (S.η x) ≫ (centralValue G (S.J.obj x)).hom)
    (fun {x y} g => by
      change G.toFunctor.map g ≫ G.toFunctor.map (S.η y) ≫ _ =
        (_ ≫ _) ≫ G.toFunctor.obj (𝟙_ D) ◁ (value P).map (S.J.map g)
      rw [← G.toFunctor.map_comp_assoc, S.η_naturality, G.toFunctor.map_comp_assoc,
        centralValue_naturality, Category.assoc])
    (fun Z x => by
      have hη : (forget D).obj Z ◁ S.η x ≫ (forget D).map (S.θ Z x).inv =
          S.η ((forget D).obj Z ⊗ x) := by
        rw [← S.η_θ]
        exact (Category.assoc _ _ _).trans (by
          rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
            Category.comp_id])
      calc _ = ((value P).obj Z ◁ G.toFunctor.map (S.η x)) ≫
            ((value P).obj Z ◁ (centralValue G (S.J.obj x)).hom ≫ (α_ _ _ _).inv ≫
              (swap P Z (G.toFunctor.obj (𝟙_ D))).hom ▷ (value P).obj (S.J.obj x) ≫
                (α_ _ _ _).hom ≫ G.toFunctor.obj (𝟙_ D) ◁ μ (value P) Z (S.J.obj x)) ≫
            G.toFunctor.obj (𝟙_ D) ◁ (value P).map (S.θ Z x).inv := by
            rw [action_iso_hom, free_iso_hom]
            simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
            rfl
        _ = (G.iso Z x).hom ≫ G.toFunctor.map ((forget D).obj Z ◁ S.η x) ≫
            G.toFunctor.map ((forget D).map (S.θ Z x).inv) ≫
              (centralValue G (S.J.obj ((forget D).obj Z ⊗ x))).hom := by
            rw [centralValue_naturality]
            refine (congrArg (fun t => _ ≫ t ≫ _)
              (centralValue_tensor G Z (S.J.obj x)).symm).trans ?_
            refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
            exact (reassoc_of% G.iso_naturality_right Z (S.η x)) _
        _ = _ := by
            refine congrArg (_ ≫ ·) ?_
            refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
            exact (G.toFunctor.map_comp _ _).symm.trans (congrArg G.toFunctor.map hη))

/-- The components of the inclusion into the free functor. -/
@[simp]
theorem app_freeIncl (G : ModFunctor k P) (x : D) :
    app (freeIncl S G) x = G.toFunctor.map (S.η x) ≫ (centralValue G (S.J.obj x)).hom := rfl

set_option backward.isDefEq.respectTransparency false in
/-- A free functor over the centre projects onto a functor over the centre. -/
def freeProj (G : ModFunctor k P) : G.toFunctor.obj (𝟙_ D) ⊙ₗ free S ⟶ G :=
  homMk (fun x => (centralValue G (S.J.obj x)).inv ≫ G.toFunctor.map (S.κ x))
    (fun {x y} g => by
      change G.toFunctor.obj (𝟙_ D) ◁ (value P).map (S.J.map g) ≫ _ ≫ _ =
        (_ ≫ _) ≫ G.toFunctor.map g
      rw [Category.assoc, ← G.toFunctor.map_comp, ← S.κ_naturality, G.toFunctor.map_comp,
        ← cancel_epi (centralValue G (S.J.obj x)).hom, Iso.hom_inv_id_assoc,
        ← centralValue_naturality_assoc, Iso.hom_inv_id_assoc])
    (fun Z x => by
      have h2 : ((G.toFunctor.obj (𝟙_ D) ⊙ₗ free (P := P) S).iso Z x).hom ≫
            (centralValue G (S.J.obj ((forget D).obj Z ⊗ x))).inv =
          (value P).obj Z ◁ (centralValue G (S.J.obj x)).inv ≫
            (G.iso Z ((forget D).obj (S.J.obj x))).hom ≫
              G.toFunctor.map ((forget D).map (S.θ Z x).inv) := by
        rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, centralValue_naturality,
          ← Category.assoc (G.iso Z ((forget D).obj (S.J.obj x))).hom]
        erw [centralValue_tensor]
        rw [action_iso_hom, free_iso_hom]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
          whiskerLeft_inv_hom_assoc]
        rfl
      have hκ : (forget D).map (S.θ Z x).inv ≫ S.κ ((forget D).obj Z ⊗ x) =
          (forget D).obj Z ◁ S.κ x := by
        rw [← S.θ_κ, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
        exact Category.id_comp _
      change (value P).obj Z ◁ ((centralValue G (S.J.obj x)).inv ≫ G.toFunctor.map (S.κ x)) ≫
          (G.iso Z x).hom = ((G.toFunctor.obj (𝟙_ D) ⊙ₗ free S).iso Z x).hom ≫
        (centralValue G (S.J.obj ((forget D).obj Z ⊗ x))).inv ≫ G.toFunctor.map (S.κ _)
      rw [reassoc_of% h2, ← G.toFunctor.map_comp, hκ, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, G.iso_naturality_right])

/-- The components of the projection from the free functor. -/
@[simp]
theorem app_freeProj (G : ModFunctor k P) (x : D) :
    app (freeProj S G) x = (centralValue G (S.J.obj x)).inv ≫ G.toFunctor.map (S.κ x) := rfl

omit [MonoidalPreadditive D] [MonoidalLinear k D] [P.Additive] [P.Linear k] in
set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism at central objects commutes with the action. -/
theorem centralValue_action (c : C) (G : ModFunctor k P) (W : DrinfeldCenter D) :
    c ◁ (centralValue G W).hom ≫ (α_ c (G.toFunctor.obj (𝟙_ D)) ((value P).obj W)).inv =
      (centralValue (c ⊙ₗ G) W).hom := by
  have e : (centralIso (c ⊙ₗ G) W).hom = (α_ _ _ _).inv ≫
      (swap P W c).hom ▷ G.toFunctor.obj (𝟙_ D) ≫ (α_ _ _ _).hom ≫
        c ◁ (centralIso G W).hom := by
    change (((c ⊙ₗ G).iso W (𝟙_ D)).hom ≫ c ◁ G.toFunctor.map _) = _
    rw [action_iso_hom, centralIso_hom]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [centralValue_hom, centralValue_hom, Iso.eq_inv_comp, e]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]
  change _ = (swap P W (c ⊗ G.toFunctor.obj (𝟙_ D))).hom
  rw [swap_tensor_right]

set_option backward.isDefEq.respectTransparency false in
/-- The retraction generator given by an induction section. -/
def retractGenerator : RetractGenerator k C (ModFunctor k P) where
  p := free S
  coord := evalUnit
  coord_additive := inferInstance
  coord_linear := inferInstance
  coordIso c G := Iso.refl (c ⊗ G.toFunctor.obj (𝟙_ D))
  incl := freeIncl S
  proj := freeProj S
  incl_proj G := hom_ext fun x => by
    simp [← G.toFunctor.map_comp, S.η_κ]
  incl_naturality {G G'} f := hom_ext fun x => by
    change app f x ≫ G'.toFunctor.map (S.η x) ≫ (centralValue G' (S.J.obj x)).hom =
      (G.toFunctor.map (S.η x) ≫ (centralValue G (S.J.obj x)).hom) ≫
        app f (𝟙_ D) ▷ (value P).obj (S.J.obj x)
    rw [← app_naturality_assoc, Category.assoc]
    exact congrArg (G.toFunctor.map (S.η x) ≫ ·) (centralValue_app f (S.J.obj x))
  proj_naturality {G G'} f := hom_ext fun x => by
    change app f (𝟙_ D) ▷ (value P).obj (S.J.obj x) ≫
        (centralValue G' (S.J.obj x)).inv ≫ G'.toFunctor.map (S.κ x) =
      ((centralValue G (S.J.obj x)).inv ≫ G.toFunctor.map (S.κ x)) ≫ app f x
    rw [Category.assoc, app_naturality, ← cancel_epi (centralValue G (S.J.obj x)).hom,
      Iso.hom_inv_id_assoc, ← reassoc_of% centralValue_app f (S.J.obj x),
      Iso.hom_inv_id_assoc]
  incl_action c G := hom_ext fun x => by
    change c ◁ (G.toFunctor.map (S.η x) ≫ (centralValue G (S.J.obj x)).hom) ≫
        (α_ _ _ _).inv ≫ 𝟙 (c ⊗ G.toFunctor.obj (𝟙_ D)) ▷ (value P).obj (S.J.obj x) =
      c ◁ G.toFunctor.map (S.η x) ≫ (centralValue (c ⊙ₗ G) (S.J.obj x)).hom
    rw [← centralValue_action]
    simp
  proj_action c G := hom_ext fun x => by
    change (α_ _ _ _).inv ≫ 𝟙 (c ⊗ G.toFunctor.obj (𝟙_ D)) ▷ (value P).obj (S.J.obj x) ≫
        (centralValue (c ⊙ₗ G) (S.J.obj x)).inv ≫ c ◁ G.toFunctor.map (S.κ x) =
      c ◁ ((centralValue G (S.J.obj x)).inv ≫ G.toFunctor.map (S.κ x))
    rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_comp,
      ← cancel_epi (c ◁ (centralValue G (S.J.obj x)).hom), whiskerLeft_hom_inv_assoc,
      reassoc_of% centralValue_action c G (S.J.obj x), Iso.hom_inv_id_assoc]

end Free

end ModFunctor

end TensorCat
