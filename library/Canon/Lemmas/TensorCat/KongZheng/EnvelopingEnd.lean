/-
Bimodule endofunctors are the module endofunctors of the enveloping action.
-/
import Canon.Lemmas.TensorCat.KongZheng.EnvelopingAction
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.BimoduleFunctorCategory
import Canon.TensorCat.ModuleEnd

/-!
# Bimodule endofunctors as module endofunctors

Let `M` be a `C`–`D`-bimodule category. An endofunctor of `M` that commutes with the action
`(c, d) ⊙ₗ m = c ⊙ₗ (m ⊙ᵣ d)` of `C × Dᴹᵒᵖ` commutes with each of the two actions, by taking
`d = 𝟙` or `c = 𝟙`, and these two structures are compatible with the middle associator.

* `TensorCat.BimoduleCategory.ofModuleEnd`: the functor from the dual category of `C × Dᴹᵒᵖ` to
  bimodule endofunctors.
* `TensorCat.BimoduleCategory.isEquivalence_ofModuleEnd`: it is an equivalence.
-/

namespace TensorCat.BimoduleCategory

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {C D : Type u} [Category.{v} C] [MonoidalCategory C]
  [Category.{v} D] [MonoidalCategory D] {M : Type u} [Category.{v} M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory C D M]

section Coherence

/-- The unitors and the associator of the action at `(c, 1)` and `(1, d)`. -/
theorem prodAssocIso_unit_right (c : C) (m : M) (d : D) :
    (ρ_ c).hom ⊵ₗ (m ⊙ᵣ (d ⊗ 𝟙_ D)) ≫ c ⊴ₗ m ⊴ᵣ (ρ_ d).hom =
      (prodAssocIso c (𝟙_ C) m (𝟙_ D) d).hom ≫
        c ⊴ₗ (ρᵣ ((𝟙_ C) ⊙ₗ (m ⊙ᵣ d))).hom ≫ c ⊴ₗ (λₗ (m ⊙ᵣ d)).hom := by
  simp only [prodAssocIso_hom, Category.assoc]
  rw [← MonoidalLeftAction.actionHomRight_comp c (ρᵣ ((𝟙_ C) ⊙ₗ (m ⊙ᵣ d))).hom,
    ← MonoidalLeftAction.actionHomRight_comp c, ← MonoidalLeftAction.actionHomRight_comp c,
    ← triangle_right (𝟙_ C) (m ⊙ᵣ d), Category.assoc, Iso.inv_hom_id_assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, ← MonoidalRightAction.actionHom_rightUnitor,
    MonoidalLeftAction.unit_actionHomRight_assoc, Iso.inv_hom_id,
    Category.comp_id, MonoidalLeftAction.actionHomRight_comp,
    MonoidalLeftAction.rightUnitor_actionHom, Category.assoc]

/-- The unitors and the associator of the action at `(1, d)` and `(c, 1)`. -/
theorem prodAssocIso_unit_left (c : C) (m : M) (d : D) :
    (λ_ c).hom ⊵ₗ (m ⊙ᵣ (𝟙_ D ⊗ d)) ≫ c ⊴ₗ m ⊴ᵣ (λ_ d).hom =
      (prodAssocIso (𝟙_ C) c m d (𝟙_ D)).hom ≫
        (λₗ ((c ⊙ₗ (m ⊙ᵣ 𝟙_ D)) ⊙ᵣ d)).hom ≫ (c ⊴ₗ (ρᵣ m).hom) ⊵ᵣ d ≫
          (middleAssocIso c m d).hom := by
  simp only [prodAssocIso_hom, MonoidalLeftAction.unit_actionHomRight, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← middle_inv_natural_assoc, Iso.inv_hom_id, Category.comp_id,
    ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalRightAction.actionHom_leftUnitor,
    MonoidalLeftAction.leftUnitor_actionHom, Category.assoc]

/-- The unit of `D` and the associator of the action at `(c, 1)` and `(c', 1)`. -/
theorem prodAssocIso_left (c c' : C) (m : M) :
    (c ⊗ c') ⊴ₗ m ⊴ᵣ (λ_ (𝟙_ D)).hom ≫ (c ⊗ c') ⊴ₗ (ρᵣ m).hom ≫ (αₗ c c' m).hom =
      (prodAssocIso c c' m (𝟙_ D) (𝟙_ D)).hom ≫
        c ⊴ₗ (ρᵣ (c' ⊙ₗ (m ⊙ᵣ 𝟙_ D))).hom ≫ c ⊴ₗ c' ⊴ₗ (ρᵣ m).hom := by
  simp only [prodAssocIso_hom, MonoidalLeftAction.tensor_actionHomRight, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← MonoidalLeftAction.actionHomRight_comp_assoc c (middleAssocIso c' (m ⊙ᵣ 𝟙_ D) (𝟙_ D)).inv,
    ← triangle_right c' (m ⊙ᵣ 𝟙_ D), Iso.inv_hom_id_assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc,
    ← MonoidalLeftAction.actionHomRight_comp c' (αᵣ m (𝟙_ D) (𝟙_ D)).hom,
    ← MonoidalRightAction.actionHom_rightUnitor, unitors_equal]

/-- The unit of `C` and the associator of the action at `(1, d)` and `(1, d')`. -/
theorem prodAssocIso_right (m : M) (d d' : D) :
    (λ_ (𝟙_ C)).hom ⊵ₗ (m ⊙ᵣ (d' ⊗ d)) ≫ (λₗ (m ⊙ᵣ (d' ⊗ d))).hom ≫ (αᵣ m d' d).hom =
      (prodAssocIso (𝟙_ C) (𝟙_ C) m d d').hom ≫
        (λₗ (((𝟙_ C) ⊙ₗ (m ⊙ᵣ d')) ⊙ᵣ d)).hom ≫ (λₗ (m ⊙ᵣ d')).hom ⊵ᵣ d := by
  simp only [prodAssocIso_hom, MonoidalLeftAction.unit_actionHomRight, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← triangle_left (C := C) (m ⊙ᵣ d') d, Iso.inv_hom_id_assoc,
    MonoidalLeftAction.leftUnitor_actionHom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Coherence

attribute [local instance] prodAction

variable (C D M)

/-- The action of `C × Dᴹᵒᵖ` on `M`, on objects. -/
theorem prodAction_obj (c : C) (d : D) (m : M) :
    ((c, mop d) : C × Dᴹᵒᵖ) ⊙ₗ m = c ⊙ₗ (m ⊙ᵣ d) :=
  rfl

variable {C D M}

section ofLineator

variable {N : Type u} [Category.{v} N] [MonoidalLeftAction C N] [MonoidalRightAction D N]
  [BimoduleCategory C D N] (G : M ⥤ N) [G.LeftLinear (C × Dᴹᵒᵖ)]

/-- The lineator of a functor linear over `C × Dᴹᵒᵖ`, in terms of the two actions. -/
def pairIso (c : C) (m : M) (d : D) :
    G.obj (c ⊙ₗ (m ⊙ᵣ d)) ≅ c ⊙ₗ (G.obj m ⊙ᵣ d) where
  hom := δₗ G ((c, mop d) : C × Dᴹᵒᵖ) m
  inv := μₗ G ((c, mop d) : C × Dᴹᵒᵖ) m
  hom_inv_id := Functor.LeftLinear.δₗ_comp_μₗ G _ _
  inv_hom_id := Functor.LeftLinear.μₗ_comp_δₗ G _ _

/-- The lineator is natural in the object of `C`. -/
@[reassoc]
theorem pairIso_natural_left {c c' : C} (f : c ⟶ c') (m : M) (d : D) :
    G.map (f ⊵ₗ (m ⊙ᵣ d)) ≫ (pairIso G c' m d).hom =
      (pairIso G c m d).hom ≫ f ⊵ₗ (G.obj m ⊙ᵣ d) := by
  have h := δₗ_naturality_left G (Prod.mkHom f (𝟙 (mop d))) m
  change G.map (f ⊵ₗ (m ⊙ᵣ d) ≫ c' ⊴ₗ m ⊴ᵣ 𝟙 d) ≫ (pairIso G c' m d).hom =
    (pairIso G c m d).hom ≫ (f ⊵ₗ (G.obj m ⊙ᵣ d) ≫ c' ⊴ₗ G.obj m ⊴ᵣ 𝟙 d) at h
  simpa using h

/-- The lineator is natural in the object of `D`. -/
@[reassoc]
theorem pairIso_natural_right (c : C) (m : M) {d d' : D} (g : d ⟶ d') :
    G.map (c ⊴ₗ m ⊴ᵣ g) ≫ (pairIso G c m d').hom =
      (pairIso G c m d).hom ≫ c ⊴ₗ G.obj m ⊴ᵣ g := by
  have h := δₗ_naturality_left G (Prod.mkHom (𝟙 c) g.mop) m
  change G.map (𝟙 c ⊵ₗ (m ⊙ᵣ d) ≫ c ⊴ₗ m ⊴ᵣ g) ≫ (pairIso G c m d').hom =
    (pairIso G c m d).hom ≫ (𝟙 c ⊵ₗ (G.obj m ⊙ᵣ d) ≫ c ⊴ₗ G.obj m ⊴ᵣ g) at h
  simpa using h

/-- The lineator is natural in the object acted on. -/
@[reassoc]
theorem pairIso_natural (c : C) {m m' : M} (g : m ⟶ m') (d : D) :
    G.map (c ⊴ₗ g ⊵ᵣ d) ≫ (pairIso G c m' d).hom =
      (pairIso G c m d).hom ≫ c ⊴ₗ G.map g ⊵ᵣ d :=
  δₗ_naturality_right G ((c, mop d) : C × Dᴹᵒᵖ) g

/-- The lineator is compatible with the associator of the action. -/
@[reassoc]
theorem pairIso_associativity (c c' : C) (m : M) (d d' : D) :
    (pairIso G (c ⊗ c') m (d' ⊗ d)).hom ≫ (prodAssocIso c c' (G.obj m) d d').hom =
      G.map (prodAssocIso c c' m d d').hom ≫ (pairIso G c (c' ⊙ₗ (m ⊙ᵣ d')) d).hom ≫
        c ⊴ₗ (pairIso G c' m d').hom ⊵ᵣ d :=
  δₗ_associativity G ((c, mop d) : C × Dᴹᵒᵖ) ((c', mop d') : C × Dᴹᵒᵖ) m

/-- The lineator is compatible with the unit isomorphisms. -/
@[reassoc]
theorem pairIso_unitality (m : M) :
    (pairIso G (𝟙_ C) m (𝟙_ D)).hom ≫ (λₗ (G.obj m ⊙ᵣ 𝟙_ D)).hom ≫ (ρᵣ (G.obj m)).hom =
      G.map (λₗ (m ⊙ᵣ 𝟙_ D)).hom ≫ G.map (ρᵣ m).hom := by
  rw [← G.map_comp]
  exact δₗ_unitality_hom G (C := C × Dᴹᵒᵖ) m

/-- The lineator for the action of `C`: the one of `C × Dᴹᵒᵖ` at `(c, 1)`. -/
def leftLineator (c : C) (m : M) : G.obj (c ⊙ₗ m) ≅ c ⊙ₗ G.obj m :=
  G.mapIso (actionHomRightIso c (ρᵣ m).symm) ≪≫ pairIso G c m (𝟙_ D) ≪≫
    actionHomRightIso c (ρᵣ (G.obj m))
where
  actionHomRightIso {P : Type u} [Category.{v} P] [MonoidalLeftAction C P] (c : C) {p q : P}
      (e : p ≅ q) : c ⊙ₗ p ≅ c ⊙ₗ q :=
    { hom := c ⊴ₗ e.hom, inv := c ⊴ₗ e.inv }

/-- The lineator for the action of `D`: the one of `C × Dᴹᵒᵖ` at `(1, d)`. -/
def rightLineator (m : M) (d : D) : G.obj (m ⊙ᵣ d) ≅ G.obj m ⊙ᵣ d :=
  G.mapIso (λₗ[C] (m ⊙ᵣ d)).symm ≪≫ pairIso G (𝟙_ C) m d ≪≫ λₗ (G.obj m ⊙ᵣ d)

/-- The left lineator is the comparison of the pair action at the unit of `D`, conjugated by
unitors. -/
theorem leftLineator_hom (c : C) (m : M) :
    (leftLineator (D := D) G c m).hom = G.map (c ⊴ₗ (ρᵣ m).inv) ≫
      (pairIso G c m (𝟙_ D)).hom ≫ c ⊴ₗ (ρᵣ (G.obj m)).hom :=
  rfl

/-- The right lineator is the comparison of the pair action at the unit of `C`, conjugated by
unitors. -/
theorem rightLineator_hom (m : M) (d : D) :
    (rightLineator (C := C) G m d).hom = G.map (λₗ (m ⊙ᵣ d)).inv ≫
      (pairIso G (𝟙_ C) m d).hom ≫ (λₗ (G.obj m ⊙ᵣ d)).hom :=
  rfl

/-- The lineator at `(c, 1)` in terms of the lineator for `C`. -/
@[reassoc]
theorem pairIso_unit_right (c : C) (m : M) :
    (pairIso G c m (𝟙_ D)).hom ≫ c ⊴ₗ (ρᵣ (G.obj m)).hom =
      G.map (c ⊴ₗ (ρᵣ m).hom) ≫ (leftLineator (D := D) G c m).hom := by
  rw [leftLineator_hom, ← G.map_comp_assoc, ← MonoidalLeftAction.actionHomRight_comp,
    Iso.hom_inv_id, MonoidalLeftAction.actionHomRight_id, G.map_id, Category.id_comp]

/-- The lineator at `(1, d)` in terms of the lineator for `D`. -/
@[reassoc]
theorem pairIso_unit_left (m : M) (d : D) :
    (pairIso G (𝟙_ C) m d).hom ≫ (λₗ (G.obj m ⊙ᵣ d)).hom =
      G.map (λₗ (m ⊙ᵣ d)).hom ≫ (rightLineator (C := C) G m d).hom := by
  rw [rightLineator_hom, ← G.map_comp_assoc, Iso.hom_inv_id, G.map_id, Category.id_comp]

/-- The lineator for `C` is natural in the object of `C`. -/
@[reassoc]
theorem leftLineator_natural_left {c c' : C} (f : c ⟶ c') (m : M) :
    G.map (f ⊵ₗ m) ≫ (leftLineator (D := D) G c' m).hom =
      (leftLineator (D := D) G c m).hom ≫ f ⊵ₗ G.obj m := by
  simp only [leftLineator_hom, Category.assoc]
  rw [← G.map_comp_assoc, ← MonoidalLeftAction.action_exchange, G.map_comp_assoc,
    pairIso_natural_left_assoc, MonoidalLeftAction.action_exchange]

/-- The lineator for `C` is natural in the object acted on. -/
@[reassoc]
theorem leftLineator_natural (c : C) {m m' : M} (g : m ⟶ m') :
    G.map (c ⊴ₗ g) ≫ (leftLineator (D := D) G c m').hom =
      (leftLineator (D := D) G c m).hom ≫ c ⊴ₗ G.map g := by
  simp only [leftLineator_hom, Category.assoc]
  rw [← G.map_comp_assoc, ← MonoidalLeftAction.actionHomRight_comp,
    ← MonoidalRightAction.actionUnitIso_inv_naturality, MonoidalLeftAction.actionHomRight_comp,
    G.map_comp_assoc, pairIso_natural_assoc, ← MonoidalLeftAction.actionHomRight_comp,
    ← MonoidalRightAction.actionUnitIso_hom_naturality, MonoidalLeftAction.actionHomRight_comp]

/-- The lineator for `D` is natural in the object of `D`. -/
@[reassoc]
theorem rightLineator_natural_right (m : M) {d d' : D} (g : d ⟶ d') :
    G.map (m ⊴ᵣ g) ≫ (rightLineator (C := C) G m d').hom =
      (rightLineator (C := C) G m d).hom ≫ G.obj m ⊴ᵣ g := by
  simp only [rightLineator_hom, Category.assoc]
  rw [← G.map_comp_assoc, ← MonoidalLeftAction.actionUnitIso_inv_naturality, G.map_comp_assoc,
    pairIso_natural_right_assoc, ← MonoidalLeftAction.actionUnitIso_hom_naturality]

/-- The lineator for `D` is natural in the object acted on. -/
@[reassoc]
theorem rightLineator_natural {m m' : M} (g : m ⟶ m') (d : D) :
    G.map (g ⊵ᵣ d) ≫ (rightLineator (C := C) G m' d).hom =
      (rightLineator (C := C) G m d).hom ≫ G.map g ⊵ᵣ d := by
  simp only [rightLineator_hom, Category.assoc]
  rw [← G.map_comp_assoc, ← MonoidalLeftAction.actionUnitIso_inv_naturality, G.map_comp_assoc,
    pairIso_natural_assoc, ← MonoidalLeftAction.actionUnitIso_hom_naturality]

/-- The lineator for `C` is compatible with the unit isomorphism. -/
theorem leftLineator_unitality (m : M) :
    (leftLineator (D := D) G (𝟙_ C) m).hom ≫ (λₗ (G.obj m)).hom = G.map (λₗ m).hom := by
  simp only [leftLineator_hom, Category.assoc]
  rw [← MonoidalLeftAction.actionUnitIso_hom_naturality, pairIso_unitality, ← G.map_comp,
    ← G.map_comp, ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The lineator for `D` is compatible with the unit isomorphism. -/
theorem rightLineator_unitality (m : M) :
    (rightLineator (C := C) G m (𝟙_ D)).hom ≫ (ρᵣ (G.obj m)).hom = G.map (ρᵣ m).hom := by
  simp only [rightLineator_hom, Category.assoc]
  rw [pairIso_unitality, ← G.map_comp_assoc, Iso.inv_hom_id, G.map_id, Category.id_comp]

/-- The lineator of `C × Dᴹᵒᵖ` is the composite of the two lineators. -/
theorem pairIso_eq (c : C) (m : M) (d : D) :
    (pairIso G c m d).hom =
      (leftLineator (D := D) G c (m ⊙ᵣ d)).hom ≫ c ⊴ₗ (rightLineator (C := C) G m d).hom := by
  rw [← cancel_epi (G.map ((prodAssocIso c (𝟙_ C) m (𝟙_ D) d).hom ≫
    c ⊴ₗ (ρᵣ ((𝟙_ C) ⊙ₗ (m ⊙ᵣ d))).hom ≫ c ⊴ₗ (λₗ (m ⊙ᵣ d)).hom))]
  conv_lhs =>
    rw [← prodAssocIso_unit_right, G.map_comp, Category.assoc, pairIso_natural_right,
      pairIso_natural_left_assoc, prodAssocIso_unit_right, pairIso_associativity_assoc,
      ← MonoidalLeftAction.actionHomRight_comp_assoc,
      ← MonoidalRightAction.actionUnitIso_hom_naturality,
      MonoidalLeftAction.actionHomRight_comp_assoc, pairIso_unit_right_assoc,
      ← MonoidalLeftAction.actionHomRight_comp, pairIso_unit_left,
      MonoidalLeftAction.actionHomRight_comp, ← leftLineator_natural_assoc]
  simp only [Functor.map_comp, Category.assoc]

/-- The two lineators are compatible with the middle associator. -/
theorem lineator_middle (c : C) (m : M) (d : D) :
    G.map (middleAssocIso c m d).hom ≫ (leftLineator (D := D) G c (m ⊙ᵣ d)).hom ≫
        c ⊴ₗ (rightLineator (C := C) G m d).hom =
      (rightLineator (C := C) G (c ⊙ₗ m) d).hom ≫ (leftLineator (D := D) G c m).hom ⊵ᵣ d ≫
        (middleAssocIso c (G.obj m) d).hom := by
  rw [← pairIso_eq, ← cancel_epi (G.map ((prodAssocIso (𝟙_ C) c m d (𝟙_ D)).hom ≫
    (λₗ ((c ⊙ₗ (m ⊙ᵣ 𝟙_ D)) ⊙ᵣ d)).hom ≫ (c ⊴ₗ (ρᵣ m).hom) ⊵ᵣ d))]
  conv_lhs =>
    rw [← G.map_comp_assoc, Category.assoc, Category.assoc, ← prodAssocIso_unit_left, G.map_comp,
      Category.assoc, pairIso_natural_right, pairIso_natural_left_assoc, prodAssocIso_unit_left,
      pairIso_associativity_assoc, ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc,
      pairIso_unit_left_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
      pairIso_unit_right, MonoidalRightAction.comp_actionHomLeft_assoc,
      ← rightLineator_natural_assoc]
  simp only [Functor.map_comp, Category.assoc]

/-- The lineator for `C` is compatible with the associator. -/
theorem leftLineator_associativity (c c' : C) (m : M) :
    (leftLineator (D := D) G (c ⊗ c') m).hom ≫ (αₗ c c' (G.obj m)).hom =
      G.map (αₗ c c' m).hom ≫ (leftLineator (D := D) G c (c' ⊙ₗ m)).hom ≫
        c ⊴ₗ (leftLineator (D := D) G c' m).hom := by
  rw [← cancel_epi (G.map ((c ⊗ c') ⊴ₗ m ⊴ᵣ (λ_ (𝟙_ D)).hom ≫ (c ⊗ c') ⊴ₗ (ρᵣ m).hom))]
  conv_lhs =>
    rw [G.map_comp, Category.assoc, ← pairIso_unit_right_assoc, pairIso_natural_right_assoc,
      prodAssocIso_left, pairIso_associativity_assoc,
      ← MonoidalLeftAction.actionHomRight_comp_assoc,
      ← MonoidalRightAction.actionUnitIso_hom_naturality,
      MonoidalLeftAction.actionHomRight_comp_assoc, pairIso_unit_right_assoc,
      ← MonoidalLeftAction.actionHomRight_comp, pairIso_unit_right,
      MonoidalLeftAction.actionHomRight_comp, ← leftLineator_natural_assoc]
  simp only [← G.map_comp_assoc, Category.assoc, prodAssocIso_left]

/-- The lineator for `D` is compatible with the associator. -/
theorem rightLineator_associativity (m : M) (d' d : D) :
    (rightLineator (C := C) G m (d' ⊗ d)).hom ≫ (αᵣ (G.obj m) d' d).hom =
      G.map (αᵣ m d' d).hom ≫ (rightLineator (C := C) G (m ⊙ᵣ d') d).hom ≫
        (rightLineator (C := C) G m d').hom ⊵ᵣ d := by
  rw [← cancel_epi (G.map ((λ_ (𝟙_ C)).hom ⊵ₗ (m ⊙ᵣ (d' ⊗ d)) ≫ (λₗ (m ⊙ᵣ (d' ⊗ d))).hom))]
  conv_lhs =>
    rw [G.map_comp, Category.assoc, ← pairIso_unit_left_assoc, pairIso_natural_left_assoc,
      prodAssocIso_right, pairIso_associativity_assoc,
      ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc, pairIso_unit_left_assoc,
      ← MonoidalRightAction.comp_actionHomLeft, pairIso_unit_left,
      MonoidalRightAction.comp_actionHomLeft, ← rightLineator_natural_assoc]
  simp only [← G.map_comp_assoc, Category.assoc, prodAssocIso_right]

end ofLineator

variable [Preadditive M] [Linear k M]

/-- The lineator over `C × Dᴹᵒᵖ` of a bimodule endofunctor. -/
def combinedIso (F : BimoduleFunctor k C D M M) (x : C × Dᴹᵒᵖ) (m : M) :
    F.toFunctor.obj (x ⊙ₗ m) ≅ x ⊙ₗ F.toFunctor.obj m where
  hom := δₗ F.toFunctor x.1 (m ⊙ᵣ x.2.unmop) ≫ x.1 ⊴ₗ δᵣ F.toFunctor m x.2.unmop
  inv := x.1 ⊴ₗ μᵣ F.toFunctor m x.2.unmop ≫ μₗ F.toFunctor x.1 (m ⊙ᵣ x.2.unmop)
  hom_inv_id := by
    rw [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc,
      Functor.RightLinear.δᵣ_comp_μᵣ, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
      Functor.LeftLinear.δₗ_comp_μₗ]
    rfl
  inv_hom_id := by
    rw [Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ_assoc,
      ← MonoidalLeftAction.actionHomRight_comp, Functor.RightLinear.μᵣ_comp_δᵣ,
      MonoidalLeftAction.actionHomRight_id]
    rfl

/-- A bimodule endofunctor commutes with the action of `C × Dᴹᵒᵖ`. -/
@[reducible]
def combinedLeftLinear (F : BimoduleFunctor k C D M M) :
    F.toFunctor.LeftLinear (C × Dᴹᵒᵖ) :=
  leftLinearOfLineator F.toFunctor (combinedIso F)
    (fun {x x'} f m => by
      change F.toFunctor.map (f.1 ⊵ₗ (m ⊙ᵣ x.2.unmop) ≫ x'.1 ⊴ₗ m ⊴ᵣ f.2.unmop) ≫
          δₗ F.toFunctor x'.1 (m ⊙ᵣ x'.2.unmop) ≫ x'.1 ⊴ₗ δᵣ F.toFunctor m x'.2.unmop =
        (δₗ F.toFunctor x.1 (m ⊙ᵣ x.2.unmop) ≫ x.1 ⊴ₗ δᵣ F.toFunctor m x.2.unmop) ≫
          f.1 ⊵ₗ (F.toFunctor.obj m ⊙ᵣ x.2.unmop) ≫
            x'.1 ⊴ₗ F.toFunctor.obj m ⊴ᵣ f.2.unmop
      simp only [Functor.map_comp, Category.assoc]
      rw [δₗ_naturality_right_assoc, ← MonoidalLeftAction.actionHomRight_comp,
        δᵣ_naturality_right, MonoidalLeftAction.actionHomRight_comp, δₗ_naturality_left_assoc,
        MonoidalLeftAction.action_exchange_assoc])
    (fun x m m' g => by
      change F.toFunctor.map (x.1 ⊴ₗ g ⊵ᵣ x.2.unmop) ≫
          δₗ F.toFunctor x.1 (m' ⊙ᵣ x.2.unmop) ≫ x.1 ⊴ₗ δᵣ F.toFunctor m' x.2.unmop =
        (δₗ F.toFunctor x.1 (m ⊙ᵣ x.2.unmop) ≫ x.1 ⊴ₗ δᵣ F.toFunctor m x.2.unmop) ≫
          x.1 ⊴ₗ F.toFunctor.map g ⊵ᵣ x.2.unmop
      rw [δₗ_naturality_right_assoc, ← MonoidalLeftAction.actionHomRight_comp,
        δᵣ_naturality_left, MonoidalLeftAction.actionHomRight_comp, Category.assoc])
    (fun x y m => by
      change (δₗ F.toFunctor (x.1 ⊗ y.1) (m ⊙ᵣ (y.2.unmop ⊗ x.2.unmop)) ≫
            (x.1 ⊗ y.1) ⊴ₗ δᵣ F.toFunctor m (y.2.unmop ⊗ x.2.unmop)) ≫
          (prodAssocIso x.1 y.1 (F.toFunctor.obj m) x.2.unmop y.2.unmop).hom =
        F.toFunctor.map (prodAssocIso x.1 y.1 m x.2.unmop y.2.unmop).hom ≫
          (δₗ F.toFunctor x.1 ((y.1 ⊙ₗ (m ⊙ᵣ y.2.unmop)) ⊙ᵣ x.2.unmop) ≫
            x.1 ⊴ₗ δᵣ F.toFunctor (y.1 ⊙ₗ (m ⊙ᵣ y.2.unmop)) x.2.unmop) ≫
          x.1 ⊴ₗ (δₗ F.toFunctor y.1 (m ⊙ᵣ y.2.unmop) ≫
            y.1 ⊴ₗ δᵣ F.toFunctor m y.2.unmop) ⊵ᵣ x.2.unmop
      simp only [prodAssocIso_hom, Functor.map_comp, Category.assoc,
        MonoidalLeftAction.tensor_actionHomRight, Iso.inv_hom_id_assoc]
      rw [δₗ_associativity_assoc, δₗ_naturality_right_assoc, δₗ_naturality_right_assoc]
      simp only [← MonoidalLeftAction.actionHomRight_comp x.1,
        MonoidalRightAction.comp_actionHomLeft]
      congr 3
      have hm : F.toFunctor.map (middleAssocIso y.1 (m ⊙ᵣ y.2.unmop) x.2.unmop).inv ≫
          δᵣ F.toFunctor (y.1 ⊙ₗ (m ⊙ᵣ y.2.unmop)) x.2.unmop ≫
            δₗ F.toFunctor y.1 (m ⊙ᵣ y.2.unmop) ⊵ᵣ x.2.unmop =
          δₗ F.toFunctor y.1 ((m ⊙ᵣ y.2.unmop) ⊙ᵣ x.2.unmop) ≫
            y.1 ⊴ₗ δᵣ F.toFunctor (m ⊙ᵣ y.2.unmop) x.2.unmop ≫
              (middleAssocIso y.1 (F.toFunctor.obj (m ⊙ᵣ y.2.unmop)) x.2.unmop).inv := by
        rw [← cancel_mono (middleAssocIso y.1 (F.toFunctor.obj (m ⊙ᵣ y.2.unmop)) x.2.unmop).hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [← F.middle, ← F.toFunctor.map_comp_assoc, Iso.inv_hom_id, F.toFunctor.map_id,
          Category.id_comp]
      rw [reassoc_of% hm, ← middle_inv_natural, δₗ_naturality_right_assoc]
      simp only [← MonoidalLeftAction.actionHomRight_comp_assoc y.1, δᵣ_associativity])
    (fun m => by
      change (δₗ F.toFunctor (𝟙_ C) (m ⊙ᵣ 𝟙_ D) ≫
            (𝟙_ C) ⊴ₗ δᵣ F.toFunctor m (𝟙_ D)) ≫
          (λₗ (F.toFunctor.obj m ⊙ᵣ 𝟙_ D)).hom ≫ (ρᵣ (F.toFunctor.obj m)).hom =
        F.toFunctor.map ((λₗ (m ⊙ᵣ 𝟙_ D)).hom ≫ (ρᵣ m).hom)
      rw [Category.assoc, ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc,
        δᵣ_unitality_hom, δₗ_unitality_hom_assoc, F.toFunctor.map_comp])

/-- A bimodule endofunctor as a module endofunctor over `C × Dᴹᵒᵖ`. -/
def toModuleEndObj (F : BimoduleFunctor k C D M M) : ModuleEnd k (C × Dᴹᵒᵖ) M where
  toFunctor := F.toFunctor
  additive := F.isRightExactLinear.1
  linear := F.isRightExactLinear.2.1
  preservesFiniteColimits := F.isRightExactLinear.2.2
  leftLinear := combinedLeftLinear F

/-- For a bimodule endofunctor read over the pairs, the comparison of the pair action is the left
lineator followed by the right one. -/
theorem pairIso_toModuleEndObj (F : BimoduleFunctor k C D M M) (c : C) (m : M) (d : D) :
    (pairIso (toModuleEndObj F).toFunctor c m d).hom =
      δₗ F.toFunctor c (m ⊙ᵣ d) ≫ c ⊴ₗ δᵣ F.toFunctor m d :=
  rfl

/-- The lineators of a bimodule endofunctor are those of the functor over `C × Dᴹᵒᵖ` it
gives. -/
theorem leftLineator_toModuleEndObj (F : BimoduleFunctor k C D M M) (c : C) (m : M) :
    (leftLineator (D := D) (toModuleEndObj F).toFunctor c m).hom = δₗ F.toFunctor c m := by
  rw [leftLineator_hom, pairIso_toModuleEndObj]
  change F.toFunctor.map (c ⊴ₗ (ρᵣ m).inv) ≫
    (δₗ F.toFunctor c (m ⊙ᵣ 𝟙_ D) ≫ c ⊴ₗ δᵣ F.toFunctor m (𝟙_ D)) ≫
      c ⊴ₗ (ρᵣ (F.toFunctor.obj m)).hom = δₗ F.toFunctor c m
  rw [Category.assoc, δₗ_naturality_right_assoc, ← MonoidalLeftAction.actionHomRight_comp,
    δᵣ_unitality_hom, ← MonoidalLeftAction.actionHomRight_comp, ← F.toFunctor.map_comp,
    Iso.inv_hom_id, F.toFunctor.map_id, MonoidalLeftAction.actionHomRight_id, Category.comp_id]

/-- The lineators of a bimodule endofunctor are those of the functor over `C × Dᴹᵒᵖ` it
gives. -/
theorem rightLineator_toModuleEndObj (F : BimoduleFunctor k C D M M) (m : M) (d : D) :
    (rightLineator (C := C) (toModuleEndObj F).toFunctor m d).hom = δᵣ F.toFunctor m d := by
  rw [rightLineator_hom, pairIso_toModuleEndObj]
  change F.toFunctor.map (λₗ (m ⊙ᵣ d)).inv ≫
    (δₗ F.toFunctor (𝟙_ C) (m ⊙ᵣ d) ≫ (𝟙_ C) ⊴ₗ δᵣ F.toFunctor m d) ≫
      (λₗ (F.toFunctor.obj m ⊙ᵣ d)).hom = δᵣ F.toFunctor m d
  rw [Category.assoc, ← MonoidalLeftAction.actionUnitIso_hom_naturality, δₗ_unitality_hom_assoc,
    ← F.toFunctor.map_comp_assoc, Iso.inv_hom_id, F.toFunctor.map_id, Category.id_comp]

/-- A module endofunctor over `C × Dᴹᵒᵖ` as a bimodule endofunctor. -/
def ofModuleEndObj (G : ModuleEnd k (C × Dᴹᵒᵖ) M) : BimoduleFunctor k C D M M where
  toFunctor := G.toFunctor
  leftLinear := TensorCat.leftLinearOfLineator G.toFunctor (leftLineator (D := D) G.toFunctor)
    (fun f m => leftLineator_natural_left G.toFunctor f m)
    (fun c _ _ g => leftLineator_natural G.toFunctor c g)
    (leftLineator_associativity G.toFunctor) (leftLineator_unitality G.toFunctor)
  rightLinear := TensorCat.rightLinearOfLineator G.toFunctor (rightLineator (C := C) G.toFunctor)
    (fun m _ _ g => rightLineator_natural_right G.toFunctor m g)
    (fun g d => rightLineator_natural G.toFunctor g d)
    (rightLineator_associativity G.toFunctor) (rightLineator_unitality G.toFunctor)
  isRightExactLinear := ⟨G.additive, G.linear, G.preservesFiniteColimits⟩
  middle c m d := lineator_middle G.toFunctor c m d

variable (k C D M) in
/-- Module endofunctors over `C × Dᴹᵒᵖ` as bimodule endofunctors. -/
def ofModuleEnd : ModuleEnd k (C × Dᴹᵒᵖ) M ⥤ BimoduleFunctor k C D M M where
  obj := ofModuleEndObj
  map {F G} η :=
    ⟨ModuleEnd.natTrans η, by
      have h : ∀ (c : C) (m : M) (d : D),
          (pairIso F.toFunctor c m d).hom ≫ c ⊴ₗ (ModuleEnd.natTrans η).app m ⊵ᵣ d =
            (ModuleEnd.natTrans η).app (c ⊙ₗ (m ⊙ᵣ d)) ≫ (pairIso G.toFunctor c m d).hom :=
        fun c m d => η.2 ((c, mop d) : C × Dᴹᵒᵖ) m
      constructor
      · intro c m
        change (F.toFunctor.map (c ⊴ₗ (ρᵣ m).inv) ≫ (pairIso F.toFunctor c m (𝟙_ D)).hom ≫
              c ⊴ₗ (ρᵣ (F.toFunctor.obj m)).hom) ≫ c ⊴ₗ (ModuleEnd.natTrans η).app m =
          (ModuleEnd.natTrans η).app (c ⊙ₗ m) ≫ G.toFunctor.map (c ⊴ₗ (ρᵣ m).inv) ≫
            (pairIso G.toFunctor c m (𝟙_ D)).hom ≫ c ⊴ₗ (ρᵣ (G.toFunctor.obj m)).hom
        simp only [Category.assoc]
        rw [← MonoidalLeftAction.actionHomRight_comp,
          MonoidalRightAction.actionUnitIso_hom_naturality,
          MonoidalLeftAction.actionHomRight_comp, reassoc_of% (h c m (𝟙_ D)),
          ← (ModuleEnd.natTrans η).naturality_assoc]
      · intro m d
        change (F.toFunctor.map (λₗ (m ⊙ᵣ d)).inv ≫ (pairIso F.toFunctor (𝟙_ C) m d).hom ≫
              (λₗ (F.toFunctor.obj m ⊙ᵣ d)).hom) ≫ (ModuleEnd.natTrans η).app m ⊵ᵣ d =
          (ModuleEnd.natTrans η).app (m ⊙ᵣ d) ≫ G.toFunctor.map (λₗ (m ⊙ᵣ d)).inv ≫
            (pairIso G.toFunctor (𝟙_ C) m d).hom ≫ (λₗ (G.toFunctor.obj m ⊙ᵣ d)).hom
        simp only [Category.assoc]
        rw [MonoidalLeftAction.actionUnitIso_hom_naturality, reassoc_of% (h (𝟙_ C) m d),
          ← (ModuleEnd.natTrans η).naturality_assoc]⟩

/-- `ofModuleEnd` keeps the natural transformation underlying a morphism. -/
@[simp]
theorem ofModuleEnd_map_val {F G : ModuleEnd k (C × Dᴹᵒᵖ) M} (η : F ⟶ G) :
    ((ofModuleEnd k C D M).map η).1 = ModuleEnd.natTrans η :=
  rfl

instance : (ofModuleEnd k C D M).Faithful where
  map_injective {F G} _ _ h := ModuleEnd.natTrans_injective F G (congrArg Subtype.val h :)

instance : (ofModuleEnd k C D M).Full where
  map_surjective {F G} ν := by
    let N : F.toFunctor ⟶ G.toFunctor := ν.1
    refine ⟨⟨N, fun x m => ?_⟩, rfl⟩
    change (pairIso F.toFunctor x.1 m x.2.unmop).hom ≫ x.1 ⊴ₗ N.app m ⊵ᵣ x.2.unmop =
      N.app (x.1 ⊙ₗ (m ⊙ᵣ x.2.unmop)) ≫ (pairIso G.toFunctor x.1 m x.2.unmop).hom
    have hₗ : (leftLineator (D := D) F.toFunctor x.1 (m ⊙ᵣ x.2.unmop)).hom ≫
          x.1 ⊴ₗ N.app (m ⊙ᵣ x.2.unmop) =
        N.app (x.1 ⊙ₗ (m ⊙ᵣ x.2.unmop)) ≫
          (leftLineator (D := D) G.toFunctor x.1 (m ⊙ᵣ x.2.unmop)).hom :=
      ν.2.1 x.1 (m ⊙ᵣ x.2.unmop)
    have hᵣ : (rightLineator (C := C) F.toFunctor m x.2.unmop).hom ≫ N.app m ⊵ᵣ x.2.unmop =
        N.app (m ⊙ᵣ x.2.unmop) ≫ (rightLineator (C := C) G.toFunctor m x.2.unmop).hom :=
      ν.2.2 m x.2.unmop
    rw [pairIso_eq, pairIso_eq, Category.assoc, ← MonoidalLeftAction.actionHomRight_comp, hᵣ,
      MonoidalLeftAction.actionHomRight_comp, reassoc_of% hₗ]

instance : (ofModuleEnd k C D M).EssSurj where
  mem_essImage F :=
    ⟨toModuleEndObj F, ⟨
      { hom := ⟨𝟙 F.toFunctor, fun c m => by
            change (leftLineator (D := D) (toModuleEndObj F).toFunctor c m).hom ≫
                c ⊴ₗ 𝟙 (F.toFunctor.obj m) =
              𝟙 (F.toFunctor.obj (c ⊙ₗ m)) ≫ δₗ F.toFunctor c m
            rw [leftLineator_toModuleEndObj]
            change δₗ F.toFunctor c m ≫ c ⊴ₗ 𝟙 (F.toFunctor.obj m) =
              𝟙 (F.toFunctor.obj (c ⊙ₗ m)) ≫ δₗ F.toFunctor c m
            simp, fun m d => by
            change (rightLineator (C := C) (toModuleEndObj F).toFunctor m d).hom ≫
                𝟙 (F.toFunctor.obj m) ⊵ᵣ d =
              𝟙 (F.toFunctor.obj (m ⊙ᵣ d)) ≫ δᵣ F.toFunctor m d
            rw [rightLineator_toModuleEndObj]
            change δᵣ F.toFunctor m d ≫ 𝟙 (F.toFunctor.obj m) ⊵ᵣ d =
              𝟙 (F.toFunctor.obj (m ⊙ᵣ d)) ≫ δᵣ F.toFunctor m d
            simp⟩
        inv := ⟨𝟙 F.toFunctor, fun c m => by
            change δₗ F.toFunctor c m ≫ c ⊴ₗ 𝟙 (F.toFunctor.obj m) =
              𝟙 (F.toFunctor.obj (c ⊙ₗ m)) ≫
                (leftLineator (D := D) (toModuleEndObj F).toFunctor c m).hom
            rw [leftLineator_toModuleEndObj]
            change δₗ F.toFunctor c m ≫ c ⊴ₗ 𝟙 (F.toFunctor.obj m) =
              𝟙 (F.toFunctor.obj (c ⊙ₗ m)) ≫ δₗ F.toFunctor c m
            simp, fun m d => by
            change δᵣ F.toFunctor m d ≫ 𝟙 (F.toFunctor.obj m) ⊵ᵣ d =
              𝟙 (F.toFunctor.obj (m ⊙ᵣ d)) ≫
                (rightLineator (C := C) (toModuleEndObj F).toFunctor m d).hom
            rw [rightLineator_toModuleEndObj]
            change δᵣ F.toFunctor m d ≫ 𝟙 (F.toFunctor.obj m) ⊵ᵣ d =
              𝟙 (F.toFunctor.obj (m ⊙ᵣ d)) ≫ δᵣ F.toFunctor m d
            simp⟩
        hom_inv_id := BimoduleFunctor.hom_ext (Category.id_comp _)
        inv_hom_id := BimoduleFunctor.hom_ext (Category.id_comp _) }⟩⟩

/-- **Bimodule endofunctors are the module endofunctors over `C × Dᴹᵒᵖ`.** -/
theorem isEquivalence_ofModuleEnd : (ofModuleEnd k C D M).IsEquivalence := { }

/-- The lineator for `C` of a composite is the composite of the lineators. -/
theorem leftLineator_tensorObj (F G : ModuleEnd k (C × Dᴹᵒᵖ) M) (c : C) (m : M) :
    (leftLineator (D := D) (F ⊗ G).toFunctor c m).hom =
      F.toFunctor.map (leftLineator (D := D) G.toFunctor c m).hom ≫
        (leftLineator (D := D) F.toFunctor c (G.toFunctor.obj m)).hom := by
  change F.toFunctor.map (G.toFunctor.map (c ⊴ₗ (ρᵣ m).inv)) ≫
      (F.toFunctor.map (pairIso G.toFunctor c m (𝟙_ D)).hom ≫
        (pairIso F.toFunctor c (G.toFunctor.obj m) (𝟙_ D)).hom) ≫
        c ⊴ₗ (ρᵣ (F.toFunctor.obj (G.toFunctor.obj m))).hom = _
  rw [Category.assoc, pairIso_unit_right, leftLineator_hom (D := D) G.toFunctor]
  simp only [Functor.map_comp, Category.assoc]

/-- The lineator for `D` of a composite is the composite of the lineators. -/
theorem rightLineator_tensorObj (F G : ModuleEnd k (C × Dᴹᵒᵖ) M) (m : M) (d : D) :
    (rightLineator (C := C) (F ⊗ G).toFunctor m d).hom =
      F.toFunctor.map (rightLineator (C := C) G.toFunctor m d).hom ≫
        (rightLineator (C := C) F.toFunctor (G.toFunctor.obj m) d).hom := by
  change F.toFunctor.map (G.toFunctor.map (λₗ (m ⊙ᵣ d)).inv) ≫
      (F.toFunctor.map (pairIso G.toFunctor (𝟙_ C) m d).hom ≫
        (pairIso F.toFunctor (𝟙_ C) (G.toFunctor.obj m) d).hom) ≫
        (λₗ (F.toFunctor.obj (G.toFunctor.obj m) ⊙ᵣ d)).hom = _
  rw [Category.assoc, pairIso_unit_left, rightLineator_hom (C := C) G.toFunctor]
  simp only [Functor.map_comp, Category.assoc]

/-- The lineator for `C` of the identity is the identity. -/
theorem leftLineator_tensorUnit (c : C) (m : M) :
    (leftLineator (D := D) (𝟙_ (ModuleEnd k (C × Dᴹᵒᵖ) M)).toFunctor c m).hom = 𝟙 _ := by
  change c ⊴ₗ (ρᵣ m).inv ≫ 𝟙 _ ≫ c ⊴ₗ (ρᵣ m).hom = _
  rw [Category.id_comp, ← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
    MonoidalLeftAction.actionHomRight_id]
  rfl

/-- The lineator for `D` of the identity is the identity. -/
theorem rightLineator_tensorUnit (m : M) (d : D) :
    (rightLineator (C := C) (𝟙_ (ModuleEnd k (C × Dᴹᵒᵖ) M)).toFunctor m d).hom = 𝟙 _ := by
  change (λₗ (m ⊙ᵣ d)).inv ≫ 𝟙 _ ≫ (λₗ (m ⊙ᵣ d)).hom = _
  rw [Category.id_comp, Iso.inv_hom_id]
  rfl

end TensorCat.BimoduleCategory
