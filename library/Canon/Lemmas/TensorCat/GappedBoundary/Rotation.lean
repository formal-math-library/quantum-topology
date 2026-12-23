/-
Rotating morphisms of a module category past an object that acts.
-/
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.Lemmas.TensorCat.GappedBoundary.Corner
import Canon.TensorCat.ModuleTrace

/-!
# Rotations of morphisms at the edges of a lattice

A morphism `s ⊙ m ⟶ m'` turns into one `m ⟶ sᘁ ⊙ m'` by the cup of the loop `s`, and a morphism
`m' ⟶ s ⊙ m` into one `sᘁ ⊙ m' ⟶ m` by its cap; the product of the two is a partial trace. The
same holds on the right of an edge of the bulk. At the corner of a vertex the rotated morphisms of
its edges carry the loop `sᘁ` where the morphisms carry the loop `s`.
-/

universe w v u v' u'

open CategoryTheory MonoidalCategory MonoidalLeftAction StringNet

noncomputable section

namespace TensorCat.GappedBoundary

section Cups

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u'} [Category.{v'} M]
  [MonoidalLeftAction C M] {Y X : C}

/-- A cup beside an object of a module category. -/
def actCup (c : 𝟙_ C ⟶ Y ⊗ X) (m : M) : m ⟶ Y ⊙ₗ X ⊙ₗ m :=
  (λₗ m).inv ≫ c ⊵ₗ m ≫ (αₗ Y X m).hom

/-- A cap beside an object of a module category. -/
def actCap (e : Y ⊗ X ⟶ 𝟙_ C) (m : M) : Y ⊙ₗ X ⊙ₗ m ⟶ m :=
  (αₗ Y X m).inv ≫ e ⊵ₗ m ≫ (λₗ m).hom

/-- Morphisms pass a cup. -/
@[reassoc]
theorem comp_actCup (c : 𝟙_ C ⟶ Y ⊗ X) {m m' : M} (f : m ⟶ m') :
    f ≫ actCup c m' = actCup c m ≫ Y ⊴ₗ X ⊴ₗ f := by
  simp only [actCup, Category.assoc]
  rw [← actionUnitIso_inv_naturality_assoc, action_exchange_assoc, tensor_actionHomRight]
  simp

/-- Morphisms pass a cap. -/
@[reassoc]
theorem comp_actCap (e : Y ⊗ X ⟶ 𝟙_ C) {m m' : M} (f : m ⟶ m') :
    Y ⊴ₗ X ⊴ₗ f ≫ actCap e m' = actCap e m ≫ f := by
  simp only [actCap, Category.assoc]
  rw [actionUnitIso_hom_naturality, ← action_exchange_assoc, tensor_actionHomRight]
  simp

/-- A cup beside an object that is acted on. -/
theorem actCup_action (c : 𝟙_ C ⟶ Y ⊗ X) (x : C) (n : M) :
    actCup c (x ⊙ₗ n) = ((λ_ x).inv ≫ c ▷ x ≫ (α_ Y X x).hom) ⊵ₗ n ≫
      (αₗ Y (X ⊗ x) n).hom ≫ Y ⊴ₗ (αₗ X x n).hom := by
  have hl : (λ_ x).inv ⊵ₗ n = (λₗ (x ⊙ₗ n)).inv ≫ (αₗ (𝟙_ C) x n).inv := by
    rw [← cancel_epi ((λ_ x).hom ⊵ₗ n), hom_inv_actionHomLeft, leftUnitor_actionHom]
    simp
  simp only [actCup, comp_actionHomLeft, whiskerRight_actionHomLeft, hl, Category.assoc,
    associator_actionHom, Iso.inv_hom_id_assoc]

/-- A cap beside an object that is acted on. -/
theorem actCap_action (e : Y ⊗ X ⟶ 𝟙_ C) (x : C) (n : M) :
    actCap e (x ⊙ₗ n) = Y ⊴ₗ (αₗ X x n).inv ≫ (αₗ Y (X ⊗ x) n).inv ≫
      ((α_ Y X x).inv ≫ e ▷ x ≫ (λ_ x).hom) ⊵ₗ n := by
  simp only [actCap, comp_actionHomLeft, whiskerRight_actionHomLeft, leftUnitor_actionHom,
    associator_inv_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc]
  simp

/-- An object acting on a cup. -/
theorem actionHomRight_actCup (c : 𝟙_ C ⟶ Y ⊗ X) (x : C) (n : M) :
    x ⊴ₗ actCup c n ≫ (αₗ x Y (X ⊙ₗ n)).inv =
      ((ρ_ x).inv ≫ x ◁ c ≫ (α_ x Y X).inv) ⊵ₗ n ≫ (αₗ (x ⊗ Y) X n).hom := by
  have hr : (ρ_ x).inv ⊵ₗ n = x ⊴ₗ (λₗ n).inv ≫ (αₗ x (𝟙_ C) n).inv := by
    rw [← cancel_epi ((ρ_ x).hom ⊵ₗ n), hom_inv_actionHomLeft, rightUnitor_actionHom]
    simp
  simp only [actCup, comp_actionHomLeft, whiskerLeft_actionHomLeft, hr, actionHomRight_comp,
    associator_inv_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- An object acting on a cap. -/
theorem actionHomRight_actCap (e : Y ⊗ X ⟶ 𝟙_ C) (x : C) (n : M) :
    (αₗ x Y (X ⊙ₗ n)).hom ≫ x ⊴ₗ actCap e n =
      (αₗ (x ⊗ Y) X n).inv ≫ ((α_ x Y X).hom ≫ x ◁ e ≫ (ρ_ x).hom) ⊵ₗ n := by
  simp only [actCap, comp_actionHomLeft, whiskerLeft_actionHomLeft, rightUnitor_actionHom,
    actionHomRight_comp, associator_hom_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc]

end Cups

section Rotation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {M : Type u'} [Category.{v'} M] [MonoidalLeftAction C M] {s : C}

/-- A morphism out of an object that `s` acts on, rotated past `s`. -/
def rotIn {m m' : M} (g : s ⊙ₗ m ⟶ m') : m ⟶ (sᘁ : C) ⊙ₗ m' :=
  actCup (pivotalCoevaluation s) m ≫ (sᘁ : C) ⊴ₗ g

/-- A morphism into an object that `s` acts on, rotated past `s`. -/
def rotOut {m m' : M} (h : m' ⟶ s ⊙ₗ m) : (sᘁ : C) ⊙ₗ m' ⟶ m :=
  (sᘁ : C) ⊴ₗ h ≫ actCap (ε_ s (sᘁ : C)) m

/-- The product of two rotated morphisms is a partial trace. -/
theorem rotIn_comp_rotOut {m m' : M} (g : s ⊙ₗ m ⟶ m') (h : m' ⟶ s ⊙ₗ m) :
    rotIn g ≫ rotOut h = actionPartialTrace (g ≫ h) := by
  simp only [rotIn, rotOut, actionPartialTrace, actCup, actCap, pivotalCoevaluation,
    actionHomRight_comp, Category.assoc]

/-- Every morphism into an object that `sᘁ` acts on is a rotated one. -/
theorem exists_rotIn_eq {m m' : M} (f : m ⟶ (sᘁ : C) ⊙ₗ m') :
    ∃ g : s ⊙ₗ m ⟶ m', rotIn g = f := by
  refine ⟨s ⊴ₗ f ≫ actCap (pivotalEvaluation s) m', ?_⟩
  have h := @coevaluation_actionHomRight_evaluation C _ _ M _ _ (sᘁ : C) s
    (PivotalCategoryB.leftDualPairing s) m'
  rw [rotIn, actionHomRight_comp, ← comp_actCup_assoc]
  exact (congrArg (f ≫ ·) h).trans (Category.comp_id f)

/-- A morphism out of `s ⊗ y`, rotated past `s`. -/
def rotInLeft {y y' : C} (g : s ⊗ y ⟶ y') : y ⟶ (sᘁ : C) ⊗ y' :=
  ((λ_ y).inv ≫ pivotalCoevaluation s ▷ y ≫ (α_ (sᘁ : C) s y).hom) ≫ (sᘁ : C) ◁ g

/-- A morphism into `s ⊗ y`, rotated past `s`. -/
def rotOutLeft {y y' : C} (h : y' ⟶ s ⊗ y) : (sᘁ : C) ⊗ y' ⟶ y :=
  (sᘁ : C) ◁ h ≫ (α_ (sᘁ : C) s y).inv ≫ ε_ s (sᘁ : C) ▷ y ≫ (λ_ y).hom

omit [PivotalCategoryB C] in
/-- The rotated morphisms at the left of a bulk edge that leaves a vertex. -/
theorem rotOut_actionHom {x x' : C} {n n' : M} (h : x' ⟶ s ⊗ x) (e : n' ⟶ n) :
    rotOut ((h ⊙ₗₘ e) ≫ (αₗ s x n).hom) =
      (αₗ (sᘁ : C) x' n').inv ≫ (rotOutLeft h ⊙ₗₘ e) := by
  rw [rotOut, actCap_action, rotOutLeft]
  simp only [actionHomRight_comp, Category.assoc, actionHomRight_hom_inv_assoc]
  rw [← id_actionHom (C := C) (sᘁ : C), actionAssocIso_inv_naturality_assoc, id_tensorHom,
    ← actionHom_id, ← actionHom_comp, Category.comp_id]

/-- The rotated morphisms at the left of a bulk edge that comes into a vertex. -/
theorem rotIn_actionHom {x x' : C} {m m' : M} (g : s ⊗ x ⟶ x') (e : m ⟶ m') :
    rotIn ((αₗ s x m).inv ≫ (g ⊙ₗₘ e)) = (rotInLeft g ⊙ₗₘ e) ≫ (αₗ (sᘁ : C) x' m').hom := by
  rw [rotIn, actCup_action, rotInLeft]
  simp only [actionHomRight_comp, Category.assoc, actionHomRight_hom_inv_assoc]
  rw [← id_actionHom (C := C) (sᘁ : C) (g ⊙ₗₘ e), ← actionAssocIso_hom_naturality, id_tensorHom,
    ← Category.assoc, ← actionHom_id, ← actionHom_comp, Category.id_comp]
  simp only [Category.assoc]

/-- A morphism out of `y ⊗ sᘁ`, rotated past `sᘁ`. -/
def rotInRight {y y' : C} (g : y ⊗ (sᘁ : C) ⟶ y') : y ⟶ y' ⊗ ((sᘁ : C)ᘁ : C) :=
  (ρ_ y).inv ≫ y ◁ η_ (sᘁ : C) ((sᘁ : C)ᘁ : C) ≫ (α_ y (sᘁ : C) ((sᘁ : C)ᘁ : C)).inv ≫
    g ▷ ((sᘁ : C)ᘁ : C)

/-- A morphism into `y ⊗ sᘁ`, rotated past `sᘁ`. -/
def rotOutRight {y y' : C} (h : y' ⟶ y ⊗ (sᘁ : C)) : y' ⊗ ((sᘁ : C)ᘁ : C) ⟶ y :=
  h ▷ ((sᘁ : C)ᘁ : C) ≫ (α_ y (sᘁ : C) ((sᘁ : C)ᘁ : C)).hom ≫
    y ◁ pivotalEvaluation (sᘁ : C) ≫ (ρ_ y).hom

omit [PivotalCategoryB C] in
/-- A morphism rotated on the right and back. -/
theorem rotInRight_whiskerRight {y y' : C} (g : y ⊗ (sᘁ : C) ⟶ y') :
    rotInRight g ▷ (sᘁ : C) ≫ (α_ y' ((sᘁ : C)ᘁ : C) (sᘁ : C)).hom ≫
      y' ◁ ε_ (sᘁ : C) ((sᘁ : C)ᘁ : C) ≫ (ρ_ y').hom = g := by
  rw [rotInRight]
  calc
    _ = 𝟙 _ ⊗≫ y ◁ η_ (sᘁ : C) ((sᘁ : C)ᘁ : C) ▷ (sᘁ : C) ⊗≫
          (g ▷ (((sᘁ : C)ᘁ : C) ⊗ (sᘁ : C)) ≫ y' ◁ ε_ (sᘁ : C) ((sᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ y ◁ (η_ (sᘁ : C) ((sᘁ : C)ᘁ : C) ▷ (sᘁ : C) ⊗≫
          (sᘁ : C) ◁ ε_ (sᘁ : C) ((sᘁ : C)ᘁ : C)) ⊗≫ g := by
      rw [← whisker_exchange]
      monoidal
    _ = g := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

/-- A morphism into a product rotated on the right and back. -/
theorem whiskerLeft_rotOutRight {y y' : C} (h : y' ⟶ y ⊗ (sᘁ : C)) :
    (ρ_ y').inv ≫ y' ◁ pivotalCoevaluation (sᘁ : C) ≫
      (α_ y' ((sᘁ : C)ᘁ : C) (sᘁ : C)).inv ≫ rotOutRight h ▷ (sᘁ : C) = h := by
  have hz : (sᘁ : C) ◁ pivotalCoevaluation (sᘁ : C) ⊗≫ pivotalEvaluation (sᘁ : C) ▷ (sᘁ : C) =
      ⊗𝟙.hom :=
    @ExactPairing.coevaluation_evaluation'' C _ _ _ _ (PivotalCategoryB.leftDualPairing (sᘁ : C))
  rw [rotOutRight]
  calc
    _ = 𝟙 _ ⊗≫ (y' ◁ pivotalCoevaluation (sᘁ : C) ≫ h ▷ (((sᘁ : C)ᘁ : C) ⊗ (sᘁ : C))) ⊗≫
          y ◁ pivotalEvaluation (sᘁ : C) ▷ (sᘁ : C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = h ⊗≫ y ◁ ((sᘁ : C) ◁ pivotalCoevaluation (sᘁ : C) ⊗≫
          pivotalEvaluation (sᘁ : C) ▷ (sᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = h := by
      rw [hz]
      monoidal

/-- The product of two morphisms rotated on the right is a partial trace. -/
theorem rotInRight_comp_rotOutRight {y y' z : C} (g : y ⊗ (sᘁ : C) ⟶ y')
    (h : y' ⟶ z ⊗ (sᘁ : C)) :
    rotInRight g ≫ rotOutRight h = @Pivotal.rightPartialTrace C _ _ (sᘁ : C) ((sᘁ : C)ᘁ : C) _
      (PivotalCategoryB.leftDualPairing (sᘁ : C)) y z (g ≫ h) := by
  simp only [rotInRight, rotOutRight, Pivotal.rightPartialTrace, comp_whiskerRight,
    Category.assoc]
  rfl

omit [PivotalCategoryB C] in
/-- Every morphism into `y' ⊗ sᘁᘁ` is one rotated on the right. -/
theorem exists_rotInRight_eq {y y' : C} (f : y ⟶ y' ⊗ ((sᘁ : C)ᘁ : C)) :
    ∃ g : y ⊗ (sᘁ : C) ⟶ y', rotInRight g = f := by
  refine ⟨f ▷ (sᘁ : C) ≫ (α_ y' ((sᘁ : C)ᘁ : C) (sᘁ : C)).hom ≫
    y' ◁ ε_ (sᘁ : C) ((sᘁ : C)ᘁ : C) ≫ (ρ_ y').hom, ?_⟩
  rw [rotInRight]
  calc
    _ = 𝟙 _ ⊗≫ (y ◁ η_ (sᘁ : C) ((sᘁ : C)ᘁ : C) ≫ f ▷ ((sᘁ : C) ⊗ ((sᘁ : C)ᘁ : C))) ⊗≫
          y' ◁ ε_ (sᘁ : C) ((sᘁ : C)ᘁ : C) ▷ ((sᘁ : C)ᘁ : C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = f ⊗≫ y' ◁ (((sᘁ : C)ᘁ : C) ◁ η_ (sᘁ : C) ((sᘁ : C)ᘁ : C) ⊗≫
          ε_ (sᘁ : C) ((sᘁ : C)ᘁ : C) ▷ ((sᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = f := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal

omit [PivotalCategoryB C] in
/-- A rotated composite. -/
theorem rotOut_comp {m m' m'' : M} (f : m'' ⟶ m') (h : m' ⟶ s ⊙ₗ m) :
    rotOut (f ≫ h) = (sᘁ : C) ⊴ₗ f ≫ rotOut h := by
  simp only [rotOut, actionHomRight_comp, Category.assoc]

omit [PivotalCategoryB C] in
/-- A morphism after a rotated one. -/
theorem rotOut_comp_action {m m' m'' : M} (h : m' ⟶ s ⊙ₗ m) (f : m ⟶ m'') :
    rotOut (h ≫ s ⊴ₗ f) = rotOut h ≫ f := by
  simp only [rotOut, actionHomRight_comp, Category.assoc, comp_actCap]

/-- **The corner on the right of a bulk edge that leaves a vertex.** -/
theorem actCup_comp_rotOut {x x' : C} {n n' : M} (h : x' ⟶ x ⊗ (sᘁ : C)) (g : n' ⟶ s ⊙ₗ n) :
    x' ⊴ₗ actCup (pivotalCoevaluation (sᘁ : C)) n' ≫
        (αₗ x' ((sᘁ : C)ᘁ : C) ((sᘁ : C) ⊙ₗ n')).inv ≫ (rotOutRight h ⊙ₗₘ rotOut g) =
      (h ⊙ₗₘ g) ≫ (αₗ x (sᘁ : C) (s ⊙ₗ n)).hom ≫ x ⊴ₗ actCap (ε_ s (sᘁ : C)) n := by
  have h1 : ((ρ_ x').inv ≫ x' ◁ pivotalCoevaluation (sᘁ : C) ≫
      (α_ x' ((sᘁ : C)ᘁ : C) (sᘁ : C)).inv) ⊵ₗ n' ≫ (αₗ (x' ⊗ ((sᘁ : C)ᘁ : C)) (sᘁ : C) n').hom ≫
        rotOutRight h ⊵ₗ ((sᘁ : C) ⊙ₗ n') = h ⊵ₗ n' ≫ (αₗ x (sᘁ : C) n').hom := by
    conv_rhs => rw [← whiskerLeft_rotOutRight h]
    simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  rw [← Category.assoc, actionHomRight_actCup, actionHom_def, Category.assoc, reassoc_of% h1,
    actionHom_def, Category.assoc, tensor_actionHomRight]
  simp only [rotOut, actionHomRight_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- **The corner on the right of a bulk edge that comes into a vertex.** -/
theorem rotIn_comp_actCap {x x' : C} {m m' : M} (g : x ⊗ (sᘁ : C) ⟶ x') (h : s ⊙ₗ m ⟶ m') :
    (rotInRight g ⊙ₗₘ rotIn h) ≫ (αₗ x' ((sᘁ : C)ᘁ : C) ((sᘁ : C) ⊙ₗ m')).hom ≫
        x' ⊴ₗ actCap (ε_ (sᘁ : C) ((sᘁ : C)ᘁ : C)) m' =
      x ⊴ₗ actCup (pivotalCoevaluation s) m ≫ (αₗ x (sᘁ : C) (s ⊙ₗ m)).inv ≫ (g ⊙ₗₘ h) := by
  have h1 : rotInRight g ⊵ₗ ((sᘁ : C) ⊙ₗ m') ≫ (αₗ (x' ⊗ ((sᘁ : C)ᘁ : C)) (sᘁ : C) m').inv ≫
      ((α_ x' ((sᘁ : C)ᘁ : C) (sᘁ : C)).hom ≫ x' ◁ ε_ (sᘁ : C) ((sᘁ : C)ᘁ : C) ≫
        (ρ_ x').hom) ⊵ₗ m' = (αₗ x (sᘁ : C) m').inv ≫ g ⊵ₗ m' := by
    conv_rhs => rw [← rotInRight_whiskerRight g]
    simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, Category.assoc,
      Iso.inv_hom_id_assoc]
  rw [actionHomRight_actCap, actionHom_def', Category.assoc, h1, actionHom_def',
    tensor_actionHomRight]
  simp only [rotIn, actionHomRight_comp, Category.assoc, Iso.inv_hom_id_assoc]

end Rotation

section Trace

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {M : Type u'} [Category.{v'} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] (Θ : ModuleTrace k C M) {s x x' : C} {m m' n n' : M}

/-- The trace of a morphism through an object that `s` acts on. -/
theorem tr_comp_actionHomRight {p : M} (f : m' ⟶ s ⊙ₗ p) (ζ : p ⟶ m) (g : s ⊙ₗ m ⟶ m') :
    Θ.tr m' (f ≫ s ⊴ₗ ζ ≫ g) = Θ.tr m (rotIn g ≫ rotOut f ≫ ζ) := by
  rw [← Category.assoc, Θ.tr_comm, Θ.tr_action, ← rotIn_comp_rotOut, rotOut_comp_action]

/-- **The left corner of a vertex that a bulk edge leaves.** -/
theorem tr_out_left (g : s ⊙ₗ m ⟶ m') (η : m' ⟶ x' ⊙ₗ n') (h : x' ⟶ s ⊗ x) (e : n' ⟶ n)
    (ζ : x ⊙ₗ n ⟶ m) :
    Θ.tr m' (η ≫ (h ⊙ₗₘ e) ≫ (αₗ s x n).hom ≫ s ⊴ₗ ζ ≫ g) =
      Θ.tr m (rotIn g ≫ (sᘁ : C) ⊴ₗ η ≫ (αₗ (sᘁ : C) x' n').inv ≫
        (rotOutLeft h ⊙ₗₘ e) ≫ ζ) := by
  have h1 := tr_comp_actionHomRight Θ (η ≫ (h ⊙ₗₘ e) ≫ (αₗ s x n).hom) ζ g
  simp only [Category.assoc] at h1
  rw [h1, rotOut_comp, rotOut_actionHom]
  simp only [Category.assoc]

/-- **The left corner of a vertex that a bulk edge comes into.** -/
theorem tr_in_left (g : s ⊗ x ⟶ x') (e : m ⟶ m') (η : x' ⊙ₗ m' ⟶ n') (h : n' ⟶ s ⊙ₗ n)
    (ζ : n ⟶ x ⊙ₗ m) :
    Θ.tr (x' ⊙ₗ m') (η ≫ h ≫ s ⊴ₗ ζ ≫ (αₗ s x m).inv ≫ (g ⊙ₗₘ e)) =
      Θ.tr (x ⊙ₗ m) ((rotInLeft g ⊙ₗₘ e) ≫ (αₗ (sᘁ : C) x' m').hom ≫ (sᘁ : C) ⊴ₗ η ≫
        rotOut h ≫ ζ) := by
  have h1 := tr_comp_actionHomRight Θ (η ≫ h) ζ ((αₗ s x m).inv ≫ (g ⊙ₗₘ e))
  simp only [Category.assoc] at h1
  rw [h1, rotOut_comp, rotIn_actionHom]
  simp only [Category.assoc]

end Trace

section Right

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {s : C}

/-- A composite rotated on the right. -/
theorem rotOutRight_comp {y y' y'' : C} (f : y'' ⟶ y') (h : y' ⟶ y ⊗ (sᘁ : C)) :
    rotOutRight (f ≫ h) = f ▷ ((sᘁ : C)ᘁ : C) ≫ rotOutRight h := by
  simp only [rotOutRight, comp_whiskerRight, Category.assoc]

/-- A morphism after one rotated on the right. -/
theorem rotOutRight_comp_whiskerRight {y y' y'' : C} (h : y' ⟶ y ⊗ (sᘁ : C)) (f : y ⟶ y'') :
    rotOutRight (h ≫ f ▷ (sᘁ : C)) = rotOutRight h ≫ f := by
  simp only [rotOutRight]
  calc
    _ = h ▷ ((sᘁ : C)ᘁ : C) ⊗≫ (f ▷ ((sᘁ : C) ⊗ ((sᘁ : C)ᘁ : C)) ≫
          y'' ◁ pivotalEvaluation (sᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The morphisms rotated on the right at a vertex that splits. -/
theorem rotOutRight_tensorHom {b b' c c' : C} (e : b' ⟶ b) (h : c' ⟶ c ⊗ (sᘁ : C)) :
    rotOutRight ((e ⊗ₘ h) ≫ (α_ b c (sᘁ : C)).inv) =
      (α_ b' c' ((sᘁ : C)ᘁ : C)).hom ≫ (e ⊗ₘ rotOutRight h) := by
  simp only [rotOutRight, tensorHom_def]
  monoidal

omit [PivotalCategoryB C] in
/-- The morphisms rotated on the right at a vertex that merges. -/
theorem rotInRight_tensorHom {b b' c c' : C} (e : b ⟶ b') (g : c ⊗ (sᘁ : C) ⟶ c') :
    rotInRight ((α_ b c (sᘁ : C)).hom ≫ (e ⊗ₘ g)) =
      (e ⊗ₘ rotInRight g) ≫ (α_ b' c' ((sᘁ : C)ᘁ : C)).inv := by
  simp only [rotInRight, tensorHom_def']
  monoidal

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] (Θ : ModuleTrace k C C)

/-- The trace is compatible with partial traces on the right. -/
def IsRightTrace : Prop :=
  ∀ (y z : C) (f : y ⊗ z ⟶ y ⊗ z), Θ.tr (y ⊗ z) f = Θ.tr y (@Pivotal.rightPartialTrace C _ _ z
    (zᘁ : C) _ (PivotalCategoryB.leftDualPairing z) y y f)

variable {Θ} (hΘ : IsRightTrace Θ) {a a' b b' c c' : C}

include hΘ

/-- The trace of a morphism through an object tensored with `sᘁ`. -/
theorem tr_comp_whiskerRight {p m m' : C} (f : m' ⟶ p ⊗ (sᘁ : C)) (ζ : p ⟶ m)
    (g : m ⊗ (sᘁ : C) ⟶ m') :
    Θ.tr m' (f ≫ ζ ▷ (sᘁ : C) ≫ g) = Θ.tr m (rotInRight g ≫ rotOutRight f ≫ ζ) := by
  rw [← Category.assoc, Θ.tr_comm, hΘ, ← rotInRight_comp_rotOutRight,
    rotOutRight_comp_whiskerRight]

/-- **The right corner of a vertex that splits.** -/
theorem tr_split_right (g : a ⊗ (sᘁ : C) ⟶ a') (η : a' ⟶ b' ⊗ c') (e : b' ⟶ b)
    (h : c' ⟶ c ⊗ (sᘁ : C)) (ζ : b ⊗ c ⟶ a) :
    Θ.tr a' (η ≫ (e ⊗ₘ h) ≫ (α_ b c (sᘁ : C)).inv ≫ ζ ▷ (sᘁ : C) ≫ g) =
      Θ.tr a (rotInRight g ≫ η ▷ ((sᘁ : C)ᘁ : C) ≫ (α_ b' c' ((sᘁ : C)ᘁ : C)).hom ≫
        (e ⊗ₘ rotOutRight h) ≫ ζ) := by
  have h1 := tr_comp_whiskerRight hΘ (η ≫ (e ⊗ₘ h) ≫ (α_ b c (sᘁ : C)).inv) ζ g
  simp only [Category.assoc] at h1
  rw [h1, rotOutRight_comp, rotOutRight_tensorHom]
  simp only [Category.assoc]

/-- **The right corner of a vertex that merges.** -/
theorem tr_merge_right (e : b ⟶ b') (g : c ⊗ (sᘁ : C) ⟶ c') (η : b' ⊗ c' ⟶ a')
    (h : a' ⟶ a ⊗ (sᘁ : C)) (ζ : a ⟶ b ⊗ c) :
    Θ.tr (b' ⊗ c') (η ≫ h ≫ ζ ▷ (sᘁ : C) ≫ (α_ b c (sᘁ : C)).hom ≫ (e ⊗ₘ g)) =
      Θ.tr (b ⊗ c) ((e ⊗ₘ rotInRight g) ≫ (α_ b' c' ((sᘁ : C)ᘁ : C)).inv ≫
        η ▷ ((sᘁ : C)ᘁ : C) ≫ rotOutRight h ≫ ζ) := by
  have h1 := tr_comp_whiskerRight hΘ (η ≫ h) ζ ((α_ b c (sᘁ : C)).hom ≫ (e ⊗ₘ g))
  simp only [Category.assoc] at h1
  rw [h1, rotOutRight_comp, rotInRight_tensorHom]
  simp only [Category.assoc]

end Right

section Both

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {M : Type u'} [Category.{v'} M] [MonoidalLeftAction C M] {s : C}

/-- A morphism out of `s ⊗ (y ⊗ sᘁ)`, rotated past `s` and `sᘁ`. -/
def rotInBoth {y y' : C} (g : s ⊗ (y ⊗ (sᘁ : C)) ⟶ y') :
    y ⟶ (sᘁ : C) ⊗ (y' ⊗ ((sᘁ : C)ᘁ : C)) :=
  rotInRight (rotInLeft g) ≫ (α_ (sᘁ : C) y' ((sᘁ : C)ᘁ : C)).hom

/-- A morphism into `s ⊗ (y ⊗ sᘁ)`, rotated past `s` and `sᘁ`. -/
def rotOutBoth {y y' : C} (h : y' ⟶ s ⊗ (y ⊗ (sᘁ : C))) :
    (sᘁ : C) ⊗ (y' ⊗ ((sᘁ : C)ᘁ : C)) ⟶ y :=
  (α_ (sᘁ : C) y' ((sᘁ : C)ᘁ : C)).inv ≫ rotOutRight (rotOutLeft h)

/-- Every morphism into `sᘁ ⊗ (y' ⊗ sᘁᘁ)` is one rotated on both sides. -/
theorem exists_rotInBoth_eq {y y' : C} (f : y ⟶ (sᘁ : C) ⊗ (y' ⊗ ((sᘁ : C)ᘁ : C))) :
    ∃ g : s ⊗ (y ⊗ (sᘁ : C)) ⟶ y', rotInBoth g = f := by
  obtain ⟨f', hf'⟩ := exists_rotInRight_eq (f ≫ (α_ (sᘁ : C) y' ((sᘁ : C)ᘁ : C)).inv)
  obtain ⟨g, rfl⟩ : ∃ g : s ⊗ (y ⊗ (sᘁ : C)) ⟶ y', rotInLeft g = f' :=
    exists_rotIn_eq (M := C) (s := s) (m := y ⊗ (sᘁ : C)) (m' := y') f'
  exact ⟨g, by rw [rotInBoth, hf', Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

/-- The trace of two morphisms rotated on both sides. -/
theorem tr_rotInBoth_comp_rotOutBoth {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    {Θ : ModuleTrace k C C} (hΘ : IsRightTrace Θ) {y y' : C} (g : s ⊗ (y ⊗ (sᘁ : C)) ⟶ y')
    (h : y' ⟶ s ⊗ (y ⊗ (sᘁ : C))) :
    Θ.tr y (rotInBoth g ≫ rotOutBoth h) = Θ.tr (s ⊗ (y ⊗ (sᘁ : C))) (g ≫ h) := by
  rw [rotInBoth, rotOutBoth, Category.assoc, Iso.hom_inv_id_assoc, rotInRight_comp_rotOutRight,
    ← hΘ]
  exact (congrArg (Θ.tr (y ⊗ (sᘁ : C))) (rotIn_comp_rotOut (M := C) (s := s)
    (m := y ⊗ (sᘁ : C)) g h)).trans (Θ.tr_action s (y ⊗ (sᘁ : C)) (g ≫ h)).symm

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The first factor of a composite acts first. -/
theorem comp_actionHom {x y z : C} {m n : M} (f : x ⟶ y) (g : y ⟶ z) (h : m ⟶ n) :
    (f ≫ g ⊙ₗₘ h) = f ⊵ₗ m ≫ (g ⊙ₗₘ h) := by
  rw [← actionHom_id, ← actionHom_comp, Category.id_comp]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The second factor of a composite acts last. -/
theorem actionHom_comp_left {x y z : C} {m n : M} (f : x ⟶ y) (g : y ⟶ z) (h : m ⟶ n) :
    (f ≫ g ⊙ₗₘ h) = (f ⊙ₗₘ h) ≫ g ⊵ₗ n := by
  rw [← actionHom_id, ← actionHom_comp, Category.comp_id]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- An object acting on a spin with a cup next to it. -/
theorem assoc_actCup {Y X : C} (c : 𝟙_ C ⟶ Y ⊗ X) (t x : C) (n : M) :
    t ⊴ₗ (x ⊴ₗ actCup c n ≫ (αₗ x Y (X ⊙ₗ n)).inv) ≫ (αₗ t (x ⊗ Y) (X ⊙ₗ n)).inv ≫
        (α_ t x Y).inv ⊵ₗ (X ⊙ₗ n) =
      (αₗ t x n).inv ≫ (t ⊗ x) ⊴ₗ actCup c n ≫ (αₗ (t ⊗ x) Y (X ⊙ₗ n)).inv := by
  rw [associator_inv_actionHomLeft]
  simp [-actionHomLeft_action]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- An object acting on a spin with a cap next to it. -/
theorem assoc_actCap {Y X : C} (e : Y ⊗ X ⟶ 𝟙_ C) (t x : C) (n : M) :
    (α_ t x Y).hom ⊵ₗ (X ⊙ₗ n) ≫ (αₗ t (x ⊗ Y) (X ⊙ₗ n)).hom ≫
        t ⊴ₗ ((αₗ x Y (X ⊙ₗ n)).hom ≫ x ⊴ₗ actCap e n) =
      ((αₗ (t ⊗ x) Y (X ⊙ₗ n)).hom ≫ (t ⊗ x) ⊴ₗ actCap e n) ≫ (αₗ t x n).hom := by
  rw [actionHomRight_comp, associator_actionHom_assoc]
  simp [-actionHomLeft_action]

end Both

end TensorCat.GappedBoundary
