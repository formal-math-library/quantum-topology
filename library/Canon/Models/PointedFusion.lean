import Canon.CategoryTheory.Monoidal.Fusion.ModularData
import Canon.CategoryTheory.Dagger.Monoidal
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace PointedFusion

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits

structure HMat where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]

attribute [scoped instance] HMat.fintype HMat.decEq

namespace HMat

scoped instance : Category HMat where
  Hom X Y := Matrix X.ι Y.ι ℂ
  id X := (1 : Matrix X.ι X.ι ℂ)
  comp {X Y Z} f g := (show Matrix X.ι Y.ι ℂ from f) * (show Matrix Y.ι Z.ι ℂ from g)
  id_comp := Matrix.one_mul
  comp_id := Matrix.mul_one
  assoc := Matrix.mul_assoc

@[ext]
theorem hom_ext {X Y : HMat} {f g : X ⟶ Y} (h : ∀ i j, f i j = g i j) : f = g :=
  Matrix.ext h

theorem comp_apply {X Y Z : HMat} (f : X ⟶ Y) (g : Y ⟶ Z) (i : X.ι) (k : Z.ι) :
    (f ≫ g) i k = ∑ j, f i j * g j k :=
  Matrix.mul_apply

theorem id_apply (X : HMat) (i j : X.ι) : (𝟙 X : X ⟶ X) i j = if i = j then 1 else 0 :=
  Matrix.one_apply

scoped instance (X Y : HMat) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (Matrix X.ι Y.ι ℂ))

scoped instance (X Y : HMat) : Module ℂ (X ⟶ Y) :=
  inferInstanceAs (Module ℂ (Matrix X.ι Y.ι ℂ))

@[simp] theorem add_apply {X Y : HMat} (f g : X ⟶ Y) (i j) : (f + g) i j = f i j + g i j := rfl
@[simp] theorem zero_apply {X Y : HMat} (i j) : (0 : X ⟶ Y) i j = 0 := rfl
@[simp] theorem smul_apply {X Y : HMat} (c : ℂ) (f : X ⟶ Y) (i j) : (c • f) i j = c * f i j :=
  rfl

scoped instance : Preadditive HMat where
  add_comp _ _ _ f f' g := by
    ext i k; simp only [comp_apply, add_apply, add_mul, Finset.sum_add_distrib]
  comp_add _ _ _ f g g' := by
    ext i k; simp only [comp_apply, add_apply, mul_add, Finset.sum_add_distrib]

scoped instance : Linear ℂ HMat where
  smul_comp _ _ _ c f g := by
    ext i k; simp only [comp_apply, smul_apply, mul_assoc, Finset.mul_sum]
  comp_smul _ _ _ f c g := by
    ext i k; simp only [comp_apply, smul_apply, mul_left_comm, Finset.mul_sum]

abbrev tensorObj (X Y : HMat) : HMat := ⟨X.ι × Y.ι⟩

abbrev unitObj : HMat := ⟨PUnit.{1}⟩

variable {X Y Z X' Y' Z' : HMat}

def kron (f : X ⟶ Y) (g : X' ⟶ Y') : tensorObj X X' ⟶ tensorObj Y Y' :=
  fun p q => f p.1 q.1 * g p.2 q.2

@[simp] theorem kron_apply (f : X ⟶ Y) (g : X' ⟶ Y') (p : X.ι × X'.ι) (q : Y.ι × Y'.ι) :
    kron f g p q = f p.1 q.1 * g p.2 q.2 := rfl

def perm (e : X.ι → Y.ι) : X ⟶ Y := fun a b => if e a = b then 1 else 0

theorem perm_comp_apply (e : X.ι → Y.ι) (f : Y ⟶ Z) (a : X.ι) (c : Z.ι) :
    (perm e ≫ f) a c = f (e a) c := by
  rw [comp_apply]
  simp [perm]

theorem comp_perm_apply (f : X ⟶ Y) (e : Y.ι → Z.ι) (e' : Z.ι → Y.ι)
    (h₁ : ∀ y, e' (e y) = y) (h₂ : ∀ z, e (e' z) = z) (a : X.ι) (c : Z.ι) :
    (f ≫ perm e) a c = f a (e' c) := by
  rw [comp_apply]
  have h : ∀ b, (e b = c) ↔ (b = e' c) := fun b =>
    ⟨fun h => h ▸ (h₁ b).symm, fun h => h ▸ h₂ c⟩
  simp only [perm, mul_ite, mul_one, mul_zero, h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem perm_comp (e : X.ι → Y.ι) (e' : Y.ι → Z.ι) :
    perm e ≫ perm e' = perm (e' ∘ e) := by
  ext a c
  rw [perm_comp_apply]
  rfl

theorem perm_id (X : HMat) : perm (id : X.ι → X.ι) = 𝟙 X := by
  ext a b
  rw [id_apply]
  rfl

theorem kron_comp_kron (f : X ⟶ Y) (g : X' ⟶ Y') (f' : Y ⟶ Z) (g' : Y' ⟶ Z') :
    kron f g ≫ kron f' g' = kron (f ≫ f') (g ≫ g') := by
  ext p q
  rw [comp_apply, kron_apply, comp_apply, comp_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [kron_apply]
  ring

theorem kron_id (X Y : HMat) : kron (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kron_apply, id_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem kron_perm (e : X.ι → Y.ι) (e' : X'.ι → Y'.ι) :
    kron (perm e) (perm e') = perm (Prod.map e e') := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kron_apply, perm, Prod.map, Prod.mk.injEq]
  split_ifs <;> simp_all

def permIso (e : X.ι → Y.ι) (e' : Y.ι → X.ι) (h₁ : ∀ x, e' (e x) = x)
    (h₂ : ∀ y, e (e' y) = y) : X ≅ Y where
  hom := perm e
  inv := perm e'
  hom_inv_id := by
    rw [perm_comp, ← perm_id]
    exact congrArg perm (funext h₁)
  inv_hom_id := by
    rw [perm_comp, ← perm_id]
    exact congrArg perm (funext h₂)

abbrev assocFun (X Y Z : HMat) : (X.ι × Y.ι) × Z.ι → X.ι × (Y.ι × Z.ι) :=
  fun p => (p.1.1, (p.1.2, p.2))

abbrev assocInvFun (X Y Z : HMat) : X.ι × (Y.ι × Z.ι) → (X.ι × Y.ι) × Z.ι :=
  fun p => ((p.1, p.2.1), p.2.2)

scoped instance : MonoidalCategoryStruct HMat where
  tensorObj := tensorObj
  whiskerLeft X _ _ g := kron (𝟙 X) g
  whiskerRight f Y := kron f (𝟙 Y)
  tensorHom f g := kron f g
  tensorUnit := unitObj
  associator X Y Z := permIso (assocFun X Y Z) (assocInvFun X Y Z) (fun _ => rfl) (fun _ => rfl)
  leftUnitor _ := permIso (fun p => p.2) (fun a => (PUnit.unit, a)) (fun _ => rfl) (fun _ => rfl)
  rightUnitor _ := permIso (fun p => p.1) (fun a => (a, PUnit.unit)) (fun _ => rfl)
    (fun _ => rfl)

theorem whiskerLeft_def (X : HMat) (g : Y ⟶ Z) : X ◁ g = kron (𝟙 X) g := rfl
theorem whiskerRight_def (f : Y ⟶ Z) (X : HMat) : f ▷ X = kron f (𝟙 X) := rfl
theorem tensorHom_def' (f : X ⟶ Y) (g : X' ⟶ Y') : f ⊗ₘ g = kron f g := rfl
theorem associator_hom (X Y Z : HMat) : (α_ X Y Z).hom = perm (assocFun X Y Z) := rfl
theorem leftUnitor_hom (X : HMat) :
    (λ_ X).hom = perm (fun p : PUnit.{1} × X.ι => p.2) := rfl
theorem rightUnitor_hom (X : HMat) :
    (ρ_ X).hom = perm (fun p : X.ι × PUnit.{1} => p.1) := rfl

scoped instance : MonoidalCategory HMat where
  tensorHom_def f g := by
    rw [tensorHom_def', whiskerRight_def, whiskerLeft_def, kron_comp_kron, Category.comp_id,
      Category.id_comp]
  id_tensorHom_id X Y := kron_id X Y
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := kron_comp_kron f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := kron_id X Y
  id_whiskerRight X Y := kron_id X Y
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    ext ⟨⟨a, b⟩, c⟩ ⟨x, y, z⟩
    rw [associator_hom, associator_hom, comp_perm_apply _ _ (assocInvFun Y₁ Y₂ Y₃)
      (fun _ => rfl) (fun _ => rfl), perm_comp_apply]
    exact mul_assoc (f₁ a x) (f₂ b y) (f₃ c z)
  leftUnitor_naturality {X Y} f := by
    ext ⟨⟨⟩, a⟩ b
    rw [leftUnitor_hom, leftUnitor_hom, comp_perm_apply _ _ (fun b => (PUnit.unit, b))
      (fun _ => rfl) (fun _ => rfl), perm_comp_apply]
    show (𝟙 (𝟙_ HMat) : _ ⟶ _) PUnit.unit PUnit.unit * f a b = f a b
    simp [id_apply]
  rightUnitor_naturality {X Y} f := by
    ext ⟨a, ⟨⟩⟩ b
    rw [rightUnitor_hom, rightUnitor_hom, comp_perm_apply _ _ (fun b => (b, PUnit.unit))
      (fun _ => rfl) (fun _ => rfl), perm_comp_apply]
    show f a b * (𝟙 (𝟙_ HMat) : _ ⟶ _) PUnit.unit PUnit.unit = f a b
    simp [id_apply]
  pentagon W X Y Z := by
    simp only [whiskerLeft_def, whiskerRight_def, associator_hom, ← perm_id, kron_perm,
      perm_comp]
    rfl
  triangle X Y := by
    simp only [whiskerLeft_def, whiskerRight_def, associator_hom, leftUnitor_hom,
      rightUnitor_hom, ← perm_id, kron_perm, perm_comp]
    rfl

scoped instance : MonoidalPreadditive HMat where
  whiskerLeft_zero := by intros; ext; simp [whiskerLeft_def]
  zero_whiskerRight := by intros; ext; simp [whiskerRight_def]
  whiskerLeft_add := by intros; ext; simp [whiskerLeft_def, mul_add]
  add_whiskerRight := by intros; ext; simp [whiskerRight_def, add_mul]

scoped instance : MonoidalLinear ℂ HMat where
  whiskerLeft_smul := by intros; ext; simp [whiskerLeft_def]; ring
  smul_whiskerRight := by intros; ext; simp [whiskerRight_def]; ring

end HMat

open scoped PointedFusion.HMat

namespace HMat

def lin {X Y : HMat} (f : X ⟶ Y) : (X.ι → ℂ) →ₗ[ℂ] (Y.ι → ℂ) :=
  Matrix.toLin' (Matrix.transpose (show Matrix X.ι Y.ι ℂ from f))

def toFG : HMat ⥤ FGModuleCat.{0} ℂ where
  obj X := FGModuleCat.of ℂ (X.ι → ℂ)
  map f := FGModuleCat.ofHom (lin f)
  map_id X := by
    ext1
    change lin (1 : Matrix X.ι X.ι ℂ) = LinearMap.id
    rw [lin, Matrix.transpose_one, Matrix.toLin'_one]
  map_comp {X Y Z} f g := by
    ext1
    change Matrix.toLin' (Matrix.transpose
      ((show Matrix X.ι Y.ι ℂ from f) * (show Matrix Y.ι Z.ι ℂ from g))) = lin g ∘ₗ lin f
    rw [lin, lin, Matrix.transpose_mul, Matrix.toLin'_mul]

def toFGFullyFaithful : toFG.FullyFaithful where
  preimage {X Y} φ := show Matrix X.ι Y.ι ℂ from
    Matrix.transpose (LinearMap.toMatrix' (φ.hom.hom : (X.ι → ℂ) →ₗ[ℂ] (Y.ι → ℂ)))
  map_preimage {X Y} φ := by
    ext1
    exact (congrArg Matrix.toLin' (Matrix.transpose_transpose _)).trans
      (Matrix.toLin'_toMatrix' _)
  preimage_map {X Y} f := by
    change Matrix.transpose (LinearMap.toMatrix' (lin f)) = f
    rw [lin, LinearMap.toMatrix'_toLin', Matrix.transpose_transpose]

scoped instance : toFG.Full := toFGFullyFaithful.full

scoped instance : toFG.Faithful := toFGFullyFaithful.faithful

scoped instance : toFG.EssSurj where
  mem_essImage V := ⟨⟨Fin (Module.finrank ℂ V)⟩,
    ⟨((Module.finBasis ℂ V).equivFun.toFGModuleCatIso).symm⟩⟩

scoped instance : toFG.IsEquivalence where

scoped instance : HasFiniteProducts HMat :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence toFG⟩

scoped instance : Abelian HMat := abelianOfEquivalence toFG

def cup (X : HMat) : 𝟙_ HMat ⟶ X ⊗ X := fun _ p => if p.1 = p.2 then 1 else 0

def cap (X : HMat) : X ⊗ X ⟶ 𝟙_ HMat := fun p _ => if p.1 = p.2 then 1 else 0

theorem associator_inv (X Y Z : HMat) : (α_ X Y Z).inv = perm (assocInvFun X Y Z) := rfl
theorem leftUnitor_inv (X : HMat) :
    (λ_ X).inv = perm (fun a : X.ι => (PUnit.unit, a)) := rfl
theorem rightUnitor_inv (X : HMat) :
    (ρ_ X).inv = perm (fun a : X.ι => (a, PUnit.unit)) := rfl

theorem sum_tensor {X Y : HMat} (f : (X ⊗ Y).ι → ℂ) : ∑ p, f p = ∑ a, ∑ b, f (a, b) :=
  Fintype.sum_prod_type f

theorem sum_tensorObj {X Y : HMat} (f : (tensorObj X Y).ι → ℂ) :
    ∑ p, f p = ∑ a, ∑ b, f (a, b) :=
  Fintype.sum_prod_type f

scoped instance exactPairing (X : HMat) : ExactPairing X X where
  coevaluation' := cup X
  evaluation' := cap X
  coevaluation_evaluation' := by
    ext ⟨a, ⟨⟩⟩ ⟨⟨⟩, b⟩
    rw [associator_inv, rightUnitor_hom, leftUnitor_inv, perm_comp_apply, comp_apply]
    simp only [perm_comp_apply]
    erw [Fintype.sum_prod_type]
    simp only [whiskerLeft_def, whiskerRight_def, kron_apply, id_apply,
      cup, cap, perm]
    simp [sum_tensor, mul_ite, Finset.sum_ite_eq, eq_comm]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (h₁ ▸ rfl) h₂
    · exact absurd (congrArg Prod.snd h₂) h₁
    · rfl
  evaluation_coevaluation' := by
    ext ⟨⟨⟩, a⟩ ⟨b, ⟨⟩⟩
    rw [associator_hom, leftUnitor_hom, rightUnitor_inv, perm_comp_apply, comp_apply]
    simp only [perm_comp_apply]
    erw [Fintype.sum_prod_type]
    simp only [whiskerLeft_def, whiskerRight_def, kron_apply, id_apply,
      cup, cap, perm]
    simp [sum_tensor, mul_ite, Finset.sum_ite_eq, eq_comm]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (h₁ ▸ rfl) h₂
    · exact absurd (congrArg Prod.fst h₂) h₁
    · rfl

scoped instance : RigidCategory HMat where
  rightDual X := ⟨X⟩
  leftDual X := ⟨X⟩

theorem unit_id_apply : (𝟙 (𝟙_ HMat) : 𝟙_ HMat ⟶ 𝟙_ HMat) PUnit.unit PUnit.unit = 1 := rfl

def ofMat {X Y : HMat} (m : X.ι → Y.ι → ℂ) : X ⟶ Y := m

theorem sum_unit (φ : (𝟙_ HMat).ι → ℂ) : ∑ x, φ x = φ PUnit.unit :=
  Finset.sum_eq_single PUnit.unit (fun _ _ h => absurd rfl h)
    (fun h => absurd (Finset.mem_univ _) h)

theorem zero_apply' {X Y : HMat} (a : X.ι) (b : Y.ι) : (0 : X ⟶ Y) a b = 0 := rfl

theorem hom_sum_apply {J : Type*} {X Y : HMat} (s : Finset J) (g : J → (X ⟶ Y)) (a : X.ι)
    (b : Y.ι) : (∑ j ∈ s, g j) a b = ∑ j ∈ s, g j a b :=
  Matrix.sum_apply a b s g

end HMat

open scoped PointedFusion.HMat

structure SignForm (A : Type) [AddCommGroup A] where
  b : A → A → ℤ
  add_left (x y z : A) : b (x + y) z = b x z * b y z
  add_right (x y z : A) : b x (y + z) = b x y * b x z
  sq (x y : A) : b x y * b x y = 1
  two (x : A) : x + x = 0

structure GMat {A : Type} [AddCommGroup A] (σ : SignForm A) where
  X : HMat
  deg : X.ι → A

namespace GMat

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {σ : SignForm A}

def graded (X Y : GMat σ) : Submodule ℂ (X.X ⟶ Y.X) where
  carrier := {f | ∀ a b, X.deg a ≠ Y.deg b → f a b = 0}
  add_mem' {f g} hf hg a b h := by
    rw [HMat.add_apply, hf a b h, hg a b h, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c f hf a b h := by
    rw [HMat.smul_apply, hf a b h, mul_zero]

scoped instance : Category (GMat σ) where
  Hom X Y := graded X Y
  id X := ⟨𝟙 X.X, fun a b h => by
    rw [HMat.id_apply, if_neg fun e => h (congrArg X.deg e)]⟩
  comp {X Y Z} f g := ⟨f.1 ≫ g.1, fun a c h => by
    rw [HMat.comp_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : X.deg a = Y.deg b
    · rw [g.2 b c fun e => h (hb.trans e), mul_zero]
    · rw [f.2 a b hb, zero_mul]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable {X Y Z : GMat σ}

omit [Fintype A] in
theorem hom_zero (f : X ⟶ Y) {a : X.X.ι} {b : Y.X.ι} (h : X.deg a ≠ Y.deg b) : f.1 a b = 0 :=
  f.2 a b h

omit [Fintype A] in
@[simp] theorem comp_val (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = f.1 ≫ g.1 := rfl
omit [Fintype A] in
@[simp] theorem id_val (X : GMat σ) : (𝟙 X : X ⟶ X).1 = 𝟙 X.X := rfl

scoped instance (X Y : GMat σ) : AddCommGroup (X ⟶ Y) := inferInstanceAs (AddCommGroup (graded X Y))

scoped instance (X Y : GMat σ) : Module ℂ (X ⟶ Y) := inferInstanceAs (Module ℂ (graded X Y))

omit [Fintype A] in
@[simp] theorem add_val (f g : X ⟶ Y) : (f + g).1 = f.1 + g.1 := rfl
omit [Fintype A] in
@[simp] theorem smul_val (c : ℂ) (f : X ⟶ Y) : (c • f).1 = c • f.1 := rfl

scoped instance : Preadditive (GMat σ) where
  add_comp _ _ _ f f' g := Subtype.ext (by
    rw [comp_val, add_val, add_val, comp_val, comp_val]
    exact Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ f g g' := Subtype.ext (by
    rw [comp_val, add_val, add_val, comp_val, comp_val]
    exact Preadditive.comp_add _ _ _ _ _ _)

scoped instance : Linear ℂ (GMat σ) where
  smul_comp _ _ _ c f g := Subtype.ext (by
    rw [comp_val, smul_val, smul_val, comp_val]
    exact Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ f c g := Subtype.ext (by
    rw [comp_val, smul_val, smul_val, comp_val]
    exact Linear.comp_smul _ _ _ _ _ _)

omit [Fintype A] in
theorem sum_val {J : Type*} (s : Finset J) (g : J → (X ⟶ Y)) :
    (∑ j ∈ s, g j).1 = ∑ j ∈ s, (g j).1 :=
  map_sum (graded X Y).subtype g s

abbrev tensorObj (X Y : GMat σ) : GMat σ := ⟨HMat.tensorObj X.X Y.X, fun p => X.deg p.1 + Y.deg p.2⟩

abbrev unitObj : GMat σ := ⟨HMat.unitObj, fun _ => 0⟩

omit [Fintype A] [DecidableEq A] in
theorem perm_mem (e : X.X.ι → Y.X.ι) (he : ∀ a, Y.deg (e a) = X.deg a) :
    HMat.perm e ∈ graded X Y := fun a b h => by
  simp only [HMat.perm]
  rw [if_neg]
  rintro rfl
  exact h (he a).symm

def permIso (e : X.X.ι → Y.X.ι) (e' : Y.X.ι → X.X.ι) (h₁ : ∀ x, e' (e x) = x)
    (h₂ : ∀ y, e (e' y) = y) (he : ∀ a, Y.deg (e a) = X.deg a) : X ≅ Y where
  hom := ⟨HMat.perm e, perm_mem e he⟩
  inv := ⟨HMat.perm e', perm_mem e' fun b => by
    have := he (e' b)
    rw [h₂] at this
    exact this.symm⟩
  hom_inv_id := Subtype.ext (HMat.permIso e e' h₁ h₂).hom_inv_id
  inv_hom_id := Subtype.ext (HMat.permIso e e' h₁ h₂).inv_hom_id

omit [Fintype A] in
theorem kron_mem {X Y X' Y' : GMat σ} (f : X ⟶ Y) (g : X' ⟶ Y') :
    HMat.kron f.1 g.1 ∈ graded (tensorObj X X') (tensorObj Y Y') := fun p q h => by
  rw [HMat.kron_apply]
  by_cases h₁ : X.deg p.1 = Y.deg q.1
  · rw [hom_zero g fun h₂ => h (by
      change X.deg p.1 + X'.deg p.2 = Y.deg q.1 + Y'.deg q.2
      rw [h₁, h₂]), mul_zero]
  · rw [hom_zero f h₁, zero_mul]

scoped instance : MonoidalCategoryStruct (GMat σ) where
  tensorObj := tensorObj
  whiskerLeft X _ _ g := ⟨HMat.kron (𝟙 X.X) g.1, kron_mem (𝟙 X) g⟩
  whiskerRight f Y := ⟨HMat.kron f.1 (𝟙 Y.X), kron_mem f (𝟙 Y)⟩
  tensorHom f g := ⟨HMat.kron f.1 g.1, kron_mem f g⟩
  tensorUnit := unitObj
  associator X Y Z := permIso (HMat.assocFun X.X Y.X Z.X) (HMat.assocInvFun X.X Y.X Z.X)
    (fun _ => rfl) (fun _ => rfl) (fun _ => (add_assoc _ _ _).symm)
  leftUnitor X := permIso (fun p : PUnit.{1} × X.X.ι => p.2) (fun a => (PUnit.unit, a))
    (fun _ => rfl) (fun _ => rfl) (fun _ => (zero_add _).symm)
  rightUnitor X := permIso (fun p : X.X.ι × PUnit.{1} => p.1) (fun a => (a, PUnit.unit))
    (fun _ => rfl) (fun _ => rfl) (fun _ => (add_zero _).symm)

scoped instance : MonoidalCategory (GMat σ) where
  tensorHom_def f g := Subtype.ext (MonoidalCategory.tensorHom_def f.1 g.1)
  id_tensorHom_id X Y := Subtype.ext (MonoidalCategory.id_tensorHom_id X.X Y.X)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    Subtype.ext (MonoidalCategory.tensorHom_comp_tensorHom f₁.1 f₂.1 g₁.1 g₂.1)
  whiskerLeft_id X Y := Subtype.ext (MonoidalCategory.whiskerLeft_id X.X Y.X)
  id_whiskerRight X Y := Subtype.ext (MonoidalCategory.id_whiskerRight X.X Y.X)
  associator_naturality f₁ f₂ f₃ :=
    Subtype.ext (MonoidalCategory.associator_naturality f₁.1 f₂.1 f₃.1)
  leftUnitor_naturality f := Subtype.ext (MonoidalCategory.leftUnitor_naturality f.1)
  rightUnitor_naturality f := Subtype.ext (MonoidalCategory.rightUnitor_naturality f.1)
  pentagon W X Y Z := Subtype.ext (MonoidalCategory.pentagon W.X X.X Y.X Z.X)
  triangle X Y := Subtype.ext (MonoidalCategory.triangle X.X Y.X)

scoped instance : MonoidalPreadditive (GMat σ) where
  whiskerLeft_zero {X Y Z} := Subtype.ext (MonoidalPreadditive.whiskerLeft_zero (X := X.X)
    (Y := Y.X) (Z := Z.X))
  zero_whiskerRight {X Y Z} := Subtype.ext (MonoidalPreadditive.zero_whiskerRight (X := X.X)
    (Y := Y.X) (Z := Z.X))
  whiskerLeft_add {X _ _} f g :=
    Subtype.ext (MonoidalPreadditive.whiskerLeft_add (X := X.X) f.1 g.1)
  add_whiskerRight {X _ _} f g :=
    Subtype.ext (MonoidalPreadditive.add_whiskerRight (X := X.X) f.1 g.1)

scoped instance : MonoidalLinear ℂ (GMat σ) where
  whiskerLeft_smul X _ _ c f := Subtype.ext (MonoidalLinear.whiskerLeft_smul X.X c f.1)
  smul_whiskerRight c _ _ f X := Subtype.ext (MonoidalLinear.smul_whiskerRight c f.1 X.X)

abbrev part (X : GMat σ) (g : A) : HMat := ⟨{a // X.deg a = g}⟩

omit [Fintype A] in
theorem sum_part (f : X ⟶ Y) (h : Y ⟶ Z) {g : A} (a : (part X g).ι) (c : Z.X.ι) :
    ∑ b, f.1 a.1 b * h.1 b c = ∑ b : (part Y g).ι, f.1 a.1 b.1 * h.1 b.1 c := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun b => Y.deg b = g)
    (fun b => f.1 a.1 b * h.1 b c), add_eq_left]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [hom_zero f fun e => b.2 (e.symm.trans a.2), zero_mul]

def toPieces (σ : SignForm A) : GMat σ ⥤ (Discrete A ⥤ HMat) where
  obj X := Discrete.functor (part X)
  map {X Y} f := Discrete.natTrans fun g =>
    (show Matrix (part X g.as).ι (part Y g.as).ι ℂ from fun a b => f.1 a.1 b.1)
  map_id X := by
    ext g a b
    change (𝟙 X.X : X.X ⟶ X.X) a.1 b.1 = (𝟙 (part X g.as) : _ ⟶ _) a b
    rw [HMat.id_apply, HMat.id_apply]
    simp only [Subtype.ext_iff]
  map_comp {X Y Z} f h := by
    ext g a c
    change (f.1 ≫ h.1) a.1 c.1 = ∑ b : (part Y g.as).ι, f.1 a.1 b.1 * h.1 b.1 c.1
    rw [HMat.comp_apply, sum_part]

def toPiecesFullyFaithful : (toPieces σ).FullyFaithful where
  preimage {X Y} η := ⟨fun a b => if h : Y.deg b = X.deg a then
      η.app ⟨X.deg a⟩ ⟨a, rfl⟩ ⟨b, h⟩ else 0, fun _ _ h => dif_neg (Ne.symm h)⟩
  map_preimage {X Y} η := by
    ext g a b
    obtain ⟨g⟩ := g
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    have key : ∀ (g' : A) (ha : X.deg a = g') (hb : Y.deg b = g'),
        η.app ⟨g'⟩ ⟨a, ha⟩ ⟨b, hb⟩ = η.app ⟨X.deg a⟩ ⟨a, rfl⟩ ⟨b, hb.trans ha.symm⟩ := by
      rintro g' rfl hb
      rfl
    exact (dif_pos (hb.trans ha.symm)).trans (key g ha hb).symm
  preimage_map {X Y} f := by
    refine Subtype.ext (HMat.hom_ext fun a b => ?_)
    change (if h : Y.deg b = X.deg a then f.1 a b else 0) = f.1 a b
    split_ifs with h
    · rfl
    · exact (hom_zero f (Ne.symm h)).symm

scoped instance : (toPieces σ).Full := toPiecesFullyFaithful.full

scoped instance : (toPieces σ).Faithful := toPiecesFullyFaithful.faithful

scoped instance : (toPieces σ).EssSurj where
  mem_essImage F := ⟨⟨⟨Σ g : A, (F.obj ⟨g⟩).ι⟩, Sigma.fst⟩, ⟨Discrete.natIso fun g =>
    HMat.permIso (X := part ⟨⟨Σ g : A, (F.obj ⟨g⟩).ι⟩, Sigma.fst⟩ g.as) (Y := F.obj g)
      (fun p => cast (congrArg (fun g' : A => (F.obj ⟨g'⟩).ι) p.2 :) p.1.2)
      (fun x => ⟨⟨g.as, x⟩, rfl⟩)
      (fun p => Subtype.ext (Sigma.ext p.2.symm (cast_heq _ _)))
      (fun _ => rfl)⟩⟩

scoped instance : (toPieces σ).IsEquivalence where

scoped instance : HasFiniteProducts (GMat σ) :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (toPieces σ)⟩

scoped instance : Abelian (GMat σ) := abelianOfEquivalence (toPieces σ)

def cup (X : GMat σ) : 𝟙_ (GMat σ) ⟶ X ⊗ X := ⟨HMat.cup X.X, fun _ p h => by
  change (if p.1 = p.2 then (1 : ℂ) else 0) = 0
  rw [if_neg]
  intro e
  apply h
  change (0 : A) = X.deg p.1 + X.deg p.2
  rw [e, σ.two]⟩

def cap (X : GMat σ) : X ⊗ X ⟶ 𝟙_ (GMat σ) := ⟨HMat.cap X.X, fun p _ h => by
  change (if p.1 = p.2 then (1 : ℂ) else 0) = 0
  rw [if_neg]
  intro e
  apply h
  change X.deg p.1 + X.deg p.2 = (0 : A)
  rw [e, σ.two]⟩

scoped instance exactPairing (X : GMat σ) : ExactPairing X X where
  coevaluation' := cup X
  evaluation' := cap X
  coevaluation_evaluation' := Subtype.ext (HMat.exactPairing X.X).coevaluation_evaluation'
  evaluation_coevaluation' := Subtype.ext (HMat.exactPairing X.X).evaluation_coevaluation'

scoped instance : RigidCategory (GMat σ) where
  rightDual X := ⟨X⟩
  leftDual X := ⟨X⟩

abbrev simpleObj (σ : SignForm A) (g : A) : GMat σ := ⟨HMat.unitObj, fun _ => g⟩

def basisVec (Y : GMat σ) (y : Y.X.ι) : simpleObj σ (Y.deg y) ⟶ Y :=
  ⟨fun _ z => if z = y then 1 else 0, fun _ _ h => if_neg fun e => h (congrArg Y.deg e).symm⟩

omit [Fintype A] in
theorem basisVec_comp_apply {Y W : GMat σ} (y : Y.X.ι) (f : Y ⟶ W) (u : PUnit.{1})
    (w : W.X.ι) : (basisVec Y y ≫ f).1 u w = f.1 y w := by
  rw [comp_val, HMat.comp_apply]
  simp [basisVec]

scoped instance mono_basisVec (Y : GMat σ) (y : Y.X.ι) : Mono (basisVec Y y) :=
  ⟨fun h k hhk => Subtype.ext (HMat.hom_ext fun a u => by
    cases u
    have := congrFun (congrFun (congrArg Subtype.val hhk) a) y
    rw [comp_val, comp_val, HMat.comp_apply, HMat.comp_apply] at this
    simpa [basisVec, HMat.sum_unit] using this)⟩

omit [Fintype A] in
theorem basisVec_ne_zero (Y : GMat σ) (y : Y.X.ι) : basisVec Y y ≠ 0 := fun h => by
  have h' := congrFun (congrFun (congrArg Subtype.val h) PUnit.unit) y
  change (if y = y then (1 : ℂ) else 0) = 0 at h'
  simp at h'

omit [Fintype A] in
theorem one_ne_zero_end (g : A) : 𝟙 (simpleObj σ g) ≠ 0 := fun h => by
  have : (1 : ℂ) = 0 := congrFun (congrFun (congrArg Subtype.val h) PUnit.unit) PUnit.unit
  exact one_ne_zero this

scoped instance simple_simpleObj (g : A) : Simple (simpleObj σ g) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      exact one_ne_zero_end g (by
        rw [← IsIso.inv_hom_id f]
        simp [h0])
    · intro hf
      have hrow : ∀ y, f.1 y PUnit.unit ≠ 0 := fun y hy => by
        have h0 : basisVec Y y ≫ f = 0 ≫ f := by
          rw [Limits.zero_comp]
          refine Subtype.ext (HMat.hom_ext fun u v => ?_)
          cases v
          rw [basisVec_comp_apply]
          exact hy
        exact basisVec_ne_zero Y y ((cancel_mono f).1 h0)
      have hdeg : ∀ y, Y.deg y = g := fun y => by
        by_contra h
        exact hrow y (hom_zero f h)
      obtain ⟨y⟩ : Nonempty Y.X.ι := by
        by_contra h
        rw [not_nonempty_iff] at h
        exact hf (Subtype.ext (HMat.hom_ext fun a => isEmptyElim a))
      have hY : ∀ y', y' = y := fun y' => by
        by_contra hne
        let t : simpleObj σ g ⟶ Y := ⟨fun _ z =>
          (if z = y then f.1 y' PUnit.unit else 0) - (if z = y' then f.1 y PUnit.unit else 0),
          fun _ z h => by
            have hz : z ≠ y ∧ z ≠ y' := ⟨fun e => h ((congrArg Y.deg e).trans (hdeg y)).symm,
              fun e => h ((congrArg Y.deg e).trans (hdeg y')).symm⟩
            simp only [if_neg hz.1, if_neg hz.2, sub_zero]⟩
        have ht : t ≫ f = 0 ≫ f := by
          rw [Limits.zero_comp]
          refine Subtype.ext (HMat.hom_ext fun a b => ?_)
          cases b
          change ∑ z, t.1 a z * f.1 z PUnit.unit = 0
          simp only [t, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, if_true]
          ring
        have h0 := congrFun (congrFun (congrArg Subtype.val ((cancel_mono f).1 ht))
          PUnit.unit) y'
        change (if y' = y then f.1 y' PUnit.unit else 0) -
          (if y' = y' then f.1 y PUnit.unit else 0) = 0 at h0
        rw [if_neg hne, if_pos rfl, zero_sub, neg_eq_zero] at h0
        exact hrow y h0
      refine ⟨⟨⟨fun _ z => if z = y then (f.1 y PUnit.unit)⁻¹ else 0, fun _ z h => by
        exact if_neg fun _ => h (hdeg z).symm⟩, ?_, ?_⟩⟩
      · refine Subtype.ext (HMat.hom_ext fun a b => ?_)
        rw [comp_val, HMat.comp_apply, hY a, hY b, id_val, HMat.id_apply]
        simp [hrow y]
      · refine Subtype.ext (HMat.hom_ext fun a b => ?_)
        rw [comp_val, HMat.comp_apply, id_val, HMat.id_apply]
        cases a; cases b
        simp [hrow y, Finset.sum_ite_eq']

scoped instance : Simple (𝟙_ (GMat σ)) := simple_simpleObj (σ := σ) 0

omit [Fintype A] in
theorem exists_iso_simpleObj (X : GMat σ) [Simple X] : ∃ g : A, Nonempty (X ≅ simpleObj σ g) := by
  obtain ⟨x⟩ : Nonempty X.X.ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact id_nonzero X (Subtype.ext (HMat.hom_ext fun a => isEmptyElim a))
  have : IsIso (basisVec X x) := (Simple.mono_isIso_iff_nonzero _).2 (basisVec_ne_zero X x)
  exact ⟨X.deg x, ⟨(asIso (basisVec X x)).symm⟩⟩

def bicone (X : GMat σ) :
    Bicone fun i : Fin (Fintype.card X.X.ι) => simpleObj σ (X.deg ((Fintype.equivFin _).symm i))
    where
  pt := X
  π i := ⟨fun a _ => if Fintype.equivFin X.X.ι a = i then 1 else 0, fun a _ h => if_neg
    fun e => h (by rw [← e, Equiv.symm_apply_apply])⟩
  ι i := ⟨fun _ a => if Fintype.equivFin X.X.ι a = i then 1 else 0, fun _ a h => if_neg
    fun e => h (by rw [← e, Equiv.symm_apply_apply])⟩
  ι_π i j := by
    split_ifs with h
    · subst h
      rw [eqToHom_refl]
      refine Subtype.ext (HMat.hom_ext fun u v => ?_)
      cases u; cases v
      change ∑ a, (if Fintype.equivFin X.X.ι a = i then (1 : ℂ) else 0) *
        (if Fintype.equivFin X.X.ι a = i then 1 else 0) = 1
      refine ((Fintype.equivFin X.X.ι).sum_comp
        (fun k => (if k = i then (1 : ℂ) else 0) * (if k = i then 1 else 0))).trans ?_
      simp
    · refine Subtype.ext (HMat.hom_ext fun u v => ?_)
      cases u; cases v
      change ∑ a, (if Fintype.equivFin X.X.ι a = i then (1 : ℂ) else 0) *
        (if Fintype.equivFin X.X.ι a = j then 1 else 0) = 0
      refine ((Fintype.equivFin X.X.ι).sum_comp
        (fun k => (if k = i then (1 : ℂ) else 0) * (if k = j then 1 else 0))).trans ?_
      simp [Ne.symm h]

omit [Fintype A] in
theorem isBilimit_bicone (X : GMat σ) : Nonempty (bicone X).IsBilimit :=
  ⟨isBilimitOfTotal _ (by
    refine Subtype.ext (HMat.hom_ext fun a b => ?_)
    rw [sum_val, HMat.hom_sum_apply]
    change ∑ j, ∑ _u : PUnit.{1}, (if Fintype.equivFin X.X.ι a = j then (1 : ℂ) else 0) *
      (if Fintype.equivFin X.X.ι b = j then 1 else 0) = if a = b then 1 else 0
    simp only [Fintype.univ_punit, Finset.sum_singleton, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd ((Fintype.equivFin X.X.ι).injective h₁).symm h₂
    · exact absurd (congrArg _ h₂.symm) h₁
    · rfl)⟩

attribute [local instance] Abelian.hasFiniteBiproducts in
scoped instance isFusionCategory : IsFusionCategory ℂ (GMat σ) where
  finiteDimensional_hom X Y := by
    have : FiniteDimensional ℂ (X.X ⟶ Y.X) :=
      inferInstanceAs (FiniteDimensional ℂ (Matrix X.X.ι Y.X.ι ℂ))
    exact inferInstanceAs (FiniteDimensional ℂ (graded X Y))
  exists_iso_biproduct_simple X := ⟨Fintype.card X.X.ι, _, fun _ => inferInstance,
    ⟨biproduct.uniqueUpToIso _ (isBilimit_bicone X).some⟩⟩
  exists_simple_representatives := ⟨Fintype.card A,
    fun i => simpleObj σ ((Fintype.equivFin A).symm i), fun X _ => by
      obtain ⟨g, ⟨e⟩⟩ := exists_iso_simpleObj X
      exact ⟨Fintype.equivFin A g, ⟨e.trans (eqToIso (by simp only [Equiv.symm_apply_apply]))⟩⟩⟩
  finrank_end_tensorUnit := by
    have htop : graded (𝟙_ (GMat σ)) (𝟙_ (GMat σ)) = ⊤ :=
      Submodule.eq_top_iff'.2 fun _ _ _ h => absurd rfl h
    change Module.finrank ℂ (graded (𝟙_ (GMat σ)) (𝟙_ (GMat σ))) = 1
    rw [htop, finrank_top]
    change Module.finrank ℂ (Matrix PUnit.{1} PUnit.{1} ℂ) = 1
    simp [Module.finrank_matrix]

scoped instance : IsAbsolutelySimple ℂ (𝟙_ (GMat σ)) where
  surjective_algebraMap f := ⟨f.1 PUnit.unit PUnit.unit, by
    refine Subtype.ext (HMat.hom_ext fun a b => ?_)
    rw [Algebra.algebraMap_eq_smul_one]
    cases a; cases b
    change f.1 PUnit.unit PUnit.unit * 1 = _
    rw [mul_one]⟩

omit [Fintype A] in
theorem scalar_eq (g : 𝟙_ (GMat σ) ⟶ 𝟙_ (GMat σ)) :
    IsAbsolutelySimple.scalar ℂ g = g.1 PUnit.unit PUnit.unit := by
  have h : algebraMap ℂ (End (𝟙_ (GMat σ))) (IsAbsolutelySimple.scalar ℂ g) = g :=
    Classical.choose_spec (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := 𝟙_ (GMat σ)) g)
  have := congrFun (congrFun (congrArg Subtype.val h) PUnit.unit) PUnit.unit
  rw [Algebra.algebraMap_eq_smul_one] at this
  change IsAbsolutelySimple.scalar ℂ g * 1 = _ at this
  rwa [mul_one] at this

end GMat

open scoped PointedFusion.GMat

namespace HMat

variable {X Y Z X' Y' : HMat}

def wperm (e : X.ι → Y.ι) (w : X.ι → ℂ) : X ⟶ Y := fun a b => if e a = b then w a else 0

theorem wperm_comp_apply (e : X.ι → Y.ι) (w : X.ι → ℂ) (f : Y ⟶ Z) (a : X.ι) (c : Z.ι) :
    (wperm e w ≫ f) a c = w a * f (e a) c := by
  rw [comp_apply]
  simp [wperm, ite_mul, Finset.sum_ite_eq]

theorem comp_wperm_apply (f : X ⟶ Y) (e : Y.ι → Z.ι) (e' : Z.ι → Y.ι) (w : Y.ι → ℂ)
    (h₁ : ∀ y, e' (e y) = y) (h₂ : ∀ z, e (e' z) = z) (a : X.ι) (c : Z.ι) :
    (f ≫ wperm e w) a c = f a (e' c) * w (e' c) := by
  rw [comp_apply]
  have h : ∀ b, (e b = c) ↔ (b = e' c) := fun b =>
    ⟨fun h => h ▸ (h₁ b).symm, fun h => h ▸ h₂ c⟩
  simp only [wperm, mul_ite, mul_zero, h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem wperm_comp (e : X.ι → Y.ι) (w : X.ι → ℂ) (e' : Y.ι → Z.ι) (w' : Y.ι → ℂ) :
    wperm e w ≫ wperm e' w' = wperm (e' ∘ e) (fun a => w a * w' (e a)) := by
  ext a c
  rw [wperm_comp_apply]
  simp only [wperm, Function.comp, mul_ite, mul_zero]

theorem wperm_comp_assoc (e : X.ι → Y.ι) (w : X.ι → ℂ) (e' : Y.ι → Z.ι) (w' : Y.ι → ℂ)
    {W : HMat} (h : Z ⟶ W) :
    wperm e w ≫ wperm e' w' ≫ h = wperm (e' ∘ e) (fun a => w a * w' (e a)) ≫ h := by
  rw [← Category.assoc, wperm_comp]

theorem comp_wperm_id_apply (f : X ⟶ Y) (w : Y.ι → ℂ) (a : X.ι) (c : Y.ι) :
    (f ≫ wperm id w) a c = f a c * w c :=
  comp_wperm_apply f id id w (fun _ => rfl) (fun _ => rfl) a c

theorem perm_eq_wperm (e : X.ι → Y.ι) : perm e = wperm e (fun _ => 1) := rfl

theorem id_eq_wperm (X : HMat) : 𝟙 X = wperm id (fun _ => 1) := (perm_id X).symm

theorem kron_wperm (e : X.ι → Y.ι) (w : X.ι → ℂ) (e' : X'.ι → Y'.ι) (w' : X'.ι → ℂ) :
    kron (wperm e w) (wperm e' w') =
      wperm (Prod.map e e') (fun p : X.ι × X'.ι => w p.1 * w' p.2) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kron_apply, wperm, Prod.map, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem wperm_congr {e e' : X.ι → Y.ι} {w w' : X.ι → ℂ} (he : ∀ a, e a = e' a)
    (hw : ∀ a, w a = w' a) : wperm e w = wperm e' w' := by
  rw [funext he, funext hw]

end HMat

open scoped PointedFusion.HMat

namespace GMat

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {σ : SignForm A}
variable {X Y Z : GMat σ}

omit [Fintype A] [DecidableEq A] in
theorem wperm_mem (e : X.X.ι → Y.X.ι) (he : ∀ a, Y.deg (e a) = X.deg a) (w : X.X.ι → ℂ) :
    HMat.wperm e w ∈ graded X Y := fun a b h => by
  simp only [HMat.wperm]
  rw [if_neg]
  rintro rfl
  exact h (he a).symm

def wp (e : X.X.ι → Y.X.ι) (he : ∀ a, Y.deg (e a) = X.deg a) (w : X.X.ι → ℂ) : X ⟶ Y :=
  ⟨HMat.wperm e w, wperm_mem e he w⟩

abbrev bc (σ : SignForm A) (x y : A) : ℂ := (σ.b x y : ℂ)

omit [Fintype A] [DecidableEq A] in
theorem bc_sq (x y : A) : bc σ x y * bc σ x y = 1 := by
  rw [bc, ← Int.cast_mul, σ.sq, Int.cast_one]

omit [Fintype A] [DecidableEq A] in
theorem bc_add_left (x y z : A) : bc σ (x + y) z = bc σ x z * bc σ y z := by
  rw [bc, σ.add_left, Int.cast_mul]

omit [Fintype A] [DecidableEq A] in
theorem bc_add_right (x y z : A) : bc σ x (y + z) = bc σ x y * bc σ x z := by
  rw [bc, σ.add_right, Int.cast_mul]

def braid (X Y : GMat σ) : X ⊗ Y ≅ Y ⊗ X where
  hom := wp (X := X ⊗ Y) (Y := Y ⊗ X) Prod.swap (fun _ => add_comm _ _)
    (fun p => bc σ (X.deg p.1) (Y.deg p.2))
  inv := wp (X := Y ⊗ X) (Y := X ⊗ Y) Prod.swap (fun _ => add_comm _ _)
    (fun p => bc σ (X.deg p.2) (Y.deg p.1))
  hom_inv_id := Subtype.ext (by
    change HMat.wperm _ _ ≫ HMat.wperm _ _ = HMat.wperm id (fun _ => 1)
    rw [HMat.wperm_comp]
    exact HMat.wperm_congr (fun _ => rfl) (fun _ => bc_sq _ _))
  inv_hom_id := Subtype.ext (by
    change HMat.wperm _ _ ≫ HMat.wperm _ _ = HMat.wperm id (fun _ => 1)
    rw [HMat.wperm_comp]
    exact HMat.wperm_congr (fun _ => rfl) (fun _ => bc_sq _ _))

omit [Fintype A] in
theorem braid_hom_val (X Y : GMat σ) : (braid X Y).hom.1 =
    HMat.wperm (X := HMat.tensorObj X.X Y.X) (Y := HMat.tensorObj Y.X X.X) Prod.swap
      (fun p => bc σ (X.deg p.1) (Y.deg p.2)) := rfl

omit [Fintype A] in
theorem tensor_deg (X Y : GMat σ) (p : X.X.ι × Y.X.ι) :
    (X ⊗ Y).deg p = X.deg p.1 + Y.deg p.2 := rfl

omit [Fintype A] in
theorem whiskerLeft_val (X : GMat σ) (g : Y ⟶ Z) : (X ◁ g).1 = HMat.kron (𝟙 X.X) g.1 := rfl
omit [Fintype A] in
theorem whiskerRight_val (f : Y ⟶ Z) (X : GMat σ) : (f ▷ X).1 = HMat.kron f.1 (𝟙 X.X) := rfl
omit [Fintype A] in
theorem associator_hom_val (X Y Z : GMat σ) :
    (α_ X Y Z).hom.1 = HMat.perm (HMat.assocFun X.X Y.X Z.X) := rfl
omit [Fintype A] in
theorem associator_inv_val (X Y Z : GMat σ) :
    (α_ X Y Z).inv.1 = HMat.perm (HMat.assocInvFun X.X Y.X Z.X) := rfl

scoped instance : BraidedCategory (GMat σ) where
  braiding := braid
  braiding_naturality_right X {Y Z} f := Subtype.ext (by
    ext ⟨a, b⟩ ⟨c, d⟩
    change (HMat.kron (𝟙 X.X) f.1 ≫ HMat.wperm (X := HMat.tensorObj X.X Z.X)
      (Y := HMat.tensorObj Z.X X.X) Prod.swap _) (a, b) (c, d) =
      (HMat.wperm (X := HMat.tensorObj X.X Y.X) (Y := HMat.tensorObj Y.X X.X) Prod.swap _ ≫
        HMat.kron f.1 (𝟙 X.X)) (a, b) (c, d)
    rw [HMat.comp_wperm_apply _ _ Prod.swap _ (fun _ => rfl) (fun _ => rfl),
      HMat.wperm_comp_apply]
    simp only [HMat.kron_apply, HMat.id_apply, Prod.swap]
    by_cases h : Y.deg b = Z.deg c
    · rw [h]
      by_cases had : a = d
      · subst had; ring
      · simp [had]
    · rw [hom_zero f h]; ring)
  braiding_naturality_left {X Y} f Z := Subtype.ext (by
    ext ⟨a, b⟩ ⟨c, d⟩
    change (HMat.kron f.1 (𝟙 Z.X) ≫ HMat.wperm (X := HMat.tensorObj Y.X Z.X)
      (Y := HMat.tensorObj Z.X Y.X) Prod.swap _) (a, b) (c, d) =
      (HMat.wperm (X := HMat.tensorObj X.X Z.X) (Y := HMat.tensorObj Z.X X.X) Prod.swap _ ≫
        HMat.kron (𝟙 Z.X) f.1) (a, b) (c, d)
    rw [HMat.comp_wperm_apply _ _ Prod.swap _ (fun _ => rfl) (fun _ => rfl),
      HMat.wperm_comp_apply]
    simp only [HMat.kron_apply, HMat.id_apply, Prod.swap]
    by_cases h : X.deg a = Y.deg d
    · rw [h]
      by_cases hbc : b = c
      · subst hbc; ring
      · simp [hbc]
    · rw [hom_zero f h]; ring)
  hexagon_forward X Y Z := Subtype.ext (by
    change HMat.perm _ ≫ HMat.wperm _ _ ≫ HMat.perm _ =
      HMat.kron (HMat.wperm _ _) (𝟙 Z.X) ≫ HMat.perm _ ≫ HMat.kron (𝟙 Y.X) (HMat.wperm _ _)
    simp only [HMat.perm_eq_wperm, HMat.id_eq_wperm, HMat.kron_wperm, HMat.wperm_comp]
    exact HMat.wperm_congr (fun _ => rfl) (fun p => by
      simp only [Prod.map, Prod.swap, id, tensor_deg, bc_add_right]
      ring))
  hexagon_reverse X Y Z := Subtype.ext (by
    change HMat.perm _ ≫ HMat.wperm _ _ ≫ HMat.perm _ =
      HMat.kron (𝟙 X.X) (HMat.wperm _ _) ≫ HMat.perm _ ≫ HMat.kron (HMat.wperm _ _) (𝟙 Y.X)
    simp only [HMat.perm_eq_wperm, HMat.id_eq_wperm, HMat.kron_wperm, HMat.wperm_comp]
    exact HMat.wperm_congr (fun _ => rfl) (fun p => by
      simp only [Prod.map, Prod.swap, id, tensor_deg, bc_add_left]
      ring))

omit [Fintype A] in
theorem braiding_hom_val (X Y : GMat σ) : (β_ X Y).hom.1 =
    HMat.wperm (X := HMat.tensorObj X.X Y.X) (Y := HMat.tensorObj Y.X X.X) Prod.swap
      (fun p => bc σ (X.deg p.1) (Y.deg p.2)) := rfl

def twistIso (X : GMat σ) : X ≅ X where
  hom := wp id (fun _ => rfl) (fun a => bc σ (X.deg a) (X.deg a))
  inv := wp id (fun _ => rfl) (fun a => bc σ (X.deg a) (X.deg a))
  hom_inv_id := Subtype.ext (by
    change HMat.wperm _ _ ≫ HMat.wperm _ _ = HMat.wperm id (fun _ => 1)
    rw [HMat.wperm_comp]
    exact HMat.wperm_congr (fun _ => rfl) (fun _ => bc_sq _ _))
  inv_hom_id := Subtype.ext (by
    change HMat.wperm _ _ ≫ HMat.wperm _ _ = HMat.wperm id (fun _ => 1)
    rw [HMat.wperm_comp]
    exact HMat.wperm_congr (fun _ => rfl) (fun _ => bc_sq _ _))

scoped instance : BalancedCategory (GMat σ) where
  twist := twistIso
  twist_naturality {X Y} f := Subtype.ext (by
    ext a b
    change (f.1 ≫ HMat.wperm id _) a b = (HMat.wperm id _ ≫ f.1) a b
    rw [HMat.comp_wperm_id_apply, HMat.wperm_comp_apply]
    by_cases h : X.deg a = Y.deg b
    · simp only [id, h]; ring
    · simp only [id]; rw [hom_zero f h]; ring)
  twist_tensor X Y := Subtype.ext (by
    change HMat.wperm _ _ = HMat.wperm _ _ ≫ HMat.wperm _ _ ≫ HMat.kron (HMat.wperm _ _)
      (HMat.wperm _ _)
    simp only [HMat.kron_wperm, HMat.wperm_comp]
    exact HMat.wperm_congr (fun _ => rfl) (fun p => by
      simp only [Prod.swap, tensor_deg, bc_add_left, bc_add_right]
      ring))

omit [Fintype A] in
theorem twist_hom_val (X : GMat σ) : (BalancedCategory.twist X).hom.1 =
    HMat.wperm id (fun a => bc σ (X.deg a) (X.deg a)) := rfl

theorem tensor_pair_eq {X Y : HMat} {a c : X.ι} {b d : Y.ι} :
    (((a, b) : (X ⊗ Y).ι) = (c, d)) = (a = c ∧ b = d) := Prod.mk.injEq _ _ _ _

theorem tensorObj_pair_eq {X Y : HMat} {a c : X.ι} {b d : Y.ι} :
    (((a, b) : (HMat.tensorObj X Y).ι) = (c, d)) = (a = c ∧ b = d) := Prod.mk.injEq _ _ _ _

theorem prod_pair_eq {α β : Type} {a c : α} {b d : β} :
    (((a, b) : α × β) = (c, d)) = (a = c ∧ b = d) := Prod.mk.injEq _ _ _ _

theorem cup_kron_apply {X Y : HMat} (f : X ⟶ Y) (d : Y.ι) (c : X.ι) :
    (HMat.cup X ≫ HMat.kron f (𝟙 X)) PUnit.unit (d, c) = f c d := by
  rw [HMat.comp_apply]
  erw [Fintype.sum_prod_type]
  simp [HMat.cup, HMat.id_apply, ite_mul, mul_ite, Finset.sum_ite_eq']

theorem cup_kron_apply' {X Y : HMat} (g : X ⟶ Y) (c : X.ι) (d : Y.ι) :
    (HMat.cup X ≫ HMat.kron (𝟙 X) g) PUnit.unit (c, d) = g c d := by
  rw [HMat.comp_apply]
  erw [Fintype.sum_prod_type]
  simp [HMat.cup, HMat.id_apply, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem mate_apply {X Y : HMat} (f : X ⟶ Y) (b : Y.ι) (a : X.ι) : (fᘁ) b a = f a b := by
  have h := congrFun (congrFun (coevaluation_comp_rightAdjointMate f) PUnit.unit) (b, a)
  exact (cup_kron_apply' (fᘁ) b a).symm.trans (h.trans (cup_kron_apply f b a))

omit [Fintype A] in
theorem mate_val (f : X ⟶ Y) : (fᘁ).1 = (f.1)ᘁ := rfl

scoped instance : RibbonCategory (GMat σ) where
  twist_rightDual X := Subtype.ext (by
    rw [mate_val]
    ext a b
    rw [mate_apply]
    change (BalancedCategory.twist X).hom.1 a b = (BalancedCategory.twist X).hom.1 b a
    rw [twist_hom_val]
    simp only [HMat.wperm, id]
    split_ifs with h₁ h₂ h₂
    · subst h₁; rfl
    · exact absurd h₁.symm h₂
    · exact absurd h₂.symm h₁
    · rfl)

theorem snake_key {X : HMat} (T : X ⊗ X ⟶ 𝟙_ HMat) (p : (X ⊗ (X ⊗ X)).ι) (a' : X.ι) :
    ((α_ X X X).inv ≫ T ▷ X ≫ (λ_ X).hom) p a' =
      T (p.1, p.2.1) PUnit.unit * (if p.2.2 = a' then 1 else 0) := by
  rw [HMat.associator_inv, HMat.perm_comp_apply, HMat.leftUnitor_hom,
    HMat.comp_perm_apply (e' := fun c => (PUnit.unit, c))]
  · rfl
  · intro; rfl
  · intro; rfl

theorem snake_apply {X : HMat} (T : X ⊗ X ⟶ 𝟙_ HMat) (a a' : X.ι) :
    (X ◁ HMat.cup X ≫ (α_ X X X).inv ≫ T ▷ X ≫ (λ_ X).hom) (a, PUnit.unit) a' =
      T (a, a') PUnit.unit := by
  rw [HMat.comp_apply, Finset.sum_congr rfl fun p _ => congrArg _ (snake_key T p a')]
  refine (Fintype.sum_eq_single (a, (a', a')) ?_).trans ?_
  · rintro ⟨x, y, z⟩ h
    simp only [HMat.whiskerLeft_def, HMat.kron_apply, HMat.id_apply, HMat.cup]
    split_ifs with h₁ h₂ h₃ <;> simp_all
  · simp [HMat.whiskerLeft_def, HMat.kron_apply, HMat.id_apply, HMat.cup]

omit [Fintype A] in
theorem rightUnitor_inv_val (X : GMat σ) :
    (ρ_ X).inv.1 = HMat.perm (fun a : X.X.ι => (a, PUnit.unit)) := rfl
omit [Fintype A] in
theorem leftUnitor_hom_val (X : GMat σ) :
    (λ_ X).hom.1 = HMat.perm (fun p : PUnit.{1} × X.X.ι => p.2) := rfl

omit [Fintype A] in
theorem canonicalPivotal_eq (X : GMat σ) : RibbonCategory.canonicalPivotal X = 𝟙 X := by
  change (BalancedCategory.twist X).hom ≫ (ρ_ X).inv ≫ X ◁ cup X ≫ (α_ X X X).inv ≫
    (β_ X X).hom ▷ X ≫ cap X ▷ X ≫ (λ_ X).hom = 𝟙 X
  rw [← comp_whiskerRight_assoc]
  refine Subtype.ext (HMat.hom_ext fun a a' => ?_)
  change (HMat.wperm id _ ≫ HMat.perm (fun a : X.X.ι => (a, PUnit.unit)) ≫
    X.X ◁ HMat.cup X.X ≫ (α_ X.X X.X X.X).inv ≫
    (HMat.wperm (X := X.X ⊗ X.X) (Y := X.X ⊗ X.X) Prod.swap
      (fun p => bc σ (X.deg p.1) (X.deg p.2)) ≫ HMat.cap X.X) ▷ X.X ≫ (λ_ X.X).hom) a a' = _
  rw [HMat.wperm_comp_apply, HMat.perm_comp_apply, snake_apply, HMat.wperm_comp_apply]
  simp only [id_val, HMat.id_apply, HMat.cap, Prod.swap, id]
  split_ifs with h₁ h₂ h₂
  · subst h₂; rw [mul_one, bc_sq]
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · rw [mul_zero, mul_zero]

omit [Fintype A] in
theorem neg_val (f : X ⟶ Y) : (-f).1 = -f.1 := rfl

omit [Fintype A] in
theorem monodromy_val (X Y : GMat σ) : ((β_ X Y).hom ≫ (β_ Y X).hom).1 =
    HMat.wperm id (fun p : X.X.ι × Y.X.ι => bc σ (X.deg p.1) (Y.deg p.2) *
      bc σ (Y.deg p.2) (X.deg p.1)) := by
  change HMat.wperm _ _ ≫ HMat.wperm _ _ = _
  rw [HMat.wperm_comp]
  rfl

def simpleObjSq (g : A) : simpleObj σ g ⊗ simpleObj σ g ≅ 𝟙_ (GMat σ) :=
  permIso (fun _ => PUnit.unit) (fun _ => (PUnit.unit, PUnit.unit)) (fun _ => rfl)
    (fun _ => rfl) (fun _ => (σ.two g).symm)

omit [Fintype A] in
theorem qtrace_eq (f : X ⟶ X) : RibbonCategory.qtrace f = ∑ a, f.1 a a := by
  rw [RibbonCategory.qtrace, canonicalPivotal_eq, Category.comp_id, scalar_eq]
  change (HMat.cup X.X ≫ HMat.kron f.1 (𝟙 X.X) ≫ HMat.cap X.X) PUnit.unit PUnit.unit = _
  rw [← Category.assoc, HMat.comp_apply,
    Finset.sum_congr rfl fun p _ => congrArg (· * _) (cup_kron_apply f.1 p.1 p.2)]
  erw [Fintype.sum_prod_type]
  simp [HMat.cap, mul_ite, Finset.sum_ite_eq]

omit [Fintype A] in
theorem nonempty_label (X : GMat σ) [Simple X] : Nonempty X.X.ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact id_nonzero X (Subtype.ext (HMat.hom_ext fun a => isEmptyElim a))

omit [Fintype A] in
theorem label_unique (X : GMat σ) [Simple X] (x y : X.X.ι) : y = x := by
  by_contra hyx
  have : IsIso (basisVec X x) := (Simple.mono_isIso_iff_nonzero _).2 (basisVec_ne_zero X x)
  have h := congrFun (congrFun (congrArg Subtype.val (IsIso.inv_hom_id (basisVec X x))) y) y
  rw [comp_val, HMat.comp_apply, id_val, HMat.id_apply, if_pos rfl] at h
  simp [basisVec, hyx] at h

omit [Fintype A] in
theorem deg_eq_of_iso {X Y : GMat σ} [Simple X] [Simple Y] (e : X ≅ Y) (x : X.X.ι)
    (y : Y.X.ι) : X.deg x = Y.deg y := by
  by_contra h
  have h0 : e.hom = 0 := Subtype.ext (HMat.hom_ext fun a b => by
    rw [label_unique X x a, label_unique Y y b]
    exact hom_zero e.hom h)
  exact id_nonzero X (by rw [← e.hom_inv_id, h0, Limits.zero_comp])

omit [Fintype A] in
theorem qtrace_monodromy (X Y : GMat σ) [Simple X] [Simple Y] (x : X.X.ι) (y : Y.X.ι) :
    RibbonCategory.qtrace ((β_ X Y).hom ≫ (β_ Y X).hom) =
      bc σ (X.deg x) (Y.deg y) * bc σ (Y.deg y) (X.deg x) := by
  rw [qtrace_eq, monodromy_val]
  refine (Fintype.sum_eq_single ((x, y) : (X ⊗ Y).X.ι) fun p hp => ?_).trans ?_
  · exact absurd (Prod.ext (label_unique X x p.1) (label_unique Y y p.2)) hp
  · simp [HMat.wperm]

def cls (g : A) : SimpleClass (GMat σ) :=
  ⟨⟦simpleObj σ g⟧,
    Simple.of_iso (Quotient.mk_out (s := isIsomorphicSetoid _) (simpleObj σ g)).some⟩

def cdeg (i : SimpleClass (GMat σ)) : A :=
  haveI := i.2
  i.1.out.deg (Classical.choice (nonempty_label i.1.out))

omit [Fintype A] in
theorem cdeg_cls (g : A) : cdeg (cls (σ := σ) g) = g := by
  have hs : Simple (Quotient.out (s := isIsomorphicSetoid (GMat σ)) ⟦simpleObj σ g⟧) :=
    (cls (σ := σ) g).2
  unfold cdeg
  exact deg_eq_of_iso (Quotient.mk_out (s := isIsomorphicSetoid _) (simpleObj σ g)).some _
    PUnit.unit

omit [Fintype A] in
theorem cls_cdeg (i : SimpleClass (GMat σ)) : cls (cdeg i) = i := by
  have := i.2
  refine Subtype.ext ?_
  change ⟦simpleObj σ (cdeg i)⟧ = i.1
  rw [← Quotient.out_eq i.1]
  have : IsIso (basisVec i.1.out (Classical.choice (nonempty_label i.1.out))) :=
    (Simple.mono_isIso_iff_nonzero _).2 (basisVec_ne_zero _ _)
  exact Quotient.sound
    ⟨@asIso _ _ _ _ (basisVec i.1.out (Classical.choice (nonempty_label i.1.out))) this⟩

def classEquiv : A ≃ SimpleClass (GMat σ) where
  toFun := cls
  invFun := cdeg
  left_inv := cdeg_cls
  right_inv := cls_cdeg

omit [Fintype A] in
theorem sMatrix_apply (i j : SimpleClass (GMat σ)) :
    RibbonCategory.sMatrix (GMat σ) i j =
      bc σ (cdeg i) (cdeg j) * bc σ (cdeg j) (cdeg i) := by
  have := i.2
  have := j.2
  have : Simple (i.1.out)ᘁ := i.2
  exact qtrace_monodromy (i.1.out)ᘁ j.1.out _ _

theorem isModular_of (h : ∀ y : A → ℂ,
    (∀ h, ∑ g, y g * (bc σ g h * bc σ h g) = 0) → y = 0) :
    RibbonCategory.IsModular (GMat σ) := by
  refine ⟨inferInstance, fun x hx => ?_⟩
  have : Fintype (SimpleClass (GMat σ)) := Fintype.ofEquiv A classEquiv
  have hy := h (fun g => x (cls g)) (fun k => by
    have e1 := hx (cls k)
    rw [finsum_eq_sum_of_fintype] at e1
    rw [← e1]
    refine (Fintype.sum_equiv classEquiv _ _ (fun g => ?_))
    change x (cls g) * _ = x (cls g) * RibbonCategory.sMatrix (GMat σ) (cls g) (cls k)
    rw [sMatrix_apply, cdeg_cls, cdeg_cls])
  funext i
  have := congrFun hy (cdeg i)
  simpa [cls_cdeg] using this

end GMat

open scoped PointedFusion.GMat

namespace GMat

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {σ : SignForm A}

def dagMat {X Y : HMat} (f : X ⟶ Y) : Y ⟶ X := fun b a => star (f a b)

theorem dagMat_perm {X Y : HMat} (e : X.ι → Y.ι) (e' : Y.ι → X.ι) (h₁ : ∀ x, e' (e x) = x)
    (h₂ : ∀ y, e (e' y) = y) : dagMat (HMat.perm e) = HMat.perm e' := HMat.hom_ext fun b a => by
  simp only [dagMat, HMat.perm]
  by_cases h : e a = b
  · subst h; simp [h₁]
  · rw [if_neg h, if_neg (fun h' => h (by rw [← h', h₂])), star_zero]

theorem dagMat_wperm {X Y : HMat} (e : X.ι → Y.ι) (e' : Y.ι → X.ι) (w : X.ι → ℂ)
    (h₁ : ∀ x, e' (e x) = x) (h₂ : ∀ y, e (e' y) = y) :
    dagMat (HMat.wperm e w) = HMat.wperm e' (fun b => star (w (e' b))) :=
  HMat.hom_ext fun b a => by
    simp only [dagMat, HMat.wperm]
    by_cases h : e a = b
    · subst h; simp [h₁]
    · rw [if_neg h, if_neg (fun h' => h (by rw [← h', h₂])), star_zero]

scoped instance : DaggerCategory (GMat σ) where
  dagger {X Y} f := ⟨dagMat f.1, fun b a h => by
    change star (f.1 a b) = 0
    rw [hom_zero f (Ne.symm h), star_zero]⟩
  dagger_id X := Subtype.ext (HMat.hom_ext fun a b => by
    change star ((𝟙 X.X : X.X ⟶ X.X) b a) = (𝟙 X.X : X.X ⟶ X.X) a b
    rw [HMat.id_apply, HMat.id_apply]
    rcases eq_or_ne a b with rfl | h
    · simp
    · simp [h, Ne.symm h])
  dagger_comp {X Y Z} f g := Subtype.ext (HMat.hom_ext fun c a => by
    change star ((f.1 ≫ g.1) a c) = (dagMat g.1 ≫ dagMat f.1) c a
    rw [HMat.comp_apply, HMat.comp_apply, star_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp only [dagMat, star_mul', mul_comm])
  dagger_dagger f := Subtype.ext (HMat.hom_ext fun a b => star_star _)

omit [Fintype A] in
theorem dag_val {X Y : GMat σ} (f : X ⟶ Y) : (f†).1 = dagMat f.1 := rfl

omit [Fintype A] in
theorem isUnitary_of_iso {X Y : GMat σ} (e : X ≅ Y) (h : e.hom† = e.inv) : IsUnitary e.hom :=
  ⟨by rw [h, e.hom_inv_id], by rw [h, e.inv_hom_id]⟩

omit [Fintype A] in
theorem isUnitary_perm {X Y : GMat σ} (e : X ≅ Y) (f : X.X.ι → Y.X.ι) (g : Y.X.ι → X.X.ι)
    (hf : e.hom.1 = HMat.perm f) (hg : e.inv.1 = HMat.perm g) (h₁ : ∀ x, g (f x) = x)
    (h₂ : ∀ y, f (g y) = y) : IsUnitary e.hom :=
  isUnitary_of_iso e (Subtype.ext (by rw [dag_val, hf, dagMat_perm f g h₁ h₂, hg]))

omit [Fintype A] in
theorem braiding_inv_val (X Y : GMat σ) : (β_ X Y).inv.1 =
    HMat.wperm (X := HMat.tensorObj Y.X X.X) (Y := HMat.tensorObj X.X Y.X) Prod.swap
      (fun p => bc σ (X.deg p.2) (Y.deg p.1)) := rfl

scoped instance isDaggerBraided : IsDaggerBraided (GMat σ) where
  dagger_tensorHom {X₁ Y₁ X₂ Y₂} f g := Subtype.ext (HMat.hom_ext fun q p => by
    change star (HMat.kron f.1 g.1 p q) = HMat.kron (dagMat f.1) (dagMat g.1) q p
    simp only [HMat.kron_apply, dagMat, star_mul'])
  isUnitary_associator X Y Z :=
    isUnitary_perm (α_ X Y Z) _ _ rfl rfl (fun _ => rfl) (fun _ => rfl)
  isUnitary_leftUnitor X := isUnitary_perm (λ_ X) _ _ rfl rfl (fun _ => rfl) (fun _ => rfl)
  isUnitary_rightUnitor X := isUnitary_perm (ρ_ X) _ _ rfl rfl (fun _ => rfl) (fun _ => rfl)
  isUnitary_braiding X Y := isUnitary_of_iso (β_ X Y) (Subtype.ext (by
    rw [dag_val, braiding_hom_val, dagMat_wperm _ Prod.swap _ (fun _ => rfl) (fun _ => rfl),
      braiding_inv_val]
    exact HMat.wperm_congr (fun _ => rfl) (fun p => by simp [bc])))

omit [Fintype A] in
theorem self_comp_dag_apply {X : GMat σ} (f : 𝟙_ (GMat σ) ⟶ X) :
    (f ≫ f†).1 PUnit.unit PUnit.unit = ((∑ a, Complex.normSq (f.1 PUnit.unit a) : ℝ) : ℂ) := by
  rw [comp_val, HMat.comp_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change f.1 _ a * star (f.1 _ a) = _
  rw [Complex.star_def, Complex.mul_conj]

omit [Fintype A] in
theorem eq_zero_of_sum {X : GMat σ} (f : 𝟙_ (GMat σ) ⟶ X)
    (h : ∑ a, Complex.normSq (f.1 PUnit.unit a) = 0) : f = 0 :=
  Subtype.ext (HMat.hom_ext fun u a => by
    cases u
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => Complex.normSq_nonneg (f.1 PUnit.unit b))).1 h a (Finset.mem_univ _)
    rw [Complex.normSq_eq_zero] at this
    rw [this]
    rfl)

omit [Fintype A] in
theorem sum_normSq_pos {X : GMat σ} (f : 𝟙_ (GMat σ) ⟶ X) (hf : f ≠ 0) :
    0 < ∑ a, Complex.normSq (f.1 PUnit.unit a) :=
  lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    (fun h => hf (eq_zero_of_sum f h.symm))

omit [Fintype A] in
theorem qtrace_id (X : GMat σ) : RibbonCategory.qtrace (𝟙 X) = RibbonCategory.qdim ℂ X := by
  simp only [RibbonCategory.qtrace, RibbonCategory.qdim, RibbonCategory.dim, Category.id_comp]

omit [Fintype A] in
theorem qdim_simple (X : GMat σ) [Simple X] : RibbonCategory.qdim ℂ X = 1 := by
  rw [← qtrace_id, qtrace_eq]
  obtain ⟨x⟩ := nonempty_label X
  rw [Fintype.sum_eq_single x (fun a ha => absurd (label_unique X x a) ha), id_val,
    HMat.id_apply, if_pos rfl]

theorem globalDim_eq_card : RibbonCategory.globalDim (GMat σ) = Fintype.card A := by
  have : Fintype (SimpleClass (GMat σ)) := Fintype.ofEquiv A classEquiv
  have h : ∀ i : SimpleClass (GMat σ), RibbonCategory.qdim ℂ i.1.out ^ 2 = (1 : ℂ) :=
    fun i => by have := i.2; rw [qdim_simple, one_pow]
  rw [RibbonCategory.globalDim, finsum_eq_sum_of_fintype]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Fintype.card_congr classEquiv.symm]

end GMat

end

end PointedFusion
