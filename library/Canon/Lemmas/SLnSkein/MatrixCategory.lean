/-
The monoidal category of matrices over a commutative ring.
-/
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

/-!
# The monoidal category of matrices over a commutative ring

An object is a finite type and a morphism from `X` to `Y` is a matrix whose rows are indexed by
`X` and whose columns are indexed by `Y`; the tensor product is the product of types and the
Kronecker product of matrices. It is the target of state sums with coefficients in any
commutative ring.

## Main definitions

* `SLnSkein.RMat R`: the category, with its monoidal and linear structure.
* `SLnSkein.RMat.perm`, `SLnSkein.RMat.permIso`: the matrix of a map and of a bijection.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace SLnSkein

/-- An object of the category of matrices over `R`: a finite type of indices. -/
structure RMat (R : Type u) where
  /-- The indices. -/
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]

namespace RMat

/-- The indices form a finite type. -/
instance instFintype {R : Type u} (X : RMat R) : Fintype X.ι := X.fintype

/-- The indices have decidable equality. -/
instance instDecidableEq {R : Type u} (X : RMat R) : DecidableEq X.ι := X.decEq

variable {R : Type u} [CommRing R]

/-- Matrices as morphisms. -/
instance : Category (RMat R) where
  Hom X Y := Matrix X.ι Y.ι R
  id X := (1 : Matrix X.ι X.ι R)
  comp {X Y Z} f g := (show Matrix X.ι Y.ι R from f) * (show Matrix Y.ι Z.ι R from g)
  id_comp := Matrix.one_mul
  comp_id := Matrix.mul_one
  assoc := Matrix.mul_assoc

/-- Morphisms with the same entries are equal. -/
@[ext]
theorem hom_ext {X Y : RMat R} {f g : X ⟶ Y} (h : ∀ i j, f i j = g i j) : f = g :=
  Matrix.ext h

/-- The entries of a composite. -/
theorem comp_apply {X Y Z : RMat R} (f : X ⟶ Y) (g : Y ⟶ Z) (i : X.ι) (k : Z.ι) :
    (f ≫ g) i k = ∑ j, f i j * g j k :=
  Matrix.mul_apply

/-- The entries of an identity. -/
theorem id_apply (X : RMat R) (i j : X.ι) :
    (𝟙 X : X ⟶ X) i j = if i = j then 1 else 0 :=
  Matrix.one_apply

instance (X Y : RMat R) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (Matrix X.ι Y.ι R))

instance (X Y : RMat R) : Module R (X ⟶ Y) :=
  inferInstanceAs (Module R (Matrix X.ι Y.ι R))

/-- The entries of a sum. -/
@[simp]
theorem add_apply {X Y : RMat R} (f g : X ⟶ Y) (i j) : (f + g) i j = f i j + g i j := rfl

/-- The entries of zero. -/
@[simp]
theorem zero_apply {X Y : RMat R} (i j) : (0 : X ⟶ Y) i j = 0 := rfl

/-- The entries of a multiple. -/
@[simp]
theorem smul_apply {X Y : RMat R} (c : R) (f : X ⟶ Y) (i j) : (c • f) i j = c * f i j := rfl

instance : Preadditive (RMat R) where
  add_comp _ _ _ f f' g := by
    ext i k; simp only [comp_apply, add_apply, add_mul, Finset.sum_add_distrib]
  comp_add _ _ _ f g g' := by
    ext i k; simp only [comp_apply, add_apply, mul_add, Finset.sum_add_distrib]

instance : Linear R (RMat R) where
  smul_comp _ _ _ c f g := by
    ext i k; simp only [comp_apply, smul_apply, mul_assoc, Finset.mul_sum]
  comp_smul _ _ _ f c g := by
    ext i k; simp only [comp_apply, smul_apply, mul_left_comm, Finset.mul_sum]

/-- The tensor product of two objects. -/
abbrev tensorObj (X Y : RMat R) : RMat R := ⟨X.ι × Y.ι⟩

/-- The unit object. -/
abbrev unitObj : RMat R := ⟨PUnit.{1}⟩

variable {X Y Z X' Y' Z' W' : RMat R}

/-- The Kronecker product of two morphisms. -/
def kron (f : X ⟶ Y) (g : X' ⟶ Y') : tensorObj X X' ⟶ tensorObj Y Y' :=
  fun p q => f p.1 q.1 * g p.2 q.2

/-- The entries of a Kronecker product. -/
@[simp]
theorem kron_apply (f : X ⟶ Y) (g : X' ⟶ Y') (p : X.ι × X'.ι) (q : Y.ι × Y'.ι) :
    kron f g p q = f p.1 q.1 * g p.2 q.2 := rfl

/-- The matrix of a map of indices. -/
def perm (e : X.ι → Y.ι) : X ⟶ Y := fun a b => if e a = b then 1 else 0

/-- The entries of a composite whose first factor is the matrix of a map. -/
theorem perm_comp_apply (e : X.ι → Y.ι) (f : Y ⟶ Z) (a : X.ι) (c : Z.ι) :
    (perm e ≫ f) a c = f (e a) c := by
  rw [comp_apply]
  simp [perm]

/-- The entries of a composite whose second factor is the matrix of a bijection. -/
theorem comp_perm_apply (f : X ⟶ Y) (e : Y.ι → Z.ι) (e' : Z.ι → Y.ι)
    (h₁ : ∀ y, e' (e y) = y) (h₂ : ∀ z, e (e' z) = z) (a : X.ι) (c : Z.ι) :
    (f ≫ perm e) a c = f a (e' c) := by
  rw [comp_apply]
  have h : ∀ b, (e b = c) ↔ (b = e' c) := fun b =>
    ⟨fun h => h ▸ (h₁ b).symm, fun h => h ▸ h₂ c⟩
  simp only [perm, mul_ite, mul_one, mul_zero, h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The matrices of maps compose as the maps do. -/
theorem perm_comp (e : X.ι → Y.ι) (e' : Y.ι → Z.ι) :
    perm e ≫ perm e' = (perm (e' ∘ e) : X ⟶ Z) := by
  ext a c
  rw [perm_comp_apply]
  rfl

/-- The matrix of the identity map is the identity. -/
theorem perm_id (X : RMat R) : perm (id : X.ι → X.ι) = 𝟙 X := by
  ext a b
  rw [id_apply]
  rfl

/-- The Kronecker product respects composition. -/
theorem kron_comp_kron (f : X ⟶ Y) (g : X' ⟶ Y') (f' : Y ⟶ Z) (g' : Y' ⟶ Z') :
    kron f g ≫ kron f' g' = kron (f ≫ f') (g ≫ g') := by
  ext p q
  rw [comp_apply, kron_apply, comp_apply, comp_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [kron_apply]
  ring

/-- The Kronecker product of identities is the identity. -/
theorem kron_id (X Y : RMat R) : kron (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kron_apply, id_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The Kronecker product of the matrices of two maps. -/
theorem kron_perm (e : X.ι → Y.ι) (e' : X'.ι → Y'.ι) :
    kron (perm e) (perm e') =
      (perm (Prod.map e e') : tensorObj X X' ⟶ tensorObj Y Y') := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kron_apply, perm, Prod.map, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The isomorphism of a bijection of indices. -/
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

/-- The reassociation of indices. -/
abbrev assocFun (X Y Z : RMat R) : (X.ι × Y.ι) × Z.ι → X.ι × (Y.ι × Z.ι) :=
  fun p => (p.1.1, (p.1.2, p.2))

/-- The inverse reassociation of indices. -/
abbrev assocInvFun (X Y Z : RMat R) : X.ι × (Y.ι × Z.ι) → (X.ι × Y.ι) × Z.ι :=
  fun p => ((p.1, p.2.1), p.2.2)

instance : MonoidalCategoryStruct (RMat R) where
  tensorObj := tensorObj
  whiskerLeft X _ _ g := kron (𝟙 X) g
  whiskerRight f Y := kron f (𝟙 Y)
  tensorHom f g := kron f g
  tensorUnit := unitObj
  associator X Y Z := permIso (assocFun X Y Z) (assocInvFun X Y Z) (fun _ => rfl) (fun _ => rfl)
  leftUnitor _ := permIso (fun p => p.2) (fun a => (PUnit.unit, a)) (fun _ => rfl) (fun _ => rfl)
  rightUnitor _ := permIso (fun p => p.1) (fun a => (a, PUnit.unit)) (fun _ => rfl)
    (fun _ => rfl)

/-- Left whiskering is a Kronecker product. -/
theorem whiskerLeft_def (X : RMat R) (g : Y ⟶ Z) : X ◁ g = kron (𝟙 X) g := rfl

/-- Right whiskering is a Kronecker product. -/
theorem whiskerRight_def (f : Y ⟶ Z) (X : RMat R) : f ▷ X = kron f (𝟙 X) := rfl

/-- The tensor product of morphisms is the Kronecker product. -/
theorem tensorHom_def' (f : X ⟶ Y) (g : X' ⟶ Y') : f ⊗ₘ g = kron f g := rfl

/-- The associator. -/
theorem associator_hom (X Y Z : RMat R) : (α_ X Y Z).hom = perm (assocFun X Y Z) := rfl

/-- The inverse associator. -/
theorem associator_inv (X Y Z : RMat R) : (α_ X Y Z).inv = perm (assocInvFun X Y Z) := rfl

/-- The left unitor. -/
theorem leftUnitor_hom (X : RMat R) :
    (λ_ X).hom = (perm (fun p : PUnit.{1} × X.ι => p.2) : 𝟙_ (RMat R) ⊗ X ⟶ X) := rfl

/-- The inverse left unitor. -/
theorem leftUnitor_inv (X : RMat R) :
    (λ_ X).inv = (perm (fun a : X.ι => (PUnit.unit, a)) : X ⟶ 𝟙_ (RMat R) ⊗ X) := rfl

/-- The right unitor. -/
theorem rightUnitor_hom (X : RMat R) :
    (ρ_ X).hom = (perm (fun p : X.ι × PUnit.{1} => p.1) : X ⊗ 𝟙_ (RMat R) ⟶ X) := rfl

/-- The inverse right unitor. -/
theorem rightUnitor_inv (X : RMat R) :
    (ρ_ X).inv = (perm (fun a : X.ι => (a, PUnit.unit)) : X ⟶ X ⊗ 𝟙_ (RMat R)) := rfl

instance : MonoidalCategory (RMat R) where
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
    show (𝟙 (𝟙_ (RMat R)) : _ ⟶ _) PUnit.unit PUnit.unit * f a b = f a b
    simp [id_apply]
  rightUnitor_naturality {X Y} f := by
    ext ⟨a, ⟨⟩⟩ b
    rw [rightUnitor_hom, rightUnitor_hom, comp_perm_apply _ _ (fun b => (b, PUnit.unit))
      (fun _ => rfl) (fun _ => rfl), perm_comp_apply]
    show f a b * (𝟙 (𝟙_ (RMat R)) : _ ⟶ _) PUnit.unit PUnit.unit = f a b
    simp [id_apply]
  pentagon W X Y Z := by
    simp only [whiskerLeft_def, whiskerRight_def, associator_hom, ← perm_id, kron_perm,
      perm_comp]
    rfl
  triangle X Y := by
    simp only [whiskerLeft_def, whiskerRight_def, associator_hom, leftUnitor_hom,
      rightUnitor_hom, ← perm_id, kron_perm, perm_comp]
    rfl

/-- A sum over the indices of a tensor product is a double sum. -/
theorem sum_tensorObj {M : Type*} [AddCommMonoid M] (F : (X ⊗ Y).ι → M) :
    ∑ j, F j = ∑ a : X.ι, ∑ b : Y.ι, F (a, b) :=
  Fintype.sum_prod_type F

/-- A sum over the indices of the unit is one term. -/
theorem sum_unitObj {M : Type*} [AddCommMonoid M] (F : (𝟙_ (RMat R)).ι → M) :
    ∑ j, F j = F PUnit.unit :=
  Fintype.sum_unique (ι := PUnit.{1}) F

/-- The entries of a left whiskering. -/
theorem whiskerLeft_apply (W : RMat R) (g : X ⟶ Y) (p : (W ⊗ X).ι) (q : (W ⊗ Y).ι) :
    (W ◁ g) p q = if p.1 = q.1 then g p.2 q.2 else 0 := by
  simp [whiskerLeft_def, id_apply]

/-- The entries of a right whiskering. -/
theorem whiskerRight_apply (g : X ⟶ Y) (W : RMat R) (p : (X ⊗ W).ι) (q : (Y ⊗ W).ι) :
    (g ▷ W) p q = if p.2 = q.2 then g p.1 q.1 else 0 := by
  simp [whiskerRight_def, id_apply]

/-- A left whiskering followed by a morphism. -/
theorem whiskerLeft_comp_apply (W : RMat R) (g : X ⟶ Y) (h : W ⊗ Y ⟶ Z) (p : (W ⊗ X).ι)
    (c : Z.ι) : (W ◁ g ≫ h) p c = ∑ y, g p.2 y * h (p.1, y) c := by
  rw [comp_apply]
  refine (sum_tensorObj _).trans ?_
  rw [Finset.sum_eq_single p.1]
  · simp [whiskerLeft_apply]
  · intro a' _ ha
    simp [whiskerLeft_apply, Ne.symm ha]
  · simp

/-- A right whiskering followed by a morphism. -/
theorem whiskerRight_comp_apply (g : X ⟶ Y) (W : RMat R) (h : Y ⊗ W ⟶ Z) (p : (X ⊗ W).ι)
    (c : Z.ι) : (g ▷ W ≫ h) p c = ∑ y, g p.1 y * h (y, p.2) c := by
  rw [comp_apply]
  refine (sum_tensorObj _).trans (Finset.sum_congr rfl fun y _ => ?_)
  simp [whiskerRight_apply]

/-- A morphism followed by a left whiskering. -/
theorem comp_whiskerLeft_apply (h : Z ⟶ W' ⊗ X) (g : X ⟶ Y) (c : Z.ι) (q : (W' ⊗ Y).ι) :
    (h ≫ W' ◁ g) c q = ∑ x, h c (q.1, x) * g x q.2 := by
  rw [comp_apply]
  refine (sum_tensorObj _).trans ?_
  rw [Finset.sum_eq_single q.1]
  · simp [whiskerLeft_apply]
  · intro a' _ ha
    simp [whiskerLeft_apply, ha]
  · simp

/-- A morphism followed by a right whiskering. -/
theorem comp_whiskerRight_apply (h : Z ⟶ X ⊗ W') (g : X ⟶ Y) (c : Z.ι) (q : (Y ⊗ W').ι) :
    (h ≫ g ▷ W') c q = ∑ x, h c (x, q.2) * g x q.1 := by
  rw [comp_apply]
  refine (sum_tensorObj _).trans (Finset.sum_congr rfl fun x _ => ?_)
  simp [whiskerRight_apply]

/-- A morphism after an associator. -/
theorem associator_comp_apply (h : X ⊗ (Y ⊗ Z) ⟶ W') (p : ((X ⊗ Y) ⊗ Z).ι) (d : W'.ι) :
    ((α_ X Y Z).hom ≫ h) p d = h (p.1.1, (p.1.2, p.2)) d :=
  perm_comp_apply (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ (Y ⊗ Z)) (assocFun X Y Z) h p d

/-- A morphism after an inverse associator. -/
theorem associator_inv_comp_apply (h : (X ⊗ Y) ⊗ Z ⟶ W') (p : (X ⊗ (Y ⊗ Z)).ι) (d : W'.ι) :
    ((α_ X Y Z).inv ≫ h) p d = h ((p.1, p.2.1), p.2.2) d :=
  perm_comp_apply (X := X ⊗ (Y ⊗ Z)) (Y := (X ⊗ Y) ⊗ Z) (assocInvFun X Y Z) h p d

/-- A morphism before an associator. -/
theorem comp_associator_apply (h : W' ⟶ (X ⊗ Y) ⊗ Z) (d : W'.ι) (q : (X ⊗ (Y ⊗ Z)).ι) :
    (h ≫ (α_ X Y Z).hom) d q = h d ((q.1, q.2.1), q.2.2) :=
  comp_perm_apply (Z := X ⊗ (Y ⊗ Z)) h (assocFun X Y Z) (assocInvFun X Y Z) (fun _ => rfl)
    (fun _ => rfl) d q

/-- A morphism before an inverse associator. -/
theorem comp_associator_inv_apply (h : W' ⟶ X ⊗ (Y ⊗ Z)) (d : W'.ι) (q : ((X ⊗ Y) ⊗ Z).ι) :
    (h ≫ (α_ X Y Z).inv) d q = h d (q.1.1, (q.1.2, q.2)) :=
  comp_perm_apply (Z := (X ⊗ Y) ⊗ Z) h (assocInvFun X Y Z) (assocFun X Y Z) (fun _ => rfl)
    (fun _ => rfl) d q

/-- A morphism after a left unitor. -/
theorem leftUnitor_comp_apply (h : X ⟶ Y) (p : (𝟙_ (RMat R) ⊗ X).ι) (b : Y.ι) :
    ((λ_ X).hom ≫ h) p b = h p.2 b :=
  perm_comp_apply (X := 𝟙_ (RMat R) ⊗ X) Prod.snd h p b

/-- A morphism after a right unitor. -/
theorem rightUnitor_comp_apply (h : X ⟶ Y) (p : (X ⊗ 𝟙_ (RMat R)).ι) (b : Y.ι) :
    ((ρ_ X).hom ≫ h) p b = h p.1 b :=
  perm_comp_apply (X := X ⊗ 𝟙_ (RMat R)) Prod.fst h p b

/-- The entries of an inverse left unitor. -/
theorem leftUnitor_inv_apply (a : X.ι) (q : (𝟙_ (RMat R) ⊗ X).ι) :
    (λ_ X).inv a q = if a = q.2 then 1 else 0 :=
  if_congr ⟨fun h => h ▸ rfl, fun h => Prod.ext rfl h⟩ rfl rfl

/-- The entries of an inverse right unitor. -/
theorem rightUnitor_inv_apply (a : X.ι) (q : (X ⊗ 𝟙_ (RMat R)).ι) :
    (ρ_ X).inv a q = if a = q.1 then 1 else 0 :=
  if_congr ⟨fun h => h ▸ rfl, fun h => Prod.ext h rfl⟩ rfl rfl

instance : MonoidalPreadditive (RMat R) where
  whiskerLeft_zero := by intros; ext; simp [whiskerLeft_def]
  zero_whiskerRight := by intros; ext; simp [whiskerRight_def]
  whiskerLeft_add := by intros; ext; simp [whiskerLeft_def, mul_add]
  add_whiskerRight := by intros; ext; simp [whiskerRight_def, add_mul]

instance : MonoidalLinear R (RMat R) where
  whiskerLeft_smul := by intros; ext; simp [whiskerLeft_def]; ring
  smul_whiskerRight := by intros; ext; simp [whiskerRight_def]; ring

end RMat

end SLnSkein
