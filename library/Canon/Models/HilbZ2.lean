import Canon.CategoryTheory.Monoidal.Fusion.ModularCategory
import Canon.CategoryTheory.Monoidal.Fusion.SixJSymbol
import Canon.CategoryTheory.Monoidal.Fusion.FPDimension
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

namespace HilbZ2

open _root_.CategoryTheory MonoidalCategory Limits

/-- Finite-dimensional complex vector spaces with a chosen orthonormal basis, labelled by `ι`. -/
structure HMat where
  /-- The basis labels. -/
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]

attribute [scoped instance] HMat.fintype HMat.decEq

namespace HMat

/-- Matrices as morphisms: composition is the matrix product. -/
scoped instance : Category HMat where
  Hom X Y := Matrix X.ι Y.ι ℂ
  id X := (1 : Matrix X.ι X.ι ℂ)
  comp {X Y Z} f g := (show Matrix X.ι Y.ι ℂ from f) * (show Matrix Y.ι Z.ι ℂ from g)
  id_comp := Matrix.one_mul
  comp_id := Matrix.mul_one
  assoc := Matrix.mul_assoc

/-- Two morphisms with the same entries are equal. -/
@[ext]
theorem hom_ext {X Y : HMat} {f g : X ⟶ Y} (h : ∀ i j, f i j = g i j) : f = g :=
  Matrix.ext h

/-- The entries of a composite are those of the matrix product. -/
theorem comp_apply {X Y Z : HMat} (f : X ⟶ Y) (g : Y ⟶ Z) (i : X.ι) (k : Z.ι) :
    (f ≫ g) i k = ∑ j, f i j * g j k :=
  Matrix.mul_apply

/-- The entries of the identity are those of the unit matrix. -/
theorem id_apply (X : HMat) (i j : X.ι) : (𝟙 X : X ⟶ X) i j = if i = j then 1 else 0 :=
  Matrix.one_apply

/-- Morphisms add entrywise. -/
scoped instance (X Y : HMat) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (Matrix X.ι Y.ι ℂ))

/-- Morphisms are scaled entrywise. -/
scoped instance (X Y : HMat) : Module ℂ (X ⟶ Y) :=
  inferInstanceAs (Module ℂ (Matrix X.ι Y.ι ℂ))

/-- The entries of a sum. -/
@[simp] theorem add_apply {X Y : HMat} (f g : X ⟶ Y) (i j) : (f + g) i j = f i j + g i j := rfl
/-- The entries of the zero morphism. -/
@[simp] theorem zero_apply {X Y : HMat} (i j) : (0 : X ⟶ Y) i j = 0 := rfl
/-- The entries of a scalar multiple. -/
@[simp] theorem smul_apply {X Y : HMat} (c : ℂ) (f : X ⟶ Y) (i j) : (c • f) i j = c * f i j :=
  rfl

/-- Composition is bilinear. -/
scoped instance : Preadditive HMat where
  add_comp _ _ _ f f' g := by
    ext i k; simp only [comp_apply, add_apply, add_mul, Finset.sum_add_distrib]
  comp_add _ _ _ f g g' := by
    ext i k; simp only [comp_apply, add_apply, mul_add, Finset.sum_add_distrib]

/-- Composition is `ℂ`-bilinear. -/
scoped instance : Linear ℂ HMat where
  smul_comp _ _ _ c f g := by
    ext i k; simp only [comp_apply, smul_apply, mul_assoc, Finset.mul_sum]
  comp_smul _ _ _ f c g := by
    ext i k; simp only [comp_apply, smul_apply, mul_left_comm, Finset.mul_sum]

/-- The tensor product: labels are pairs. -/
abbrev tensorObj (X Y : HMat) : HMat := ⟨X.ι × Y.ι⟩

/-- The unit: one label. -/
abbrev unitObj : HMat := ⟨PUnit.{1}⟩

variable {X Y Z X' Y' Z' : HMat}

/-- The Kronecker product of matrices. -/
def kron (f : X ⟶ Y) (g : X' ⟶ Y') : tensorObj X X' ⟶ tensorObj Y Y' :=
  fun p q => f p.1 q.1 * g p.2 q.2

/-- The entries of a Kronecker product. -/
@[simp] theorem kron_apply (f : X ⟶ Y) (g : X' ⟶ Y') (p : X.ι × X'.ι) (q : Y.ι × Y'.ι) :
    kron f g p q = f p.1 q.1 * g p.2 q.2 := rfl

/-- The matrix of a map of labels (a permutation matrix when the map is bijective). -/
def perm (e : X.ι → Y.ι) : X ⟶ Y := fun a b => if e a = b then 1 else 0

/-- Composing with a permutation matrix on the left reindexes rows. -/
theorem perm_comp_apply (e : X.ι → Y.ι) (f : Y ⟶ Z) (a : X.ι) (c : Z.ι) :
    (perm e ≫ f) a c = f (e a) c := by
  rw [comp_apply]
  simp [perm]

/-- Composing with a permutation matrix on the right reindexes columns. -/
theorem comp_perm_apply (f : X ⟶ Y) (e : Y.ι → Z.ι) (e' : Z.ι → Y.ι)
    (h₁ : ∀ y, e' (e y) = y) (h₂ : ∀ z, e (e' z) = z) (a : X.ι) (c : Z.ι) :
    (f ≫ perm e) a c = f a (e' c) := by
  rw [comp_apply]
  have h : ∀ b, (e b = c) ↔ (b = e' c) := fun b =>
    ⟨fun h => h ▸ (h₁ b).symm, fun h => h ▸ h₂ c⟩
  simp only [perm, mul_ite, mul_one, mul_zero, h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Permutation matrices compose as their maps. -/
theorem perm_comp (e : X.ι → Y.ι) (e' : Y.ι → Z.ι) :
    perm e ≫ perm e' = perm (e' ∘ e) := by
  ext a c
  rw [perm_comp_apply]
  rfl

/-- The permutation matrix of the identity is the identity. -/
theorem perm_id (X : HMat) : perm (id : X.ι → X.ι) = 𝟙 X := by
  ext a b
  rw [id_apply]
  rfl

/-- Kronecker products compose factorwise. -/
theorem kron_comp_kron (f : X ⟶ Y) (g : X' ⟶ Y') (f' : Y ⟶ Z) (g' : Y' ⟶ Z') :
    kron f g ≫ kron f' g' = kron (f ≫ f') (g ≫ g') := by
  ext p q
  rw [comp_apply, kron_apply, comp_apply, comp_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [kron_apply]
  ring

/-- The Kronecker product of identities is the identity. -/
theorem kron_id (X Y : HMat) : kron (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kron_apply, id_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The Kronecker product of permutation matrices is a permutation matrix. -/
theorem kron_perm (e : X.ι → Y.ι) (e' : X'.ι → Y'.ι) :
    kron (perm e) (perm e') = perm (Prod.map e e') := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kron_apply, perm, Prod.map, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The isomorphism given by a bijection of labels. -/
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

/-- The associativity map of labels. -/
abbrev assocFun (X Y Z : HMat) : (X.ι × Y.ι) × Z.ι → X.ι × (Y.ι × Z.ι) :=
  fun p => (p.1.1, (p.1.2, p.2))

/-- Its inverse. -/
abbrev assocInvFun (X Y Z : HMat) : X.ι × (Y.ι × Z.ι) → (X.ι × Y.ι) × Z.ι :=
  fun p => ((p.1, p.2.1), p.2.2)

/-- The Kronecker tensor product with the trivial associator and unitors. -/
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

/-- Left whiskering is the Kronecker product with an identity. -/
theorem whiskerLeft_def (X : HMat) (g : Y ⟶ Z) : X ◁ g = kron (𝟙 X) g := rfl
/-- Right whiskering is the Kronecker product with an identity. -/
theorem whiskerRight_def (f : Y ⟶ Z) (X : HMat) : f ▷ X = kron f (𝟙 X) := rfl
/-- The tensor product of morphisms is the Kronecker product. -/
theorem tensorHom_def' (f : X ⟶ Y) (g : X' ⟶ Y') : f ⊗ₘ g = kron f g := rfl
/-- The associator is the permutation matrix of rebracketing. -/
theorem associator_hom (X Y Z : HMat) : (α_ X Y Z).hom = perm (assocFun X Y Z) := rfl
/-- The left unitor is the permutation matrix dropping the unit label. -/
theorem leftUnitor_hom (X : HMat) :
    (λ_ X).hom = perm (fun p : PUnit.{1} × X.ι => p.2) := rfl
/-- The right unitor is the permutation matrix dropping the unit label. -/
theorem rightUnitor_hom (X : HMat) :
    (ρ_ X).hom = perm (fun p : X.ι × PUnit.{1} => p.1) := rfl

/-- Matrices with the Kronecker product form a monoidal category. -/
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

/-- Whiskering is additive. -/
scoped instance : MonoidalPreadditive HMat where
  whiskerLeft_zero := by intros; ext; simp [whiskerLeft_def]
  zero_whiskerRight := by intros; ext; simp [whiskerRight_def]
  whiskerLeft_add := by intros; ext; simp [whiskerLeft_def, mul_add]
  add_whiskerRight := by intros; ext; simp [whiskerRight_def, add_mul]

/-- Whiskering is `ℂ`-linear. -/
scoped instance : MonoidalLinear ℂ HMat where
  whiskerLeft_smul := by intros; ext; simp [whiskerLeft_def]; ring
  smul_whiskerRight := by intros; ext; simp [whiskerRight_def]; ring

end HMat

open scoped HMat

namespace HMat

/-- The conjugate transpose as a dagger. -/
scoped instance : DaggerCategory HMat where
  dagger {X Y} f := Matrix.conjTranspose (show Matrix X.ι Y.ι ℂ from f)
  dagger_id _ := Matrix.conjTranspose_one
  dagger_comp _ _ := Matrix.conjTranspose_mul _ _
  dagger_dagger _ := Matrix.conjTranspose_conjTranspose _

/-- The entries of the dagger are the conjugated transposed entries. -/
theorem dagger_apply {X Y : HMat} (f : X ⟶ Y) (b : Y.ι) (a : X.ι) : f† b a = star (f a b) := rfl

/-- The linear map `v ↦ v ᵥ* f` of a matrix. -/
def lin {X Y : HMat} (f : X ⟶ Y) : (X.ι → ℂ) →ₗ[ℂ] (Y.ι → ℂ) :=
  Matrix.toLin' (Matrix.transpose (show Matrix X.ι Y.ι ℂ from f))

/-- `HMat ⥤ FGModuleCat ℂ`, `X ↦ ℂ^X.ι`. -/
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

/-- `toFG` is fully faithful. -/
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

/-- `toFG` is full. -/
scoped instance : toFG.Full := toFGFullyFaithful.full

/-- `toFG` is faithful. -/
scoped instance : toFG.Faithful := toFGFullyFaithful.faithful

/-- Every finite-dimensional space is `ℂ^n` for a basis. -/
scoped instance : toFG.EssSurj where
  mem_essImage V := ⟨⟨Fin (Module.finrank ℂ V)⟩,
    ⟨((Module.finBasis ℂ V).equivFun.toFGModuleCatIso).symm⟩⟩

/-- `toFG` is an equivalence. -/
scoped instance : toFG.IsEquivalence where

/-- Finite products, transported from `FGModuleCat ℂ`. -/
scoped instance : HasFiniteProducts HMat :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence toFG⟩

/-- `HMat` is abelian, transported from `FGModuleCat ℂ`. -/
scoped instance : Abelian HMat := abelianOfEquivalence toFG

/-- The coevaluation `1 ↦ Σ_a e_a ⊗ e_a`. -/
def cup (X : HMat) : 𝟙_ HMat ⟶ X ⊗ X := fun _ p => if p.1 = p.2 then 1 else 0

/-- The evaluation `e_a ⊗ e_b ↦ δ_ab`. -/
def cap (X : HMat) : X ⊗ X ⟶ 𝟙_ HMat := fun p _ => if p.1 = p.2 then 1 else 0

/-- The inverse associator is the permutation matrix of rebracketing. -/
theorem associator_inv (X Y Z : HMat) : (α_ X Y Z).inv = perm (assocInvFun X Y Z) := rfl
/-- The inverse left unitor is the permutation matrix adding the unit label. -/
theorem leftUnitor_inv (X : HMat) :
    (λ_ X).inv = perm (fun a : X.ι => (PUnit.unit, a)) := rfl
/-- The inverse right unitor is the permutation matrix adding the unit label. -/
theorem rightUnitor_inv (X : HMat) :
    (ρ_ X).inv = perm (fun a : X.ι => (a, PUnit.unit)) := rfl

/-- A sum over the labels of a tensor product is a double sum. -/
theorem sum_tensor {X Y : HMat} (f : (X ⊗ Y).ι → ℂ) : ∑ p, f p = ∑ a, ∑ b, f (a, b) :=
  Fintype.sum_prod_type f

/-- A sum over the labels of `tensorObj` is a double sum. -/
theorem sum_tensorObj {X Y : HMat} (f : (tensorObj X Y).ι → ℂ) :
    ∑ p, f p = ∑ a, ∑ b, f (a, b) :=
  Fintype.sum_prod_type f

/-- Every object is its own dual, by the standard pairing. -/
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

/-- `HMat` is rigid, every object self-dual. -/
scoped instance : RigidCategory HMat where
  rightDual X := ⟨X⟩
  leftDual X := ⟨X⟩

/-- The one entry of the identity of the unit. -/
theorem unit_id_apply : (𝟙 (𝟙_ HMat) : 𝟙_ HMat ⟶ 𝟙_ HMat) PUnit.unit PUnit.unit = 1 := rfl

/-- A matrix as a morphism. -/
def ofMat {X Y : HMat} (m : X.ι → Y.ι → ℂ) : X ⟶ Y := m

/-- A sum over the one label of the unit. -/
theorem sum_unit (φ : (𝟙_ HMat).ι → ℂ) : ∑ x, φ x = φ PUnit.unit :=
  Finset.sum_eq_single PUnit.unit (fun _ _ h => absurd rfl h)
    (fun h => absurd (Finset.mem_univ _) h)

/-- The entries of the zero morphism. -/
theorem zero_apply' {X Y : HMat} (a : X.ι) (b : Y.ι) : (0 : X ⟶ Y) a b = 0 := rfl

/-- A morphism into the unit that is mono and nonzero has one row. -/
theorem subsingleton_of_mono {Y : HMat} (f : Y ⟶ 𝟙_ HMat) [Mono f] {y : Y.ι}
    (hy : f y PUnit.unit ≠ 0) (y' : Y.ι) : y' = y := by
  by_contra hne
  let g : 𝟙_ HMat ⟶ Y := ofMat fun _ z =>
    (if z = y then f y' PUnit.unit else 0) - (if z = y' then f y PUnit.unit else 0)
  have hg : g ≫ f = 0 ≫ f := by
    rw [Limits.zero_comp]
    refine hom_ext fun a b => ?_
    change ∑ z, g a z * f z b = 0
    simp only [g, ofMat, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    cases b
    ring
  have h0 : g PUnit.unit y' = 0 := congrFun (congrFun ((cancel_mono f).1 hg) PUnit.unit) y'
  simp only [g, ofMat, if_neg hne, if_true, zero_sub, neg_eq_zero] at h0
  exact hy h0

/-- The unit is simple. -/
scoped instance simple_unit : Simple (𝟙_ HMat) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      have h : 𝟙 (𝟙_ HMat) = 0 := by
        rw [← IsIso.inv_hom_id f]
        simp [h0]
      have : (1 : ℂ) = 0 := congrFun (congrFun h PUnit.unit) PUnit.unit
      exact one_ne_zero this
    · intro hf
      obtain ⟨y, hy⟩ : ∃ y, f y PUnit.unit ≠ 0 := by
        by_contra h
        push Not at h
        exact hf (hom_ext fun a b => by cases b; exact h a)
      have hY := subsingleton_of_mono f hy
      refine ⟨⟨ofMat fun _ z => if z = y then (f y PUnit.unit)⁻¹ else 0, ?_, ?_⟩⟩
      · refine hom_ext fun a b => ?_
        rw [comp_apply, hY a, hY b, id_apply, sum_unit]
        simp [ofMat, hy]
      · refine hom_ext fun a b => ?_
        rw [comp_apply, id_apply]
        cases a; cases b
        simp [ofMat, hy, Finset.sum_ite_eq']

/-- The endomorphisms of the unit are the scalars. -/
scoped instance : IsAbsolutelySimple ℂ (𝟙_ HMat) where
  surjective_algebraMap f := ⟨f PUnit.unit PUnit.unit, by
    refine hom_ext fun a b => ?_
    rw [Algebra.algebraMap_eq_smul_one]
    cases a; cases b
    change f PUnit.unit PUnit.unit * 1 = _
    rw [mul_one]⟩

/-- The scalar of an endomorphism of the unit is its one entry. -/
theorem scalar_eq (g : 𝟙_ HMat ⟶ 𝟙_ HMat) :
    IsAbsolutelySimple.scalar ℂ g = g PUnit.unit PUnit.unit := by
  have h : algebraMap ℂ (End (𝟙_ HMat)) (IsAbsolutelySimple.scalar ℂ g) = g :=
    Classical.choose_spec (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := 𝟙_ HMat) g)
  have := congrFun (congrFun h PUnit.unit) PUnit.unit
  rw [Algebra.algebraMap_eq_smul_one] at this
  change IsAbsolutelySimple.scalar ℂ g * 1 = _ at this
  rwa [mul_one] at this

/-- Every simple object is isomorphic to the unit. -/
theorem nonempty_iso_unit (X : HMat) [Simple X] : Nonempty (X ≅ 𝟙_ HMat) := by
  have hne : Nonempty X.ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact id_nonzero X (hom_ext fun a => isEmptyElim a)
  obtain ⟨x⟩ := hne
  let f : 𝟙_ HMat ⟶ X := ofMat fun _ z => if z = x then 1 else 0
  have : Mono f := ⟨fun g h hgh => hom_ext fun a b => by
    cases b
    have := congrFun (congrFun hgh a) x
    rw [comp_apply, comp_apply] at this
    simpa [f, ofMat, sum_unit] using this⟩
  have hf : f ≠ 0 := fun h => by
    have h' : f PUnit.unit x = (0 : 𝟙_ HMat ⟶ X) PUnit.unit x := by rw [h]
    change (if x = x then (1 : ℂ) else 0) = 0 at h'
    simp at h'
  have : IsIso f := (Simple.mono_isIso_iff_nonzero f).2 hf
  exact ⟨(asIso f).symm⟩

/-- The entries of a finite sum of morphisms. -/
theorem hom_sum_apply {J : Type*} {X Y : HMat} (s : Finset J) (g : J → (X ⟶ Y)) (a : X.ι)
    (b : Y.ι) : (∑ j ∈ s, g j) a b = ∑ j ∈ s, g j a b :=
  Matrix.sum_apply a b s g

/-- The bicone exhibiting `X` as `⨁_{Fin n} 𝟙`, `n = |X.ι|`. -/
def unitBicone (X : HMat) : Bicone fun _ : Fin (Fintype.card X.ι) => 𝟙_ HMat where
  pt := X
  π i := ofMat fun a _ => if Fintype.equivFin X.ι a = i then 1 else 0
  ι i := ofMat fun _ a => if Fintype.equivFin X.ι a = i then 1 else 0
  ι_π i j := by
    split_ifs with h
    · subst h
      rw [eqToHom_refl]
      ext ⟨⟩ ⟨⟩
      change ∑ a, (if Fintype.equivFin X.ι a = i then (1 : ℂ) else 0) *
        (if Fintype.equivFin X.ι a = i then 1 else 0) = 1
      refine ((Fintype.equivFin X.ι).sum_comp
        (fun k => (if k = i then (1 : ℂ) else 0) * (if k = i then 1 else 0))).trans ?_
      simp
    · ext ⟨⟩ ⟨⟩
      change ∑ a, (if Fintype.equivFin X.ι a = i then (1 : ℂ) else 0) *
        (if Fintype.equivFin X.ι a = j then 1 else 0) = 0
      refine ((Fintype.equivFin X.ι).sum_comp
        (fun k => (if k = i then (1 : ℂ) else 0) * (if k = j then 1 else 0))).trans ?_
      simp [Ne.symm h]

/-- The bicone `unitBicone X` is a biproduct. -/
theorem isBilimit_unitBicone (X : HMat) : Nonempty (unitBicone X).IsBilimit :=
  ⟨isBilimitOfTotal _ (by
    ext a b
    rw [hom_sum_apply]
    change ∑ j, ∑ _u : PUnit.{1}, (if Fintype.equivFin X.ι a = j then (1 : ℂ) else 0) *
      (if Fintype.equivFin X.ι b = j then 1 else 0) = if a = b then 1 else 0
    simp only [Fintype.univ_punit, Finset.sum_singleton, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd ((Fintype.equivFin X.ι).injective h₁).symm h₂
    · exact absurd (congrArg _ h₂.symm) h₁
    · rfl)⟩

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- `Vec_ℂ` is a fusion category with one simple object. -/
scoped instance isFusionCategory : IsFusionCategory ℂ HMat where
  finiteDimensional_hom X Y := inferInstanceAs (FiniteDimensional ℂ (Matrix X.ι Y.ι ℂ))
  exists_iso_biproduct_simple X := ⟨Fintype.card X.ι, fun _ => 𝟙_ HMat,
    fun _ => inferInstance, ⟨biproduct.uniqueUpToIso _ (isBilimit_unitBicone X).some⟩⟩
  exists_simple_representatives := ⟨1, fun _ => 𝟙_ HMat, fun X _ => ⟨0, nonempty_iso_unit X⟩⟩
  finrank_end_tensorUnit := by
    change Module.finrank ℂ (Matrix PUnit.{1} PUnit.{1} ℂ) = 1
    simp [Module.finrank_matrix]

variable {X Y : HMat}

/-- The dagger of a permutation matrix is the matrix of the inverse map. -/
theorem perm_dagger (e : X.ι → Y.ι) (e' : Y.ι → X.ι) (h₁ : ∀ x, e' (e x) = x)
    (h₂ : ∀ y, e (e' y) = y) : (perm e)† = perm e' := by
  ext b a
  rw [dagger_apply]
  simp only [perm]
  split_ifs with h h' h'
  · exact star_one ℂ
  · exact absurd (h ▸ h₁ a) h'
  · exact absurd (h' ▸ h₂ b) h
  · exact star_zero ℂ

/-- A permutation matrix of a bijection is unitary. -/
theorem isUnitary_perm (e : X.ι → Y.ι) (e' : Y.ι → X.ι) (h₁ : ∀ x, e' (e x) = x)
    (h₂ : ∀ y, e (e' y) = y) : IsUnitary (perm e) where
  hom_dagger_id := by
    rw [perm_dagger e e' h₁ h₂]
    exact (permIso e e' h₁ h₂).hom_inv_id
  dagger_hom_id := by
    rw [perm_dagger e e' h₁ h₂]
    exact (permIso e e' h₁ h₂).inv_hom_id

/-- The dagger is monoidal and the structure isomorphisms are unitary. -/
scoped instance isDaggerMonoidal : IsDaggerMonoidal HMat where
  dagger_tensorHom f g := by
    ext p q
    simp only [tensorHom_def', dagger_apply, kron_apply, star_mul']
  isUnitary_associator X Y Z := isUnitary_perm _ (assocInvFun X Y Z) (fun _ => rfl) (fun _ => rfl)
  isUnitary_leftUnitor X :=
    isUnitary_perm _ (fun a : X.ι => (PUnit.unit, a)) (fun _ => rfl) (fun _ => rfl)
  isUnitary_rightUnitor X :=
    isUnitary_perm _ (fun a : X.ι => (a, PUnit.unit)) (fun _ => rfl) (fun _ => rfl)

/-- `⟨f, f⟩ = Σ_a |f_a|²`. -/
theorem self_comp_dagger_apply (f : 𝟙_ HMat ⟶ X) :
    (f ≫ f†) PUnit.unit PUnit.unit = ((∑ a, Complex.normSq (f PUnit.unit a) : ℝ) : ℂ) := by
  rw [comp_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dagger_apply, Complex.star_def, Complex.mul_conj]

/-- A nonzero vector has a nonzero entry. -/
theorem exists_ne_zero {f : 𝟙_ HMat ⟶ X} (hf : f ≠ 0) : ∃ a, f PUnit.unit a ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (hom_ext fun u a => by cases u; exact h a)

/-- A nonzero vector has positive squared norm. -/
theorem normSq_sum_pos {f : 𝟙_ HMat ⟶ X} (hf : f ≠ 0) :
    0 < ∑ a, Complex.normSq (f PUnit.unit a) := by
  obtain ⟨a, ha⟩ := exists_ne_zero hf
  exact Finset.sum_pos' (fun b _ => Complex.normSq_nonneg _)
    ⟨a, Finset.mem_univ _, Complex.normSq_pos.2 ha⟩

end HMat

/-- `Hilb_{ℤ/2}` (`Vec_{ℤ/2}` with its Hilbert structure, trivial associator): an `HMat` object
with a degree in `ℤ/2` on each vector of its orthonormal basis. -/
structure GMat where
  /-- The underlying Hilbert space. -/
  X : HMat
  /-- The degree of each basis vector. -/
  deg : X.ι → ZMod 2

namespace GMat

/-- The degree-preserving matrices. -/
def graded (X Y : GMat) : Submodule ℂ (X.X ⟶ Y.X) where
  carrier := {f | ∀ a b, X.deg a ≠ Y.deg b → f a b = 0}
  add_mem' {f g} hf hg a b h := by
    rw [HMat.add_apply, hf a b h, hg a b h, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c f hf a b h := by
    rw [HMat.smul_apply, hf a b h, mul_zero]

/-- The degree-preserving matrices as morphisms. -/
scoped instance : Category GMat where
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

variable {X Y Z : GMat}

/-- A morphism vanishes between basis vectors of different degrees. -/
theorem hom_zero (f : X ⟶ Y) {a : X.X.ι} {b : Y.X.ι} (h : X.deg a ≠ Y.deg b) : f.1 a b = 0 :=
  f.2 a b h

/-- The matrix of a composite. -/
@[simp] theorem comp_val (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = f.1 ≫ g.1 := rfl
/-- The matrix of the identity. -/
@[simp] theorem id_val (X : GMat) : (𝟙 X : X ⟶ X).1 = 𝟙 X.X := rfl

/-- Morphisms add as matrices. -/
scoped instance (X Y : GMat) : AddCommGroup (X ⟶ Y) := inferInstanceAs (AddCommGroup (graded X Y))

/-- Morphisms are scaled as matrices. -/
scoped instance (X Y : GMat) : Module ℂ (X ⟶ Y) := inferInstanceAs (Module ℂ (graded X Y))

/-- The matrix of a sum. -/
@[simp] theorem add_val (f g : X ⟶ Y) : (f + g).1 = f.1 + g.1 := rfl
/-- The matrix of a scalar multiple. -/
@[simp] theorem smul_val (c : ℂ) (f : X ⟶ Y) : (c • f).1 = c • f.1 := rfl

/-- Composition is bilinear. -/
scoped instance : Preadditive GMat where
  add_comp _ _ _ f f' g := Subtype.ext (by
    rw [comp_val, add_val, add_val, comp_val, comp_val]
    exact Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ f g g' := Subtype.ext (by
    rw [comp_val, add_val, add_val, comp_val, comp_val]
    exact Preadditive.comp_add _ _ _ _ _ _)

/-- Composition is `ℂ`-bilinear. -/
scoped instance : Linear ℂ GMat where
  smul_comp _ _ _ c f g := Subtype.ext (by
    rw [comp_val, smul_val, smul_val, comp_val]
    exact Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ f c g := Subtype.ext (by
    rw [comp_val, smul_val, smul_val, comp_val]
    exact Linear.comp_smul _ _ _ _ _ _)

/-- The matrix of a finite sum. -/
theorem sum_val {J : Type*} (s : Finset J) (g : J → (X ⟶ Y)) :
    (∑ j ∈ s, g j).1 = ∑ j ∈ s, (g j).1 :=
  map_sum (graded X Y).subtype g s

/-- The tensor product, degrees adding. -/
abbrev tensorObj (X Y : GMat) : GMat := ⟨HMat.tensorObj X.X Y.X, fun p => X.deg p.1 + Y.deg p.2⟩

/-- The unit, in degree `0`. -/
abbrev unitObj : GMat := ⟨HMat.unitObj, fun _ => 0⟩

/-- A degree-preserving map of labels gives a graded permutation matrix. -/
theorem perm_mem (e : X.X.ι → Y.X.ι) (he : ∀ a, Y.deg (e a) = X.deg a) :
    HMat.perm e ∈ graded X Y := fun a b h => by
  simp only [HMat.perm]
  rw [if_neg]
  rintro rfl
  exact h (he a).symm

/-- The isomorphism of a degree-preserving bijection of labels. -/
def permIso (e : X.X.ι → Y.X.ι) (e' : Y.X.ι → X.X.ι) (h₁ : ∀ x, e' (e x) = x)
    (h₂ : ∀ y, e (e' y) = y) (he : ∀ a, Y.deg (e a) = X.deg a) : X ≅ Y where
  hom := ⟨HMat.perm e, perm_mem e he⟩
  inv := ⟨HMat.perm e', perm_mem e' fun b => by
    have := he (e' b)
    rw [h₂] at this
    exact this.symm⟩
  hom_inv_id := Subtype.ext (HMat.permIso e e' h₁ h₂).hom_inv_id
  inv_hom_id := Subtype.ext (HMat.permIso e e' h₁ h₂).inv_hom_id

/-- The Kronecker product of graded matrices is graded. -/
theorem kron_mem {X Y X' Y' : GMat} (f : X ⟶ Y) (g : X' ⟶ Y') :
    HMat.kron f.1 g.1 ∈ graded (tensorObj X X') (tensorObj Y Y') := fun p q h => by
  rw [HMat.kron_apply]
  by_cases h₁ : X.deg p.1 = Y.deg q.1
  · rw [hom_zero g fun h₂ => h (by
      change X.deg p.1 + X'.deg p.2 = Y.deg q.1 + Y'.deg q.2
      rw [h₁, h₂]), mul_zero]
  · rw [hom_zero f h₁, zero_mul]

/-- The graded Kronecker tensor product with the trivial associator. -/
scoped instance : MonoidalCategoryStruct GMat where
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

/-- `GMat` is monoidal, every axiom read off `HMat`. -/
scoped instance : MonoidalCategory GMat where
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

/-- Whiskering is additive. -/
scoped instance : MonoidalPreadditive GMat where
  whiskerLeft_zero {X Y Z} := Subtype.ext (MonoidalPreadditive.whiskerLeft_zero (X := X.X)
    (Y := Y.X) (Z := Z.X))
  zero_whiskerRight {X Y Z} := Subtype.ext (MonoidalPreadditive.zero_whiskerRight (X := X.X)
    (Y := Y.X) (Z := Z.X))
  whiskerLeft_add {X _ _} f g :=
    Subtype.ext (MonoidalPreadditive.whiskerLeft_add (X := X.X) f.1 g.1)
  add_whiskerRight {X _ _} f g :=
    Subtype.ext (MonoidalPreadditive.add_whiskerRight (X := X.X) f.1 g.1)

/-- Whiskering is `ℂ`-linear. -/
scoped instance : MonoidalLinear ℂ GMat where
  whiskerLeft_smul X _ _ c f := Subtype.ext (MonoidalLinear.whiskerLeft_smul X.X c f.1)
  smul_whiskerRight c _ _ f X := Subtype.ext (MonoidalLinear.smul_whiskerRight c f.1 X.X)

/-- The degree-`g` part of `X`. -/
abbrev part (X : GMat) (g : ZMod 2) : HMat := ⟨{a // X.deg a = g}⟩

/-- A composite of graded matrices sums over one degree only. -/
theorem sum_part (f : X ⟶ Y) (h : Y ⟶ Z) {g : ZMod 2} (a : (part X g).ι) (c : Z.X.ι) :
    ∑ b, f.1 a.1 b * h.1 b c = ∑ b : (part Y g).ι, f.1 a.1 b.1 * h.1 b.1 c := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun b => Y.deg b = g)
    (fun b => f.1 a.1 b * h.1 b c), add_eq_left]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [hom_zero f fun e => b.2 (e.symm.trans a.2), zero_mul]

/-- `X ↦ (X_g)_{g ∈ ℤ/2}`. -/
def toPieces : GMat ⥤ (Discrete (ZMod 2) ⥤ HMat) where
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

/-- `toPieces` is fully faithful. -/
def toPiecesFullyFaithful : toPieces.FullyFaithful where
  preimage {X Y} η := ⟨fun a b => if h : Y.deg b = X.deg a then
      η.app ⟨X.deg a⟩ ⟨a, rfl⟩ ⟨b, h⟩ else 0, fun _ _ h => dif_neg (Ne.symm h)⟩
  map_preimage {X Y} η := by
    ext g a b
    obtain ⟨g⟩ := g
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    have key : ∀ (g' : ZMod 2) (ha : X.deg a = g') (hb : Y.deg b = g'),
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

/-- `toPieces` is full. -/
scoped instance : toPieces.Full := toPiecesFullyFaithful.full

/-- `toPieces` is faithful. -/
scoped instance : toPieces.Faithful := toPiecesFullyFaithful.faithful

/-- Every family of spaces is the family of parts of one graded space. -/
scoped instance : toPieces.EssSurj where
  mem_essImage F := ⟨⟨⟨Σ g : ZMod 2, (F.obj ⟨g⟩).ι⟩, Sigma.fst⟩, ⟨Discrete.natIso fun g =>
    HMat.permIso (X := part ⟨⟨Σ g : ZMod 2, (F.obj ⟨g⟩).ι⟩, Sigma.fst⟩ g.as) (Y := F.obj g)
      (fun p => cast (congrArg (fun g' : ZMod 2 => (F.obj ⟨g'⟩).ι) p.2 :) p.1.2)
      (fun x => ⟨⟨g.as, x⟩, rfl⟩)
      (fun p => Subtype.ext (Sigma.ext p.2.symm (cast_heq _ _)))
      (fun _ => rfl)⟩⟩

/-- `toPieces` is an equivalence. -/
scoped instance : toPieces.IsEquivalence where

/-- Finite products, transported along `toPieces`. -/
scoped instance : HasFiniteProducts GMat :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence toPieces⟩

/-- `GMat` is abelian, transported along `toPieces`. -/
scoped instance : Abelian GMat := abelianOfEquivalence toPieces

/-- Every degree is its own negative in `ℤ/2`. -/
theorem two_deg (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

/-- The coevaluation. -/
def cup (X : GMat) : 𝟙_ GMat ⟶ X ⊗ X := ⟨HMat.cup X.X, fun _ p h => by
  change (if p.1 = p.2 then (1 : ℂ) else 0) = 0
  rw [if_neg]
  intro e
  apply h
  change (0 : ZMod 2) = X.deg p.1 + X.deg p.2
  rw [e, two_deg]⟩

/-- The evaluation. -/
def cap (X : GMat) : X ⊗ X ⟶ 𝟙_ GMat := ⟨HMat.cap X.X, fun p _ h => by
  change (if p.1 = p.2 then (1 : ℂ) else 0) = 0
  rw [if_neg]
  intro e
  apply h
  change X.deg p.1 + X.deg p.2 = (0 : ZMod 2)
  rw [e, two_deg]⟩

/-- Every object is its own dual, by the standard pairing. -/
scoped instance exactPairing (X : GMat) : ExactPairing X X where
  coevaluation' := cup X
  evaluation' := cap X
  coevaluation_evaluation' := Subtype.ext (HMat.exactPairing X.X).coevaluation_evaluation'
  evaluation_coevaluation' := Subtype.ext (HMat.exactPairing X.X).evaluation_coevaluation'

/-- `GMat` is rigid, every object self-dual. -/
scoped instance : RigidCategory GMat where
  rightDual X := ⟨X⟩
  leftDual X := ⟨X⟩

/-- The one-dimensional object in degree `g`. -/
abbrev simpleObj (g : ZMod 2) : GMat := ⟨HMat.unitObj, fun _ => g⟩

/-- The basis vector `e_y : ℂ_{deg y} ⟶ Y`. -/
def basisVec (Y : GMat) (y : Y.X.ι) : simpleObj (Y.deg y) ⟶ Y :=
  ⟨fun _ z => if z = y then 1 else 0, fun _ _ h => if_neg fun e => h (congrArg Y.deg e).symm⟩

/-- Composing after a basis vector picks a row. -/
theorem basisVec_comp_apply {Y W : GMat} (y : Y.X.ι) (f : Y ⟶ W) (u : PUnit.{1})
    (w : W.X.ι) : (basisVec Y y ≫ f).1 u w = f.1 y w := by
  rw [comp_val, HMat.comp_apply]
  simp [basisVec]

/-- A basis vector is a monomorphism. -/
scoped instance mono_basisVec (Y : GMat) (y : Y.X.ι) : Mono (basisVec Y y) :=
  ⟨fun h k hhk => Subtype.ext (HMat.hom_ext fun a u => by
    cases u
    have := congrFun (congrFun (congrArg Subtype.val hhk) a) y
    rw [comp_val, comp_val, HMat.comp_apply, HMat.comp_apply] at this
    simpa [basisVec, HMat.sum_unit] using this)⟩

/-- A basis vector is nonzero. -/
theorem basisVec_ne_zero (Y : GMat) (y : Y.X.ι) : basisVec Y y ≠ 0 := fun h => by
  have h' := congrFun (congrFun (congrArg Subtype.val h) PUnit.unit) y
  change (if y = y then (1 : ℂ) else 0) = 0 at h'
  simp at h'

/-- The identity of `ℂ_g` is nonzero. -/
theorem one_ne_zero_end (g : ZMod 2) : 𝟙 (simpleObj g) ≠ 0 := fun h => by
  have : (1 : ℂ) = 0 := congrFun (congrFun (congrArg Subtype.val h) PUnit.unit) PUnit.unit
  exact one_ne_zero this

/-- The one-dimensional object `ℂ_g` is simple. -/
scoped instance simple_simpleObj (g : ZMod 2) : Simple (simpleObj g) where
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
        let t : simpleObj g ⟶ Y := ⟨fun _ z =>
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

/-- The unit `ℂ₀` is simple. -/
scoped instance : Simple (𝟙_ GMat) := simple_simpleObj 0

/-- Every simple object is `ℂ₀` or `ℂ₁`. -/
theorem exists_iso_simpleObj (X : GMat) [Simple X] : ∃ i : Fin 2, Nonempty (X ≅ simpleObj i) := by
  obtain ⟨x⟩ : Nonempty X.X.ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact id_nonzero X (Subtype.ext (HMat.hom_ext fun a => isEmptyElim a))
  have : IsIso (basisVec X x) := (Simple.mono_isIso_iff_nonzero _).2 (basisVec_ne_zero X x)
  exact ⟨X.deg x, ⟨(asIso (basisVec X x)).symm⟩⟩

/-- The two simple objects are not isomorphic: the rank is `2`. -/
theorem not_iso_simpleObj_one_unit : IsEmpty (simpleObj 1 ≅ 𝟙_ GMat) := ⟨fun e => by
  have h : e.hom = 0 := Subtype.ext (HMat.hom_ext fun _ _ =>
    hom_zero e.hom (show (1 : ZMod 2) ≠ 0 by decide))
  exact one_ne_zero_end 1 (by rw [← e.hom_inv_id, h, Limits.zero_comp])⟩

/-- The bicone exhibiting `X` as `⨁_a ℂ_{deg a}`. -/
def bicone (X : GMat) :
    Bicone fun i : Fin (Fintype.card X.X.ι) => simpleObj (X.deg ((Fintype.equivFin _).symm i))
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

/-- The bicone `bicone X` is a biproduct. -/
theorem isBilimit_bicone (X : GMat) : Nonempty (bicone X).IsBilimit :=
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
/-- `Vec_{ℤ/2}` is a fusion category with the two simple objects `ℂ₀`, `ℂ₁`. -/
scoped instance isFusionCategory : IsFusionCategory ℂ GMat where
  finiteDimensional_hom X Y := by
    have : FiniteDimensional ℂ (X.X ⟶ Y.X) :=
      inferInstanceAs (FiniteDimensional ℂ (Matrix X.X.ι Y.X.ι ℂ))
    exact inferInstanceAs (FiniteDimensional ℂ (graded X Y))
  exists_iso_biproduct_simple X := ⟨Fintype.card X.X.ι, _, fun _ => inferInstance,
    ⟨biproduct.uniqueUpToIso _ (isBilimit_bicone X).some⟩⟩
  exists_simple_representatives := ⟨2, fun i => simpleObj i, fun X _ => exists_iso_simpleObj X⟩
  finrank_end_tensorUnit := by
    have htop : graded (𝟙_ GMat) (𝟙_ GMat) = ⊤ :=
      Submodule.eq_top_iff'.2 fun _ _ _ h => absurd rfl h
    change Module.finrank ℂ (graded (𝟙_ GMat) (𝟙_ GMat)) = 1
    rw [htop, finrank_top]
    change Module.finrank ℂ (Matrix PUnit.{1} PUnit.{1} ℂ) = 1
    simp [Module.finrank_matrix]

/-- The endomorphisms of the unit are the scalars. -/
scoped instance : IsAbsolutelySimple ℂ (𝟙_ GMat) where
  surjective_algebraMap f := ⟨f.1 PUnit.unit PUnit.unit, by
    refine Subtype.ext (HMat.hom_ext fun a b => ?_)
    rw [Algebra.algebraMap_eq_smul_one]
    cases a; cases b
    change f.1 PUnit.unit PUnit.unit * 1 = _
    rw [mul_one]⟩

/-- The scalar of an endomorphism of the unit is its one entry. -/
theorem scalar_eq (g : 𝟙_ GMat ⟶ 𝟙_ GMat) :
    IsAbsolutelySimple.scalar ℂ g = g.1 PUnit.unit PUnit.unit := by
  have h : algebraMap ℂ (End (𝟙_ GMat)) (IsAbsolutelySimple.scalar ℂ g) = g :=
    Classical.choose_spec (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := 𝟙_ GMat) g)
  have := congrFun (congrFun (congrArg Subtype.val h) PUnit.unit) PUnit.unit
  rw [Algebra.algebraMap_eq_smul_one] at this
  change IsAbsolutelySimple.scalar ℂ g * 1 = _ at this
  rwa [mul_one] at this

/-- The conjugate transpose as a dagger on graded matrices. -/
scoped instance : DaggerCategory GMat where
  dagger {X Y} f := ⟨f.1†, fun b a h => by
    rw [HMat.dagger_apply, hom_zero f (Ne.symm h), star_zero]⟩
  dagger_id X := Subtype.ext (DaggerCategory.dagger_id X.X)
  dagger_comp f g := Subtype.ext (DaggerCategory.dagger_comp f.1 g.1)
  dagger_dagger f := Subtype.ext (DaggerCategory.dagger_dagger f.1)

/-- A graded morphism is unitary if its matrix is. -/
theorem isUnitary_of (f : X ⟶ Y) (h : IsUnitary f.1) : IsUnitary f :=
  ⟨Subtype.ext (h.hom_dagger_id), Subtype.ext (h.dagger_hom_id)⟩

/-- The dagger is monoidal and the structure isomorphisms are unitary. -/
scoped instance isDaggerMonoidal : IsDaggerMonoidal GMat where
  dagger_tensorHom f g := Subtype.ext (IsDaggerMonoidal.dagger_tensorHom f.1 g.1)
  isUnitary_associator X Y Z :=
    isUnitary_of _ (IsDaggerMonoidal.isUnitary_associator X.X Y.X Z.X)
  isUnitary_leftUnitor X := isUnitary_of _ (IsDaggerMonoidal.isUnitary_leftUnitor X.X)
  isUnitary_rightUnitor X := isUnitary_of _ (IsDaggerMonoidal.isUnitary_rightUnitor X.X)

/-- `⟨f, f⟩ = Σ_a |f_a|²`. -/
theorem self_comp_dagger_apply (f : 𝟙_ GMat ⟶ X) :
    (f ≫ f†).1 PUnit.unit PUnit.unit = ((∑ a, Complex.normSq (f.1 PUnit.unit a) : ℝ) : ℂ) :=
  HMat.self_comp_dagger_apply (X := X.X) f.1

/-- A nonzero vector has positive squared norm. -/
theorem normSq_sum_pos {f : 𝟙_ GMat ⟶ X} (hf : f ≠ 0) :
    0 < ∑ a, Complex.normSq (f.1 PUnit.unit a) :=
  HMat.normSq_sum_pos (X := X.X) fun e => hf (Subtype.ext e)

/-- `Hilb_{ℤ/2}` is a Hermitian fusion category: the dagger is linear and nondegenerate. -/
scoped instance isHermitianFusionCategory : IsHermitianFusionCategory GMat where
  isFusionCategory := isFusionCategory
  dagger_add f g := Subtype.ext (Matrix.conjTranspose_add f.1 g.1)
  dagger_smul c f := Subtype.ext (Matrix.conjTranspose_smul c f.1)
  nondegenerate {X} f h := by
    by_contra hf
    have h0 := congrFun (congrFun (congrArg Subtype.val (h f)) PUnit.unit) PUnit.unit
    rw [self_comp_dagger_apply] at h0
    exact (normSq_sum_pos hf).ne' (Complex.ofReal_eq_zero.1 h0)

open scoped ComplexOrder in
/-- `Hilb_{ℤ/2}` is a unitary fusion category: `f ≫ f†` is positive for `f ≠ 0`. -/
scoped instance isUnitaryFusionCategory : IsUnitaryFusionCategory GMat where
  positive {X} f hf := by
    rw [scalar_eq, self_comp_dagger_apply]
    exact Complex.zero_lt_real.2 (normSq_sum_pos hf)

end GMat

open scoped GMat

namespace FPDimensionCopy

variable {C : Type*} [Category C] [Abelian C]

/-- In a simple object `S`, a step `a ≤ b` of subobjects with simple quotient `b / a` has
`b / a ≅ S`. -/
lemma nonempty_iso_of_simple_factor (S : C) [Simple S] {a b : Subobject S} (h : a ≤ b)
    [Simple (cokernel (Subobject.ofLE a b h))] :
    Nonempty (cokernel (Subobject.ofLE a b h) ≅ S) := by
  have := (simple_iff_subobject_isSimpleOrder S).mp inferInstance
  have hb : b = ⊤ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top b with hb | hb
    · exfalso
      have hz : IsZero (b : C) :=
        (isZero_zero C).of_iso (Subobject.isoOfEq b ⊥ hb ≪≫ Subobject.botCoeIsoZero)
      exact Simple.not_isZero _ (IsZero.of_epi (cokernel.π (Subobject.ofLE a b h)) hz)
    · exact hb
  obtain ⟨e, _⟩ : ∃ e : S ⟶ cokernel (Subobject.ofLE a b h), Epi e :=
    ⟨inv (⊤ : Subobject S).arrow ≫ (Subobject.isoOfEq ⊤ b hb.symm).hom ≫
      cokernel.π (Subobject.ofLE a b h), inferInstance⟩
  have he : e ≠ 0 := fun he0 => Simple.not_isZero _ (IsZero.of_epi_eq_zero e he0)
  have : Mono e := mono_of_nonzero_from_simple he
  have : IsIso e := isIso_of_mono_of_nonzero he
  exact ⟨(asIso e).symm⟩

/-- In `S`, the quotient `b / a` of `a = ⊥ ≤ b = ⊤` is `S`. -/
noncomputable def cokernelBotTopIso (S : C) {a b : Subobject S} (h : a ≤ b) (ha : a = ⊥)
    (hb : b = ⊤) : cokernel (Subobject.ofLE a b h) ≅ S :=
  cokernelIsoOfEq (((isZero_zero C).of_iso (Subobject.isoOfEq a ⊥ ha ≪≫
      Subobject.botCoeIsoZero)).eq_of_src (Subobject.ofLE a b h) 0) ≪≫
    cokernelZeroIsoTarget ≪≫ Subobject.isoOfEq b ⊤ hb ≪≫ asIso (⊤ : Subobject S).arrow

/-- The counts `#{m | Xₘ₊₁ / Xₘ ≅ L}` of the composition series `0 = X₀ ≤ ⋯ ≤ Xₙ = X`
(simple factors) of `X`, one for each series. -/
def seriesCounts (X L : C) : Set ℕ :=
  {n | ∃ s : RelSeries ({p | p.1 ≤ p.2} : SetRel (Subobject X) (Subobject X)),
    s.head = ⊥ ∧ s.last = ⊤ ∧
    (∀ m : Fin s.length,
      Simple (cokernel (Subobject.ofLE _ _ (s.step m : s m.castSucc ≤ s m.succ)))) ∧
    n = Nat.card {m : Fin s.length //
      Nonempty (cokernel (Subobject.ofLE _ _ (s.step m : s m.castSucc ≤ s m.succ)) ≅ L)}}

/-- The multiplicity of `L` in a Jordan–Hölder series of `X` is one of the counts. -/
lemma multiplicity_mem_seriesCounts {X : C} (L : C) (s : JordanHolderSeries X) :
    s.multiplicity L ∈ seriesCounts X L :=
  ⟨⟨s.length, s.toFun, fun m => (s.step m).1⟩, s.head_eq_bot, s.last_eq_top,
    fun m => (s.step m).2, rfl⟩

/-- On an object with a Jordan–Hölder series, the least count is
`compositionMultiplicity X L`. -/
lemma sInf_seriesCounts_eq_compositionMultiplicity (X L : C)
    (h : Nonempty (JordanHolderSeries X)) :
    ((sInf (seriesCounts X L) : ℕ) : ℕ∞) = compositionMultiplicity X L := by
  obtain ⟨s₀⟩ := h
  unfold compositionMultiplicity
  refine le_antisymm (le_iInf fun s => ENat.natCast_le_natCast.mpr
    (Nat.sInf_le (multiplicity_mem_seriesCounts L s))) ?_
  obtain ⟨r, hh, hl, hs, hn⟩ := Nat.sInf_mem ⟨_, multiplicity_mem_seriesCounts L s₀⟩
  rw [hn]
  exact iInf_le (fun s : JordanHolderSeries X => (s.multiplicity L : ℕ∞))
    ⟨⟨r.length, r.toFun, fun m => ⟨r.step m, hs m⟩⟩, hh, hl⟩

/-- `[X : L]` is the least count over all composition series of `X`, `0` if there is none
(`sInf ∅ = 0` in `ℕ`, `ENat.toNat ⊤ = 0`). -/
lemma jordanHolderMultiplicity_eq_sInf (X L : C) :
    jordanHolderMultiplicity X L = sInf (seriesCounts X L) := by
  unfold jordanHolderMultiplicity
  by_cases h : Nonempty (JordanHolderSeries X)
  · rw [← sInf_seriesCounts_eq_compositionMultiplicity X L h, ENat.toNat_natCast]
  · have : IsEmpty (JordanHolderSeries X) := not_nonempty_iff.mp h
    rw [compositionMultiplicity, iInf_of_empty, ENat.toNat_top]
    refine (Nat.sInf_eq_zero.mpr (Or.inr (Set.eq_empty_of_forall_notMem ?_))).symm
    rintro n ⟨s, hh, hl, hs, -⟩
    exact h ⟨⟨⟨s.length, s.toFun, fun m => ⟨s.step m, hs m⟩⟩, hh, hl⟩⟩

open scoped Classical in
/-- For a simple object `S`, `[S : M] = 1` if `M ≅ S` and `0` otherwise. -/
theorem jordanHolderMultiplicity_simple (S M : C) [Simple S] :
    jordanHolderMultiplicity S M = if Nonempty (S ≅ M) then 1 else 0 := by
  have := (simple_iff_subobject_isSimpleOrder S).mp inferInstance
  rw [jordanHolderMultiplicity_eq_sInf, seriesCounts]
  split_ifs with hSM
  · obtain ⟨eSM⟩ := hSM
    refine le_antisymm (Nat.sInf_le ?m1) (le_csInf ⟨1, ?m1⟩ ?low)
    · refine Set.mem_ofPred.mpr ⟨⟨1, fun m => if m = 0 then ⊥ else ⊤, fun m => ?_⟩, ?_, ?_,
        fun m => ?_, ?_⟩
      · obtain rfl : m = 0 := Subsingleton.elim _ _
        simp
      · show (if (0 : Fin 2) = 0 then ⊥ else ⊤) = (⊥ : Subobject S)
        exact if_pos rfl
      · show (if Fin.last 1 = (0 : Fin 2) then ⊥ else ⊤) = (⊤ : Subobject S)
        exact if_neg (by decide)
      · obtain rfl : m = 0 := Subsingleton.elim _ _
        exact Simple.of_iso (cokernelBotTopIso S _ (by simp) (by simp))
      · refine ((Nat.card_congr (Equiv.subtypeUnivEquiv fun m => ?_)).trans (by simp)).symm
        obtain rfl : m = 0 := Subsingleton.elim _ _
        exact ⟨cokernelBotTopIso S _ (by simp) (by simp) ≪≫ eSM⟩
    · rintro n ⟨s, hh, hl, hs, rfl⟩
      have hall : ∀ m : Fin s.length, Nonempty (cokernel (Subobject.ofLE _ _
          (s.step m : s m.castSucc ≤ s m.succ)) ≅ M) := fun m => by
        have := hs m
        obtain ⟨e⟩ := nonempty_iso_of_simple_factor S (s.step m : s m.castSucc ≤ s m.succ)
        exact ⟨e ≪≫ eSM⟩
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card,
        Fintype.card_fin]
      refine Nat.one_le_iff_ne_zero.mpr fun h0 => bot_ne_top (α := Subobject S) ?_
      rw [← hh, ← hl]
      show s 0 = s (Fin.last _)
      exact congrArg (fun i => s i) (Fin.ext (by rw [Fin.val_zero, Fin.val_last, h0]))
  · refine Nat.sInf_eq_zero.mpr (or_iff_not_imp_right.mpr fun hne => ?_)
    obtain ⟨n, s, hh, hl, hs, -⟩ := Set.nonempty_iff_ne_empty.mpr hne
    refine ⟨s, hh, hl, hs, ?_⟩
    have : IsEmpty {m : Fin s.length // Nonempty (cokernel (Subobject.ofLE _ _
        (s.step m : s m.castSucc ≤ s m.succ)) ≅ M)} := ⟨fun ⟨m, ⟨e⟩⟩ => by
      have := hs m
      obtain ⟨e'⟩ := nonempty_iso_of_simple_factor S (s.step m : s m.castSucc ≤ s m.succ)
      exact hSM ⟨e'.symm ≪≫ e⟩⟩
    exact Nat.card_of_isEmpty.symm

end FPDimensionCopy

namespace GMat

variable {Y Z : GMat}

/-- The entries of an isomorphism onto `ℂ_g` against those of its inverse. -/
theorem iso_entry {g : ZMod 2} (f : Y ≅ simpleObj g) (y y' : Y.X.ι) :
    f.hom.1 y PUnit.unit * f.inv.1 PUnit.unit y' = if y = y' then 1 else 0 := by
  have h := congrFun (congrFun (congrArg Subtype.val f.hom_inv_id) y) y'
  rw [comp_val, HMat.comp_apply, id_val, HMat.id_apply] at h
  rw [← h]
  exact (Fintype.sum_unique (fun u : PUnit.{1} => f.hom.1 y u * f.inv.1 u y')).symm

/-- An object isomorphic to `ℂ_g` has its basis vectors in degree `g`. -/
theorem deg_eq_of_iso {g : ZMod 2} (f : Y ≅ simpleObj g) (y : Y.X.ι) : Y.deg y = g := by
  by_contra h
  have := iso_entry f y y
  rw [hom_zero f.hom h, zero_mul, if_pos rfl] at this
  exact zero_ne_one this

/-- An object isomorphic to `ℂ_g` has exactly one basis vector. -/
@[reducible] def uniqueOfIso {g : ZMod 2} (f : Y ≅ simpleObj g) : Unique Y.X.ι := by
  have hne : Nonempty Y.X.ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := congrFun (congrFun (congrArg Subtype.val f.inv_hom_id) PUnit.unit) PUnit.unit
    rw [comp_val, HMat.comp_apply, id_val, HMat.id_apply, if_pos rfl] at h1
    simp at h1
  refine ⟨⟨Classical.choice hne⟩, fun y => ?_⟩
  by_contra hy
  have hy' : y ≠ Classical.choice hne := hy
  have h0 := iso_entry f y (Classical.choice hne)
  rw [if_neg hy'] at h0
  rcases mul_eq_zero.1 h0 with h | h
  · have := iso_entry f y y
    rw [h, zero_mul, if_pos rfl] at this
    exact zero_ne_one this
  · have := iso_entry f (Classical.choice hne) (Classical.choice hne)
    rw [h, mul_zero, if_pos rfl] at this
    exact zero_ne_one this

/-- A tensor product of objects with one basis vector has one basis vector. -/
scoped instance (Y Z : GMat) [Unique Y.X.ι] [Unique Z.X.ι] : Unique (Y ⊗ Z).X.ι :=
  ⟨⟨(default, default)⟩, fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- Two objects with one basis vector are isomorphic iff the degrees agree. -/
theorem nonempty_iso_iff [Unique Y.X.ι] [Unique Z.X.ι] :
    Nonempty (Y ≅ Z) ↔ Y.deg default = Z.deg default := by
  constructor
  · rintro ⟨e⟩
    by_contra h
    have h1 := congrFun (congrFun (congrArg Subtype.val e.hom_inv_id) default) default
    rw [comp_val, HMat.comp_apply, id_val, HMat.id_apply, if_pos rfl, Fintype.sum_unique,
      hom_zero e.hom h, zero_mul] at h1
    exact zero_ne_one h1
  · intro h
    exact ⟨permIso (fun _ => default) (fun _ => default) (fun _ => Subsingleton.elim _ _)
      (fun _ => Subsingleton.elim _ _) fun a => by rw [Subsingleton.elim a default]; exact h.symm⟩

/-- The hom space between objects with one basis vector. -/
theorem finrank_hom [Unique Y.X.ι] [Unique Z.X.ι] :
    Module.finrank ℂ (Y ⟶ Z) = if Y.deg default = Z.deg default then 1 else 0 := by
  change Module.finrank ℂ (graded Y Z) = _
  split_ifs with h
  · have htop : graded Y Z = ⊤ := Submodule.eq_top_iff'.2 fun _ p q hpq => absurd (by
      rw [Subsingleton.elim p default, Subsingleton.elim q default]; exact h) hpq
    rw [htop, finrank_top]
    change Module.finrank ℂ (Matrix Y.X.ι Z.X.ι ℂ) = 1
    simp [Module.finrank_matrix]
  · have hbot : graded Y Z = ⊥ := (Submodule.eq_bot_iff _).2 fun f hf => HMat.hom_ext
      fun p q => hf p q (by rw [Subsingleton.elim p default, Subsingleton.elim q default]; exact h)
    rw [hbot, finrank_bot]

/-- The simple class of `ℂ_g`. -/
def simpleClass (g : ZMod 2) : SimpleClass GMat :=
  ⟨⟦simpleObj g⟧, Simple.of_iso (Quotient.mk_out (s := isIsomorphicSetoid GMat) (simpleObj g)).some⟩

end GMat

/-- The labelling `Fin 2 ≃ O(Hilb_{ℤ/2})`, `g ↦ [ℂ_g]`. -/
def labelZ2 : Fin 2 ≃ SimpleClass GMat :=
  Equiv.ofBijective (fun g => GMat.simpleClass g) ⟨fun g h hgh => by
      obtain ⟨e⟩ : Nonempty (GMat.simpleObj g ≅ GMat.simpleObj h) :=
        Quotient.exact (congrArg Subtype.val hgh)
      exact GMat.deg_eq_of_iso e PUnit.unit, fun x => by
      have := x.2
      obtain ⟨i, ⟨e⟩⟩ := GMat.exists_iso_simpleObj x.1.out
      exact ⟨i, Subtype.ext ((Quotient.sound
        (⟨e.symm⟩ : Nonempty (GMat.simpleObj i ≅ x.1.out))).trans (Quotient.out_eq x.1))⟩⟩

namespace GMat

/-- The chosen representative of `[ℂ_g]` is isomorphic to `ℂ_g`. -/
def outIso (g : Fin 2) : (labelZ2 g).1.out ≅ simpleObj g :=
  (Quotient.mk_out (s := isIsomorphicSetoid GMat) (simpleObj g)).some

/-- The chosen representative of a simple class has one basis vector. -/
scoped instance (g : Fin 2) : Unique (labelZ2 g).1.out.X.ι := uniqueOfIso (outIso g)

/-- The basis vector of the representative of `[ℂ_g]` has degree `g`. -/
theorem deg_out (g : Fin 2) (p : (labelZ2 g).1.out.X.ι) : (labelZ2 g).1.out.deg p = g :=
  deg_eq_of_iso (outIso g) p

/-- The basis vector of `X_a ⊗ X_b` has degree `a + b`. -/
theorem deg_tensor_out (a b : Fin 2) (p : ((labelZ2 a).1.out ⊗ (labelZ2 b).1.out).X.ι) :
    ((labelZ2 a).1.out ⊗ (labelZ2 b).1.out).deg p = a + b := by
  change (labelZ2 a).1.out.deg p.1 + (labelZ2 b).1.out.deg p.2 = _
  rw [deg_out, deg_out]
  rfl

/-- `X_a ⊗ X_b` is simple. -/
scoped instance (a b : Fin 2) : Simple ((labelZ2 a).1.out ⊗ (labelZ2 b).1.out) :=
  have : Simple (simpleObj (a + b)) := simple_simpleObj (a + b)
  Simple.of_iso (nonempty_iso_iff.2 (deg_tensor_out a b default) :
    Nonempty (_ ≅ simpleObj (a + b))).some

open scoped Classical in
/-- `[X_a ⊗ X_b : X_c] = δ_{c, a + b}`. -/
theorem jordanHolderFusionCoeff_eq (a b c : Fin 2) :
    jordanHolderFusionCoeff (labelZ2 a) (labelZ2 b) (labelZ2 c) = if a + b = c then 1 else 0 := by
  unfold jordanHolderFusionCoeff
  rw [FPDimensionCopy.jordanHolderMultiplicity_simple]
  refine if_congr ?_ rfl rfl
  rw [nonempty_iso_iff, deg_tensor_out, deg_out]
  exact Iff.rfl

/-- Cancellation in `ℤ/2`. -/
theorem z2_cancel (x y : Fin 2) : x + (x + y) = y := by
  revert x y
  decide

/-- `FPdim(X_a) = 1`: the fusion matrix of `X_a` is the permutation `c ↦ a + c`. -/
theorem frobeniusPerronDimSimple_eq (a : Fin 2) : frobeniusPerronDimSimple (labelZ2 a) = 1 := by
  have hsum : ∀ (v : SimpleClass GMat → ℝ) (c : Fin 2), ∑ᶠ j,
      (jordanHolderFusionCoeff (labelZ2 a) j (labelZ2 c) : ℝ) * v j = v (labelZ2 (a + c)) :=
    fun v c => by
    rw [finsum_eq_single _ (labelZ2 (a + c)) fun j hj => by
      obtain ⟨b, rfl⟩ := labelZ2.surjective j
      have hb : a + b ≠ c := fun h => hj (congrArg labelZ2 (by rw [← h, z2_cancel]))
      rw [jordanHolderFusionCoeff_eq, if_neg hb, Nat.cast_zero, zero_mul]]
    rw [jordanHolderFusionCoeff_eq, if_pos (z2_cancel a c), Nat.cast_one, one_mul]
  unfold frobeniusPerronDimSimple Matrix.perronRoot
  refine (congrArg sSup (?_ : _ = ({1} : Set ℝ))).trans (csSup_singleton 1)
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hr, v, hv, h⟩
    have h' : ∀ c, v (labelZ2 (a + c)) = r * v (labelZ2 c) := fun c => (hsum v c).symm.trans (h _)
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hv
    obtain ⟨c, rfl⟩ := labelZ2.surjective x
    have h2 : v (labelZ2 c) = r * r * v (labelZ2 c) := by
      have := h' (a + c)
      rw [z2_cancel, h' c] at this
      rw [mul_assoc]
      exact this
    have hr2 : r * r = 1 :=
      mul_right_cancel₀ (hx : v (labelZ2 c) ≠ 0) (h2.symm.trans (one_mul _).symm)
    rcases mul_self_eq_one_iff.1 hr2 with h1 | h1
    · exact h1
    · exact absurd h1 (by linarith)
  · rintro rfl
    refine ⟨zero_le_one, fun _ => 1, fun h => one_ne_zero (congrFun h (labelZ2 0)), fun l => ?_⟩
    obtain ⟨c, rfl⟩ := labelZ2.surjective l
    rw [hsum, one_mul]

end GMat

/-- The fusion rule of `Vec_{ℤ/2}` on labels `Fin 2`: `N^c_{ab} = 1` iff `c = a + b`. -/
def fusionZ2 (c a b : Fin 2) : ℕ := if c = a + b then 1 else 0

/-- The quantum dimensions `d = (1, 1)` of `Vec_{ℤ/2}`. -/
def qdimZ2 : Fin 2 → ℝ := fun _ => 1

/-- The tetrahedral symbols of `Vec_{ℤ/2}`: `φ s e {(j,j'),(k,k')} = 1` iff `s = j + j' = k + k'`
and `e = j + k = j' + k'`, else `0` (symmetric in the two pairs). -/
def sixjZ2 (s e : Fin 2) : Sym2 (Fin 2 × Fin 2) → ℂ :=
  Sym2.lift ⟨fun x y => if s = x.1 + x.2 ∧ s = y.1 + y.2 ∧ e = x.1 + y.1 ∧ e = x.2 + y.2
      then 1 else 0, fun _ _ => if_congr ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1,
        h3.trans (add_comm _ _), h4.trans (add_comm _ _)⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1,
        h3.trans (add_comm _ _), h4.trans (add_comm _ _)⟩⟩ rfl rfl⟩

/-- `sixjZ2` at a pair of label pairs. -/
@[simp] theorem sixjZ2_mk (s e j j' k k' : Fin 2) : sixjZ2 s e s((j, j'), (k, k')) =
    if s = j + j' ∧ s = k + k' ∧ e = j + k ∧ e = j' + k' then 1 else 0 := rfl

namespace GMat

/-- The vertex map `t^c_{ab} : X_c → X_a ⊗ X_b`, the `1 × 1` matrix `(1)` if `c = a + b`. -/
def vertexZ2 (a b c : Fin 2) : (labelZ2 c).1.out ⟶ (labelZ2 a).1.out ⊗ (labelZ2 b).1.out :=
  ⟨fun _ _ => if c = a + b then 1 else 0, fun p q h => if_neg fun e =>
    h (by rw [deg_out, deg_tensor_out]; exact e)⟩

/-- The one entry of a vertex map. -/
theorem vertexZ2_apply (a b c : Fin 2) (p q) :
    (vertexZ2 a b c).1 p q = if c = a + b then 1 else 0 := rfl

/-- The matrix of the dagger is the conjugate transpose. -/
theorem dagger_val {X Y : GMat} (f : X ⟶ Y) : (f†).1 = f.1† := rfl

/-- The matrix of a right whiskering. -/
theorem whiskerRight_val {X Y : GMat} (f : X ⟶ Y) (Z : GMat) :
    (f ▷ Z).1 = HMat.kron f.1 (𝟙 Z.X) := rfl

/-- The matrix of a left whiskering. -/
theorem whiskerLeft_val (Z : GMat) {X Y : GMat} (f : X ⟶ Y) :
    (Z ◁ f).1 = HMat.kron (𝟙 Z.X) f.1 := rfl

/-- The matrix of the inverse associator. -/
theorem associator_inv_val (X Y Z : GMat) :
    (α_ X Y Z).inv.1 = HMat.perm (HMat.assocInvFun X.X Y.X Z.X) := rfl

end GMat

/-- The fusion rule is the fusion coefficient: `N^c_{ab} = dim Hom(X_c, X_a ⊗ X_b)`. -/
theorem fusionCoeff_eq (a b c : Fin 2) : fusionZ2 c a b =
    fusionCoeff ℂ (labelZ2 a).1.out (labelZ2 b).1.out (labelZ2 c).1.out := by
  change fusionZ2 c a b = Module.finrank ℂ ((labelZ2 c).1.out ⟶ _)
  rw [GMat.finrank_hom, GMat.deg_out, GMat.deg_tensor_out]
  rfl

/-- The fusion rule is multiplicity free. -/
theorem le_one (a b c : Fin 2) : fusionZ2 c a b ≤ 1 := by
  unfold fusionZ2; split_ifs <;> simp

/-- Every simple object is self-dual (`X* = X` in `GMat`). -/
theorem selfDual (a : Fin 2) : Nonempty ((labelZ2 a).1.out ≅ ((labelZ2 a).1.out)ᘁ) :=
  ⟨Iso.refl _⟩

/-- The dimensions are the Frobenius–Perron dimensions `(1, 1)`. -/
theorem qdim_eq (a : Fin 2) : qdimZ2 a = frobeniusPerronDimSimple (labelZ2 a) :=
  (GMat.frobeniusPerronDimSimple_eq a).symm

/-- The symbols vanish off admissible tetrahedra. -/
theorem support (s e j j' k k' : Fin 2) (h : sixjZ2 s e s((j, j'), (k, k')) ≠ 0) :
    fusionZ2 e j k ≠ 0 ∧ fusionZ2 e j' k' ≠ 0 ∧ fusionZ2 j' j s ≠ 0 ∧ fusionZ2 s k k' ≠ 0 := by
  rw [sixjZ2_mk] at h
  split_ifs at h with hc
  · revert hc
    unfold fusionZ2
    revert s e j j' k k'
    decide
  · exact absurd rfl h

/-- The vertex maps `t^c_{ab}` are normalised and in them the F-move on maps
`X_{j'} → (X_j ⊗ X_k) ⊗ X_{k'}` has the coefficients `φ s e {(j,j'),(k,k')} √(d_e d_s)`. -/
theorem sixj : ∃ t : ∀ a b c : Fin 2, (labelZ2 c).1.out ⟶ (labelZ2 a).1.out ⊗ (labelZ2 b).1.out,
    (∀ a b c, fusionZ2 c a b ≠ 0 →
      (t a b c)† ≫ t a b c = ((Real.sqrt (qdimZ2 a * qdimZ2 b / qdimZ2 c) : ℝ) : ℂ) • 𝟙 _) ∧
    ∀ j k k' j' e : Fin 2, t e k' j' ≫ t j k e ▷ _ = ∑ s, (sixjZ2 s e s((j, j'), (k, k')) *
      ((Real.sqrt (qdimZ2 e * qdimZ2 s) : ℝ) : ℂ)) • (t j s j' ≫ _ ◁ t k k' s ≫ (α_ _ _ _).inv) :=
  ⟨GMat.vertexZ2, fun a b c hN => by
      refine Subtype.ext (HMat.hom_ext fun p q => ?_)
      have hc : c = a + b := by
        unfold fusionZ2 at hN
        split_ifs at hN with h
        · exact h
        · exact absurd rfl hN
      simp [GMat.comp_val, HMat.comp_apply, GMat.id_val, HMat.id_apply, GMat.dagger_val,
        HMat.dagger_apply, GMat.vertexZ2_apply, hc, qdimZ2]
      exact Subsingleton.elim p q, fun j k k' j' e => by
      refine Subtype.ext (HMat.hom_ext fun p q => ?_)
      simp only [GMat.comp_val, HMat.comp_apply, GMat.smul_val,
        HMat.smul_apply, GMat.whiskerRight_val, GMat.whiskerLeft_val, GMat.associator_inv_val,
        HMat.kron_apply, HMat.id_apply, HMat.perm, GMat.vertexZ2_apply, Fintype.sum_unique,
        eq_iff_true_of_subsingleton, if_true, qdimZ2, mul_one, Real.sqrt_one, Complex.ofReal_one,
        Fin.sum_univ_two, sixjZ2_mk, GMat.add_val, HMat.add_apply]
      clear p q
      fin_cases j <;> fin_cases k <;> fin_cases k' <;> fin_cases j' <;> fin_cases e <;>
        simp⟩

/-- The vertex maps `t^c_{ab}` are normalised by `t ≫ t† = √(d_a d_b / d_c) • 𝟙` on `X_c`, and in
them the F-move on maps `X_{j'} → (X_j ⊗ X_k) ⊗ X_{k'}` has the coefficients
`φ s e {(j,j'),(k,k')} √(d_e d_s)`. -/
theorem sixj' : ∃ t : ∀ a b c : Fin 2, (labelZ2 c).1.out ⟶ (labelZ2 a).1.out ⊗ (labelZ2 b).1.out,
    (∀ a b c, fusionZ2 c a b ≠ 0 →
      t a b c ≫ (t a b c)† = ((Real.sqrt (qdimZ2 a * qdimZ2 b / qdimZ2 c) : ℝ) : ℂ) • 𝟙 _) ∧
    ∀ j k k' j' e : Fin 2, t e k' j' ≫ t j k e ▷ _ = ∑ s, (sixjZ2 s e s((j, j'), (k, k')) *
      ((Real.sqrt (qdimZ2 e * qdimZ2 s) : ℝ) : ℂ)) • (t j s j' ≫ _ ◁ t k k' s ≫ (α_ _ _ _).inv) :=
  ⟨GMat.vertexZ2, fun a b c hN => by
      refine Subtype.ext (HMat.hom_ext fun p q => ?_)
      have hc : c = a + b := by
        unfold fusionZ2 at hN
        split_ifs at hN with h
        · exact h
        · exact absurd rfl hN
      simp [GMat.comp_val, HMat.comp_apply, GMat.id_val, HMat.id_apply, GMat.dagger_val,
        HMat.dagger_apply, GMat.vertexZ2_apply, hc, qdimZ2]
      exact Subsingleton.elim p q, fun j k k' j' e => by
      refine Subtype.ext (HMat.hom_ext fun p q => ?_)
      simp only [GMat.comp_val, HMat.comp_apply, GMat.smul_val,
        HMat.smul_apply, GMat.whiskerRight_val, GMat.whiskerLeft_val, GMat.associator_inv_val,
        HMat.kron_apply, HMat.id_apply, HMat.perm, GMat.vertexZ2_apply, Fintype.sum_unique,
        eq_iff_true_of_subsingleton, if_true, qdimZ2, mul_one, Real.sqrt_one, Complex.ofReal_one,
        Fin.sum_univ_two, sixjZ2_mk, GMat.add_val, HMat.add_apply]
      clear p q
      fin_cases j <;> fin_cases k <;> fin_cases k' <;> fin_cases j' <;> fin_cases e <;>
        simp⟩

/-- `Hilb_{ℤ/2}` has exactly two simple classes, labelled by the elements of `ℤ/2`. -/
theorem card_simpleClass : Nat.card (SimpleClass GMat) = 2 := by
  rw [← Nat.card_congr labelZ2, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The simple objects fuse by the group law: `X_a ⊗ X_b ≅ X_{a + b}`. -/
theorem tensor_iso (a b : Fin 2) :
    Nonempty ((labelZ2 a).1.out ⊗ (labelZ2 b).1.out ≅ (labelZ2 (a + b)).1.out) :=
  GMat.nonempty_iso_iff.2 (by rw [GMat.deg_tensor_out, GMat.deg_out])

/-- The symbols are not the constant `1`: `φ 1 0 {(0,0),(0,0)} = 0`. -/
theorem sixjZ2_ne_one : sixjZ2 1 0 s(((0 : Fin 2), (0 : Fin 2)), (0, 0)) = 0 := by
  rw [sixjZ2_mk, if_neg (by decide)]

namespace HMat

/-- `Vec_ℂ` is a Hermitian fusion category: the dagger is linear and nondegenerate. -/
scoped instance isHermitianFusionCategory : IsHermitianFusionCategory HMat where
  isFusionCategory := isFusionCategory
  dagger_add f g := Matrix.conjTranspose_add (show Matrix _ _ ℂ from f) g
  dagger_smul c f := Matrix.conjTranspose_smul c (show Matrix _ _ ℂ from f)
  nondegenerate {X} f h := by
    by_contra hf
    have h0 := congrFun (congrFun (h f) PUnit.unit) PUnit.unit
    rw [self_comp_dagger_apply] at h0
    exact (normSq_sum_pos hf).ne' (Complex.ofReal_eq_zero.1 h0)

open scoped ComplexOrder in
/-- `Vec_ℂ` is a unitary fusion category: `f ≫ f†` is positive for `f ≠ 0`. -/
scoped instance isUnitaryFusionCategory : IsUnitaryFusionCategory HMat where
  positive {X} f hf := by
    rw [scalar_eq, self_comp_dagger_apply]
    exact Complex.zero_lt_real.2 (normSq_sum_pos hf)

/-- The simple class of the unit. -/
def unitClass : SimpleClass HMat :=
  ⟨⟦𝟙_ HMat⟧, Simple.of_iso (Quotient.mk_out (s := isIsomorphicSetoid HMat) (𝟙_ HMat)).some⟩

/-- The labelling `Fin 1 ≃ O(Vec_ℂ)`: the one simple class is the unit's. -/
def labelOne : Fin 1 ≃ SimpleClass HMat :=
  Equiv.ofBijective (fun _ => unitClass) ⟨fun a b _ => Subsingleton.elim a b, fun x => by
    have := x.2
    obtain ⟨e⟩ := nonempty_iso_unit x.1.out
    exact ⟨0, Subtype.ext ((Quotient.sound
      (⟨e.symm⟩ : Nonempty (𝟙_ HMat ≅ x.1.out))).trans (Quotient.out_eq x.1))⟩⟩

/-- The chosen representative of the unit class is isomorphic to the unit. -/
def outIsoOne (a : Fin 1) : (labelOne a).1.out ≅ 𝟙_ HMat :=
  (Quotient.mk_out (s := isIsomorphicSetoid HMat) (𝟙_ HMat)).some

/-- The entries of an isomorphism onto the unit against those of its inverse. -/
theorem iso_entry {Y : HMat} (f : Y ≅ 𝟙_ HMat) (y y' : Y.ι) :
    f.hom y PUnit.unit * f.inv PUnit.unit y' = if y = y' then 1 else 0 := by
  have h := congrFun (congrFun f.hom_inv_id y) y'
  rw [comp_apply, id_apply] at h
  rw [← h]
  exact (Fintype.sum_unique (fun u : PUnit.{1} => f.hom y u * f.inv u y')).symm

/-- An object isomorphic to the unit has exactly one basis vector. -/
@[reducible] def uniqueOfIso {Y : HMat} (f : Y ≅ 𝟙_ HMat) : Unique Y.ι := by
  have hne : Nonempty Y.ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := congrFun (congrFun f.inv_hom_id PUnit.unit) PUnit.unit
    rw [comp_apply, id_apply, if_pos rfl] at h1
    simp at h1
  refine ⟨⟨Classical.choice hne⟩, fun y => ?_⟩
  by_contra hy
  have hy' : y ≠ Classical.choice hne := hy
  have h0 := iso_entry f y (Classical.choice hne)
  rw [if_neg hy'] at h0
  rcases mul_eq_zero.1 h0 with h | h
  · have := iso_entry f y y
    rw [h, zero_mul, if_pos rfl] at this
    exact zero_ne_one this
  · have := iso_entry f (Classical.choice hne) (Classical.choice hne)
    rw [h, mul_zero, if_pos rfl] at this
    exact zero_ne_one this

/-- The representative of the unit class has one basis vector. -/
scoped instance (a : Fin 1) : Unique (labelOne a).1.out.ι := uniqueOfIso (outIsoOne a)

/-- A tensor product of objects with one basis vector has one basis vector. -/
scoped instance (Y Z : HMat) [Unique Y.ι] [Unique Z.ι] : Unique (Y ⊗ Z).ι :=
  ⟨⟨(default, default)⟩, fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- The unit has one basis vector. -/
scoped instance : Unique (𝟙_ HMat).ι := inferInstanceAs (Unique PUnit.{1})

/-- Two objects with one basis vector are isomorphic. -/
def isoOfUnique (Y Z : HMat) [Unique Y.ι] [Unique Z.ι] : Y ≅ Z :=
  permIso (fun _ => default) (fun _ => default) (fun _ => Subsingleton.elim _ _)
    (fun _ => Subsingleton.elim _ _)

/-- The hom space between objects with one basis vector is a line. -/
theorem finrank_hom (Y Z : HMat) [Unique Y.ι] [Unique Z.ι] : Module.finrank ℂ (Y ⟶ Z) = 1 := by
  change Module.finrank ℂ (Matrix Y.ι Z.ι ℂ) = 1
  simp [Module.finrank_matrix]

/-- `X_0 ⊗ X_0` is simple. -/
scoped instance (a b : Fin 1) : Simple ((labelOne a).1.out ⊗ (labelOne b).1.out) :=
  Simple.of_iso (isoOfUnique _ (𝟙_ HMat))

open scoped Classical in
/-- `[X_0 ⊗ X_0 : X_0] = 1`. -/
theorem jordanHolderFusionCoeff_eq (a b c : Fin 1) :
    jordanHolderFusionCoeff (labelOne a) (labelOne b) (labelOne c) = 1 := by
  unfold jordanHolderFusionCoeff
  rw [FPDimensionCopy.jordanHolderMultiplicity_simple, if_pos ⟨isoOfUnique _ _⟩]

/-- `FPdim(X_0) = 1`. -/
theorem frobeniusPerronDimSimple_eq (a : Fin 1) : frobeniusPerronDimSimple (labelOne a) = 1 := by
  have hsum : ∀ (v : SimpleClass HMat → ℝ) (c : Fin 1), ∑ᶠ j,
      (jordanHolderFusionCoeff (labelOne a) j (labelOne c) : ℝ) * v j = v (labelOne c) :=
    fun v c => by
    rw [finsum_eq_single _ (labelOne c) fun j hj => by
      obtain ⟨b, rfl⟩ := labelOne.surjective j
      exact absurd (congrArg labelOne (Subsingleton.elim b c)) hj]
    rw [jordanHolderFusionCoeff_eq, Nat.cast_one, one_mul]
  unfold frobeniusPerronDimSimple Matrix.perronRoot
  refine (congrArg sSup (?_ : _ = ({1} : Set ℝ))).trans (csSup_singleton 1)
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hr, v, hv, h⟩
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hv
    obtain ⟨c, rfl⟩ := labelOne.surjective x
    have h2 : v (labelOne c) = r * v (labelOne c) := (hsum v c).symm.trans (h _)
    exact (mul_right_cancel₀ (hx : v (labelOne c) ≠ 0) (h2.symm.trans (one_mul _).symm))
  · rintro rfl
    refine ⟨zero_le_one, fun _ => 1, fun h => one_ne_zero (congrFun h (labelOne 0)), fun l => ?_⟩
    obtain ⟨c, rfl⟩ := labelOne.surjective l
    rw [hsum, one_mul]

/-- The vertex map `t : X_0 → X_0 ⊗ X_0`, the `1 × 1` matrix `(1)`. -/
def vertexOne (a b c : Fin 1) : (labelOne c).1.out ⟶ (labelOne a).1.out ⊗ (labelOne b).1.out :=
  ofMat fun _ _ => 1

end HMat

/-- Rank one: the fusion rule `1` is the fusion coefficient `dim Hom(𝟙, 𝟙 ⊗ 𝟙) = 1`. -/
theorem one_fusionCoeff_eq (a b c : Fin 1) : (fun _ _ _ : Fin 1 => (1 : ℕ)) c a b =
    fusionCoeff ℂ (HMat.labelOne a).1.out (HMat.labelOne b).1.out (HMat.labelOne c).1.out :=
  (HMat.finrank_hom _ _).symm

/-- Rank one: the dimension `1` is the Frobenius–Perron dimension of the unit. -/
theorem one_qdim_eq (a : Fin 1) :
    (fun _ : Fin 1 => (1 : ℝ)) a = frobeniusPerronDimSimple (HMat.labelOne a) :=
  (HMat.frobeniusPerronDimSimple_eq a).symm

/-- Rank one: the unit is self-dual. -/
theorem one_selfDual (a : Fin 1) :
    Nonempty ((HMat.labelOne a).1.out ≅ ((HMat.labelOne a).1.out)ᘁ) :=
  ⟨Iso.refl _⟩

/-- Rank one: with the unit vertex map, the F-move coefficient is the symbol `1`. -/
theorem one_sixj : ∃ t : ∀ a b c : Fin 1,
    (HMat.labelOne c).1.out ⟶ (HMat.labelOne a).1.out ⊗ (HMat.labelOne b).1.out,
    (∀ a b c, (fun _ _ _ : Fin 1 => (1 : ℕ)) c a b ≠ 0 →
      (t a b c)† ≫ t a b c = ((Real.sqrt ((fun _ : Fin 1 => (1 : ℝ)) a *
        (fun _ : Fin 1 => (1 : ℝ)) b / (fun _ : Fin 1 => (1 : ℝ)) c) : ℝ) : ℂ) • 𝟙 _) ∧
    ∀ j k k' j' e : Fin 1, t e k' j' ≫ t j k e ▷ _ = ∑ s,
      ((fun _ _ _ => (1 : ℂ)) s e s((j, j'), (k, k')) *
      ((Real.sqrt ((fun _ : Fin 1 => (1 : ℝ)) e * (fun _ : Fin 1 => (1 : ℝ)) s) : ℝ) : ℂ)) •
        (t j s j' ≫ _ ◁ t k k' s ≫ (α_ _ _ _).inv) :=
  ⟨HMat.vertexOne, fun a b c _ => by
      ext p q
      rw [HMat.comp_apply, HMat.smul_apply, HMat.id_apply, if_pos (Subsingleton.elim p q)]
      simp only [HMat.dagger_apply, Fintype.sum_unique]
      simp [HMat.vertexOne, HMat.ofMat], fun j k k' j' e => by
      ext p q
      rw [Fin.sum_univ_one, HMat.smul_apply, HMat.comp_apply, HMat.comp_apply]
      simp only [HMat.comp_apply, HMat.whiskerRight_def, HMat.whiskerLeft_def,
        HMat.associator_inv, HMat.kron_apply, HMat.id_apply, HMat.perm, Fintype.sum_unique,
        eq_iff_true_of_subsingleton, if_true]
      simp [HMat.vertexOne, HMat.ofMat]⟩

/-- Rank one: the unit vertex map is normalised by `t ≫ t† = 1 • 𝟙` on `X_0`, and with it the
F-move coefficient is the symbol `1`. -/
theorem one_sixj' : ∃ t : ∀ a b c : Fin 1,
    (HMat.labelOne c).1.out ⟶ (HMat.labelOne a).1.out ⊗ (HMat.labelOne b).1.out,
    (∀ a b c, (fun _ _ _ : Fin 1 => (1 : ℕ)) c a b ≠ 0 →
      t a b c ≫ (t a b c)† = ((Real.sqrt ((fun _ : Fin 1 => (1 : ℝ)) a *
        (fun _ : Fin 1 => (1 : ℝ)) b / (fun _ : Fin 1 => (1 : ℝ)) c) : ℝ) : ℂ) • 𝟙 _) ∧
    ∀ j k k' j' e : Fin 1, t e k' j' ≫ t j k e ▷ _ = ∑ s,
      ((fun _ _ _ => (1 : ℂ)) s e s((j, j'), (k, k')) *
      ((Real.sqrt ((fun _ : Fin 1 => (1 : ℝ)) e * (fun _ : Fin 1 => (1 : ℝ)) s) : ℝ) : ℂ)) •
        (t j s j' ≫ _ ◁ t k k' s ≫ (α_ _ _ _).inv) :=
  ⟨HMat.vertexOne, fun a b c _ => by
      ext p q
      rw [HMat.comp_apply, HMat.smul_apply, HMat.id_apply, if_pos (Subsingleton.elim p q)]
      simp only [HMat.dagger_apply, Fintype.sum_unique]
      simp [HMat.vertexOne, HMat.ofMat], fun j k k' j' e => by
      ext p q
      rw [Fin.sum_univ_one, HMat.smul_apply, HMat.comp_apply, HMat.comp_apply]
      simp only [HMat.comp_apply, HMat.whiskerRight_def, HMat.whiskerLeft_def,
        HMat.associator_inv, HMat.kron_apply, HMat.id_apply, HMat.perm, Fintype.sum_unique,
        eq_iff_true_of_subsingleton, if_true]
      simp [HMat.vertexOne, HMat.ofMat]⟩

/-- `Vec_ℂ` has exactly one simple class, the unit's. -/
theorem card_simpleClass_one : Nat.card (SimpleClass HMat) = 1 := by
  rw [← Nat.card_congr HMat.labelOne, Nat.card_eq_fintype_card, Fintype.card_fin]

end HilbZ2
