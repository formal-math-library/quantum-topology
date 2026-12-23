/-
The structure morphisms of the canonical Frobenius algebra in `C ⊠ Cᵒᵖ` and their laws.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Monoidal
import Canon.Lemmas.DeligneProduct.LinearProductMap
import Canon.Lemmas.TensorCat.TraceCasimir

/-!
# The canonical Frobenius algebra of a semisimple spherical category

For a finite splitting family `S` of a semisimple spherical category `C` over `k`, the object
`⊕ᵢ (S i, op (S i))` of `C ⊠ Cᵒᵖ` carries a multiplication, a unit, a comultiplication and a
counit, each entry of which is a multiple of a Casimir element of the trace pairing.

* `TensorCat.BoxOp.diagonal`: the object.
* `TensorCat.BoxOp.diagonalOne`, `diagonalMul`, `diagonalCounit`, `diagonalComul`: the
  morphisms.
* `TensorCat.BoxOp.one_diagonalMul`, `diagonalMul_one`, `diagonalMul_assoc`,
  `diagonalComul_counit_left`, `diagonalComul_counit_right`, `diagonalComul_assoc`,
  `diagonalMul_diagonalComul_left`, `diagonalMul_diagonalComul_right`: the laws.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory Opposite StateSum
open scoped TensorProduct

attribute [local instance] CategoryTheory.Linear.opLinear
  TensorCat.BoxOp.monoidalPreadditive_op TensorCat.BoxOp.monoidalLinear_op

namespace TensorCat.BoxOp

section Entries

variable {A : Type u} [Category.{v} A] [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A]

attribute [local instance] Mat_.instMonoidalCategoryStruct_canon
  Mat_.instMonoidalCategory_canon

/-- An entry of a composite that starts with a right whiskering. -/
theorem whiskerRight_comp_apply {M M' N K : Mat_ A} (F : M ⟶ M') (G : M' ⊗ N ⟶ K) (i : M.ι)
    (j : N.ι) (l : K.ι) :
    (F ▷ N ≫ G : M ⊗ N ⟶ K) (i, j) l = ∑ r, F i r ▷ N.X j ≫ G (r, j) l := by
  refine (Mat_.comp_apply _ _ _ _).trans ((Fintype.sum_prod_type _).trans ?_)
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [Mat_.whiskerRight_apply_self]
  · intro j' _ hj'
    rw [Mat_.whiskerRight_apply_of_ne _ _ _ _ (Ne.symm hj'), Limits.zero_comp]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- An entry of a composite that starts with a left whiskering. -/
theorem whiskerLeft_comp_apply {M N N' K : Mat_ A} (F : N ⟶ N') (G : M ⊗ N' ⟶ K) (i : M.ι)
    (j : N.ι) (l : K.ι) :
    (M ◁ F ≫ G : M ⊗ N ⟶ K) (i, j) l = ∑ r, M.X i ◁ F j r ≫ G (i, r) l := by
  refine (Mat_.comp_apply _ _ _ _).trans ((Fintype.sum_prod_type _).trans ?_)
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Mat_.whiskerLeft_apply_self]
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Mat_.whiskerLeft_apply_of_ne _ _ (Ne.symm hi'), Limits.zero_comp]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- An entry of a composite that ends with a right whiskering. -/
theorem comp_whiskerRight_apply {K M M' N : Mat_ A} (G : K ⟶ M ⊗ N) (F : M ⟶ M') (l : K.ι)
    (i : M'.ι) (j : N.ι) :
    (G ≫ F ▷ N : K ⟶ M' ⊗ N) l (i, j) = ∑ r, G l (r, j) ≫ F r i ▷ N.X j := by
  refine (Mat_.comp_apply _ _ _ _).trans ((Fintype.sum_prod_type _).trans ?_)
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [Mat_.whiskerRight_apply_self]
  · intro j' _ hj'
    rw [Mat_.whiskerRight_apply_of_ne _ _ _ _ hj', Limits.comp_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- An entry of a composite that ends with a left whiskering. -/
theorem comp_whiskerLeft_apply {K M N N' : Mat_ A} (G : K ⟶ M ⊗ N) (F : N ⟶ N') (l : K.ι)
    (i : M.ι) (j : N'.ι) :
    (G ≫ M ◁ F : K ⟶ M ⊗ N') l (i, j) = ∑ r, G l (i, r) ≫ M.X i ◁ F r j := by
  refine (Mat_.comp_apply _ _ _ _).trans ((Fintype.sum_prod_type _).trans ?_)
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Mat_.whiskerLeft_apply_self]
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Mat_.whiskerLeft_apply_of_ne _ _ hi', Limits.comp_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

omit [MonoidalPreadditive A] in
/-- An entry of a composite that starts with an associator. -/
theorem associator_hom_comp_apply {M N P K : Mat_ A} (G : M ⊗ (N ⊗ P) ⟶ K) (i : M.ι) (j : N.ι)
    (m : P.ι) (l : K.ι) :
    ((α_ M N P).hom ≫ G : (M ⊗ N) ⊗ P ⟶ K) ((i, j), m) l =
      (α_ (M.X i) (N.X j) (P.X m)).hom ≫ G (i, (j, m)) l := by
  rw [Mat_.associator_hom_def]
  exact Mat_.mono_comp_apply (M := Mat_.tensorObj (Mat_.tensorObj M N) P)
    (N := Mat_.tensorObj M (Mat_.tensorObj N P)) _ _ G ((i, j), m) l

omit [MonoidalPreadditive A] in
/-- An entry of a composite that starts with an inverse associator. -/
theorem associator_inv_comp_apply {M N P K : Mat_ A} (G : (M ⊗ N) ⊗ P ⟶ K) (i : M.ι) (j : N.ι)
    (m : P.ι) (l : K.ι) :
    ((α_ M N P).inv ≫ G : M ⊗ (N ⊗ P) ⟶ K) (i, (j, m)) l =
      (α_ (M.X i) (N.X j) (P.X m)).inv ≫ G ((i, j), m) l := by
  rw [Mat_.associator_inv_def]
  exact Mat_.mono_comp_apply (M := Mat_.tensorObj M (Mat_.tensorObj N P))
    (N := Mat_.tensorObj (Mat_.tensorObj M N) P) _ _ G (i, (j, m)) l

omit [MonoidalPreadditive A] in
/-- An entry of a composite that ends with an associator. -/
theorem comp_associator_hom_apply {K M N P : Mat_ A} (G : K ⟶ (M ⊗ N) ⊗ P) (l : K.ι) (i : M.ι)
    (j : N.ι) (m : P.ι) :
    (G ≫ (α_ M N P).hom : K ⟶ M ⊗ (N ⊗ P)) l (i, (j, m)) =
      G l ((i, j), m) ≫ (α_ (M.X i) (N.X j) (P.X m)).hom := by
  rw [Mat_.associator_hom_def]
  exact Mat_.comp_mono_apply (M := (M ⊗ N) ⊗ P) (N := M ⊗ (N ⊗ P)) G _
    (Equiv.prodAssoc M.ι N.ι P.ι).injective _ l ((i, j), m)

omit [MonoidalPreadditive A] in
/-- An entry of an associator followed by a left whiskering, in a diagonal block. -/
theorem associator_hom_whiskerLeft_apply_self {M N P N' : Mat_ A} (F : N ⊗ P ⟶ N') (i : M.ι)
    (r : N.ι) (j : P.ι) (b : N'.ι) :
    ((α_ M N P).hom ≫ M ◁ F : (M ⊗ N) ⊗ P ⟶ M ⊗ N') ((i, r), j) (i, b) =
      (α_ (M.X i) (N.X r) (P.X j)).hom ≫ M.X i ◁ F (r, j) b := by
  rw [associator_hom_comp_apply]
  exact congrArg (_ ≫ ·) (Mat_.whiskerLeft_apply_self M F i (r, j) b)

/-- An entry of an associator followed by a left whiskering, off the diagonal blocks. -/
theorem associator_hom_whiskerLeft_apply_of_ne {M N P N' : Mat_ A} (F : N ⊗ P ⟶ N')
    {i i' : M.ι} (h : i ≠ i') (r : N.ι) (j : P.ι) (b : N'.ι) :
    ((α_ M N P).hom ≫ M ◁ F : (M ⊗ N) ⊗ P ⟶ M ⊗ N') ((i, r), j) (i', b) = 0 := by
  rw [associator_hom_comp_apply]
  exact (congrArg (_ ≫ ·) (Mat_.whiskerLeft_apply_of_ne M F h (r, j) b)).trans Limits.comp_zero

omit [MonoidalPreadditive A] in
/-- An entry of an inverse associator followed by a right whiskering, in a diagonal block. -/
theorem associator_inv_whiskerRight_apply_self {M N P M' : Mat_ A} (F : M ⊗ N ⟶ M') (i : M.ι)
    (r : N.ι) (b : P.ι) (a : M'.ι) :
    ((α_ M N P).inv ≫ F ▷ P : M ⊗ (N ⊗ P) ⟶ M' ⊗ P) (i, (r, b)) (a, b) =
      (α_ (M.X i) (N.X r) (P.X b)).inv ≫ F (i, r) a ▷ P.X b := by
  rw [associator_inv_comp_apply]
  exact congrArg (_ ≫ ·) (Mat_.whiskerRight_apply_self F P (i, r) a b)

/-- An entry of an inverse associator followed by a right whiskering, off the diagonal blocks. -/
theorem associator_inv_whiskerRight_apply_of_ne {M N P M' : Mat_ A} (F : M ⊗ N ⟶ M') (i : M.ι)
    (r : N.ι) {b b' : P.ι} (h : b ≠ b') (a : M'.ι) :
    ((α_ M N P).inv ≫ F ▷ P : M ⊗ (N ⊗ P) ⟶ M' ⊗ P) (i, (r, b)) (a, b') = 0 := by
  rw [associator_inv_comp_apply]
  exact (congrArg (_ ≫ ·) (Mat_.whiskerRight_apply_of_ne F P (i, r) a h)).trans Limits.comp_zero

end Entries

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (hC : IsSemisimpleSpherical k C) {Γ : Type} [Fintype Γ] (S : Γ → C)

variable (k) in
/-- The object `⊕ᵢ (S i, op (S i))` of `C ⊠ Cᵒᵖ`. -/
abbrev diagonal : DeligneProduct k C Cᵒᵖ :=
  ⟨Γ, fun i => box k (S i)⟩

/-- The unit of `diagonal k S`: its entries are the Casimir elements from `𝟙`. -/
def diagonalOne : 𝟙_ (DeligneProduct k C Cᵒᵖ) ⟶ diagonal k S :=
  fun _ r => casimir hC (𝟙_ C) (S r)

/-- The counit of `diagonal k S`, scaled by `μ₀`. -/
def diagonalCounit (μ₀ : k) : diagonal k S ⟶ 𝟙_ (DeligneProduct k C Cᵒᵖ) :=
  fun r _ => μ₀ • casimir hC (S r) (𝟙_ C)

/-- The multiplication of `diagonal k S`: the entry at `((i, j), r)` is the Casimir element
from `S i ⊗ S j` to `S r` times the dimensions of `S i` and `S j`. -/
def diagonalMul : diagonal k S ⊗ diagonal k S ⟶ diagonal k S :=
  fun p r => (PivotalCategoryB.scalarDim k (S p.1) * PivotalCategoryB.scalarDim k (S p.2)) •
    casimir hC (S p.1 ⊗ S p.2) (S r)

/-- The comultiplication of `diagonal k S`: the entry at `(r, (i, j))` is the Casimir element
from `S r` to `S i ⊗ S j` times the dimension of `S r`, divided by `μ₀`. -/
def diagonalComul (μ₀ : k) : diagonal k S ⟶ diagonal k S ⊗ diagonal k S :=
  fun r p => (μ₀⁻¹ * PivotalCategoryB.scalarDim k (S r)) • casimir hC (S r) (S p.1 ⊗ S p.2)

variable {S} (hS : IsSplittingFamily k S)

omit [Fintype Γ] in
include hS in
/-- The dimension of a member times the Casimir element from it to another member is the
identity or zero. -/
theorem scalarDim_smul_casimir [DecidableEq Γ] (j l : Γ) :
    PivotalCategoryB.scalarDim k (S j) • casimir hC (S j) (S l) =
      if h : j = l then eqToHom (by rw [h]) else 0 := by
  split_ifs with h
  · subst h
    rw [eqToHom_refl]
    exact scalarDim_smul_casimir_self hC (hS.isSimpleObject j)
  · rw [casimir_eq_zero hC fun x => hS.eq_zero_of_ne h x, smul_zero]

omit [Fintype Γ] in
include hS hC in
/-- A member of the family with a non-zero morphism to or from the unit has dimension `1`. -/
theorem scalarDim_eq_one_of_hom_unit {r : Γ}
    (h : (∃ x : S r ⟶ 𝟙_ C, x ≠ 0) ∨ ∃ x : 𝟙_ C ⟶ S r, x ≠ 0) :
    PivotalCategoryB.scalarDim k (S r) = 1 := by
  obtain ⟨z, ⟨e⟩⟩ := hS.exists_iso (X := 𝟙_ C) hC.1.algebraMap_bijective
  have hr : r = z := by
    rcases h with ⟨x, hx⟩ | ⟨x, hx⟩
    · by_contra hne
      apply hx
      have h0 := hS.eq_zero_of_ne hne (x ≫ e.hom)
      simpa using congrArg (· ≫ e.inv) h0
    · by_contra hne
      apply hx
      have h0 := hS.eq_zero_of_ne (Ne.symm hne) (e.inv ≫ x)
      simpa using congrArg (e.hom ≫ ·) h0
  subst hr
  rw [← PivotalCategoryB.scalarDim_eq_of_iso k e,
    PivotalCategoryB.scalarDim_unit k hC.1.algebraMap_bijective]

omit [Fintype Γ] in
include hS in
/-- The Casimir element from a member to the unit is fixed by the dimension of the member. -/
theorem scalarDim_smul_casimir_to_unit (r : Γ) :
    PivotalCategoryB.scalarDim k (S r) • casimir hC (S r) (𝟙_ C) = casimir hC (S r) (𝟙_ C) := by
  by_cases h : ∃ x : S r ⟶ 𝟙_ C, x ≠ 0
  · rw [scalarDim_eq_one_of_hom_unit hC hS (Or.inl h), one_smul]
  · rw [casimir_eq_zero hC fun x => by_contra fun hx => h ⟨x, hx⟩, smul_zero]

attribute [local instance] Mat_.instMonoidalCategoryStruct_canon
  Mat_.instMonoidalCategory_canon

include hS in
/-- The unit is a left unit of the multiplication. -/
theorem one_diagonalMul :
    diagonalOne hC S ▷ diagonal k S ≫ diagonalMul hC S = (λ_ (diagonal k S)).hom := by
  classical
  ext ⟨z, j⟩ l
  rw [whiskerRight_comp_apply, Mat_.leftUnitor_hom_def]
  simp only [diagonalOne, diagonalMul, Linear.comp_smul]
  simp only [mul_comm (PivotalCategoryB.scalarDim k (S _)) (PivotalCategoryB.scalarDim k (S j)),
    mul_smul, ← Finset.smul_sum]
  erw [sum_smul_whiskerRight_comp_casimir hC hS (𝟙_ C) (S j) (S l)]
  rw [← pair_iso_comp_casimir hC (λ_ (S j)), ← Linear.comp_smul,
    scalarDim_smul_casimir hC hS j l]
  split_ifs with h
  · subst h
    rw [eqToHom_refl, Category.comp_id]
    exact (Mat_.mono_apply_self (M := Mat_.tensorObj Mat_.unitSingle (diagonal k S))
      (N := diagonal k S)
      (fun p => p.2) (fun p => (λ_ (box k (S p.2))).hom) (z, j)).symm
  · rw [Limits.comp_zero]
    exact (Mat_.mono_apply_of_ne (M := Mat_.tensorObj Mat_.unitSingle (diagonal k S))
      (N := diagonal k S)
      (fun p => p.2) (fun p => (λ_ (box k (S p.2))).hom)
      (i := (z, j)) (j := l) h).symm

include hS in
/-- The unit is a right unit of the multiplication. -/
theorem diagonalMul_one :
    diagonal k S ◁ diagonalOne hC S ≫ diagonalMul hC S = (ρ_ (diagonal k S)).hom := by
  classical
  ext ⟨j, z⟩ l
  rw [whiskerLeft_comp_apply, Mat_.rightUnitor_hom_def]
  simp only [diagonalOne, diagonalMul, Linear.comp_smul]
  simp only [mul_smul, ← Finset.smul_sum]
  erw [sum_smul_whiskerLeft_comp_casimir hC hS (S j) (𝟙_ C) (S l)]
  rw [← pair_iso_comp_casimir hC (ρ_ (S j)), ← Linear.comp_smul,
    scalarDim_smul_casimir hC hS j l]
  split_ifs with h
  · subst h
    rw [eqToHom_refl, Category.comp_id]
    exact (Mat_.mono_apply_self (M := Mat_.tensorObj (diagonal k S) Mat_.unitSingle)
      (N := diagonal k S)
      (fun p => p.1) (fun p => (ρ_ (box k (S p.1))).hom) (j, z)).symm
  · rw [Limits.comp_zero]
    exact (Mat_.mono_apply_of_ne (M := Mat_.tensorObj (diagonal k S) Mat_.unitSingle)
      (N := diagonal k S)
      (fun p => p.1) (fun p => (ρ_ (box k (S p.1))).hom)
      (i := (j, z)) (j := l) h).symm

include hS in
/-- The multiplication is associative. -/
theorem diagonalMul_assoc :
    diagonalMul hC S ▷ diagonal k S ≫ diagonalMul hC S =
      (α_ (diagonal k S) (diagonal k S) (diagonal k S)).hom ≫
        diagonal k S ◁ diagonalMul hC S ≫ diagonalMul hC S := by
  ext ⟨⟨i, j⟩, m⟩ l
  rw [whiskerRight_comp_apply, associator_hom_comp_apply, whiskerLeft_comp_apply]
  simp only [diagonalMul, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul]
  have hL : ∀ r : Γ, PivotalCategoryB.scalarDim k (S r) * PivotalCategoryB.scalarDim k (S m) *
      (PivotalCategoryB.scalarDim k (S i) * PivotalCategoryB.scalarDim k (S j)) =
      (PivotalCategoryB.scalarDim k (S i) * PivotalCategoryB.scalarDim k (S j) *
        PivotalCategoryB.scalarDim k (S m)) * PivotalCategoryB.scalarDim k (S r) := fun r => by
    ring
  have hR : ∀ r : Γ, PivotalCategoryB.scalarDim k (S i) * PivotalCategoryB.scalarDim k (S r) *
      (PivotalCategoryB.scalarDim k (S j) * PivotalCategoryB.scalarDim k (S m)) =
      (PivotalCategoryB.scalarDim k (S i) * PivotalCategoryB.scalarDim k (S j) *
        PivotalCategoryB.scalarDim k (S m)) * PivotalCategoryB.scalarDim k (S r) := fun r => by
    ring
  simp only [hL, hR, mul_smul _ (PivotalCategoryB.scalarDim k (S _)), ← Finset.smul_sum,
    Linear.comp_smul]
  erw [sum_smul_whiskerRight_comp_casimir hC hS, sum_smul_whiskerLeft_comp_casimir hC hS]
  rw [← pair_iso_comp_casimir hC (α_ (S i) (S j) (S m))]
  rfl

include hS in
/-- The counit is a left counit of the comultiplication. -/
theorem diagonalComul_counit_left {μ₀ : k} (hμ : μ₀ ≠ 0) :
    diagonalComul hC S μ₀ ≫ diagonalCounit hC S μ₀ ▷ diagonal k S =
      (λ_ (diagonal k S)).inv := by
  classical
  ext l ⟨z, j⟩
  rw [comp_whiskerRight_apply, Mat_.leftUnitor_inv_def]
  simp only [diagonalComul, diagonalCounit, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, smul_smul]
  have hterm : ∀ r, casimir hC (S l) (S r ⊗ S j) ≫ casimir hC (S r) (𝟙_ C) ▷ box k (S j) =
      PivotalCategoryB.scalarDim k (S r) •
        (casimir hC (S l) (S r ⊗ S j) ≫ casimir hC (S r) (𝟙_ C) ▷ box k (S j)) := fun r => by
    conv_lhs => rw [← scalarDim_smul_casimir_to_unit hC hS r, MonoidalLinear.smul_whiskerRight,
      Linear.comp_smul]
  have hc : μ₀ * (μ₀⁻¹ * PivotalCategoryB.scalarDim k (S l)) =
      PivotalCategoryB.scalarDim k (S l) := by field_simp
  rw [← Finset.smul_sum, hc]
  erw [Finset.sum_congr rfl fun r _ => hterm r,
    sum_smul_casimir_comp_whiskerRight hC hS (S l) (𝟙_ C) (S j)]
  rw [← casimir_comp_pair_iso hC (λ_ (S j)).symm, ← Linear.smul_comp,
    scalarDim_smul_casimir hC hS l j]
  split_ifs with h
  · subst h
    rw [eqToHom_refl, Category.id_comp]
    exact (Mat_.mono_apply_self (M := diagonal k S)
      (N := Mat_.tensorObj Mat_.unitSingle (diagonal k S))
      (fun i => (PUnit.unit, i)) (fun i => (λ_ (box k (S i))).inv) l).symm
  · rw [Limits.zero_comp]
    exact (Mat_.mono_apply_of_ne (M := diagonal k S)
      (N := Mat_.tensorObj Mat_.unitSingle (diagonal k S))
      (fun i => (PUnit.unit, i)) (fun i => (λ_ (box k (S i))).inv) fun he => h (Prod.mk.inj he).2).symm

include hS in
/-- The counit is a right counit of the comultiplication. -/
theorem diagonalComul_counit_right {μ₀ : k} (hμ : μ₀ ≠ 0) :
    diagonalComul hC S μ₀ ≫ diagonal k S ◁ diagonalCounit hC S μ₀ =
      (ρ_ (diagonal k S)).inv := by
  classical
  ext l ⟨j, z⟩
  rw [comp_whiskerLeft_apply, Mat_.rightUnitor_inv_def]
  simp only [diagonalComul, diagonalCounit, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul]
  have hterm : ∀ r, casimir hC (S l) (S j ⊗ S r) ≫ box k (S j) ◁ casimir hC (S r) (𝟙_ C) =
      PivotalCategoryB.scalarDim k (S r) •
        (casimir hC (S l) (S j ⊗ S r) ≫ box k (S j) ◁ casimir hC (S r) (𝟙_ C)) := fun r => by
    conv_lhs => rw [← scalarDim_smul_casimir_to_unit hC hS r, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul]
  have hc : μ₀ * (μ₀⁻¹ * PivotalCategoryB.scalarDim k (S l)) =
      PivotalCategoryB.scalarDim k (S l) := by field_simp
  rw [← Finset.smul_sum, hc]
  erw [Finset.sum_congr rfl fun r _ => hterm r,
    sum_smul_casimir_comp_whiskerLeft hC hS (S l) (S j) (𝟙_ C)]
  rw [← casimir_comp_pair_iso hC (ρ_ (S j)).symm, ← Linear.smul_comp,
    scalarDim_smul_casimir hC hS l j]
  split_ifs with h
  · subst h
    rw [eqToHom_refl, Category.id_comp]
    exact (Mat_.mono_apply_self (M := diagonal k S)
      (N := Mat_.tensorObj (diagonal k S) Mat_.unitSingle)
      (fun i => (i, PUnit.unit)) (fun i => (ρ_ (box k (S i))).inv) l).symm
  · rw [Limits.zero_comp]
    exact (Mat_.mono_apply_of_ne (M := diagonal k S)
      (N := Mat_.tensorObj (diagonal k S) Mat_.unitSingle)
      (fun i => (i, PUnit.unit)) (fun i => (ρ_ (box k (S i))).inv) fun he => h (Prod.mk.inj he).1).symm

include hS in
/-- The comultiplication is coassociative. -/
theorem diagonalComul_assoc (μ₀ : k) :
    diagonalComul hC S μ₀ ≫ diagonal k S ◁ diagonalComul hC S μ₀ =
      diagonalComul hC S μ₀ ≫ diagonalComul hC S μ₀ ▷ diagonal k S ≫
        (α_ (diagonal k S) (diagonal k S) (diagonal k S)).hom := by
  ext l ⟨i, j, m⟩
  rw [← Category.assoc, comp_associator_hom_apply, comp_whiskerRight_apply,
    comp_whiskerLeft_apply]
  change ∑ r, ((μ₀⁻¹ * PivotalCategoryB.scalarDim k (S l)) • casimir hC (S l) (S i ⊗ S r)) ≫
      box k (S i) ◁ ((μ₀⁻¹ * PivotalCategoryB.scalarDim k (S r)) • casimir hC (S r) (S j ⊗ S m)) =
    (∑ r, ((μ₀⁻¹ * PivotalCategoryB.scalarDim k (S l)) • casimir hC (S l) (S r ⊗ S m)) ≫
      ((μ₀⁻¹ * PivotalCategoryB.scalarDim k (S r)) • casimir hC (S r) (S i ⊗ S j)) ▷ box k (S m)) ≫
        (α_ (box k (S i)) (box k (S j)) (box k (S m))).hom
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul]
  have hc : ∀ r : Γ, μ₀⁻¹ * PivotalCategoryB.scalarDim k (S r) *
      (μ₀⁻¹ * PivotalCategoryB.scalarDim k (S l)) =
      (μ₀⁻¹ * μ₀⁻¹ * PivotalCategoryB.scalarDim k (S l)) *
        PivotalCategoryB.scalarDim k (S r) := fun r => by
    ring
  simp only [hc, mul_smul _ (PivotalCategoryB.scalarDim k (S _)), ← Finset.smul_sum,
    Linear.smul_comp]
  refine congrArg (_ • ·) (congrArg (_ • ·) ?_)
  refine (sum_smul_casimir_comp_whiskerLeft hC hS _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) (sum_smul_casimir_comp_whiskerRight hC hS _ _ _)).symm
  exact (casimir_comp_pair_iso hC (α_ (S i) (S j) (S m))).symm

include hS in
/-- An entry of the multiplication followed by the comultiplication. -/
theorem diagonalMul_diagonalComul_apply (μ₀ : k) (i j a b : Γ) :
    (diagonalMul hC S ≫ diagonalComul hC S μ₀ :
        diagonal k S ⊗ diagonal k S ⟶ diagonal k S ⊗ diagonal k S) (i, j) (a, b) =
      (μ₀⁻¹ * (PivotalCategoryB.scalarDim k (S i) * PivotalCategoryB.scalarDim k (S j))) •
        casimir hC (S i ⊗ S j) (S a ⊗ S b) := by
  rw [Mat_.comp_apply]
  simp only [diagonalMul, diagonalComul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  have hc : ∀ r : Γ, μ₀⁻¹ * PivotalCategoryB.scalarDim k (S r) *
      (PivotalCategoryB.scalarDim k (S i) * PivotalCategoryB.scalarDim k (S j)) =
      (μ₀⁻¹ * (PivotalCategoryB.scalarDim k (S i) * PivotalCategoryB.scalarDim k (S j))) *
        PivotalCategoryB.scalarDim k (S r) := fun r => by
    ring
  simp only [hc, mul_smul _ (PivotalCategoryB.scalarDim k (S _)), ← Finset.smul_sum]
  erw [sum_smul_casimir_comp hC hS]

include hS in
/-- The Frobenius equation with the comultiplication applied to the left factor first. -/
theorem diagonalMul_diagonalComul_left (μ₀ : k) :
    diagonalMul hC S ≫ diagonalComul hC S μ₀ =
      diagonalComul hC S μ₀ ▷ diagonal k S ≫
        (α_ (diagonal k S) (diagonal k S) (diagonal k S)).hom ≫
          diagonal k S ◁ diagonalMul hC S := by
  classical
  ext ⟨i, j⟩ ⟨a, b⟩
  rw [diagonalMul_diagonalComul_apply hC hS, whiskerRight_comp_apply]
  refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
  rw [Finset.sum_eq_single a]
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun r _ => congrArg (_ ≫ ·)
      (associator_hom_whiskerLeft_apply_self (diagonalMul hC S) a r j b)).symm
    change _ = ∑ r, ((μ₀⁻¹ * PivotalCategoryB.scalarDim k (S i)) • casimir hC (S i) (S a ⊗ S r)) ▷ box k (S j) ≫
      (α_ (box k (S a)) (box k (S r)) (box k (S j))).hom ≫
        box k (S a) ◁ ((PivotalCategoryB.scalarDim k (S r) * PivotalCategoryB.scalarDim k (S j)) • casimir hC (S r ⊗ S j) (S b))
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul]
    have hc : ∀ r : Γ, PivotalCategoryB.scalarDim k (S r) * PivotalCategoryB.scalarDim k (S j) *
        (μ₀⁻¹ * PivotalCategoryB.scalarDim k (S i)) =
        (μ₀⁻¹ * (PivotalCategoryB.scalarDim k (S i) * PivotalCategoryB.scalarDim k (S j))) *
          PivotalCategoryB.scalarDim k (S r) := fun r => by
      ring
    simp only [hc, mul_smul _ (PivotalCategoryB.scalarDim k (S _)), ← Finset.smul_sum]
    erw [sum_smul_casimir_rotate_left hC hS (S i) (S j) (S a) (S b)]
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun r _ => ?_
    exact (congrArg (_ ≫ ·) (associator_hom_whiskerLeft_apply_of_ne (diagonalMul hC S) ha' r j
      b)).trans Limits.comp_zero
  · exact fun h => absurd (Finset.mem_univ _) h

include hS in
/-- The Frobenius equation with the comultiplication applied to the right factor first. -/
theorem diagonalMul_diagonalComul_right (μ₀ : k) :
    diagonalMul hC S ≫ diagonalComul hC S μ₀ =
      diagonal k S ◁ diagonalComul hC S μ₀ ≫
        (α_ (diagonal k S) (diagonal k S) (diagonal k S)).inv ≫
          diagonalMul hC S ▷ diagonal k S := by
  classical
  ext ⟨i, j⟩ ⟨a, b⟩
  rw [diagonalMul_diagonalComul_apply hC hS, whiskerLeft_comp_apply]
  refine Eq.trans ?_ (Fintype.sum_prod_type_right _).symm
  rw [Finset.sum_eq_single b]
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun r _ => congrArg (_ ≫ ·)
      (associator_inv_whiskerRight_apply_self (diagonalMul hC S) i r b a)).symm
    change _ = ∑ r, box k (S i) ◁ ((μ₀⁻¹ * PivotalCategoryB.scalarDim k (S j)) • casimir hC (S j) (S r ⊗ S b)) ≫
      (α_ (box k (S i)) (box k (S r)) (box k (S b))).inv ≫
        ((PivotalCategoryB.scalarDim k (S i) * PivotalCategoryB.scalarDim k (S r)) • casimir hC (S i ⊗ S r) (S a)) ▷ box k (S b)
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul]
    have hc : ∀ r : Γ, PivotalCategoryB.scalarDim k (S i) * PivotalCategoryB.scalarDim k (S r) *
        (μ₀⁻¹ * PivotalCategoryB.scalarDim k (S j)) =
        (μ₀⁻¹ * (PivotalCategoryB.scalarDim k (S i) * PivotalCategoryB.scalarDim k (S j))) *
          PivotalCategoryB.scalarDim k (S r) := fun r => by
      ring
    simp only [hc, mul_smul _ (PivotalCategoryB.scalarDim k (S _)), ← Finset.smul_sum]
    erw [sum_smul_casimir_rotate_right hC hS (S i) (S j) (S a) (S b)]
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun r _ => ?_
    exact (congrArg (_ ≫ ·) (associator_inv_whiskerRight_apply_of_ne (diagonalMul hC S) i r hb'
      a)).trans Limits.comp_zero
  · exact fun h => absurd (Finset.mem_univ _) h

end TensorCat.BoxOp
