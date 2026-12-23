/-
Pointed fusion categories are categories of graded vector spaces with twisted associator.
-/
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.TensorCat.Functor
import Canon.TensorCat.Invertible
import Canon.TensorCat.VecG
import Canon.Lemmas.PointedCenter.OfPointed
import Canon.Lemmas.TensorCat.AssociatorTwist
import Canon.Lemmas.TensorCat.Functor
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Pointed fusion categories are categories of graded vector spaces

A group family `P` in a `k`-linear monoidal category `D` with finite direct sums (a family of
objects `obj g` indexed by a group `G`, with chosen isomorphisms `obj a ⊗ obj b ≅ obj (a * b)`
and `𝟙 ≅ obj 1`, see `PointedCenter.GroupFamily`) gives a monoidal functor from the category
`Vec_G^ω` of graded vector spaces, twisted by the 3-cocycle `ω` of its associativity scalars,
to `D`: a graded set goes to the direct sum of the members at the degrees of its elements
(`PointedCenter.GroupFamily.vecFunctor`). The functor is linear and faithful; it is an
equivalence when different members admit no non-zero morphism and every object is a finite
direct sum of members.

In a pointed fusion category over an algebraically closed field the invertible objects form
such a family, which gives the classification
`TensorCat.exists_isTensorEquivalent_vecG_of_isPointed`: the category is tensor equivalent to
`Vec_G^ω` for a finite group `G` and a 3-cocycle `ω`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace PointedCenter

universe w v u u₁

namespace GroupFamily

variable {k : Type u₁} [Field k] {D : Type u} [Category.{v} D] [MonoidalCategory D]
  [Preadditive D] [Linear k D] {G : Type w} [Group G] (P : GroupFamily k D G)

/-! ### Comparison morphisms between members -/

open Classical in
/-- The comparison morphism between two members of a group family: the identity, transported
along the equality of the indices, when the two indices are equal, and zero otherwise. -/
noncomputable def eqHom (a b : G) : P.obj a ⟶ P.obj b :=
  if h : a = b then eqToHom (congrArg P.obj h) else 0

/-- The comparison morphism between members with equal indices is the transport along the
equality. -/
theorem eqHom_of_eq {a b : G} (h : a = b) : P.eqHom a b = eqToHom (congrArg P.obj h) :=
  dif_pos h

/-- The comparison morphism from a member to itself is the identity. -/
@[simp]
theorem eqHom_self (a : G) : P.eqHom a a = 𝟙 (P.obj a) := by
  rw [P.eqHom_of_eq rfl, eqToHom_refl]

/-- Comparison morphisms compose, when the first two indices are equal. -/
theorem eqHom_comp_of_eq {a b : G} (h : a = b) (c : G) :
    P.eqHom a b ≫ P.eqHom b c = P.eqHom a c := by
  subst h
  simp

/-- The comparison morphism between members with equal indices, as an isomorphism. -/
noncomputable def eqIso {a b : G} (h : a = b) : P.obj a ≅ P.obj b :=
  eqToIso (congrArg P.obj h)

/-- The isomorphism `eqIso` is the comparison morphism. -/
theorem eqIso_hom {a b : G} (h : a = b) : (P.eqIso h).hom = P.eqHom a b :=
  (P.eqHom_of_eq h).symm

/-- The chosen isomorphism `obj a ⊗ obj b ≅ obj c` for `a * b = c` is the chosen isomorphism to
`obj (a * b)` followed by the comparison morphism. -/
theorem mIso_hom {a b c : G} (h : a * b = c) :
    (P.mIso h).hom = (P.mulIso a b).hom ≫ P.eqHom (a * b) c := by
  subst h
  simp [mIso]

/-- The chosen isomorphisms are compatible with the comparison morphisms. -/
@[reassoc]
theorem eqHom_tensor_comp_mulIso {a a' b b' : G} (ha : a = a') (hb : b = b') :
    (P.eqHom a a' ⊗ₘ P.eqHom b b') ≫ (P.mulIso a' b').hom =
      (P.mulIso a b).hom ≫ P.eqHom (a * b) (a' * b') := by
  subst ha hb
  simp

/-! ### The associativity and unit scalars -/

/-- The associativity constraint on three members, read through the chosen isomorphisms, is
multiplication by the associativity scalar. -/
theorem associator_comp_mulIso (a b c : G) :
    (α_ (P.obj a) (P.obj b) (P.obj c)).hom ≫ P.obj a ◁ (P.mulIso b c).hom ≫
        (P.mulIso a (b * c)).hom =
      (P.ω a b c : k) • ((P.mulIso a b).hom ▷ P.obj c ≫ (P.mulIso (a * b) c).hom ≫
        P.eqHom (a * b * c) (a * (b * c))) := by
  have h := P.pt_assoc (rfl : a * b = a * b) (rfl : b * c = b * c) (mul_assoc a b c)
    (rfl : a * (b * c) = a * (b * c)) (𝟙 (P.obj a)) (𝟙 (P.obj b)) (𝟙 (P.obj c))
  rw [P.pt_id_id, P.pt_id_id] at h
  simp only [pt, tensorHom_id, id_tensorHom, Category.assoc] at h
  rw [← cancel_epi ((P.mIso (mul_assoc a b c)).inv ≫
    (P.mIso (rfl : a * b = a * b)).inv ▷ P.obj c)]
  have h1 : (P.mIso (rfl : a * b = a * b)).hom = (P.mulIso a b).hom := by
    rw [P.mIso_hom, P.eqHom_self, Category.comp_id]
  have h2 : (P.mIso (rfl : b * c = b * c)).hom = (P.mulIso b c).hom := by
    rw [P.mIso_hom, P.eqHom_self, Category.comp_id]
  have h3 : (P.mIso (rfl : a * (b * c) = a * (b * c))).hom = (P.mulIso a (b * c)).hom := by
    rw [P.mIso_hom, P.eqHom_self, Category.comp_id]
  rw [Category.assoc, reassoc_of% h, Linear.smul_comp, Linear.comp_smul, ← h1, ← h2, ← h3,
    ← P.mIso_hom (mul_assoc a b c)]
  congr 1
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc,
    id_whiskerRight]

omit [MonoidalCategory D] in
/-- If the inverse of an isomorphism is a unit multiple of the inverse of another one, the
isomorphism is the inverse multiple of the other one. -/
theorem hom_eq_smul_of_inv_eq_smul {X Y : D} (f g : X ≅ Y) (c : kˣ)
    (h : f.inv = (c : k) • g.inv) : f.hom = ((c⁻¹ : kˣ) : k) • g.hom := by
  rw [← cancel_mono f.inv, f.hom_inv_id, h, Linear.smul_comp, Linear.comp_smul, g.hom_inv_id,
    smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- The product of the inverse of the unit isomorphism with the identity point of a member is
a unit multiple of the inverse of the left unit constraint. -/
theorem exists_units_pt_unitIso_inv_left (a : G) :
    ∃ r : kˣ,
      P.pt (one_mul a) P.unitIso.inv (𝟙 (P.obj a)) = (r : k) • (λ_ (P.obj a)).inv := by
  obtain ⟨r, hr⟩ := P.exists_units_smul_iso (λ_ (P.obj a)).symm
    ((P.mIso (one_mul a)).symm ≪≫ whiskerRightIso P.unitIso.symm (P.obj a))
  exact ⟨r, by simpa [pt] using hr⟩

/-- The product of the identity point of a member with the inverse of the unit isomorphism is
a unit multiple of the inverse of the right unit constraint. -/
theorem exists_units_pt_unitIso_inv_right (a : G) :
    ∃ r : kˣ,
      P.pt (mul_one a) (𝟙 (P.obj a)) P.unitIso.inv = (r : k) • (ρ_ (P.obj a)).inv := by
  obtain ⟨r, hr⟩ := P.exists_units_smul_iso (ρ_ (P.obj a)).symm
    ((P.mIso (mul_one a)).symm ≪≫ whiskerLeftIso (P.obj a) P.unitIso.symm)
  exact ⟨r, by simpa [pt] using hr⟩

/-- The unit scalar of a group family: the unit by which the product of the inverse of the
unit isomorphism with the identity point of the neutral member differs from the inverse of the
left unit constraint. -/
noncomputable def unitScalar : kˣ :=
  Classical.choose (P.exists_units_pt_unitIso_inv_left 1)

/-- The defining property of the unit scalar. -/
theorem pt_unitIso_inv_one :
    P.pt (one_mul (1 : G)) P.unitIso.inv (𝟙 (P.obj 1)) =
      (P.unitScalar : k) • (λ_ (P.obj 1)).inv :=
  Classical.choose_spec (P.exists_units_pt_unitIso_inv_left 1)

variable [MonoidalPreadditive D] [MonoidalLinear k D]

/-- The left unit constraint on a member, read through the chosen isomorphisms. -/
theorem pt_unitIso_inv_left (a : G) :
    P.pt (one_mul a) P.unitIso.inv (𝟙 (P.obj a)) =
      ((P.unitScalar * (P.ω 1 1 a)⁻¹ : kˣ) : k) • (λ_ (P.obj a)).inv := by
  obtain ⟨r, hr⟩ := P.exists_units_pt_unitIso_inv_left a
  have h := P.pt_assoc (one_mul (1 : G)) (one_mul a) (one_mul a) (one_mul a) P.unitIso.inv
    (𝟙 (P.obj 1)) (𝟙 (P.obj a))
  rw [P.pt_unitIso_inv_one, P.smul_pt, Linear.smul_comp, P.pt_id_id] at h
  have h1 : P.pt (one_mul a) (λ_ (P.obj 1)).inv (𝟙 (P.obj a)) ≫
      (α_ (𝟙_ D) (P.obj 1) (P.obj a)).hom =
      (λ_ (P.obj a)).inv ≫ 𝟙_ D ◁ (P.mIso (one_mul a)).inv := by
    rw [pt, tensorHom_id, Category.assoc, ← leftUnitor_tensor_inv, leftUnitor_inv_naturality]
  have h2 : P.pt (one_mul a) P.unitIso.inv (P.mIso (one_mul a)).inv =
      (r : k) • ((λ_ (P.obj a)).inv ≫ 𝟙_ D ◁ (P.mIso (one_mul a)).inv) := by
    rw [← Linear.smul_comp, ← hr, P.pt_comp_whiskerLeft, Category.id_comp]
  rw [h1, h2, smul_smul] at h
  have h3 := P.smul_iso_injective
    ((λ_ (P.obj a)).symm ≪≫ whiskerLeftIso (𝟙_ D) (P.mIso (one_mul a)).symm) h
  rw [hr]
  congr 1
  rw [Units.val_mul, h3, Units.val_inv_eq_inv_val]
  field_simp

/-- The right unit constraint on a member, read through the chosen isomorphisms. -/
theorem pt_unitIso_inv_right (a : G) :
    P.pt (mul_one a) (𝟙 (P.obj a)) P.unitIso.inv =
      ((P.unitScalar * P.ω a 1 1 : kˣ) : k) • (ρ_ (P.obj a)).inv := by
  obtain ⟨r, hr⟩ := P.exists_units_pt_unitIso_inv_right a
  have h := P.pt_assoc (mul_one a) (one_mul (1 : G)) (mul_one a) (mul_one a) (𝟙 (P.obj a))
    P.unitIso.inv (𝟙 (P.obj 1))
  rw [P.pt_unitIso_inv_one, P.pt_smul, hr, P.smul_pt, Linear.smul_comp] at h
  have h1 : P.pt (mul_one a) (ρ_ (P.obj a)).inv (𝟙 (P.obj 1)) ≫
      (α_ (P.obj a) (𝟙_ D) (P.obj 1)).hom =
      (P.mIso (mul_one a)).inv ≫ P.obj a ◁ (λ_ (P.obj 1)).inv := by
    rw [pt, tensorHom_id, Category.assoc, triangle_assoc_comp_right_inv]
  have h2 : P.pt (mul_one a) (𝟙 (P.obj a)) (λ_ (P.obj 1)).inv =
      (P.mIso (mul_one a)).inv ≫ P.obj a ◁ (λ_ (P.obj 1)).inv := by
    rw [pt, id_tensorHom]
  rw [h1, h2, smul_smul] at h
  have h3 := P.smul_iso_injective
    ((P.mIso (mul_one a)).symm ≪≫ whiskerLeftIso (P.obj a) (λ_ (P.obj 1)).symm) h
  rw [hr, h3, Units.val_mul, mul_comm]

/-- The left unit constraint on a member in terms of the unit isomorphism and the chosen
isomorphisms. -/
theorem unitIso_whiskerRight_comp_mulIso (a : G) :
    P.unitIso.hom ▷ P.obj a ≫ (P.mulIso 1 a).hom ≫ P.eqHom (1 * a) a =
      ((P.unitScalar⁻¹ * P.ω 1 1 a : kˣ) : k) • (λ_ (P.obj a)).hom := by
  have h := hom_eq_smul_of_inv_eq_smul
    (whiskerRightIso P.unitIso (P.obj a) ≪≫ P.mIso (one_mul a))
    (λ_ (P.obj a)) (P.unitScalar * (P.ω 1 1 a)⁻¹)
    (by simpa [pt] using P.pt_unitIso_inv_left a)
  simpa [P.mIso_hom, mul_comm] using h

/-- The right unit constraint on a member in terms of the unit isomorphism and the chosen
isomorphisms. -/
theorem whiskerLeft_unitIso_comp_mulIso (a : G) :
    P.obj a ◁ P.unitIso.hom ≫ (P.mulIso a 1).hom ≫ P.eqHom (a * 1) a =
      ((P.unitScalar⁻¹ * (P.ω a 1 1)⁻¹ : kˣ) : k) • (ρ_ (P.obj a)).hom := by
  have h := hom_eq_smul_of_inv_eq_smul
    (whiskerLeftIso (P.obj a) P.unitIso ≪≫ P.mIso (mul_one a))
    (ρ_ (P.obj a)) (P.unitScalar * P.ω a 1 1)
    (by simpa [pt] using P.pt_unitIso_inv_right a)
  simpa [P.mIso_hom, mul_comm] using h

/-- The associativity scalars of a group family, as a 3-cocycle with values in the units of the
ground field. -/
noncomputable def cocycle : groupCohomology.mulCocycles₃ G kˣ :=
  ⟨P.ω, fun a b c d => (P.ω_cocycle a b c d).symm⟩

/-! ### Direct sums of members and morphisms given by matrices -/

section Sum

variable [HasFiniteBiproducts D]

/-- The direct sum of the members of a group family over a finite family of indices. -/
noncomputable abbrev sumObj {ι : Type} [Finite ι] (d : ι → G) : D :=
  ⨁ fun i => P.obj (d i)

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (d : ι → G) (d' : κ → G)
  (d'' : μ → G)

/-- The morphism between two direct sums of members of a group family with a given matrix of
scalars: its component from the summand `i` to the summand `j` is the `(i, j)` entry of the
matrix times the comparison morphism. -/
noncomputable def matHom (M : Matrix ι κ k) : P.sumObj d ⟶ P.sumObj d' :=
  biproduct.matrix fun i j => M i j • P.eqHom (d i) (d' j)

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The components of the morphism given by a matrix. -/
theorem ι_matHom_π (M : Matrix ι κ k) (i : ι) (j : κ) :
    biproduct.ι (fun i => P.obj (d i)) i ≫ P.matHom d d' M ≫
        biproduct.π (fun j => P.obj (d' j)) j =
      M i j • P.eqHom (d i) (d' j) := by
  simp [matHom]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The morphism given by a matrix on a summand. -/
theorem ι_matHom (M : Matrix ι κ k) (i : ι) :
    biproduct.ι (fun i => P.obj (d i)) i ≫ P.matHom d d' M =
      ∑ j, M i j • (P.eqHom (d i) (d' j) ≫ biproduct.ι (fun j => P.obj (d' j)) j) := by
  rw [matHom, biproduct.ι_matrix, biproduct.lift_eq]
  simp [Linear.smul_comp]

omit [MonoidalPreadditive D] [MonoidalLinear k D] [Fintype ι] [Fintype κ] in
/-- Two morphisms between direct sums of members with the same components are equal. -/
theorem sumObj_hom_ext [Finite ι] [Finite κ] {f g : P.sumObj d ⟶ P.sumObj d'}
    (h : ∀ i j, biproduct.ι (fun i => P.obj (d i)) i ≫ f ≫
        biproduct.π (fun j => P.obj (d' j)) j =
      biproduct.ι (fun i => P.obj (d i)) i ≫ g ≫ biproduct.π (fun j => P.obj (d' j)) j) :
    f = g :=
  biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by simpa using h i j

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The morphism given by the identity matrix is the identity. -/
theorem matHom_one [DecidableEq ι] : P.matHom d d (1 : Matrix ι ι k) = 𝟙 (P.sumObj d) := by
  refine P.sumObj_hom_ext d d fun i j => ?_
  rw [P.ι_matHom_π, Category.id_comp]
  by_cases h : i = j
  · subst h
    simp
  · rw [Matrix.one_apply_ne h, zero_smul, biproduct.ι_π_ne _ h]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The morphism given by a product of matrices is the composite, when the first matrix
preserves degrees. -/
theorem matHom_mul (M : Matrix ι κ k) (N : Matrix κ μ k)
    (hM : TensorCat.VecG.PreservesDeg d d' M) :
    P.matHom d d' M ≫ P.matHom d' d'' N = P.matHom d d'' (M * N) := by
  refine P.sumObj_hom_ext d d'' fun i l => ?_
  rw [P.ι_matHom_π, Category.assoc, matHom, matHom, biproduct.ι_matrix_assoc,
    biproduct.matrix_π, biproduct.lift_desc, Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul]
  by_cases h : d i = d' j
  · rw [P.eqHom_comp_of_eq h]
  · rw [hM i j h, zero_mul, zero_smul, zero_smul]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The morphism given by a sum of matrices is the sum. -/
theorem matHom_add (M N : Matrix ι κ k) :
    P.matHom d d' (M + N) = P.matHom d d' M + P.matHom d d' N := by
  refine P.sumObj_hom_ext d d' fun i j => ?_
  rw [Preadditive.add_comp, Preadditive.comp_add, P.ι_matHom_π, P.ι_matHom_π, P.ι_matHom_π,
    Matrix.add_apply, add_smul]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The morphism given by a scalar multiple of a matrix is the scalar multiple. -/
theorem matHom_smul (r : k) (M : Matrix ι κ k) :
    P.matHom d d' (r • M) = r • P.matHom d d' M := by
  refine P.sumObj_hom_ext d d' fun i j => ?_
  rw [Linear.smul_comp, Linear.comp_smul, P.ι_matHom_π, P.ι_matHom_π, Matrix.smul_apply,
    smul_eq_mul, mul_smul]

end Sum

/-! ### The tensor product of two direct sums of members -/

section Tensorator

variable [HasFiniteBiproducts D]

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (d : ι → G) (d' : κ → G)
  (d'' : μ → G)

/-- The comparison morphism from the tensor product of two direct sums of members of a group
family to the direct sum over the pairs of indices of the members of the products: on the
summands `i` and `j` it is the chosen isomorphism from `obj (d i) ⊗ obj (d' j)` to
`obj (d i * d' j)`. -/
noncomputable def tensorator :
    P.sumObj d ⊗ P.sumObj d' ⟶ P.sumObj fun p : ι × κ => d p.1 * d' p.2 :=
  biproduct.lift fun p : ι × κ =>
    (biproduct.π (fun i => P.obj (d i)) p.1 ⊗ₘ biproduct.π (fun j => P.obj (d' j)) p.2) ≫
      (P.mulIso (d p.1) (d' p.2)).hom

/-- The inverse of the comparison morphism `tensorator`. -/
noncomputable def cotensorator :
    (P.sumObj fun p : ι × κ => d p.1 * d' p.2) ⟶ P.sumObj d ⊗ P.sumObj d' :=
  biproduct.desc fun p : ι × κ =>
    (P.mulIso (d p.1) (d' p.2)).inv ≫
      (biproduct.ι (fun i => P.obj (d i)) p.1 ⊗ₘ biproduct.ι (fun j => P.obj (d' j)) p.2)

omit [MonoidalLinear k D] in
/-- The comparison morphism `tensorator` on the tensor product of two summands. -/
@[reassoc]
theorem ι_tensor_ι_comp_tensorator (i : ι) (j : κ) :
    (biproduct.ι (fun i => P.obj (d i)) i ⊗ₘ biproduct.ι (fun j => P.obj (d' j)) j) ≫
        P.tensorator d d' =
      (P.mulIso (d i) (d' j)).hom ≫
        biproduct.ι (fun p : ι × κ => P.obj (d p.1 * d' p.2)) (i, j) := by
  refine biproduct.hom_ext _ _ fun q => ?_
  rw [Category.assoc, Category.assoc, tensorator, biproduct.lift_π,
    tensorHom_comp_tensorHom_assoc]
  by_cases h : (i, j) = q
  · subst h
    simp
  · rw [biproduct.ι_π_ne _ h, comp_zero]
    by_cases h1 : i = q.1
    · have h2 : j ≠ q.2 := fun h2 => h (Prod.ext h1 h2)
      rw [biproduct.ι_π_ne _ h2, MonoidalPreadditive.tensor_zero, zero_comp]
    · rw [biproduct.ι_π_ne _ h1, MonoidalPreadditive.zero_tensor, zero_comp]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The morphism `cotensorator` on a summand. -/
@[reassoc]
theorem ι_comp_cotensorator (p : ι × κ) :
    biproduct.ι (fun p : ι × κ => P.obj (d p.1 * d' p.2)) p ≫ P.cotensorator d d' =
      (P.mulIso (d p.1) (d' p.2)).inv ≫
        (biproduct.ι (fun i => P.obj (d i)) p.1 ⊗ₘ
          biproduct.ι (fun j => P.obj (d' j)) p.2) := by
  rw [cotensorator, biproduct.ι_desc]

omit [MonoidalLinear k D] in
/-- The morphism `cotensorator` is a right inverse of `tensorator`. -/
theorem tensorator_comp_cotensorator :
    P.tensorator d d' ≫ P.cotensorator d d' = 𝟙 (P.sumObj d ⊗ P.sumObj d') := by
  rw [tensorator, cotensorator, biproduct.lift_desc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom]
  rw [Fintype.sum_prod_type]
  simp only [← tensor_sum, ← sum_tensor]
  rw [biproduct.total, biproduct.total, tensorHom_id, id_whiskerRight]

omit [MonoidalLinear k D] in
/-- The morphism `cotensorator` is a left inverse of `tensorator`. -/
theorem cotensorator_comp_tensorator :
    P.cotensorator d d' ≫ P.tensorator d d' =
      𝟙 (P.sumObj fun p : ι × κ => d p.1 * d' p.2) := by
  refine biproduct.hom_ext' _ _ fun p => ?_
  rw [P.ι_comp_cotensorator_assoc, P.ι_tensor_ι_comp_tensorator, Iso.inv_hom_id_assoc,
    Category.comp_id]

/-- The comparison morphism `tensorator` as an isomorphism. -/
noncomputable def tensoratorIso :
    P.sumObj d ⊗ P.sumObj d' ≅ P.sumObj fun p : ι × κ => d p.1 * d' p.2 where
  hom := P.tensorator d d'
  inv := P.cotensorator d d'
  hom_inv_id := P.tensorator_comp_cotensorator d d'
  inv_hom_id := P.cotensorator_comp_tensorator d d'

omit [MonoidalLinear k D] in
/-- Two morphisms out of the tensor product of two direct sums of members that agree on the
tensor products of the summands are equal. -/
theorem tensor_hom_ext {Z : D} {f g : P.sumObj d ⊗ P.sumObj d' ⟶ Z}
    (h : ∀ i j, (biproduct.ι (fun i => P.obj (d i)) i ⊗ₘ
        biproduct.ι (fun j => P.obj (d' j)) j) ≫ f =
      (biproduct.ι (fun i => P.obj (d i)) i ⊗ₘ biproduct.ι (fun j => P.obj (d' j)) j) ≫ g) :
    f = g := by
  rw [← cancel_epi (P.tensoratorIso d d').inv]
  refine biproduct.hom_ext' _ _ fun p => ?_
  change biproduct.ι _ p ≫ P.cotensorator d d' ≫ f =
    biproduct.ι _ p ≫ P.cotensorator d d' ≫ g
  rw [P.ι_comp_cotensorator_assoc, P.ι_comp_cotensorator_assoc, h]

omit [MonoidalLinear k D] in
/-- Two morphisms out of the tensor product of three direct sums of members that agree on the
tensor products of the summands are equal. -/
theorem tensor_tensor_hom_ext {Z : D} {f g : (P.sumObj d ⊗ P.sumObj d') ⊗ P.sumObj d'' ⟶ Z}
    (h : ∀ i j l, ((biproduct.ι (fun i => P.obj (d i)) i ⊗ₘ
          biproduct.ι (fun j => P.obj (d' j)) j) ⊗ₘ
        biproduct.ι (fun l => P.obj (d'' l)) l) ≫ f =
      ((biproduct.ι (fun i => P.obj (d i)) i ⊗ₘ biproduct.ι (fun j => P.obj (d' j)) j) ⊗ₘ
        biproduct.ι (fun l => P.obj (d'' l)) l) ≫ g) :
    f = g := by
  rw [← cancel_epi ((P.tensoratorIso d d').inv ▷ P.sumObj d'')]
  refine P.tensor_hom_ext _ d'' fun p l => ?_
  have key : (biproduct.ι (fun p : ι × κ => P.obj (d p.1 * d' p.2)) p ⊗ₘ
        biproduct.ι (fun l => P.obj (d'' l)) l) ≫ (P.tensoratorIso d d').inv ▷ P.sumObj d'' =
      (P.mulIso (d p.1) (d' p.2)).inv ▷ P.obj (d'' l) ≫
        ((biproduct.ι (fun i => P.obj (d i)) p.1 ⊗ₘ
            biproduct.ι (fun j => P.obj (d' j)) p.2) ⊗ₘ
          biproduct.ι (fun l => P.obj (d'' l)) l) := by
    change (_ ⊗ₘ _) ≫ P.cotensorator d d' ▷ _ = _
    rw [← tensorHom_id, tensorHom_comp_tensorHom, P.ι_comp_cotensorator, Category.comp_id,
      ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [reassoc_of% key, reassoc_of% key, h]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The morphism given by a monomial matrix on a summand. -/
theorem ι_matHom_of_equiv [DecidableEq κ] (e : ι ≃ κ) (s : ι → k) (i : ι) :
    biproduct.ι (fun i => P.obj (d i)) i ≫
        P.matHom d d' (Matrix.of fun i j => if e i = j then s i else 0) =
      s i • (P.eqHom (d i) (d' (e i)) ≫ biproduct.ι (fun j => P.obj (d' j)) (e i)) := by
  rw [P.ι_matHom]
  simp only [Matrix.of_apply, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq]
  simp

/-- The comparison morphism `tensorator` is natural for morphisms given by matrices: the
tensor product of two such morphisms corresponds to the Kronecker product of the matrices. -/
theorem matHom_tensor_comp_tensorator {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι' → G)
    (e' : κ' → G) (M : Matrix ι κ k) (N : Matrix ι' κ' k)
    (hM : TensorCat.VecG.PreservesDeg d d' M) (hN : TensorCat.VecG.PreservesDeg e e' N) :
    (P.matHom d d' M ⊗ₘ P.matHom e e' N) ≫ P.tensorator d' e' =
      P.tensorator d e ≫ P.matHom (fun p : ι × ι' => d p.1 * e p.2)
        (fun q : κ × κ' => d' q.1 * e' q.2) (Matrix.kroneckerMap (fun a b => a * b) M N) := by
  refine P.tensor_hom_ext d e fun i i' => ?_
  rw [tensorHom_comp_tensorHom_assoc, P.ι_matHom, P.ι_matHom,
    P.ι_tensor_ι_comp_tensorator_assoc, P.ι_matHom, Fintype.sum_prod_type,
    Preadditive.comp_sum, sum_tensor, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tensor_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [TensorCat.Twist.smul_tensorHom, TensorCat.Twist.tensorHom_smul, smul_smul,
    Linear.smul_comp, Linear.comp_smul, ← tensorHom_comp_tensorHom, Category.assoc,
    P.ι_tensor_ι_comp_tensorator]
  change _ = (M i j * N i' j') • _
  by_cases h1 : d i = d' j
  · by_cases h2 : e i' = e' j'
    · rw [P.eqHom_tensor_comp_mulIso_assoc h1 h2]
    · rw [hN i' j' h2, mul_zero, zero_smul, zero_smul]
  · rw [hM i j h1, zero_mul, zero_smul, zero_smul]

omit [MonoidalLinear k D] in
/-- The comparison morphism `tensorator` is compatible with the associativity constraint: the
two ways of comparing a triple tensor product differ by the monomial matrix of the
associativity scalars. -/
theorem tensorator_assoc [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] :
    P.tensorator d d' ▷ P.sumObj d'' ≫ P.tensorator (fun p : ι × κ => d p.1 * d' p.2) d'' ≫
        P.matHom (fun p : (ι × κ) × μ => d p.1.1 * d' p.1.2 * d'' p.2)
          (fun q : ι × κ × μ => d q.1 * (d' q.2.1 * d'' q.2.2))
          (Matrix.of fun p q => if Equiv.prodAssoc ι κ μ p = q then
            (P.ω (d p.1.1) (d' p.1.2) (d'' p.2) : k) else 0) =
      (α_ (P.sumObj d) (P.sumObj d') (P.sumObj d'')).hom ≫
        P.sumObj d ◁ P.tensorator d' d'' ≫
          P.tensorator d (fun q : κ × μ => d' q.1 * d'' q.2) := by
  refine P.tensor_tensor_hom_ext d d' d'' fun i j l => ?_
  have hl : ((biproduct.ι (fun i => P.obj (d i)) i ⊗ₘ biproduct.ι (fun j => P.obj (d' j)) j) ⊗ₘ
        biproduct.ι (fun l => P.obj (d'' l)) l) ≫ P.tensorator d d' ▷ P.sumObj d'' =
      (P.mulIso (d i) (d' j)).hom ▷ P.obj (d'' l) ≫
        (biproduct.ι (fun p : ι × κ => P.obj (d p.1 * d' p.2)) (i, j) ⊗ₘ
          biproduct.ι (fun l => P.obj (d'' l)) l) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, P.ι_tensor_ι_comp_tensorator, Category.comp_id,
      ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have hr : (biproduct.ι (fun i => P.obj (d i)) i ⊗ₘ
        (biproduct.ι (fun j => P.obj (d' j)) j ⊗ₘ biproduct.ι (fun l => P.obj (d'' l)) l)) ≫
        P.sumObj d ◁ P.tensorator d' d'' =
      P.obj (d i) ◁ (P.mulIso (d' j) (d'' l)).hom ≫
        (biproduct.ι (fun i => P.obj (d i)) i ⊗ₘ
          biproduct.ι (fun q : κ × μ => P.obj (d' q.1 * d'' q.2)) (j, l)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, P.ι_tensor_ι_comp_tensorator, Category.comp_id,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have key := congrArg (fun t => t ≫
      biproduct.ι (fun q : ι × κ × μ => P.obj (d q.1 * (d' q.2.1 * d'' q.2.2))) (i, j, l))
    (P.associator_comp_mulIso (d i) (d' j) (d'' l))
  simp only [Category.assoc, Linear.smul_comp] at key
  rw [reassoc_of% hl, P.ι_tensor_ι_comp_tensorator_assoc,
    P.ι_matHom_of_equiv (fun p : (ι × κ) × μ => d p.1.1 * d' p.1.2 * d'' p.2)
      (fun q : ι × κ × μ => d q.1 * (d' q.2.1 * d'' q.2.2)) (Equiv.prodAssoc ι κ μ)
      (fun p => (P.ω (d p.1.1) (d' p.1.2) (d'' p.2) : k)) ((i, j), l),
    associator_naturality_assoc, reassoc_of% hr, P.ι_tensor_ι_comp_tensorator,
    Linear.comp_smul, Linear.comp_smul]
  exact key.symm

/-- The isomorphism from the unit object to the direct sum with the neutral member as its only
summand: the unit isomorphism of the group family, rescaled by the unit scalar, followed by the
inclusion of the summand. -/
noncomputable def unitSumIso : 𝟙_ D ≅ P.sumObj fun _ : PUnit => (1 : G) where
  hom := (P.unitScalar : k) •
    (P.unitIso.hom ≫ biproduct.ι (fun _ : PUnit => P.obj (1 : G)) PUnit.unit)
  inv := ((P.unitScalar⁻¹ : kˣ) : k) •
    (biproduct.π (fun _ : PUnit => P.obj (1 : G)) PUnit.unit ≫ P.unitIso.inv)
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc,
      biproduct.ι_π_self_assoc, Iso.hom_inv_id, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc,
      Iso.inv_hom_id_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    have h := biproduct.total (f := fun _ : PUnit => P.obj (1 : G))
    rw [Fintype.sum_unique] at h
    exact h

/-- The comparison morphisms `tensorator` and `unitSumIso` are compatible with the left unit
constraint. -/
theorem leftUnitor_sumObj [DecidableEq ι] :
    (λ_ (P.sumObj d)).hom =
      P.unitSumIso.hom ▷ P.sumObj d ≫ P.tensorator (fun _ : PUnit => (1 : G)) d ≫
        P.matHom (fun p : PUnit × ι => 1 * d p.2) d
          (Matrix.of fun p j => if Equiv.punitProd ι p = j then
            (((P.ω 1 1 (d p.2))⁻¹ : kˣ) : k) else 0) := by
  rw [← cancel_epi (λ_ (P.sumObj d)).inv, Iso.inv_hom_id]
  refine biproduct.hom_ext' _ _ fun i => ?_
  have h1 : 𝟙_ D ◁ biproduct.ι (fun i => P.obj (d i)) i ≫ P.unitSumIso.hom ▷ P.sumObj d ≫
        P.tensorator (fun _ : PUnit => (1 : G)) d =
      (P.unitScalar : k) • (P.unitIso.hom ▷ P.obj (d i) ≫ (P.mulIso 1 (d i)).hom ≫
        biproduct.ι (fun p : PUnit × ι => P.obj (1 * d p.2)) (PUnit.unit, i)) := by
    rw [whisker_exchange_assoc]
    change ((P.unitScalar : k) • (P.unitIso.hom ≫
      biproduct.ι (fun _ : PUnit => P.obj (1 : G)) PUnit.unit)) ▷ _ ≫ _ = _
    rw [MonoidalLinear.smul_whiskerRight, comp_whiskerRight, Linear.smul_comp, Category.assoc,
      ← tensorHom_def_assoc, P.ι_tensor_ι_comp_tensorator]
  have key := congrArg (fun t => t ≫ biproduct.ι (fun i => P.obj (d i)) i)
    (P.unitIso_whiskerRight_comp_mulIso (d i))
  simp only [Category.assoc, Linear.smul_comp] at key
  rw [Category.comp_id, leftUnitor_inv_naturality_assoc, reassoc_of% h1, Linear.smul_comp,
    Linear.comp_smul, Category.assoc, Category.assoc,
    P.ι_matHom_of_equiv (fun p : PUnit × ι => 1 * d p.2) d (Equiv.punitProd ι)
      (fun p => (((P.ω 1 1 (d p.2))⁻¹ : kˣ) : k)) (PUnit.unit, i),
    Linear.comp_smul, Linear.comp_smul, Linear.comp_smul, smul_smul]
  change _ = ((P.unitScalar : k) * ((P.ω 1 1 (d i))⁻¹ : kˣ)) • (λ_ (P.obj (d i))).inv ≫
    P.unitIso.hom ▷ P.obj (d i) ≫ (P.mulIso 1 (d i)).hom ≫ P.eqHom (1 * d i) (d i) ≫
      biproduct.ι (fun i => P.obj (d i)) i
  rw [key, Linear.comp_smul, smul_smul, Iso.inv_hom_id_assoc, ← Units.val_mul, ← Units.val_mul,
    mul_mul_mul_comm, mul_inv_cancel, inv_mul_cancel, one_mul, Units.val_one, one_smul]

/-- The comparison morphisms `tensorator` and `unitSumIso` are compatible with the right unit
constraint. -/
theorem rightUnitor_sumObj [DecidableEq ι] :
    (ρ_ (P.sumObj d)).hom =
      P.sumObj d ◁ P.unitSumIso.hom ≫ P.tensorator d (fun _ : PUnit => (1 : G)) ≫
        P.matHom (fun p : ι × PUnit => d p.1 * 1) d
          (Matrix.of fun p j => if Equiv.prodPUnit ι p = j then
            (P.ω (d p.1) 1 1 : k) else 0) := by
  rw [← cancel_epi (ρ_ (P.sumObj d)).inv, Iso.inv_hom_id]
  refine biproduct.hom_ext' _ _ fun i => ?_
  have h1 : biproduct.ι (fun i => P.obj (d i)) i ▷ 𝟙_ D ≫ P.sumObj d ◁ P.unitSumIso.hom ≫
        P.tensorator d (fun _ : PUnit => (1 : G)) =
      (P.unitScalar : k) • (P.obj (d i) ◁ P.unitIso.hom ≫ (P.mulIso (d i) 1).hom ≫
        biproduct.ι (fun p : ι × PUnit => P.obj (d p.1 * 1)) (i, PUnit.unit)) := by
    rw [← whisker_exchange_assoc]
    change P.obj (d i) ◁ ((P.unitScalar : k) • (P.unitIso.hom ≫
      biproduct.ι (fun _ : PUnit => P.obj (1 : G)) PUnit.unit)) ≫ _ = _
    rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_comp, Linear.smul_comp,
      Category.assoc, ← tensorHom_def'_assoc, P.ι_tensor_ι_comp_tensorator]
  have key := congrArg (fun t => t ≫ biproduct.ι (fun i => P.obj (d i)) i)
    (P.whiskerLeft_unitIso_comp_mulIso (d i))
  simp only [Category.assoc, Linear.smul_comp] at key
  rw [Category.comp_id, rightUnitor_inv_naturality_assoc, reassoc_of% h1, Linear.smul_comp,
    Linear.comp_smul, Category.assoc, Category.assoc,
    P.ι_matHom_of_equiv (fun p : ι × PUnit => d p.1 * 1) d (Equiv.prodPUnit ι)
      (fun p => (P.ω (d p.1) 1 1 : k)) (i, PUnit.unit),
    Linear.comp_smul, Linear.comp_smul, Linear.comp_smul, smul_smul]
  change _ = ((P.unitScalar : k) * (P.ω (d i) 1 1 : kˣ)) • (ρ_ (P.obj (d i))).inv ≫
    P.obj (d i) ◁ P.unitIso.hom ≫ (P.mulIso (d i) 1).hom ≫ P.eqHom (d i * 1) (d i) ≫
      biproduct.ι (fun i => P.obj (d i)) i
  rw [key, Linear.comp_smul, smul_smul, Iso.inv_hom_id_assoc, ← Units.val_mul, ← Units.val_mul,
    mul_mul_mul_comm, mul_inv_cancel, mul_inv_cancel, one_mul, Units.val_one, one_smul]

end Tensorator

/-! ### The functor from graded vector spaces -/

section Functor

open TensorCat TensorCat.VecG

variable [HasFiniteBiproducts D]

/-- The functor from the category of graded vector spaces twisted by the associativity scalars
of a group family to the ambient category: a graded set goes to the direct sum of the members
at the degrees of its elements, and a matrix to the morphism with that matrix. -/
noncomputable def vecFunctor : VecG k P.cocycle ⥤ D where
  obj X := P.sumObj X.deg
  map {X Y} f := P.matHom X.deg Y.deg (mat f)
  map_id X := by
    rw [mat_id]
    exact P.matHom_one X.deg
  map_comp {X Y Z} f g := by
    rw [mat_comp]
    exact (P.matHom_mul X.deg Y.deg Z.deg (mat f) (mat g) (preservesDeg_mat f)).symm

/-- The functor `vecFunctor` on morphisms. -/
theorem vecFunctor_map {X Y : VecG k P.cocycle} (f : X ⟶ Y) :
    P.vecFunctor.map f = P.matHom X.deg Y.deg (mat f) := rfl

/-- The functor `vecFunctor` is additive. -/
instance vecFunctor_additive : P.vecFunctor.Additive where
  map_add {X Y} f g := by
    rw [vecFunctor_map, vecFunctor_map, vecFunctor_map, mat_add]
    exact P.matHom_add X.deg Y.deg (mat f) (mat g)

/-- The functor `vecFunctor` is linear over the ground field. -/
instance vecFunctor_linear : P.vecFunctor.Linear k where
  map_smul {X Y} f r := by
    rw [vecFunctor_map, vecFunctor_map, mat_smul]
    exact P.matHom_smul X.deg Y.deg r (mat f)

/-- The unit isomorphism of the functor `vecFunctor`. -/
noncomputable def vecFunctorUnitIso : 𝟙_ D ≅ P.vecFunctor.obj (𝟙_ (VecG k P.cocycle)) :=
  P.unitSumIso

/-- The tensorator of the functor `vecFunctor`. -/
noncomputable def vecFunctorTensorIso (X Y : VecG k P.cocycle) :
    P.vecFunctor.obj X ⊗ P.vecFunctor.obj Y ≅ P.vecFunctor.obj (X ⊗ Y) :=
  P.tensoratorIso X.deg Y.deg

/-- The monoidal structure of the functor `vecFunctor`: its unit isomorphism and tensorator
with their naturality, associativity and unit laws. -/
noncomputable def vecFunctorCoreMonoidal : P.vecFunctor.CoreMonoidal where
  εIso := P.vecFunctorUnitIso
  μIso := P.vecFunctorTensorIso
  μIso_hom_natural_left {X Y} f X' := by
    have h := P.matHom_tensor_comp_tensorator X.deg Y.deg X'.deg X'.deg (mat f)
      (1 : Matrix X'.ι X'.ι k) (preservesDeg_mat f) (preservesDeg_one X'.deg)
    rw [P.matHom_one, tensorHom_id] at h
    exact h
  μIso_hom_natural_right {X Y} X' f := by
    have h := P.matHom_tensor_comp_tensorator X'.deg X'.deg X.deg Y.deg
      (1 : Matrix X'.ι X'.ι k) (mat f) (preservesDeg_one X'.deg) (preservesDeg_mat f)
    rw [P.matHom_one, id_tensorHom] at h
    exact h
  associativity X Y Z := P.tensorator_assoc X.deg Y.deg Z.deg
  left_unitality X := P.leftUnitor_sumObj X.deg
  right_unitality X := P.rightUnitor_sumObj X.deg

/-- The functor `vecFunctor` is monoidal. -/
noncomputable instance vecFunctor_monoidal : P.vecFunctor.Monoidal :=
  P.vecFunctorCoreMonoidal.toMonoidal

/-- The functor `vecFunctor` is faithful. -/
instance vecFunctor_faithful : P.vecFunctor.Faithful where
  map_injective {X Y} f g h := by
    refine hom_ext fun i j => ?_
    have h' := congrArg (fun t => biproduct.ι (fun i => P.obj (X.deg i)) i ≫ t ≫
      biproduct.π (fun j => P.obj (Y.deg j)) j) h
    have hf := P.ι_matHom_π X.deg Y.deg (mat f) i j
    have hg := P.ι_matHom_π X.deg Y.deg (mat g) i j
    have h'' : mat f i j • P.eqHom (X.deg i) (Y.deg j) =
        mat g i j • P.eqHom (X.deg i) (Y.deg j) := hf.symm.trans (h'.trans hg)
    by_cases hd : X.deg i = Y.deg j
    · rw [← P.eqIso_hom hd] at h''
      exact P.smul_iso_injective (P.eqIso hd) h''
    · rw [mat_eq_zero f hd, mat_eq_zero g hd]

/-- If there are no non-zero morphisms between different members of the group family, the
functor `vecFunctor` is full. -/
theorem vecFunctor_full (hzero : ∀ a b : G, a ≠ b → ∀ f : P.obj a ⟶ P.obj b, f = 0) :
    P.vecFunctor.Full where
  map_surjective {X Y} g := by
    classical
    have hc : ∀ i j, X.deg i = Y.deg j → ∃ c : k,
        biproduct.ι (fun i => P.obj (X.deg i)) i ≫ g ≫
            biproduct.π (fun j => P.obj (Y.deg j)) j =
          c • P.eqHom (X.deg i) (Y.deg j) := fun i j h => by
      obtain ⟨c, hc⟩ := P.exists_smul_iso (P.eqIso h)
        (biproduct.ι (fun i => P.obj (X.deg i)) i ≫ g ≫
          biproduct.π (fun j => P.obj (Y.deg j)) j)
      exact ⟨c, by rw [hc, P.eqIso_hom]⟩
    let M : Matrix X.ι Y.ι k := fun i j =>
      if h : X.deg i = Y.deg j then Classical.choose (hc i j h) else 0
    have hM : PreservesDeg X.deg Y.deg M := fun i j h => dif_neg h
    refine ⟨ofMat M hM, ?_⟩
    refine P.sumObj_hom_ext X.deg Y.deg fun i j => ?_
    refine (P.ι_matHom_π X.deg Y.deg M i j).trans ?_
    by_cases h : X.deg i = Y.deg j
    · have hMij : M i j = Classical.choose (hc i j h) := dif_pos h
      rw [hMij]
      exact (Classical.choose_spec (hc i j h)).symm
    · rw [hM i j h, zero_smul]
      exact (hzero _ _ h _).symm

/-- If every object is isomorphic to a finite direct sum of members of the group family, the
functor `vecFunctor` is essentially surjective. -/
theorem vecFunctor_essSurj
    (hsum : ∀ Y : D, ∃ (n : ℕ) (a : Fin n → G), Nonempty (P.sumObj a ≅ Y)) :
    P.vecFunctor.EssSurj where
  mem_essImage Y := by
    obtain ⟨n, a, ⟨e⟩⟩ := hsum Y
    exact ⟨Obj.of k P.cocycle (Fin n) a, ⟨e⟩⟩

/-- If there are no non-zero morphisms between different members of the group family and every
object is isomorphic to a finite direct sum of members, the functor `vecFunctor` is an
equivalence of categories. -/
theorem vecFunctor_isEquivalence
    (hzero : ∀ a b : G, a ≠ b → ∀ f : P.obj a ⟶ P.obj b, f = 0)
    (hsum : ∀ Y : D, ∃ (n : ℕ) (a : Fin n → G), Nonempty (P.sumObj a ≅ Y)) :
    P.vecFunctor.IsEquivalence :=
  haveI := P.vecFunctor_full hzero
  haveI := P.vecFunctor_essSurj hsum
  { }

end Functor

end GroupFamily

end PointedCenter

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory PointedCenter

universe w v u

/-- **Pointed fusion categories are categories of graded vector spaces.** A pointed fusion
category over an algebraically closed field is tensor equivalent to the category `Vec_G^ω` of
finite-dimensional `G`-graded vector spaces with associator twisted by a 3-cocycle `ω`, for a
finite group `G`: the group of isomorphism classes of its simple objects. -/
theorem exists_isTensorEquivalent_vecG_of_isPointed {k : Type w} [Field k] [IsAlgClosed k]
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [IsFusion k D] (hD : IsPointed D) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (ω : groupCohomology.mulCocycles₃ G kˣ),
      IsTensorEquivalent k (VecG k ω) D := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := D)
  have : HasFiniteBiproducts D := Abelian.hasFiniteBiproducts
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  have hend := IsTensor.unit_end (k := k) (C := D)
  have hunit : ∀ f : 𝟙_ D ⟶ 𝟙_ D, ∃ c : k, f = c • 𝟙 (𝟙_ D) := fun f => by
    obtain ⟨c, hc⟩ := exists_smul_id_eq hend f
    exact ⟨c, hc.symm⟩
  have h1 : 𝟙 (𝟙_ D) ≠ 0 := id_ne_zero_of_bijective_algebraMap hend
  let P : GroupFamily k D (Skeleton D)ˣ := unitsFamily k D hunit h1
  -- the members of the family are simple objects
  have hs : ∀ a : (Skeleton D)ˣ, Simple (unitObj a) := fun a => by
    refine simple_of_finrank_end_eq_one k (unitObj a) ?_
    rw [finrank_eq_one_iff_of_nonzero' (𝟙 (unitObj a)) (P.id_ne_zero a)]
    intro f
    obtain ⟨c, hc⟩ := P.exists_smul a f
    exact ⟨c, hc.symm⟩
  -- hence the group is finite
  have hfin : Finite (Skeleton D)ˣ := by
    have := SimpleClass.finite_of_isFiniteAbelian k D
    refine Finite.of_injective
      (fun a : (Skeleton D)ˣ => @SimpleClass.mk D _ _ (unitObj a) (hs a)) ?_
    intro a b hab
    have := hs a
    have := hs b
    obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff (unitObj a) (unitObj b)).mp hab
    exact unit_ext e
  -- different members admit no non-zero morphism, by Schur's lemma
  have hzero : ∀ a b : (Skeleton D)ˣ, a ≠ b → ∀ f : unitObj a ⟶ unitObj b, f = 0 := by
    intro a b hab f
    by_contra hf
    have := hs a
    have := hs b
    have : IsIso f := isIso_of_hom_simple hf
    exact hab (unit_ext (asIso f))
  -- every object is a finite direct sum of simple, hence invertible, objects
  have hsum : ∀ Y : D, ∃ (n : ℕ) (a : Fin n → (Skeleton D)ˣ), Nonempty (P.sumObj a ≅ Y) := by
    intro Y
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k Y
    have hinv : ∀ i, ∃ Z : D, Nonempty (S i ⊗ Z ≅ 𝟙_ D) ∧ Nonempty (Z ⊗ S i ≅ 𝟙_ D) := fun i =>
      exists_tensor_iso_unit_of_isInvertible (hD (S i) (hS i))
    choose Z hZ hZ' using hinv
    exact ⟨n, fun i => unitOfIso (hZ i).some (hZ' i).some,
      ⟨biproduct.mapIso (fun i => unitObjIso (hZ i).some (hZ' i).some) ≪≫
        (biproduct.uniqueUpToIso S hb).symm ≪≫ e.symm⟩⟩
  have := P.vecFunctor_isEquivalence hzero hsum
  exact ⟨(Skeleton D)ˣ, inferInstance, hfin, P.cocycle, P.vecFunctor, inferInstance,
    IsTensorFunctor.of_isEquivalence P.vecFunctor, inferInstance⟩

end TensorCat
