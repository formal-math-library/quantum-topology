import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.Primitive

/-!
# The splitting of `B_m ⊗ B_m`

The identities between multiplication, unit, middle coordinate and insertion that show
`B_m ⊗ B_m ≅ B_m{1} ⊕ B_m{-1}`, with their naturality.
-/

universe u

open CategoryTheory MvPolynomial
open scoped TensorProduct

noncomputable section

namespace Canon.Lemmas.LinkHomology

open Canon.LinkHomology Canon.LinkHomology.GradedBimodule

variable {k : Type u} [CommRing k] {n : ℕ} {M N : GradedBimodule k n} {m : Fin (n - 1)}

theorem coord_soergelUnitMap (x : (M.shift 1).carrier) :
    coord₀ ((soergelUnitMap M m).toLinearMap x) =
      -((X (BraidGroup.right m) : SoergelRing k n) • (show M.carrier from x)) ∧
    coord₁ ((soergelUnitMap M m).toLinearMap x) = (show M.carrier from x) := by
  rw [soergelUnitMap_apply, coord₀_sub, coord₁_sub, coord₀_pureTensor_one, coord₁_pureTensor_one,
    coord₀_pureTensor_X, coord₁_pureTensor_X, zero_sub, sub_zero]
  exact ⟨rfl, rfl⟩

/-- `B_m ⊗ M{1} → (B_m ⊗ B_m ⊗ M)` by the unit inside, then the middle coordinate, is the
identity. -/
theorem map_unit_middleHom (M : GradedBimodule k n) (m : Fin (n - 1)) :
    soergelTensorMap m (soergelUnitMap M m) ≫ middleHom M m = 𝟙 _ := by
  refine hom_ext (LinearMap.ext fun t ↦ soergelTensor_ext ?_ ?_)
  · exact (coord_middleHom _).1.trans ((congrArg coord₁
      (coord_soergelTensorMap (soergelUnitMap M m) t).1).trans (coord_soergelUnitMap _).2)
  · exact (coord_middleHom _).2.trans ((congrArg coord₁
      (coord_soergelTensorMap (soergelUnitMap M m) t).2).trans (coord_soergelUnitMap _).2)

/-- The unit outside, then the middle coordinate, is the identity. -/
theorem unit_middleHom (M : GradedBimodule k n) (m : Fin (n - 1)) :
    soergelUnitMap (M.soergelTensor m) m ≫ middleHom M m ≫ tensorShiftHom M m 1 = 𝟙 _ := by
  refine hom_ext (LinearMap.ext fun (t : (M.soergelTensor m).carrier) ↦ ?_)
  let u := (soergelUnitMap (M.soergelTensor m) m).toLinearMap t
  change (show (M.soergelTensor m).carrier from (middleHom M m).toLinearMap u) = t
  have h₀ : coord₁ (coord₀ u) = coord₀ t := by
    rw [(coord_soergelUnitMap _).1, coord₁_neg, (coord₀_right_smul _).2, neg_neg]
  have h₁ : coord₁ (coord₁ u) = coord₁ t := by rw [(coord_soergelUnitMap _).2]
  exact soergelTensor_ext ((coord_middleHom u).1.trans h₀) ((coord_middleHom u).2.trans h₁)

/-- Insertion, then multiplication outside, is the identity. -/
theorem insertHom_mul (M : GradedBimodule k n) (m : Fin (n - 1)) :
    shiftTensorHom M m (-1) ≫ insertHom M m ≫ soergelMul (M.soergelTensor m) m = 𝟙 _ := by
  refine hom_ext (LinearMap.ext fun (t : (M.soergelTensor m).carrier) ↦ ?_)
  let u := (insertHom M m).toLinearMap t
  change (soergelMul (M.soergelTensor m) m).toLinearMap u = t
  rw [soergelMul_eq]
  refine soergelTensor_ext ?_ ?_
  · rw [coord₀_add, (coord₀_left_smul _).1]
    erw [(coord_insertHom t).1, (coord_insertHom t).2]
    rw [coord₀_pureTensor_one, coord₁_pureTensor_one, smul_zero, neg_zero, add_zero]
  · rw [coord₁_add, (coord₀_left_smul _).2]
    erw [(coord_insertHom t).1, (coord_insertHom t).2]
    rw [coord₁_pureTensor_one, coord₁_pureTensor_one, coord₀_pureTensor_one, smul_zero, add_zero,
      zero_add]

/-- Insertion, then multiplication inside, is the identity. -/
theorem insertHom_map_mul (M : GradedBimodule k n) (m : Fin (n - 1)) :
    insertHom M m ≫ soergelTensorMap m (soergelMul M m) = 𝟙 _ := by
  refine hom_ext (LinearMap.ext fun t ↦ soergelTensor_ext ?_ ?_)
  · refine (coord_soergelTensorMap (soergelMul M m) _).1.trans ?_
    rw [(coord_insertHom t).1, soergelMul_eq, coord₀_pureTensor_one, coord₁_pureTensor_one,
      smul_zero, add_zero]
    rfl
  · refine (coord_soergelTensorMap (soergelMul M m) _).2.trans ?_
    rw [(coord_insertHom t).2, soergelMul_eq, coord₀_pureTensor_one, coord₁_pureTensor_one,
      smul_zero, add_zero]
    rfl

/-- Insertion, then the middle coordinate, is zero. -/
theorem insertHom_middleHom (M : GradedBimodule k n) (m : Fin (n - 1)) :
    insertHom M m ≫ middleHom M m = 0 := by
  refine hom_ext (LinearMap.ext fun t ↦ soergelTensor_ext ?_ ?_)
  · refine (coord_middleHom _).1.trans ?_
    rw [(coord_insertHom t).1, coord₁_pureTensor_one]
    exact coord₀_zero.symm
  · refine (coord_middleHom _).2.trans ?_
    rw [(coord_insertHom t).2, coord₁_pureTensor_one]
    exact coord₁_zero.symm

/-- `B_m ⊗ B_m ⊗ M` splits, with the unit inside and multiplication outside. -/
theorem splitting_map_unit (M : GradedBimodule k n) (m : Fin (n - 1)) :
    middleHom M m ≫ soergelTensorMap m (soergelUnitMap M m) +
      (𝟙 _ - middleHom M m ≫ soergelTensorMap m (soergelUnitMap M m)) ≫
        soergelMul (M.soergelTensor m) m ≫ shiftTensorHom M m (-1) ≫ insertHom M m = 𝟙 _ := by
  refine hom_ext (LinearMap.ext fun (u : ((M.soergelTensor m).soergelTensor m).carrier) ↦ ?_)
  let A : ((M.soergelTensor m).soergelTensor m).carrier :=
    (soergelTensorMap m (soergelUnitMap M m)).toLinearMap ((middleHom M m).toLinearMap u)
  let v : (M.soergelTensor m).carrier :=
    (soergelMul (M.soergelTensor m) m).toLinearMap (u - A)
  change A + (insertHom M m).toLinearMap v = u
  have a₀₀ : coord₀ (coord₀ A) =
      -((X (BraidGroup.right m) : SoergelRing k n) • coord₁ (coord₀ u)) := by
    rw [(coord_soergelTensorMap _ _).1, (coord_soergelUnitMap _).1, (coord_middleHom u).1]
  have a₀₁ : coord₁ (coord₀ A) = coord₁ (coord₀ u) := by
    rw [(coord_soergelTensorMap _ _).1, (coord_soergelUnitMap _).2, (coord_middleHom u).1]
  have a₁₀ : coord₀ (coord₁ A) =
      -((X (BraidGroup.right m) : SoergelRing k n) • coord₁ (coord₁ u)) := by
    rw [(coord_soergelTensorMap _ _).2, (coord_soergelUnitMap _).1, (coord_middleHom u).2]
  have a₁₁ : coord₁ (coord₁ A) = coord₁ (coord₁ u) := by
    rw [(coord_soergelTensorMap _ _).2, (coord_soergelUnitMap _).2, (coord_middleHom u).2]
  have i₀ : coord₀ ((insertHom M m).toLinearMap v) = pureTensor M m 1 (coord₀ v) :=
    (coord_insertHom v).1
  have i₁ : coord₁ ((insertHom M m).toLinearMap v) = pureTensor M m 1 (coord₁ v) :=
    (coord_insertHom v).2
  have hv : v = coord₀ (u - A) + (X (BraidGroup.left m) : SoergelRing k n) • coord₁ (u - A) :=
    soergelMul_eq _
  refine soergelTensor_ext (soergelTensor_ext ?_ ?_) (soergelTensor_ext ?_ ?_)
  · simp only [coord₀_add, i₀, coord₀_pureTensor_one, a₀₀]
    rw [hv]
    simp only [coord₀_add, coord₀_sub, coord₁_sub, (coord₀_left_smul _).1, a₀₀, a₁₁]
    module
  · simp only [coord₀_add, coord₁_add, i₀, coord₁_pureTensor_one, a₀₁,
      add_zero]
  · simp only [coord₁_add, coord₀_add, i₁, coord₀_pureTensor_one, a₁₀]
    rw [hv]
    simp only [coord₁_add, coord₀_sub, coord₁_sub, (coord₀_left_smul _).2, a₀₁, a₁₀, a₁₁]
    module
  · simp only [coord₁_add, i₁, coord₁_pureTensor_one, a₁₁, add_zero]

/-- `B_m ⊗ B_m ⊗ M` splits, with the unit outside and multiplication inside. -/
theorem splitting_unit (M : GradedBimodule k n) (m : Fin (n - 1)) :
    (middleHom M m ≫ tensorShiftHom M m 1) ≫ soergelUnitMap (M.soergelTensor m) m +
      (𝟙 _ - (middleHom M m ≫ tensorShiftHom M m 1) ≫ soergelUnitMap (M.soergelTensor m) m) ≫
        soergelTensorMap m (soergelMul M m) ≫ insertHom M m = 𝟙 _ := by
  refine hom_ext (LinearMap.ext fun (u : ((M.soergelTensor m).soergelTensor m).carrier) ↦ ?_)
  let z : (M.soergelTensor m).carrier := (middleHom M m).toLinearMap u
  let A : ((M.soergelTensor m).soergelTensor m).carrier :=
    (soergelUnitMap (M.soergelTensor m) m).toLinearMap z
  let v : ((M.shift (-1)).soergelTensor m).carrier :=
    (soergelTensorMap m (soergelMul M m)).toLinearMap (u - A)
  change A + (insertHom M m).toLinearMap v = u
  have z₀ : coord₀ z = coord₁ (coord₀ u) := (coord_middleHom u).1
  have z₁ : coord₁ z = coord₁ (coord₁ u) := (coord_middleHom u).2
  have a₀ : coord₀ A = -((X (BraidGroup.right m) : SoergelRing k n) • z) :=
    (coord_soergelUnitMap _).1
  have a₁ : coord₁ A = z := (coord_soergelUnitMap _).2
  have v₀ : @Eq M.carrier (coord₀ v) (coord₀ (coord₀ (u - A)) +
      (X (BraidGroup.left m) : SoergelRing k n) • coord₁ (coord₀ (u - A))) := by
    refine (coord_soergelTensorMap (soergelMul M m) _).1.trans (soergelMul_eq _)
  have v₁ : @Eq M.carrier (coord₁ v) (coord₀ (coord₁ (u - A)) +
      (X (BraidGroup.left m) : SoergelRing k n) • coord₁ (coord₁ (u - A))) := by
    refine (coord_soergelTensorMap (soergelMul M m) _).2.trans (soergelMul_eq _)
  refine soergelTensor_ext (soergelTensor_ext ?_ ?_) (soergelTensor_ext ?_ ?_)
  · simp only [coord₀_add, (coord_insertHom _).1, coord₀_pureTensor_one]
    rw [v₀]
    simp only [coord₀_sub, coord₁_sub, a₀, coord₀_neg, coord₁_neg, (coord₀_right_smul _).1,
      (coord₀_right_smul _).2, z₀, z₁]
    module
  · simp only [coord₀_add, coord₁_add, (coord_insertHom _).1, coord₁_pureTensor_one, a₀,
      coord₁_neg, (coord₀_right_smul _).2, z₀, neg_neg, add_zero]
  · simp only [coord₁_add, coord₀_add, (coord_insertHom _).2, coord₀_pureTensor_one]
    rw [v₁]
    simp only [coord₀_sub, coord₁_sub, a₁, z₀, z₁]
    module
  · simp only [coord₁_add, (coord_insertHom _).2, coord₁_pureTensor_one, a₁, z₁, add_zero]

theorem middleHom_naturality (f : M ⟶ N) :
    soergelTensorMap m (soergelTensorMap m f) ≫ middleHom N m =
      middleHom M m ≫ soergelTensorMap m (shiftMap f 1) := by
  refine hom_ext (LinearMap.ext fun t ↦ soergelTensor_ext ?_ ?_)
  · refine (coord_middleHom _).1.trans ((congrArg coord₁ (coord_soergelTensorMap _ t).1).trans
      ((coord_soergelTensorMap f _).2.trans ?_))
    refine Eq.trans ?_ (coord_soergelTensorMap (shiftMap f 1) _).1.symm
    exact congrArg f.toLinearMap (coord_middleHom t).1.symm
  · refine (coord_middleHom _).2.trans ((congrArg coord₁ (coord_soergelTensorMap _ t).2).trans
      ((coord_soergelTensorMap f _).2.trans ?_))
    refine Eq.trans ?_ (coord_soergelTensorMap (shiftMap f 1) _).2.symm
    exact congrArg f.toLinearMap (coord_middleHom t).2.symm

theorem insertHom_naturality (f : M ⟶ N) :
    soergelTensorMap m (shiftMap f (-1)) ≫ insertHom N m =
      insertHom M m ≫ soergelTensorMap m (soergelTensorMap m f) := by
  refine hom_ext (LinearMap.ext fun t ↦ soergelTensor_ext ?_ ?_)
  · refine (coord_insertHom _).1.trans ?_
    refine Eq.trans ?_ (coord_soergelTensorMap _ _).1.symm
    refine Eq.trans ?_ ((congrArg (soergelTensorMap m f).toLinearMap (coord_insertHom t).1).trans
      (soergelTensorMap_pureTensor f 1 _)).symm
    exact congrArg (pureTensor N m 1) (coord_soergelTensorMap (shiftMap f (-1)) t).1
  · refine (coord_insertHom _).2.trans ?_
    refine Eq.trans ?_ (coord_soergelTensorMap _ _).2.symm
    refine Eq.trans ?_ ((congrArg (soergelTensorMap m f).toLinearMap (coord_insertHom t).2).trans
      (soergelTensorMap_pureTensor f 1 _)).symm
    exact congrArg (pureTensor N m 1) (coord_soergelTensorMap (shiftMap f (-1)) t).2

theorem tensorShiftHom_naturality (f : M ⟶ N) (s : ℤ) :
    soergelTensorMap m (shiftMap f s) ≫ tensorShiftHom N m s =
      tensorShiftHom M m s ≫ shiftMap (soergelTensorMap m f) s := by
  refine hom_ext (LinearMap.ext fun t ↦ soergelTensor_ext (M := N) ?_ ?_)
  · exact ((coord_soergelTensorMap (shiftMap f s) t).1.trans
      (coord_soergelTensorMap (M := M) f t).1.symm :)
  · exact ((coord_soergelTensorMap (shiftMap f s) t).2.trans
      (coord_soergelTensorMap (M := M) f t).2.symm :)

end Canon.Lemmas.LinkHomology
