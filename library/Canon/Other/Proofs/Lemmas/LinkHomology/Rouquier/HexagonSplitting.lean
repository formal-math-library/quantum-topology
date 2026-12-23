import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.Hexagon

/-!
# The copies of `B_i` in `B_i B_j B_i` and of `B_j` in `B_j B_i B_j`

For `j = i + 1` we write down the maps onto the two copies and prove that they and the maps
between `B_i B_j B_i` and `B_j B_i B_j` are complementary, compatibly with the multiplications.
-/

universe u

open CategoryTheory MvPolynomial
open scoped TensorProduct

noncomputable section

namespace Canon.Lemmas.LinkHomology

open Canon.LinkHomology Canon.LinkHomology.GradedBimodule

variable {k : Type u} [CommRing k] {n : ℕ} {M N : GradedBimodule k n} {i j : Fin (n - 1)}
  (h : Adjacent i j)

/-- Values on `1 ⊗ w` of the map that carries the split copy of `B_i` in `B_i B_i ⊗ M` into
`B_i B_j B_i ⊗ M`. -/
def backFun (M : GradedBimodule k n) (i j : Fin (n - 1)) (v : (M.soergelTensor i).carrier) :
    (((M.soergelTensor i).soergelTensor j).soergelTensor i).carrier :=
  pureTensor ((M.soergelTensor i).soergelTensor j) i 1
    (quad M j i ((X (BraidGroup.right j) : SoergelRing k n) • coord₁ v) 0 (-coord₁ v) 0)

/-- The data of that map. -/
def backDatum (M : GradedBimodule k n) :
    LiftDatum ((M.soergelTensor i).shift (-1))
      (((M.soergelTensor i).soergelTensor j).soergelTensor i) i where
  toFun :=
    { toFun := fun v ↦ backFun M i j v
      map_add' := fun (v w : (M.soergelTensor i).carrier) ↦ by
        refine (congrArg (backFun M i j) (rfl : _ = v + w)).trans ?_
        refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [backFun, smul_add]
        abel
      map_smul' := fun c (v : (M.soergelTensor i).carrier) ↦ by
        refine (congrArg (backFun M i j) (rfl : _ = c • v)).trans ?_
        refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp [backFun, coord₀_k_smul, coord₁_k_smul, k_comm] }
  map_sum := fun (v : (M.soergelTensor i).carrier) ↦ by
    obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
    obtain ⟨-, q₁, q₂, q₃, q₄, q₅, q₆⟩ := adjacent_rules h (M' := M.soergelTensor i)
    obtain ⟨-, t₁, t₂, t₃, t₄, -, -⟩ :=
      adjacent_rules h (M' := (M.soergelTensor i).soergelTensor j)
    change backFun M i j (_ • v) = _ • backFun M i j v
    refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [backFun, e, add_smul, mul_smul, smul_add, r₁, r₂, r₃, r₄, q₅, q₆, t₁, t₂,
        left_coord₀, left_coord₁]
    module
  map_prod := fun (v : (M.soergelTensor i).carrier) ↦ by
    obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
    obtain ⟨-, q₁, q₂, q₃, q₄, q₅, q₆⟩ := adjacent_rules h (M' := M.soergelTensor i)
    obtain ⟨-, t₁, t₂, t₃, t₄, -, -⟩ :=
      adjacent_rules h (M' := (M.soergelTensor i).soergelTensor j)
    change backFun M i j (_ • v) = _ • backFun M i j v
    refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [backFun, e, add_smul, mul_smul, smul_add, r₁, r₂, r₃, r₄, q₅, q₆, t₁, t₂,
        left_coord₀, left_coord₁] <;> module
  map_other l h₁ h₂ := fun (v : (M.soergelTensor i).carrier) ↦ by
    obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
    obtain ⟨-, q₁, q₂, q₃, q₄, q₅, q₆⟩ := adjacent_rules h (M' := M.soergelTensor i)
    obtain ⟨-, t₁, t₂, t₃, t₄, -, -⟩ :=
      adjacent_rules h (M' := (M.soergelTensor i).soergelTensor j)
    change backFun M i j (_ • v) = _ • backFun M i j v
    by_cases h₃ : l = BraidGroup.right j
    · subst h₃
      refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [backFun, add_smul, mul_smul, r₁, r₂, r₃, r₄,
          t₃, t₄, right_coord₀, right_coord₁]
      module
    · have hi := X_mem_of_ne k h₁ h₂
      have hj := X_mem_of_ne k (m := j) (e ▸ h₂) h₃
      refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [backFun, coord₀_invariant_smul hi, coord₁_invariant_smul hi,
          coord₀_invariant_smul hj, coord₁_invariant_smul hj]
      module
  map_right l := fun (v : (M.soergelTensor i).carrier) ↦ by
    change backFun M i j (rightVar (k := k) l • v) = rightVar (k := k) l • backFun M i j v
    refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [backFun, coord₀_add_smul, rightVar_comm]
  map_mem {d v} hv := by
    obtain ⟨-, hb⟩ := coord_mem (M := M) (m := i) (d := d - -1) hv
    change backFun M i j v ∈ _
    refine mem_of_coord (mem_of_coord (mem_of_coord ?_ ?_) (mem_of_coord ?_ ?_))
      (mem_of_coord (mem_of_coord ?_ ?_) (mem_of_coord ?_ ?_))
    · simp only [backFun, coord₀_pureTensor_one, coord₀_coord₀_quad]
      rw [show d - 1 + 1 + 1 + 1 = d - -1 - 1 + 2 by ring]
      exact smul_mem_grading (isWeightedHomogeneous_X k _ _) hb
    · simp [backFun]
    · simp only [backFun, coord₀_pureTensor_one, coord₀_coord₁_quad]
      rw [show d - 1 + 1 - 1 + 1 = d - -1 - 1 by ring]
      exact Submodule.neg_mem _ hb
    all_goals simp [backFun]

/-- Values on `1 ⊗ w` of the map that carries the split copy of `B_j` in `B_j B_j ⊗ M` into
`B_j B_i B_j ⊗ M`. -/
def backFun' (M : GradedBimodule k n) (i j : Fin (n - 1)) (v : (M.soergelTensor j).carrier) :
    (((M.soergelTensor j).soergelTensor i).soergelTensor j).carrier :=
  pureTensor ((M.soergelTensor j).soergelTensor i) j 1
    (quad M i j 0 (coord₁ v) (-coord₁ v) 0)

/-- The data of that map. -/
def backDatum' (M : GradedBimodule k n) :
    LiftDatum ((M.soergelTensor j).shift (-1))
      (((M.soergelTensor j).soergelTensor i).soergelTensor j) j where
  toFun :=
    { toFun := fun v ↦ backFun' M i j v
      map_add' := fun (v w : (M.soergelTensor j).carrier) ↦ by
        refine (congrArg (backFun' M i j) (rfl : _ = v + w)).trans ?_
        refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [backFun']
        abel
      map_smul' := fun c (v : (M.soergelTensor j).carrier) ↦ by
        refine (congrArg (backFun' M i j) (rfl : _ = c • v)).trans ?_
        refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp [backFun', coord₀_k_smul, coord₁_k_smul] }
  map_sum := fun (v : (M.soergelTensor j).carrier) ↦ by
    obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
    obtain ⟨-, q₁, q₂, q₃, q₄, q₅, q₆⟩ := adjacent_rules h (M' := M.soergelTensor j)
    obtain ⟨-, -, -, -, -, t₅, t₆⟩ :=
      adjacent_rules h (M' := (M.soergelTensor j).soergelTensor i)
    change backFun' M i j (_ • v) = _ • backFun' M i j v
    refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [backFun', add_smul, mul_smul, r₅, r₆, q₁, q₂, q₃, q₄,
        left_coord₀, left_coord₁, right_coord₀, right_coord₁]
  map_prod := fun (v : (M.soergelTensor j).carrier) ↦ by
    obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
    obtain ⟨-, q₁, q₂, q₃, q₄, q₅, q₆⟩ := adjacent_rules h (M' := M.soergelTensor j)
    obtain ⟨-, -, -, -, -, t₅, t₆⟩ :=
      adjacent_rules h (M' := (M.soergelTensor j).soergelTensor i)
    change backFun' M i j (_ • v) = _ • backFun' M i j v
    refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [backFun', add_smul, mul_smul, r₅, r₆, q₁, q₂, q₃, q₄,
        left_coord₀, left_coord₁, right_coord₀, right_coord₁] <;> module
  map_other l h₁ h₂ := fun (v : (M.soergelTensor j).carrier) ↦ by
    obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
    obtain ⟨-, q₁, q₂, q₃, q₄, q₅, q₆⟩ := adjacent_rules h (M' := M.soergelTensor j)
    obtain ⟨-, -, -, -, -, t₅, t₆⟩ :=
      adjacent_rules h (M' := (M.soergelTensor j).soergelTensor i)
    change backFun' M i j (_ • v) = _ • backFun' M i j v
    by_cases h₃ : l = BraidGroup.left i
    · subst h₃
      refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [backFun', e, add_smul, mul_smul, r₅, r₆,
          t₅, t₆, left_coord₀, left_coord₁]
    · have hj := X_mem_of_ne k h₁ h₂
      have hi := X_mem_of_ne k (m := i) h₃ (e.symm ▸ h₁)
      refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [backFun', coord₀_invariant_smul hi, coord₁_invariant_smul hi,
          coord₀_invariant_smul hj, coord₁_invariant_smul hj]
  map_right l := fun (v : (M.soergelTensor j).carrier) ↦ by
    change backFun' M i j (rightVar (k := k) l • v) = rightVar (k := k) l • backFun' M i j v
    refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [backFun', coord₀_add_smul]
  map_mem {d v} hv := by
    obtain ⟨-, hb⟩ := coord_mem (M := M) (m := j) (d := d - -1) hv
    change backFun' M i j v ∈ _
    refine mem_of_coord (mem_of_coord (mem_of_coord ?_ ?_) (mem_of_coord ?_ ?_))
      (mem_of_coord (mem_of_coord ?_ ?_) (mem_of_coord ?_ ?_))
    · simp [backFun']
    · simp only [backFun', coord₀_pureTensor_one, coord₁_coord₀_quad]
      rwa [show d - 1 + 1 + 1 - 1 = d - -1 - 1 by ring]
    · simp only [backFun', coord₀_pureTensor_one, coord₀_coord₁_quad]
      rw [show d - 1 + 1 - 1 + 1 = d - -1 - 1 by ring]
      exact Submodule.neg_mem _ hb
    all_goals simp [backFun']

/-- The map `B_i B_i ⊗ M{-1} → B_i B_j B_i ⊗ M` onto the copy of `B_i`. -/
def backHom (M : GradedBimodule k n) :
    ((M.soergelTensor i).soergelTensor i).shift (-1) ⟶
      ((M.soergelTensor i).soergelTensor j).soergelTensor i :=
  shiftTensorHom (M.soergelTensor i) i (-1) ≫ (backDatum h M).extend

/-- The map `B_j B_j ⊗ M{-1} → B_j B_i B_j ⊗ M` onto the copy of `B_j`. -/
def backHom' (M : GradedBimodule k n) :
    ((M.soergelTensor j).soergelTensor j).shift (-1) ⟶
      ((M.soergelTensor j).soergelTensor i).soergelTensor j :=
  shiftTensorHom (M.soergelTensor j) j (-1) ≫ (backDatum' h M).extend

theorem coord_backHom (u : ((M.soergelTensor i).soergelTensor i).carrier) :
    coord₀ (coord₀ (coord₀ ((backHom h M).toLinearMap u))) =
        (X (BraidGroup.right j) : SoergelRing k n) • coord₁ (coord₀ u) ∧
      coord₁ (coord₀ (coord₀ ((backHom h M).toLinearMap u))) = 0 ∧
      coord₀ (coord₁ (coord₀ ((backHom h M).toLinearMap u))) = -coord₁ (coord₀ u) ∧
      coord₁ (coord₁ (coord₀ ((backHom h M).toLinearMap u))) = 0 ∧
      coord₀ (coord₀ (coord₁ ((backHom h M).toLinearMap u))) =
        (X (BraidGroup.right j) : SoergelRing k n) • coord₁ (coord₁ u) ∧
      coord₁ (coord₀ (coord₁ ((backHom h M).toLinearMap u))) = 0 ∧
      coord₀ (coord₁ (coord₁ ((backHom h M).toLinearMap u))) = -coord₁ (coord₁ u) ∧
      coord₁ (coord₁ (coord₁ ((backHom h M).toLinearMap u))) = 0 := by
  have key : (backHom h M).toLinearMap u = backFun M i j (coord₀ u) +
      (X (BraidGroup.left i) : SoergelRing k n) • backFun M i j (coord₁ u) := rfl
  rw [key]
  simp [backFun, smul_pureTensor]

theorem coord_backHom' (u : ((M.soergelTensor j).soergelTensor j).carrier) :
    coord₀ (coord₀ (coord₀ ((backHom' h M).toLinearMap u))) = 0 ∧
      coord₁ (coord₀ (coord₀ ((backHom' h M).toLinearMap u))) = coord₁ (coord₀ u) ∧
      coord₀ (coord₁ (coord₀ ((backHom' h M).toLinearMap u))) = -coord₁ (coord₀ u) ∧
      coord₁ (coord₁ (coord₀ ((backHom' h M).toLinearMap u))) = 0 ∧
      coord₀ (coord₀ (coord₁ ((backHom' h M).toLinearMap u))) = 0 ∧
      coord₁ (coord₀ (coord₁ ((backHom' h M).toLinearMap u))) = coord₁ (coord₁ u) ∧
      coord₀ (coord₁ (coord₁ ((backHom' h M).toLinearMap u))) = -coord₁ (coord₁ u) ∧
      coord₁ (coord₁ (coord₁ ((backHom' h M).toLinearMap u))) = 0 := by
  have key : (backHom' h M).toLinearMap u = backFun' M i j (coord₀ u) +
      (X (BraidGroup.left j) : SoergelRing k n) • backFun' M i j (coord₁ u) := rfl
  rw [key]
  simp [backFun', smul_pureTensor]

/-- `B_a B_b B_a ⊗ M → B_a B_a ⊗ M{-1}`, multiplication in the middle. -/
def dropMiddle (M : GradedBimodule k n) (a b : Fin (n - 1)) :
    ((M.soergelTensor a).soergelTensor b).soergelTensor a ⟶
      ((M.soergelTensor a).soergelTensor a).shift (-1) :=
  soergelTensorMap a (soergelMul (M.soergelTensor a) b) ≫ tensorShiftHom (M.soergelTensor a) a (-1)

/-- `B_a B_b B_a ⊗ M → B_a B_b ⊗ M{-1}`, multiplication on the right. -/
def dropLast (M : GradedBimodule k n) (a b : Fin (n - 1)) :
    ((M.soergelTensor a).soergelTensor b).soergelTensor a ⟶
      ((M.soergelTensor b).soergelTensor a).shift (-1) :=
  soergelTensorMap a (soergelTensorMap b (soergelMul M a) ≫ tensorShiftHom M b (-1)) ≫
    tensorShiftHom (M.soergelTensor b) a (-1)

theorem coord_dropMiddle {a b : Fin (n - 1)}
    (t : (((M.soergelTensor a).soergelTensor b).soergelTensor a).carrier)
    {u : ((M.soergelTensor a).soergelTensor a).carrier}
    (hu : u = (dropMiddle M a b).toLinearMap t) :
    coord₀ u =
        coord₀ (coord₀ t) + (X (BraidGroup.left b) : SoergelRing k n) • coord₁ (coord₀ t) ∧
      coord₁ u =
        coord₀ (coord₁ t) + (X (BraidGroup.left b) : SoergelRing k n) • coord₁ (coord₁ t) := by
  subst hu
  exact ⟨((coord_soergelTensorMap (soergelMul (M.soergelTensor a) b) t).1.trans
      (soergelMul_eq (coord₀ t)) :),
    ((coord_soergelTensorMap (soergelMul (M.soergelTensor a) b) t).2.trans
      (soergelMul_eq (coord₁ t)) :)⟩

theorem coord_dropLast {a b : Fin (n - 1)}
    (t : (((M.soergelTensor a).soergelTensor b).soergelTensor a).carrier)
    {u : ((M.soergelTensor b).soergelTensor a).carrier}
    (hu : u = (dropLast M a b).toLinearMap t) :
    coord₀ (coord₀ u) = coord₀ (coord₀ (coord₀ t)) +
        (X (BraidGroup.left a) : SoergelRing k n) • coord₁ (coord₀ (coord₀ t)) ∧
      coord₁ (coord₀ u) = coord₀ (coord₁ (coord₀ t)) +
        (X (BraidGroup.left a) : SoergelRing k n) • coord₁ (coord₁ (coord₀ t)) ∧
      coord₀ (coord₁ u) = coord₀ (coord₀ (coord₁ t)) +
        (X (BraidGroup.left a) : SoergelRing k n) • coord₁ (coord₀ (coord₁ t)) ∧
      coord₁ (coord₁ u) = coord₀ (coord₁ (coord₁ t)) +
        (X (BraidGroup.left a) : SoergelRing k n) • coord₁ (coord₁ (coord₁ t)) := by
  subst hu
  have e := coord_soergelTensorMap (m := a)
    (soergelTensorMap b (soergelMul M a) ≫ tensorShiftHom M b (-1)) t
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((congrArg coord₀ e.1).trans
      ((coord_soergelTensorMap (soergelMul M a) _).1.trans (soergelMul_eq _)) :)
  · exact ((congrArg coord₁ e.1).trans
      ((coord_soergelTensorMap (soergelMul M a) _).2.trans (soergelMul_eq _)) :)
  · exact ((congrArg coord₀ e.2).trans
      ((coord_soergelTensorMap (soergelMul M a) _).1.trans (soergelMul_eq _)) :)
  · exact ((congrArg coord₁ e.2).trans
      ((coord_soergelTensorMap (soergelMul M a) _).2.trans (soergelMul_eq _)) :)

theorem hexHom_comp_hexHom' (M : GradedBimodule k n) :
    hexHom h M ≫ hexHom' h M + dropMiddle M i j ≫ backHom h M = 𝟙 _ := by
  refine hom_ext (LinearMap.ext fun t ↦ ?_)
  let u : ((M.soergelTensor i).soergelTensor i).carrier := (dropMiddle M i j).toLinearMap t
  let v := (hexHom h M).toLinearMap t
  change (hexHom' h M).toLinearMap v + (backHom h M).toLinearMap u = t
  obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
  obtain ⟨u₀, u₁⟩ := coord_dropMiddle t (u := u) rfl
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := coord_hexHom h t
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := coord_hexHom' h v
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := coord_backHom h u
  refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, v, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, c₁, c₂, c₃, c₄, c₅,
      c₆, c₇, c₈, u₀, u₁, r₂, smul_add, sub_smul] <;> module

theorem hexHom'_comp_hexHom (M : GradedBimodule k n) :
    hexHom' h M ≫ hexHom h M + dropMiddle M j i ≫ backHom' h M = 𝟙 _ := by
  refine hom_ext (LinearMap.ext fun t ↦ ?_)
  let u : ((M.soergelTensor j).soergelTensor j).carrier := (dropMiddle M j i).toLinearMap t
  let v := (hexHom' h M).toLinearMap t
  change (hexHom h M).toLinearMap v + (backHom' h M).toLinearMap u = t
  obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
  obtain ⟨u₀, u₁⟩ := coord_dropMiddle t (u := u) rfl
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := coord_hexHom' h t
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := coord_hexHom h v
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := coord_backHom' h u
  refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, v, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, c₁, c₂, c₃, c₄, c₅,
      c₆, c₇, c₈, u₀, u₁, r₆, sub_smul] <;> module

theorem backHom_comp_hexHom (M : GradedBimodule k n) : backHom h M ≫ hexHom h M = 0 := by
  refine hom_ext (LinearMap.ext fun (u : ((M.soergelTensor i).soergelTensor i).carrier) ↦ ?_)
  let v := (backHom h M).toLinearMap u
  change (hexHom h M).toLinearMap v = 0
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := coord_hexHom h v
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := coord_backHom h u
  refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, v, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈]

theorem backHom'_comp_hexHom' (M : GradedBimodule k n) :
    backHom' h M ≫ hexHom' h M = 0 := by
  refine hom_ext (LinearMap.ext fun (u : ((M.soergelTensor j).soergelTensor j).carrier) ↦ ?_)
  let v := (backHom' h M).toLinearMap u
  change (hexHom' h M).toLinearMap v = 0
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := coord_hexHom' h v
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := coord_backHom' h u
  refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, v, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈]

/-- The hexagon map and multiplication on the left. -/
theorem hexHom_mul (M : GradedBimodule k n) :
    hexHom h M ≫ soergelMul ((M.soergelTensor j).soergelTensor i) j =
      hexHom h M ≫ hexHom' h M ≫ dropLast M i j := by
  refine hom_ext (LinearMap.ext fun t ↦ ?_)
  let v := (hexHom h M).toLinearMap t
  let w := (hexHom' h M).toLinearMap v
  let u : ((M.soergelTensor j).soergelTensor i).carrier := (dropLast M i j).toLinearMap w
  change (soergelMul ((M.soergelTensor j).soergelTensor i) j).toLinearMap v = u
  rw [soergelMul_eq]
  obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
  obtain ⟨-, q₁, q₂, -, -, -, -⟩ := adjacent_rules h (M' := M.soergelTensor j)
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := coord_hexHom h t
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := coord_hexHom' h v
  obtain ⟨u₁, u₂, u₃, u₄⟩ := coord_dropLast w (u := u) rfl
  refine soergelTensor_ext (soergelTensor_ext ?_ ?_) (soergelTensor_ext ?_ ?_) <;>
    simp [u₁, u₂, u₃, u₄, w, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, v, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈,
      r₅, r₆, q₁, q₂, left_coord₀, left_coord₁, add_smul,
      sub_smul, mul_smul, smul_add] <;> module

/-- The hexagon map and multiplication on the right. -/
theorem hexHom_dropLast (M : GradedBimodule k n) :
    hexHom h M ≫ dropLast M j i =
      hexHom h M ≫ hexHom' h M ≫ soergelMul ((M.soergelTensor i).soergelTensor j) i := by
  refine hom_ext (LinearMap.ext fun t ↦ ?_)
  let v := (hexHom h M).toLinearMap t
  let w := (hexHom' h M).toLinearMap v
  let u : ((M.soergelTensor i).soergelTensor j).carrier := (dropLast M j i).toLinearMap v
  change u = (soergelMul ((M.soergelTensor i).soergelTensor j) i).toLinearMap w
  rw [soergelMul_eq]
  obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
  obtain ⟨-, -, -, -, -, q₅, q₆⟩ := adjacent_rules h (M' := M.soergelTensor i)
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := coord_hexHom h t
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := coord_hexHom' h v
  obtain ⟨u₁, u₂, u₃, u₄⟩ := coord_dropLast v (u := u) rfl
  refine soergelTensor_ext (soergelTensor_ext ?_ ?_) (soergelTensor_ext ?_ ?_) <;>
    simp [u₁, u₂, u₃, u₄, w, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, v, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈,
      q₅, q₆, left_coord₀, left_coord₁, e, add_smul,
      sub_smul, mul_smul] <;> module

/-- The reverse hexagon map and multiplication on the left. -/
theorem hexHom'_mul (M : GradedBimodule k n) :
    hexHom' h M ≫ soergelMul ((M.soergelTensor i).soergelTensor j) i =
      hexHom' h M ≫ hexHom h M ≫ dropLast M j i := by
  refine hom_ext (LinearMap.ext fun t ↦ ?_)
  let v := (hexHom' h M).toLinearMap t
  let w := (hexHom h M).toLinearMap v
  let u : ((M.soergelTensor i).soergelTensor j).carrier := (dropLast M j i).toLinearMap w
  change (soergelMul ((M.soergelTensor i).soergelTensor j) i).toLinearMap v = u
  rw [soergelMul_eq]
  obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
  obtain ⟨-, -, -, -, -, q₅, q₆⟩ := adjacent_rules h (M' := M.soergelTensor i)
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := coord_hexHom' h t
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := coord_hexHom h v
  obtain ⟨u₁, u₂, u₃, u₄⟩ := coord_dropLast w (u := u) rfl
  refine soergelTensor_ext (soergelTensor_ext ?_ ?_) (soergelTensor_ext ?_ ?_) <;>
    simp [u₁, u₂, u₃, u₄, w, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, v, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈,
      q₅, q₆, left_coord₀, left_coord₁, e, add_smul,
      sub_smul, mul_smul] <;> module

/-- The reverse hexagon map and multiplication on the right. -/
theorem hexHom'_dropLast (M : GradedBimodule k n) :
    hexHom' h M ≫ dropLast M i j =
      hexHom' h M ≫ hexHom h M ≫ soergelMul ((M.soergelTensor j).soergelTensor i) j := by
  refine hom_ext (LinearMap.ext fun t ↦ ?_)
  let v := (hexHom' h M).toLinearMap t
  let w := (hexHom h M).toLinearMap v
  let u : ((M.soergelTensor j).soergelTensor i).carrier := (dropLast M i j).toLinearMap v
  change u = (soergelMul ((M.soergelTensor j).soergelTensor i) j).toLinearMap w
  rw [soergelMul_eq]
  obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
  obtain ⟨-, q₁, q₂, -, -, -, -⟩ := adjacent_rules h (M' := M.soergelTensor j)
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := coord_hexHom' h t
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := coord_hexHom h v
  obtain ⟨u₁, u₂, u₃, u₄⟩ := coord_dropLast v (u := u) rfl
  refine soergelTensor_ext (soergelTensor_ext ?_ ?_) (soergelTensor_ext ?_ ?_) <;>
    simp [u₁, u₂, u₃, u₄, w, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, v, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈,
      r₅, r₆, q₁, q₂, left_coord₀, left_coord₁, add_smul,
      sub_smul, mul_smul, smul_add] <;> module

end Canon.Lemmas.LinkHomology
