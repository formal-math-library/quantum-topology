import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.Coordinates

/-!
# Natural maps between products of the `B_m`

The isomorphism between tensoring and regrading, the two maps that split `B_m ⊗ B_m` into two
copies of `B_m`, and their behaviour in coordinates.
-/

universe u

open CategoryTheory MvPolynomial
open scoped TensorProduct

noncomputable section

namespace Canon.Lemmas.LinkHomology

open Canon.LinkHomology Canon.LinkHomology.GradedBimodule

variable {k : Type u} [CommRing k] {n : ℕ} {M N : GradedBimodule k n} {m : Fin (n - 1)}

theorem pureTensor_one_mem {d : ℤ} {x : M.carrier} (hx : x ∈ M.grading (d + 1)) :
    pureTensor M m 1 x ∈ (M.soergelTensor m).grading d :=
  M.tmul_mem_soergelTensorGrading m (e := 0) (zero_add _) (isWeightedHomogeneous_one k _) hx

theorem pureTensor_X_mem {d : ℤ} {x : M.carrier} (hx : x ∈ M.grading (d - 1)) :
    pureTensor M m (X (BraidGroup.left m)) x ∈ (M.soergelTensor m).grading d :=
  M.tmul_mem_soergelTensorGrading m (e := 2) (by ring) (isWeightedHomogeneous_X k _ _) hx

/-- Degrees in `B_m ⊗ M` are read off from the coordinates. -/
theorem mem_of_coord {d : ℤ} {t : (M.soergelTensor m).carrier}
    (h₀ : coord₀ t ∈ M.grading (d + 1)) (h₁ : coord₁ t ∈ M.grading (d - 1)) :
    t ∈ (M.soergelTensor m).grading d := by
  rw [eq_pureTensor_coord t]
  exact Submodule.add_mem _ (pureTensor_one_mem h₀) (pureTensor_X_mem h₁)

/-- `B_m ⊗ M{s} → (B_m ⊗ M){s}`, the identity on elements. -/
def tensorShiftHom (M : GradedBimodule k n) (m : Fin (n - 1)) (s : ℤ) :
    (M.shift s).soergelTensor m ⟶ (M.soergelTensor m).shift s where
  toLinearMap :=
    { toFun := fun t ↦ t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_mem := fun {d t} ht ↦ by
    obtain ⟨h₀, h₁⟩ := coord_mem ht
    refine mem_of_coord ?_ ?_
    · rw [show d - s + 1 = d + 1 - s by ring]; exact h₀
    · rw [show d - s - 1 = d - 1 - s by ring]; exact h₁

/-- `(B_m ⊗ M){s} → B_m ⊗ M{s}`, the identity on elements. -/
def shiftTensorHom (M : GradedBimodule k n) (m : Fin (n - 1)) (s : ℤ) :
    (M.soergelTensor m).shift s ⟶ (M.shift s).soergelTensor m where
  toLinearMap :=
    { toFun := fun t ↦ t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_mem := fun {d t} ht ↦ by
    obtain ⟨h₀, h₁⟩ := coord_mem (M := M) (m := m) (d := d - s) ht
    refine mem_of_coord ?_ ?_
    · change coord₀ (M := M) (m := m) t ∈ M.grading (d + 1 - s)
      rw [show d + 1 - s = d - s + 1 by ring]; exact h₀
    · change coord₁ (M := M) (m := m) t ∈ M.grading (d - 1 - s)
      rw [show d - 1 - s = d - s - 1 by ring]; exact h₁

/-- `B_m ⊗ M{s} ≅ (B_m ⊗ M){s}`. -/
def tensorShiftIso (M : GradedBimodule k n) (m : Fin (n - 1)) (s : ℤ) :
    (M.shift s).soergelTensor m ≅ (M.soergelTensor m).shift s where
  hom := tensorShiftHom M m s
  inv := shiftTensorHom M m s

@[simp]
theorem tensorShiftHom_apply (s : ℤ) (t : ((M.shift s).soergelTensor m).carrier) :
    (tensorShiftHom M m s).toLinearMap t = t := rfl

/-- `M{s}{-s} → M`, the identity on elements. -/
def unshiftHom (M : GradedBimodule k n) {s s' : ℤ} (h : s + s' = 0) :
    (M.shift s).shift s' ⟶ M where
  toLinearMap :=
    { toFun := fun t ↦ t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_mem := fun {d t} ht ↦ by
    change t ∈ M.grading d
    rwa [show d = d - s' - s by omega]

/-- `M → M{s}{-s}`, the identity on elements. -/
def reshiftHom (M : GradedBimodule k n) {s s' : ℤ} (h : s + s' = 0) :
    M ⟶ (M.shift s).shift s' where
  toLinearMap :=
    { toFun := fun t ↦ t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_mem := fun {d t} ht ↦ by
    change t ∈ M.grading (d - s' - s)
    rwa [show d - s' - s = d by omega]

/-- `M{s}{-s} ≅ M`. -/
def unshiftIso (M : GradedBimodule k n) {s s' : ℤ} (h : s + s' = 0) :
    (M.shift s).shift s' ≅ M where
  hom := unshiftHom M h
  inv := reshiftHom M h

theorem coord₀_add_smul (t : (M.soergelTensor m).carrier) (l : Fin n) :
    coord₀ ((rightVar (k := k) l : EnvelopingRing k n) • t) =
      (rightVar (k := k) l : EnvelopingRing k n) • coord₀ t ∧
    coord₁ ((rightVar (k := k) l : EnvelopingRing k n) • t) =
      (rightVar (k := k) l : EnvelopingRing k n) • coord₁ t :=
  ⟨coord₀_right (X l) t, coord₁_right (X l) t⟩

/-- The middle coordinate `x ↦ 1 ⊗ c₁(x)` as data for a map out of `B_m ⊗ B_m ⊗ M`. -/
def middleDatum (M : GradedBimodule k n) (m : Fin (n - 1)) :
    LiftDatum (M.soergelTensor m) ((M.shift 1).soergelTensor m) m where
  toFun :=
    { toFun := fun v ↦ pureTensor (M.shift 1) m 1 (coord₁ (M := M) v)
      map_add' := fun v w ↦ by rw [coord₁_add]; exact pureTensor_add_right 1 _ _
      map_smul' := fun c v ↦ by
        rw [(coord_k_smul c v).2, RingHom.id_apply,
          ← algebraMap_smul (SoergelRing k n) c (pureTensor (M.shift 1) m 1 (coord₁ (M := M) v)),
          invariant_smul_pureTensor (Subalgebra.algebraMap_mem _ c)]
        exact congrArg _ (algebraMap_smul _ c _).symm }
  map_sum v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, coord₁_invariant_smul (X_add_X_mem k m)]
    exact (invariant_smul_pureTensor (X_add_X_mem k m) 1 _).symm
  map_prod v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, coord₁_invariant_smul (X_mul_X_mem k m)]
    exact (invariant_smul_pureTensor (X_mul_X_mem k m) 1 _).symm
  map_other l h₁ h₂ v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, coord₁_invariant_smul (X_mem_of_ne k h₁ h₂)]
    exact (invariant_smul_pureTensor (X_mem_of_ne k h₁ h₂) 1 _).symm
  map_right l v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, (coord₀_add_smul v l).2]
    exact (right_smul_pureTensor (M := M.shift 1) (X l) 1 _).symm
  map_mem {d v} hv := by
    refine pureTensor_one_mem (M := M.shift 1) ?_
    change coord₁ (M := M) v ∈ M.grading (d - 1 + 1 - 1)
    rw [show d - 1 + 1 - 1 = d - 1 by ring]
    exact (coord_mem hv).2

/-- The map `B_m ⊗ B_m ⊗ M → B_m ⊗ M{1}` sending `f ⊗ g ⊗ x` to `f ⊗ ∂g · x`, where
`g = g₀ + x_m ∂g` with `g₀, ∂g` symmetric. -/
def middleHom (M : GradedBimodule k n) (m : Fin (n - 1)) :
    (M.soergelTensor m).soergelTensor m ⟶ (M.shift 1).soergelTensor m :=
  (middleDatum M m).extend

/-- `x ↦ 1 ⊗ 1 ⊗ x` as data for a map out of `B_m ⊗ M{-1}`. -/
def insertDatum (M : GradedBimodule k n) (m : Fin (n - 1)) :
    LiftDatum (M.shift (-1)) ((M.soergelTensor m).soergelTensor m) m where
  toFun :=
    { toFun := fun v ↦ pureTensor (M.soergelTensor m) m 1 (pureTensor M m 1 v)
      map_add' := fun v w ↦ by
        rw [← pureTensor_add_right]
        exact congrArg _ (pureTensor_add_right 1 _ _)
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, ← algebraMap_smul (SoergelRing k n) c
          (pureTensor (M.soergelTensor m) m 1 (pureTensor M m 1 v)),
          invariant_smul_pureTensor (Subalgebra.algebraMap_mem _ c),
          invariant_smul_pureTensor (Subalgebra.algebraMap_mem _ c)]
        exact congrArg (fun z ↦ pureTensor (M.soergelTensor m) m 1 (pureTensor M m 1 z))
          (algebraMap_smul (SoergelRing k n) c (show M.carrier from v)).symm }
  map_sum v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [invariant_smul_pureTensor (X_add_X_mem k m), invariant_smul_pureTensor (X_add_X_mem k m)]
  map_prod v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [invariant_smul_pureTensor (X_mul_X_mem k m), invariant_smul_pureTensor (X_mul_X_mem k m)]
  map_other l h₁ h₂ v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [invariant_smul_pureTensor (X_mem_of_ne k h₁ h₂),
      invariant_smul_pureTensor (X_mem_of_ne k h₁ h₂)]
  map_right l v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, rightVar]
    rw [right_smul_pureTensor, right_smul_pureTensor]
  map_mem {d v} hv := by
    refine pureTensor_one_mem (pureTensor_one_mem ?_)
    have hv' : v ∈ M.grading (d - -1) := hv
    rwa [show d - 1 + 1 + 1 = d - -1 by ring]

/-- The map `B_m ⊗ M{-1} → B_m ⊗ B_m ⊗ M` sending `f ⊗ x` to `f ⊗ 1 ⊗ x`. -/
def insertHom (M : GradedBimodule k n) (m : Fin (n - 1)) :
    (M.shift (-1)).soergelTensor m ⟶ (M.soergelTensor m).soergelTensor m :=
  (insertDatum M m).extend

theorem coord_middleHom (t : ((M.soergelTensor m).soergelTensor m).carrier) :
    coord₀ ((middleHom M m).toLinearMap t) = coord₁ (coord₀ t) ∧
    coord₁ ((middleHom M m).toLinearMap t) = coord₁ (coord₁ t) := by
  have h : (middleHom M m).toLinearMap t =
      pureTensor (M.shift 1) m 1 (coord₁ (coord₀ t)) +
        pureTensor (M.shift 1) m (X (BraidGroup.left m)) (coord₁ (coord₁ t)) := by
    rw [middleHom, LiftDatum.extend_apply]
    refine congrArg (_ + ·) ((smul_pureTensor _ _ _).trans ?_)
    rw [mul_one]
    rfl
  rw [h, coord₀_add, coord₁_add, coord₀_pureTensor_one, coord₁_pureTensor_one,
    coord₀_pureTensor_X, coord₁_pureTensor_X, add_zero, zero_add]
  exact ⟨rfl, rfl⟩

theorem coord_insertHom (t : ((M.shift (-1)).soergelTensor m).carrier) :
    coord₀ ((insertHom M m).toLinearMap t) = pureTensor M m 1 (coord₀ t) ∧
    coord₁ ((insertHom M m).toLinearMap t) = pureTensor M m 1 (coord₁ t) := by
  have h : (insertHom M m).toLinearMap t =
      pureTensor (M.soergelTensor m) m 1 (pureTensor M m 1 (coord₀ t)) +
        pureTensor (M.soergelTensor m) m (X (BraidGroup.left m))
          (pureTensor M m 1 (coord₁ t)) := by
    rw [insertHom, LiftDatum.extend_apply]
    refine congrArg (_ + ·) ((smul_pureTensor _ _ _).trans ?_)
    rw [mul_one]
    rfl
  rw [h, coord₀_add, coord₁_add, coord₀_pureTensor_one, coord₁_pureTensor_one,
    coord₀_pureTensor_X, coord₁_pureTensor_X, add_zero, zero_add]
  exact ⟨rfl, rfl⟩

end Canon.Lemmas.LinkHomology
