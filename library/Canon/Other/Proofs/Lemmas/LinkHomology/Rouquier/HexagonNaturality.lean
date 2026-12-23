import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.HexagonSplitting
import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.Splitting

/-!
# Naturality of the hexagon maps, and the splitting of `B_i B_i` through `B_i B_j B_i`

The hexagon maps and the maps onto the copies of `B_i` and `B_j` are natural in the bimodule, and
multiplication in the middle followed by the latter splits `B_i B_i` and `B_j B_j`.
-/

universe u

open CategoryTheory MvPolynomial
open scoped TensorProduct

noncomputable section

namespace Canon.Lemmas.LinkHomology

open Canon.LinkHomology Canon.LinkHomology.GradedBimodule

variable {k : Type u} [CommRing k] {n : ℕ} {M N : GradedBimodule k n} {i j : Fin (n - 1)}
  (h : Adjacent i j)

theorem coord₀_map {m : Fin (n - 1)} (f : M ⟶ N) (t : (M.soergelTensor m).carrier) :
    coord₀ ((soergelTensorMap m f).toLinearMap t) = f.toLinearMap (coord₀ t) :=
  (coord_soergelTensorMap f t).1

theorem coord₁_map {m : Fin (n - 1)} (f : M ⟶ N) (t : (M.soergelTensor m).carrier) :
    coord₁ ((soergelTensorMap m f).toLinearMap t) = f.toLinearMap (coord₁ t) :=
  (coord_soergelTensorMap f t).2

theorem hexHom_naturality (f : M ⟶ N) :
    soergelTensorMap i (soergelTensorMap j (soergelTensorMap i f)) ≫ hexHom h N =
      hexHom h M ≫ soergelTensorMap j (soergelTensorMap i (soergelTensorMap j f)) := by
  refine hom_ext (LinearMap.ext fun t ↦ ?_)
  let a := (soergelTensorMap i (soergelTensorMap j (soergelTensorMap i f))).toLinearMap t
  let b := (hexHom h M).toLinearMap t
  change (hexHom h N).toLinearMap a =
    (soergelTensorMap j (soergelTensorMap i (soergelTensorMap j f))).toLinearMap b
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := coord_hexHom h a
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := coord_hexHom h t
  refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a, b, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, coord₀_map,
      coord₁_map, map_smul_left]

theorem hexHom'_naturality (f : M ⟶ N) :
    soergelTensorMap j (soergelTensorMap i (soergelTensorMap j f)) ≫ hexHom' h N =
      hexHom' h M ≫ soergelTensorMap i (soergelTensorMap j (soergelTensorMap i f)) := by
  refine hom_ext (LinearMap.ext fun t ↦ ?_)
  let a := (soergelTensorMap j (soergelTensorMap i (soergelTensorMap j f))).toLinearMap t
  let b := (hexHom' h M).toLinearMap t
  change (hexHom' h N).toLinearMap a =
    (soergelTensorMap i (soergelTensorMap j (soergelTensorMap i f))).toLinearMap b
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := coord_hexHom' h a
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := coord_hexHom' h t
  refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a, b, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, coord₀_map,
      coord₁_map]

theorem backHom_naturality (f : M ⟶ N) :
    shiftMap (soergelTensorMap i (soergelTensorMap i f)) (-1) ≫ backHom h N =
      backHom h M ≫ soergelTensorMap i (soergelTensorMap j (soergelTensorMap i f)) := by
  refine hom_ext (LinearMap.ext fun (t : ((M.soergelTensor i).soergelTensor i).carrier) ↦ ?_)
  let a := (soergelTensorMap i (soergelTensorMap i f)).toLinearMap t
  let b := (backHom h M).toLinearMap t
  change (backHom h N).toLinearMap a =
    (soergelTensorMap i (soergelTensorMap j (soergelTensorMap i f))).toLinearMap b
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := coord_backHom h a
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := coord_backHom h t
  refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a, b, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, coord₀_map,
      coord₁_map, map_smul_left]

theorem backHom'_naturality (f : M ⟶ N) :
    shiftMap (soergelTensorMap j (soergelTensorMap j f)) (-1) ≫ backHom' h N =
      backHom' h M ≫ soergelTensorMap j (soergelTensorMap i (soergelTensorMap j f)) := by
  refine hom_ext (LinearMap.ext fun (t : ((M.soergelTensor j).soergelTensor j).carrier) ↦ ?_)
  let a := (soergelTensorMap j (soergelTensorMap j f)).toLinearMap t
  let b := (backHom' h M).toLinearMap t
  change (backHom' h N).toLinearMap a =
    (soergelTensorMap j (soergelTensorMap i (soergelTensorMap j f))).toLinearMap b
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := coord_backHom' h a
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := coord_backHom' h t
  refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a, b, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, coord₀_map,
      coord₁_map]

/-- `B_a ⊗ M{-1} → B_a B_a ⊗ M{-1}`, the inclusion by insertion. -/
def secHom (M : GradedBimodule k n) (a : Fin (n - 1)) :
    (M.soergelTensor a).shift (-1) ⟶ (M.soergelTensor a).soergelTensor a :=
  shiftTensorHom M a (-1) ≫ insertHom M a

theorem coord_secHom {a : Fin (n - 1)} (w : (M.soergelTensor a).carrier) :
    coord₀ ((secHom M a).toLinearMap w) = pureTensor M a 1 (coord₀ w) ∧
      coord₁ ((secHom M a).toLinearMap w) = pureTensor M a 1 (coord₁ w) :=
  coord_insertHom _

theorem secHom_backHom (M : GradedBimodule k n) :
    shiftMap (secHom M i) (-1) ≫ backHom h M = 0 := by
  refine hom_ext (LinearMap.ext fun (w : (M.soergelTensor i).carrier) ↦ ?_)
  let u := (secHom M i).toLinearMap w
  change (backHom h M).toLinearMap u = 0
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := coord_backHom h u
  refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, u, (coord_secHom w).1, (coord_secHom w).2]

theorem secHom_backHom' (M : GradedBimodule k n) :
    shiftMap (secHom M j) (-1) ≫ backHom' h M = 0 := by
  refine hom_ext (LinearMap.ext fun (w : (M.soergelTensor j).carrier) ↦ ?_)
  let u := (secHom M j).toLinearMap w
  change (backHom' h M).toLinearMap u = 0
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := coord_backHom' h u
  refine ext₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, u, (coord_secHom w).1, (coord_secHom w).2]

/-- `B_a B_a ⊗ M → B_a B_a ⊗ M`, multiplication inside followed by insertion. -/
def projHom (M : GradedBimodule k n) (a : Fin (n - 1)) :
    (M.soergelTensor a).soergelTensor a ⟶ (M.soergelTensor a).soergelTensor a :=
  (soergelTensorMap a (soergelMul M a) ≫ tensorShiftHom M a (-1)) ≫ secHom M a

theorem coord_projHom {a : Fin (n - 1)} (u : ((M.soergelTensor a).soergelTensor a).carrier) :
    coord₀ ((projHom M a).toLinearMap u) = pureTensor M a 1 (coord₀ (coord₀ u) +
        (X (BraidGroup.left a) : SoergelRing k n) • coord₁ (coord₀ u)) ∧
      coord₁ ((projHom M a).toLinearMap u) = pureTensor M a 1 (coord₀ (coord₁ u) +
        (X (BraidGroup.left a) : SoergelRing k n) • coord₁ (coord₁ u)) := by
  let w : (M.soergelTensor a).carrier :=
    (soergelTensorMap a (soergelMul M a) ≫ tensorShiftHom M a (-1)).toLinearMap u
  have e := coord_soergelTensorMap (soergelMul M a) u
  exact ⟨(coord_secHom w).1.trans (congrArg (pureTensor M a 1) (e.1.trans (soergelMul_eq _))),
    (coord_secHom w).2.trans (congrArg (pureTensor M a 1) (e.2.trans (soergelMul_eq _)))⟩

theorem backHom_split (M : GradedBimodule k n) :
    backHom h M ≫ dropMiddle M i j + shiftMap (projHom M i) (-1) -
      backHom h M ≫ dropMiddle M i j ≫ shiftMap (projHom M i) (-1) = 𝟙 _ := by
  refine hom_ext (LinearMap.ext fun (u : ((M.soergelTensor i).soergelTensor i).carrier) ↦ ?_)
  let v := (backHom h M).toLinearMap u
  let w : ((M.soergelTensor i).soergelTensor i).carrier := (dropMiddle M i j).toLinearMap v
  change w + (projHom M i).toLinearMap u - (projHom M i).toLinearMap w = u
  obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := coord_backHom h u
  obtain ⟨w₀, w₁⟩ := coord_dropMiddle v (u := w) rfl
  refine soergelTensor_ext (soergelTensor_ext ?_ ?_) (soergelTensor_ext ?_ ?_) <;>
    simp [(coord_projHom u).1, (coord_projHom u).2, (coord_projHom w).1, (coord_projHom w).2, w₀,
      w₁, v, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, r₁, r₂, add_smul]

theorem backHom'_split (M : GradedBimodule k n) :
    backHom' h M ≫ dropMiddle M j i + shiftMap (projHom M j) (-1) -
      backHom' h M ≫ dropMiddle M j i ≫ shiftMap (projHom M j) (-1) = 𝟙 _ := by
  refine hom_ext (LinearMap.ext fun (u : ((M.soergelTensor j).soergelTensor j).carrier) ↦ ?_)
  let v := (backHom' h M).toLinearMap u
  let w : ((M.soergelTensor j).soergelTensor j).carrier := (dropMiddle M j i).toLinearMap v
  change w + (projHom M j).toLinearMap u - (projHom M j).toLinearMap w = u
  obtain ⟨e, r₁, r₂, r₃, r₄, r₅, r₆⟩ := adjacent_rules h (M' := M)
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := coord_backHom' h u
  obtain ⟨w₀, w₁⟩ := coord_dropMiddle v (u := w) rfl
  refine soergelTensor_ext (soergelTensor_ext ?_ ?_) (soergelTensor_ext ?_ ?_) <;>
    simp [(coord_projHom u).1, (coord_projHom u).2, (coord_projHom w).1, (coord_projHom w).2, w₀,
      w₁, v, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, r₅, r₆]

end Canon.Lemmas.LinkHomology
