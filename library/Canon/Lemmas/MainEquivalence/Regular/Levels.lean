import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.WeightMatrix
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.RootMoves
import Canon.Lemmas.MainEquivalence.Nilpotency.RootDecomposition
import Canon.Lemmas.MainEquivalence.Regular.BorelTangent

/-!
# The level of matrices

The value of the sum of the positive coroots grades a representation. Root vectors raise this level
by twice the height, so unipotent points act on tangent vectors as the identity up to terms of
higher level.

## Main definitions and results

* `Matrix.raising`: the matrices that raise a grading by at least a constant.
* `HopfAlgebra.WeightRep.exists_tangentAdjoint_eq_add`: the action of unipotent points.
-/

noncomputable section

open Matrix

universe u

namespace Matrix

variable {ν R : Type*} [CommRing R] (g : ν → ℤ)

variable (R) in
/-- The matrices that raise a grading of the indices by at least `m`. -/
def raising (m : ℤ) : Submodule R (Matrix ν ν R) where
  carrier := {A | ∀ i j, A i j ≠ 0 → m ≤ g i - g j}
  add_mem' {A B} hA hB i j h := by
    by_cases h0 : A i j = 0
    · exact hB i j fun h1 ↦ h (by simp [h0, h1])
    · exact hA i j h0
  zero_mem' i j h := absurd rfl h
  smul_mem' c A hA i j h := hA i j fun h0 ↦ h (by simp [h0])

variable {g}

theorem raising_anti {m m' : ℤ} (h : m ≤ m') : raising R g m' ≤ raising R g m :=
  fun _ hA i j h0 ↦ h.trans (hA i j h0)

/-- Products add the bounds. -/
theorem mul_mem_raising [Fintype ν] {A B : Matrix ν ν R} {m m' : ℤ} (hA : A ∈ raising R g m)
    (hB : B ∈ raising R g m') : A * B ∈ raising R g (m + m') := by
  intro i j h
  rw [mul_apply] at h
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hA i l (left_ne_zero_of_mul hl)
  have h2 := hB l j (right_ne_zero_of_mul hl)
  omega

theorem one_mem_raising [DecidableEq ν] : (1 : Matrix ν ν R) ∈ raising R g 0 := fun i j h ↦ by
  rw [one_apply] at h
  obtain rfl : i = j := of_not_not fun h0 ↦ h (if_neg h0)
  rw [sub_self]

end Matrix

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)

namespace WeightRep

/-- Tangent vectors are known by their matrices. -/
theorem tangentMat_injective {R : Type u} [CommRing R] [Algebra k R] :
    Function.Injective (V.tangentMat : tangentSpace k H R → Matrix (Fin n) (Fin n) R) :=
  fun v w h ↦ tangentPoint_injective (V.ext_mat (by rw [mat_tangentPoint, mat_tangentPoint, h]))

/-- Root vectors are not zero. -/
theorem rootMat_ne_zero [Finite ι] (p : ι) : V.rootMat p ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  intro h
  have h1 : V.tangentMat ((D.isRootHom p).rootTangent k) = V.tangentMat 0 := by
    rw [V.tangentMat_rootTangent, h, map_zero]
    exact Matrix.map_zero _ (map_zero _)
  have h2 : bigCellTangent D.isRootHom ((0 : X →+ k), Pi.single p 1) = 0 := by
    rw [← V.tangentMat_injective h1]
    simp [bigCellTangent_apply, Pi.single_apply]
  have h3 := congrArg (fun q ↦ q.2 p) (D.bigCellTangent_injective (h2.trans (map_zero _).symm))
  simp at h3

variable [Fintype ι] (b : D.P.Base)

/-- The level of the weights of a representation. -/
def level (i : Fin n) : ℤ := D.level b (V.χ i)

/-- Root vectors raise the level by twice the height. -/
theorem level_sub_of_rootMat_ne_zero [NeZero (2 : k)] {p : ι} {r s : Fin n}
    (h : V.rootMat p r s ≠ 0) : V.level b r - V.level b s = 2 * b.height p := by
  rw [level, level, ← map_sub, V.sub_eq_root_of_rootMat_ne_zero h, D.level_root]

variable {R : Type u} [CommRing R] [Algebra k R]

/-- A positive root point is the unit up to terms that raise the level. -/
theorem mat_x_sub_one_mem [NeZero (2 : k)] {p : ι} (hp : b.IsPos p) (r : R) :
    V.mat (D.x p r) - 1 ∈ raising R (V.level b) 2 := by
  intro i j h
  obtain ⟨P, hP, hχ, h0⟩ := V.exists_mat_x p i j
  have h1 : ∃ m, m ≠ 0 ∧ P.coeff m ≠ 0 := by
    by_contra! h1
    refine h ?_
    have h2 : P = Polynomial.C (P.coeff 0) := Polynomial.ext fun m ↦ by
      rw [Polynomial.coeff_C]
      split_ifs with hm
      · rw [hm]
      · exact h1 m hm
    rw [Matrix.sub_apply, hP, h2, Polynomial.aeval_C, h0, one_apply]
    split_ifs <;> simp
  obtain ⟨m, hm, hm'⟩ := h1
  have h2 : V.level b i - V.level b j = m * (2 * b.height p) := by
    rw [level, level, ← map_sub, hχ m hm', map_zsmul, D.level_root, smul_eq_mul]
  have h3 : 0 < b.height p := hp
  have h4 : 0 < (m : ℤ) := by omega
  nlinarith

/-- Unipotent points are the unit up to terms that raise the level. -/
theorem mat_sub_one_mem [NeZero (2 : k)] {q : Points k H R}
    (hq : q ∈ D.rootSubgroup {i | b.IsPos i}) : V.mat q - 1 ∈ raising R (V.level b) 2 := by
  have hmul {A B : Matrix (Fin n) (Fin n) R} (hA : A - 1 ∈ raising R (V.level b) 2)
      (hB : B - 1 ∈ raising R (V.level b) 2) : A * B - 1 ∈ raising R (V.level b) 2 := by
    have h : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by noncomm_ring
    rw [h]
    exact add_mem (add_mem (raising_anti (by norm_num) (mul_mem_raising hA hB)) hA) hB
  induction hq using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨i, hi, r, rfl⟩ := hx
    exact V.mat_x_sub_one_mem b hi r
  | inv_mem x hx =>
    obtain ⟨i, hi, r, rfl⟩ := hx
    rw [D.x_inv]
    exact V.mat_x_sub_one_mem b hi _
  | one => rw [V.mat_one, sub_self]; exact zero_mem _
  | mul x y _ _ hx hy => rw [V.mat_mul]; exact hmul hx hy

/-- **Unipotent points act on tangent vectors as the identity** up to terms of higher level. -/
theorem exists_tangentAdjoint_eq_add [NeZero (2 : k)] {q : Points k H R}
    (hq : q ∈ D.rootSubgroup {i | b.IsPos i}) {v : tangentSpace k H R} {m : ℤ}
    (hv : V.tangentMat v ∈ raising R (V.level b) m) :
    ∃ w, V.tangentMat w ∈ raising R (V.level b) (m + 2) ∧ tangentAdjoint q v = v + w := by
  refine ⟨tangentAdjoint q v + (-1 : R) • v, ?_, by module⟩
  have h : V.tangentMat (tangentAdjoint q v + (-1 : R) • v) =
      ((V.mat q - 1) * V.tangentMat v - V.tangentMat v * (V.mat q - 1)) * V.mat q⁻¹ := by
    have h2 : ((V.mat q - 1) * V.tangentMat v - V.tangentMat v * (V.mat q - 1)) * V.mat q⁻¹ =
        V.mat q * V.tangentMat v * V.mat q⁻¹ - V.tangentMat v * (V.mat q * V.mat q⁻¹) := by
      noncomm_ring
    rw [map_add, map_smul, tangentMat_tangentAdjoint, h2, V.mat_mul_inv, mul_one, neg_one_smul,
      sub_eq_add_neg]
  have h1 : V.mat q⁻¹ ∈ raising R (V.level b) 0 := by
    rw [← sub_add_cancel (V.mat q⁻¹) 1]
    exact add_mem (raising_anti (by norm_num) (V.mat_sub_one_mem b (inv_mem hq))) one_mem_raising
  rw [h, ← add_zero (m + 2)]
  refine mul_mem_raising (sub_mem ?_ (mul_mem_raising hv (V.mat_sub_one_mem b hq))) h1
  rw [add_comm]
  exact mul_mem_raising (V.mat_sub_one_mem b hq) hv

/-- The coordinates of a tangent vector that raises the level. -/
theorem coord_eq_zero_of_mem_raising [NeZero (2 : k)] {c : X →+ R} {a : ι → R} {m : ℤ}
    (h : V.tangentMat (bigCellTangent D.isRootHom (c, a)) ∈ raising R (V.level b) m) :
    (0 < m → c = 0) ∧ ∀ p, 2 * b.height p < m → a p = 0 := by
  rw [V.tangentMat_bigCellTangent] at h
  have hlev {p : ι} {i j : Fin n} (hp : V.rootMat p i j ≠ 0) := V.level_sub_of_rootMat_ne_zero b hp
  refine ⟨fun hm ↦ ?_, fun p hp ↦ ?_⟩
  · have h1 : V.tangentMat (torusTangent D.torus c) = V.tangentMat 0 := by
      rw [V.tangentMat_torusTangent, map_zero]
      refine Matrix.ext fun i j ↦ ?_
      rcases eq_or_ne i j with rfl | hij
      · by_contra h0
        have h2 := h i i (by
          rw [Matrix.add_apply, Matrix.sum_apply, Finset.sum_eq_zero, add_zero]
          · exact h0
          · intro p _
            have h3 : V.rootMat p i i = 0 := by
              by_contra h3
              have := hlev h3
              have := b.height_ne_zero p
              omega
            simp [h3])
        omega
      · exact diagonal_apply_ne _ hij
    have h2 : bigCellTangent D.isRootHom (c, (0 : ι → R)) = 0 := by
      rw [← V.tangentMat_injective h1]
      simp [bigCellTangent_apply]
    exact congrArg Prod.fst (D.bigCellTangent_injective (h2.trans (map_zero _).symm))
  · obtain ⟨i, j, hij⟩ : ∃ i j, V.rootMat p i j ≠ 0 := by
      by_contra! h0
      exact V.rootMat_ne_zero p (Matrix.ext h0)
    have hne : i ≠ j := by
      rintro rfl
      have := hlev hij
      have := b.height_ne_zero p
      omega
    by_contra ha
    have h1 := h i j (by
      rw [Matrix.add_apply, diagonal_apply_ne _ hne, zero_add, Matrix.sum_apply,
        Finset.sum_eq_single p (fun q _ hq ↦ ?_) fun hp ↦ (hp (Finset.mem_univ p)).elim]
      · rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
        exact fun h0 ↦
          ha (((isUnit_iff_ne_zero.2 hij).map (algebraMap k R)).mul_left_eq_zero.1 h0)
      · have h2 : V.rootMat q i j = 0 := by
          by_contra h2
          exact hq (D.P.root.injective ((V.sub_eq_root_of_rootMat_ne_zero h2).symm.trans
            (V.sub_eq_root_of_rootMat_ne_zero hij)))
        simp [h2])
    rw [hlev hij] at h1
    omega

end WeightRep

end HopfAlgebra

end
