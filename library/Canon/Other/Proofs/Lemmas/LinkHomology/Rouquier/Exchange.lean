import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.Primitive

/-!
# The exchange `B_i ⊗ B_j ≅ B_j ⊗ B_i` of distant factors

For `i` and `j` at distance at least two each of `B_i ⊗ B_j ⊗ M` and `B_j ⊗ B_i ⊗ M` has four
coordinates, and exchanging the middle two is a bimodule isomorphism.
-/

universe u

open CategoryTheory MvPolynomial
open scoped TensorProduct

noncomputable section

namespace Canon.Lemmas.LinkHomology

open Canon.LinkHomology Canon.LinkHomology.GradedBimodule

variable {k : Type u} [CommRing k] {n : ℕ} {M N : GradedBimodule k n} {i j : Fin (n - 1)}

/-- Two positions at distance at least two. -/
abbrev Distant (i j : Fin (n - 1)) : Prop := (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i

theorem Distant.symm (h : Distant i j) : Distant j i := Or.symm h

variable (k) in
theorem left_mem_of_distant (h : Distant i j) :
    (X (BraidGroup.left i) : SoergelRing k n) ∈ symmetricInvariants k n j := by
  refine X_mem_of_ne k ?_ ?_ <;>
    · intro e
      simp only [BraidGroup.left, BraidGroup.right, Fin.ext_iff] at e
      rcases h with h | h <;> omega

variable (k) in
theorem right_mem_of_distant (h : Distant i j) :
    (X (BraidGroup.right i) : SoergelRing k n) ∈ symmetricInvariants k n j := by
  refine X_mem_of_ne k ?_ ?_ <;>
    · intro e
      simp only [BraidGroup.left, BraidGroup.right, Fin.ext_iff] at e
      rcases h with h | h <;> omega

/-- The two coordinates at `j` re-read as coordinates of `B_j ⊗ B_i ⊗ M` with first coordinate
`0` at `i`. -/
def exchangeFun (M : GradedBimodule k n) (i j : Fin (n - 1)) (v : (M.soergelTensor j).carrier) :
    ((M.soergelTensor i).soergelTensor j).carrier :=
  pureTensor (M.soergelTensor i) j 1 (pureTensor M i 1 (coord₀ v)) +
    pureTensor (M.soergelTensor i) j (X (BraidGroup.left j)) (pureTensor M i 1 (coord₁ v))

theorem coord_exchangeFun (v : (M.soergelTensor j).carrier) :
    coord₀ (exchangeFun M i j v) = pureTensor M i 1 (coord₀ v) ∧
      coord₁ (exchangeFun M i j v) = pureTensor M i 1 (coord₁ v) := by
  simp [exchangeFun]

theorem exchangeFun_invariant_smul {a : SoergelRing k n} (hi : a ∈ symmetricInvariants k n i)
    (hj : a ∈ symmetricInvariants k n j) (v : (M.soergelTensor j).carrier) :
    exchangeFun M i j (a • v) = a • exchangeFun M i j v := by
  refine soergelTensor_ext ?_ ?_
  · rw [(coord_exchangeFun _).1, coord₀_invariant_smul hj, coord₀_invariant_smul hj,
      (coord_exchangeFun v).1, invariant_smul_pureTensor hi]
  · rw [(coord_exchangeFun _).2, coord₁_invariant_smul hj, coord₁_invariant_smul hj,
      (coord_exchangeFun v).2, invariant_smul_pureTensor hi]

theorem exchangeFun_left_smul (h : Distant i j) (v : (M.soergelTensor j).carrier) :
    exchangeFun M i j ((X (BraidGroup.left j) : SoergelRing k n) • v) =
      (X (BraidGroup.left j) : SoergelRing k n) • exchangeFun M i j v := by
  have hp := mul_mem (left_mem_of_distant k h.symm) (right_mem_of_distant k h.symm)
  have hs := add_mem (left_mem_of_distant k h.symm) (right_mem_of_distant k h.symm)
  refine soergelTensor_ext ?_ ?_
  · rw [(coord_exchangeFun _).1, (coord₀_left_smul v).1, (coord₀_left_smul _).1,
      (coord_exchangeFun v).2, ← neg_smul, ← neg_smul, invariant_smul_pureTensor (neg_mem hp)]
  · rw [(coord_exchangeFun _).2, (coord₀_left_smul v).2, (coord₀_left_smul _).2,
      (coord_exchangeFun v).1, (coord_exchangeFun v).2, invariant_smul_pureTensor hs,
      pureTensor_add_right]

theorem exchangeFun_right_smul (h : Distant i j) (v : (M.soergelTensor j).carrier) :
    exchangeFun M i j ((X (BraidGroup.right j) : SoergelRing k n) • v) =
      (X (BraidGroup.right j) : SoergelRing k n) • exchangeFun M i j v := by
  have hp := mul_mem (left_mem_of_distant k h.symm) (right_mem_of_distant k h.symm)
  have hs := add_mem (left_mem_of_distant k h.symm) (right_mem_of_distant k h.symm)
  refine soergelTensor_ext ?_ ?_
  · rw [(coord_exchangeFun _).1, (coord₀_right_smul v).1, (coord₀_right_smul _).1,
      (coord_exchangeFun v).1, (coord_exchangeFun v).2, invariant_smul_pureTensor hs,
      invariant_smul_pureTensor hp, pureTensor_add_right]
  · rw [(coord_exchangeFun _).2, (coord₀_right_smul v).2, (coord₀_right_smul _).2,
      (coord_exchangeFun v).1, ← neg_one_smul (SoergelRing k n) (coord₀ v),
      ← neg_one_smul (SoergelRing k n) (pureTensor M i 1 (coord₀ v)),
      invariant_smul_pureTensor (neg_mem (one_mem _))]

theorem exchangeFun_X_smul (h : Distant i j) (l : Fin n) (h₁ : l ≠ BraidGroup.left i)
    (h₂ : l ≠ BraidGroup.right i) (v : (M.soergelTensor j).carrier) :
    exchangeFun M i j ((X l : SoergelRing k n) • v) =
      (X l : SoergelRing k n) • exchangeFun M i j v := by
  by_cases e₁ : l = BraidGroup.left j
  · exact e₁ ▸ exchangeFun_left_smul h v
  by_cases e₂ : l = BraidGroup.right j
  · exact e₂ ▸ exchangeFun_right_smul h v
  exact exchangeFun_invariant_smul (X_mem_of_ne k h₁ h₂) (X_mem_of_ne k e₁ e₂) v

/-- The exchange as data for a map out of `B_i ⊗ B_j ⊗ M`. -/
def exchangeDatum (M : GradedBimodule k n) (h : Distant i j) :
    LiftDatum (M.soergelTensor j) ((M.soergelTensor i).soergelTensor j) i where
  toFun :=
    { toFun := exchangeFun M i j
      map_add' := fun v w ↦ by
        refine soergelTensor_ext ?_ ?_ <;>
          simp [(coord_exchangeFun _).1, (coord_exchangeFun _).2, pureTensor_add_right]
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, ← algebraMap_smul (SoergelRing k n) c v,
          exchangeFun_invariant_smul (Subalgebra.algebraMap_mem _ c)
            (Subalgebra.algebraMap_mem _ c), algebraMap_smul] }
  map_sum v := exchangeFun_invariant_smul (X_add_X_mem k i)
    (add_mem (left_mem_of_distant k h) (right_mem_of_distant k h)) v
  map_prod v := exchangeFun_invariant_smul (X_mul_X_mem k i)
    (mul_mem (left_mem_of_distant k h) (right_mem_of_distant k h)) v
  map_other l h₁ h₂ v := exchangeFun_X_smul h l h₁ h₂ v
  map_right l v := by
    change exchangeFun M i j (rightVar (k := k) l • v) = _ • exchangeFun M i j v
    refine soergelTensor_ext ?_ ?_
    · rw [(coord_exchangeFun _).1, (coord₀_add_smul v l).1, (coord₀_add_smul _ l).1,
        (coord_exchangeFun v).1, rightVar, right_smul_pureTensor]
    · rw [(coord_exchangeFun _).2, (coord₀_add_smul v l).2, (coord₀_add_smul _ l).2,
        (coord_exchangeFun v).2, rightVar, right_smul_pureTensor]
  map_mem {d v} hv := by
    obtain ⟨h₀, h₁⟩ := coord_mem hv
    change exchangeFun M i j v ∈ _
    refine Submodule.add_mem _ (pureTensor_one_mem (pureTensor_one_mem ?_))
      (pureTensor_X_mem (pureTensor_one_mem ?_))
    · rwa [show d - 1 + 1 + 1 = d + 1 by ring]
    · rwa [show d - 1 - 1 + 1 = d - 1 by ring]

/-- The exchange `B_i ⊗ B_j ⊗ M → B_j ⊗ B_i ⊗ M`. -/
def exchangeHom (M : GradedBimodule k n) (h : Distant i j) :
    (M.soergelTensor j).soergelTensor i ⟶ (M.soergelTensor i).soergelTensor j :=
  (exchangeDatum M h).extend

theorem coord_exchangeHom (h : Distant i j) (t : ((M.soergelTensor j).soergelTensor i).carrier) :
    coord₀ ((exchangeHom M h).toLinearMap t) =
        pureTensor M i 1 (coord₀ (coord₀ t)) +
          pureTensor M i (X (BraidGroup.left i)) (coord₀ (coord₁ t)) ∧
      coord₁ ((exchangeHom M h).toLinearMap t) =
        pureTensor M i 1 (coord₁ (coord₀ t)) +
          pureTensor M i (X (BraidGroup.left i)) (coord₁ (coord₁ t)) := by
  have hi := left_mem_of_distant k h
  rw [exchangeHom, LiftDatum.extend_apply]
  change coord₀ (exchangeFun M i j (coord₀ t) +
      (X (BraidGroup.left i) : SoergelRing k n) • exchangeFun M i j (coord₁ t)) = _ ∧
    coord₁ (exchangeFun M i j (coord₀ t) +
      (X (BraidGroup.left i) : SoergelRing k n) • exchangeFun M i j (coord₁ t)) = _
  rw [coord₀_add, coord₁_add, coord₀_invariant_smul hi, coord₁_invariant_smul hi,
    (coord_exchangeFun (coord₀ t)).1, (coord_exchangeFun (coord₀ t)).2,
    (coord_exchangeFun (coord₁ t)).1, (coord_exchangeFun (coord₁ t)).2, smul_pureTensor,
    smul_pureTensor, mul_one]
  exact ⟨rfl, rfl⟩

theorem exchangeHom_exchangeHom (M : GradedBimodule k n) (h : Distant i j) :
    exchangeHom M h ≫ exchangeHom M h.symm = 𝟙 _ := by
  refine hom_ext (LinearMap.ext fun t ↦ ?_)
  let u := (exchangeHom M h).toLinearMap t
  change (exchangeHom M h.symm).toLinearMap u = t
  refine soergelTensor_ext (soergelTensor_ext ?_ ?_) (soergelTensor_ext ?_ ?_) <;>
    simp [(coord_exchangeHom h.symm u).1, (coord_exchangeHom h.symm u).2, u,
      (coord_exchangeHom h t).1, (coord_exchangeHom h t).2]

/-- `B_i ⊗ B_j ⊗ M ≅ B_j ⊗ B_i ⊗ M` for distant `i` and `j`. -/
def exchangeIso (M : GradedBimodule k n) (h : Distant i j) :
    (M.soergelTensor j).soergelTensor i ≅ (M.soergelTensor i).soergelTensor j where
  hom := exchangeHom M h
  inv := exchangeHom M h.symm
  hom_inv_id := exchangeHom_exchangeHom M h
  inv_hom_id := exchangeHom_exchangeHom M h.symm

theorem exchangeHom_naturality (h : Distant i j) (f : M ⟶ N) :
    soergelTensorMap i (soergelTensorMap j f) ≫ exchangeHom N h =
      exchangeHom M h ≫ soergelTensorMap j (soergelTensorMap i f) := by
  refine hom_ext (LinearMap.ext fun t ↦ ?_)
  let a := (soergelTensorMap i (soergelTensorMap j f)).toLinearMap t
  let b := (exchangeHom M h).toLinearMap t
  change (exchangeHom N h).toLinearMap a =
    (soergelTensorMap j (soergelTensorMap i f)).toLinearMap b
  refine soergelTensor_ext (soergelTensor_ext ?_ ?_) (soergelTensor_ext ?_ ?_) <;>
    simp [(coord_exchangeHom h a).1, (coord_exchangeHom h a).2, a, b,
      (coord_exchangeHom h t).1, (coord_exchangeHom h t).2,
      (coord_soergelTensorMap (soergelTensorMap j f) t).1,
      (coord_soergelTensorMap (soergelTensorMap j f) t).2,
      fun x ↦ (coord_soergelTensorMap (m := j) f x).1,
      fun x ↦ (coord_soergelTensorMap (m := j) f x).2,
      fun x ↦ (coord_soergelTensorMap (m := i) f x).1,
      fun x ↦ (coord_soergelTensorMap (m := i) f x).2,
      fun x ↦ (coord_soergelTensorMap (m := j) (soergelTensorMap i f) x).1,
      fun x ↦ (coord_soergelTensorMap (m := j) (soergelTensorMap i f) x).2]

/-- Multiplication at `j` passes through the exchange. -/
theorem map_mul_exchange (M : GradedBimodule k n) (h : Distant i j) :
    soergelTensorMap i (soergelMul M j) ≫ tensorShiftHom M i (-1) =
      exchangeHom M h ≫ soergelMul (M.soergelTensor i) j := by
  refine hom_ext (LinearMap.ext fun t ↦ ?_)
  let a : ((M.shift (-1)).soergelTensor i).carrier :=
    (soergelTensorMap i (soergelMul M j)).toLinearMap t
  let b := (exchangeHom M h).toLinearMap t
  change (show (M.soergelTensor i).carrier from a) =
    (soergelMul (M.soergelTensor i) j).toLinearMap b
  have hj := left_mem_of_distant k h.symm
  rw [soergelMul_eq, (coord_exchangeHom h t).1, (coord_exchangeHom h t).2, smul_add,
    invariant_smul_pureTensor hj, invariant_smul_pureTensor hj]
  refine (eq_pureTensor_coord (M := M.shift (-1)) a).trans ?_
  rw [(coord_soergelTensorMap (soergelMul M j) t).1,
    (coord_soergelTensorMap (soergelMul M j) t).2, soergelMul_eq, soergelMul_eq]
  change pureTensor M i 1 (coord₀ (coord₀ t) + _) + pureTensor M i _ (coord₀ (coord₁ t) + _) = _
  rw [pureTensor_add_right, pureTensor_add_right]
  abel

end Canon.Lemmas.LinkHomology
