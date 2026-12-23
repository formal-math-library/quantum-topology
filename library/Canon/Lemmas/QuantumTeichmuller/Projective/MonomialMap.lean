import Canon.Lemmas.QuantumTeichmuller.Dilog.Relations

/-!
# Monomial maps of a skew-symmetric matrix on its form and radical

The monomial map of a mutation carries the form of the mutated matrix to that of the matrix.
The maps of the two signs agree on the radical, so there a mutation followed by the mutation back
is the identity and the maps along a gon compose to the relabelling.

## Main results

* `QuantumTeichmuller.xForm_monomialMap`: the form is carried along.
* `QuantumTeichmuller.radicalMutationEquiv`: the mutation of radicals.
* `QuantumTeichmuller.compositeMap_eq_of_radical`: the gon on the radical.
-/

open Cluster Module
open scoped Real

noncomputable section

namespace QuantumTeichmuller

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The vectors annihilated by a matrix from the right. -/
def formRadical (ε : Matrix I I ℤ) : Submodule ℝ (I → ℝ) :=
  LinearMap.ker (ε.map fun a : ℤ => (a : ℝ)).vecMulLinear

omit [DecidableEq I] in
/-- Membership in the radical. -/
theorem mem_formRadical {ε : Matrix I I ℤ} {v : I → ℝ} :
    v ∈ formRadical ε ↔ ∀ q, ∑ p, v p * ε p q = 0 := by
  simp [formRadical, funext_iff, Matrix.vecMul, dotProduct]

/-- The values of the form with all multipliers one. -/
theorem xForm_one_apply (ħ : ℝ) (ε : Matrix I I ℤ) (u v : I → ℝ) :
    xForm ħ ε (fun _ => 1) u v = 2 * π * ħ * ∑ p, ∑ q, u p * v q * ε p q := by
  simp only [xForm, Matrix.toBilin'_apply, Matrix.of_apply, div_one, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- The kernel of the form is the radical. -/
theorem forall_xForm_eq_zero_iff {ħ : ℝ} (hħ : ħ ≠ 0) {ε : Matrix I I ℤ} {v : I → ℝ} :
    (∀ w, xForm ħ ε (fun _ => 1) v w = 0) ↔ v ∈ formRadical ε := by
  simp only [mem_formRadical, xForm_one_apply]
  refine ⟨fun h q => ?_, fun h w => ?_⟩
  · have := h (Pi.single q 1)
    simpa [Pi.single_apply, hħ, Real.pi_ne_zero] using this
  · rw [Finset.sum_comm]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q _ => ?_)
    rw [← mul_zero (w q), ← h q, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring

/-- The coordinates of the image under the monomial map. -/
theorem monomialMap_apply (ε : Matrix I I ℤ) (k : I) (v : I → ℝ) (r : I) :
    monomialMap ε k v r = (if r = k then -v k else v r) +
      if r = k then ∑ l ∈ Finset.univ.erase k, v l * ((max (ε l k) 0 : ℤ) : ℝ) else 0 := by
  rw [monomialMap, Fintype.linearCombination_apply, Finset.sum_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rcases eq_or_ne r k with rfl | hr
  · simp only [frameMutation_self, if_true]
    congr 1
    · simp [xFrame]
    · refine Finset.sum_congr rfl fun l hl => ?_
      simp [frameMutation_of_ne _ (Finset.ne_of_mem_erase hl), xFrame,
        Ne.symm (Finset.ne_of_mem_erase hl)]
  · simp only [frameMutation_self, if_neg hr, add_zero]
    rw [Finset.sum_eq_single_of_mem r (by simp [hr]) fun l hl hlr => by
      simp [frameMutation_of_ne _ (Finset.ne_of_mem_erase hl), xFrame, hr, Ne.symm hlr]]
    simp [frameMutation_of_ne _ hr, xFrame, hr]

/-- The monomial map of the opposite sign of the mutated matrix is the inverse. -/
theorem monomialMap_monomialMap_neg (ε : Matrix I I ℤ) (k : I) :
    monomialMap ε k ∘ₗ monomialMap (-matrixMutation id ε k) k = LinearMap.id := by
  refine (Pi.basisFun ℝ I).ext fun l => ?_
  rw [Pi.basisFun_apply, ← xFrame.eq_def, LinearMap.comp_apply, monomialMap_xFrame,
    map_frameMutation]
  rcases eq_or_ne l k with rfl | hl
  · simp
  · simp [frameMutation_of_ne _ hl, matrixMutation_col]

/-- A monomial map is surjective. -/
theorem monomialMap_surjective (ε : Matrix I I ℤ) (k : I) :
    Function.Surjective (monomialMap ε k) :=
  fun v => ⟨_, LinearMap.congr_fun (monomialMap_monomialMap_neg ε k) v⟩

variable {ε : Matrix I I ℤ} {k : I}

/-- The monomial map carries the form of the mutated matrix to that of the matrix. -/
theorem xForm_monomialMap (hskew : ∀ i j, ε i j = -ε j i) (ħ : ℝ) (u v : I → ℝ) :
    xForm ħ ε (fun _ => 1) (monomialMap ε k u) (monomialMap ε k v) =
      xForm ħ (matrixMutation id ε k) (fun _ => 1) u v := by
  suffices h : (xForm ħ ε fun _ => 1).compl₁₂ (monomialMap ε k) (monomialMap ε k) =
      xForm ħ (matrixMutation id ε k) fun _ => 1 from LinearMap.congr_fun₂ h u v
  refine (Pi.basisFun ℝ I).ext fun p => (Pi.basisFun ℝ I).ext fun r => ?_
  simp only [Pi.basisFun_apply, ← xFrame.eq_def, LinearMap.compl₁₂_apply, monomialMap_xFrame,
    xForm_apply, div_one]
  have hkk : ε k k = 0 := by have := hskew k k; omega
  rcases eq_or_ne p k with rfl | hp
  · rw [frameMutation_self, matrixMutation_row]
    rcases eq_or_ne r p with rfl | hr
    · simp [xForm_apply, hkk]
    · simp only [frameMutation_of_ne _ hr, ← Int.cast_smul_eq_zsmul ℝ, map_add, map_smul,
        map_neg, LinearMap.neg_apply, xForm_apply, smul_eq_mul, hkk]
      simp
  rcases eq_or_ne r k with rfl | hr
  · simp only [frameMutation_self, frameMutation_of_ne _ hp, matrixMutation_col,
      ← Int.cast_smul_eq_zsmul ℝ, map_add, map_smul, map_neg, LinearMap.add_apply,
      LinearMap.smul_apply, xForm_apply, smul_eq_mul, hkk]
    simp
  rw [frameMutation_of_ne _ hp, frameMutation_of_ne _ hr,
    matrixMutation_apply_of_ne ε (t := 1) (Or.inl rfl) hp hr, one_mul, one_mul]
  simp only [← Int.cast_smul_eq_zsmul ℝ, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, xForm_apply, div_one, smul_eq_mul, hkk]
  rw [hskew r k]
  push_cast
  ring

/-- The monomial maps of the two signs agree on the radical of the mutated matrix. -/
theorem monomialMap_neg_apply_of_mem (hskew : ∀ i j, ε i j = -ε j i) {v : I → ℝ}
    (hv : v ∈ formRadical (matrixMutation id ε k)) :
    monomialMap (-ε) k v = monomialMap ε k v := by
  have h : ∑ l ∈ Finset.univ.erase k, v l * ((ε l k : ℤ) : ℝ) = 0 := by
    have := mem_formRadical.1 hv k
    simp only [matrixMutation_col, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]
      at this
    have hkk : ε k k = 0 := by have := hskew k k; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at this
    simpa [hkk] using this
  funext r
  rw [monomialMap_apply, monomialMap_apply]
  congr 1
  split_ifs with hr
  · rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← neg_eq_zero, ← h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : max (ε l k) 0 - max (-ε l k) 0 = ε l k := by omega
    have : ((max (ε l k) 0 : ℤ) : ℝ) - ((max (-ε l k) 0 : ℤ) : ℝ) = ε l k := by
      rw [← Int.cast_sub, this]
    simp only [Matrix.neg_apply]
    rw [← this]
    ring
  · rfl

/-- The monomial map carries the radical of the mutated matrix into that of the matrix. -/
theorem monomialMap_mem_formRadical (hskew : ∀ i j, ε i j = -ε j i) {v : I → ℝ}
    (hv : v ∈ formRadical (matrixMutation id ε k)) : monomialMap ε k v ∈ formRadical ε := by
  rw [← forall_xForm_eq_zero_iff one_ne_zero] at hv ⊢
  intro w
  obtain ⟨w, rfl⟩ := monomialMap_surjective ε k w
  rw [xForm_monomialMap hskew, hv]

omit [Fintype I] in
/-- Mutation keeps skew symmetry. -/
theorem matrixMutation_skew (hskew : ∀ i j, ε i j = -ε j i) (i j : I) :
    matrixMutation id ε k i j = -matrixMutation id ε k j i := by
  rcases eq_or_ne i k with rfl | hi
  · rw [matrixMutation_row, matrixMutation_col, hskew i j]
  rcases eq_or_ne j k with rfl | hj
  · rw [matrixMutation_row, matrixMutation_col, hskew i j]
  rw [matrixMutation_apply_of_ne ε (t := 1) (Or.inl rfl) hi hj,
    matrixMutation_apply_of_ne ε (t := 1) (Or.inl rfl) hj hi, hskew i j, hskew k j, hskew k i]
  simp only [one_mul, neg_neg]
  ring

omit [Fintype I] in
/-- A second mutation undoes the first. -/
theorem matrixMutation_matrixMutation (hskew : ∀ i j, ε i j = -ε j i) :
    matrixMutation id (matrixMutation id ε k) k = ε := by
  ext i j
  rcases eq_or_ne i k with rfl | hi
  · rw [matrixMutation_row, matrixMutation_row, neg_neg]
  rcases eq_or_ne j k with rfl | hj
  · rw [matrixMutation_col, matrixMutation_col, neg_neg]
  rw [matrixMutation_apply_of_ne _ (t := 1) (Or.inl rfl) hi hj, matrixMutation_col,
    matrixMutation_row, matrixMutation_apply_of_ne ε (t := -1) (Or.inr rfl) hi hj]
  simp only [one_mul, neg_mul, neg_neg, mul_neg]
  rw [hskew k j]
  ring_nf

/-- The inverse on the radicals is the monomial map of the mutated matrix. -/
theorem monomialMap_monomialMap_of_mem (hskew : ∀ i j, ε i j = -ε j i) {v : I → ℝ}
    (hv : v ∈ formRadical ε) :
    monomialMap ε k (monomialMap (matrixMutation id ε k) k v) = v := by
  rw [← monomialMap_neg_apply_of_mem (matrixMutation_skew hskew)
    (by rwa [matrixMutation_matrixMutation hskew])]
  exact LinearMap.congr_fun (monomialMap_monomialMap_neg ε k) v

/-- The radical of the mutated matrix and that of the matrix, identified by the monomial map. -/
def radicalMutationEquiv {ε' : Matrix I I ℤ} (hskew : ∀ i j, ε i j = -ε j i)
    (h : ε' = matrixMutation id ε k) : formRadical ε' ≃ₗ[ℝ] formRadical ε where
  toFun v := ⟨monomialMap ε k v.1, monomialMap_mem_formRadical hskew (h ▸ v.2)⟩
  map_add' u v := Subtype.ext (map_add _ u.1 v.1)
  map_smul' c v := Subtype.ext (map_smul _ c v.1)
  invFun v := ⟨monomialMap ε' k v.1, by
    subst h
    exact monomialMap_mem_formRadical (matrixMutation_skew hskew)
      (by rw [matrixMutation_matrixMutation hskew]; exact v.2)⟩
  left_inv v := Subtype.ext (by
    subst h
    simpa [matrixMutation_matrixMutation hskew] using
      monomialMap_monomialMap_of_mem (matrixMutation_skew hskew) (k := k) v.2)
  right_inv v := Subtype.ext (by
    subst h
    exact monomialMap_monomialMap_of_mem hskew v.2)

/-- The monomial map commutes with a relabelling. -/
theorem monomialMap_submatrix (ε : Matrix I I ℤ) (α : Equiv.Perm I) (k : I) (v : I → ℝ) :
    monomialMap (ε.submatrix α α) (α.symm k) (v ∘ α) = monomialMap ε k v ∘ α := by
  funext r
  simp only [monomialMap_apply, Function.comp_apply, Matrix.submatrix_apply,
    Equiv.apply_symm_apply, Equiv.eq_symm_apply]
  congr 1
  split_ifs with hr
  · refine Finset.sum_equiv α (fun l => ?_) fun l _ => rfl
    simp [Equiv.eq_symm_apply]
  · rfl

/-- On the radical the maps along a sequence of mutations do not depend on the signs. -/
theorem compositeMap_eq_of_radical (hskew : ∀ i j, ε i j = -ε j i) (a b : I) {σ : ℕ → ℤ}
    (hσ : ∀ m, σ m = 1 ∨ σ m = -1) (n : ℕ) {v : I → ℝ}
    (hv : v ∈ formRadical (cycleMatrix ε a b n)) :
    WeylSystem.compositeMap
        (fun m => monomialMap (σ m • cycleMatrix ε a b m) (cycleLabel a b m)) n v =
      WeylSystem.compositeMap
        (fun m => monomialMap (cycleMatrix ε a b m) (cycleLabel a b m)) n v := by
  have hsk : ∀ m i j, cycleMatrix ε a b m i j = -cycleMatrix ε a b m j i := fun m => by
    induction m with
    | zero => exact hskew
    | succ m ih => exact matrixMutation_skew ih
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [WeylSystem.compositeMap, LinearMap.comp_apply]
    rcases hσ n with h | h <;> simp only [h, one_smul, neg_smul]
    · exact ih (monomialMap_mem_formRadical (hsk n) hv)
    · rw [monomialMap_neg_apply_of_mem (hsk n) hv]
      exact ih (monomialMap_mem_formRadical (hsk n) hv)

end QuantumTeichmuller
