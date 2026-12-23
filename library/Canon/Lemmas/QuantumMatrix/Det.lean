import Canon.Lemmas.QuantumMatrix.Basic
import Canon.Lemmas.QuantumMatrix.Sorting
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-!
# The quantum determinant is multiplicative

Let `X` be a quantum matrix with entries in an `R`-algebra. Its quantum determinant is alternating
in the columns: for a sequence `C` of columns,
`∑ σ, (-q)⁻¹ ^ ℓ(σ) • X (σ 0) (C 0) * ⋯ * X (σ (n-1)) (C (n-1))` is `0` if a column repeats and is
`(-q)⁻¹ ^ ℓ(C) • qdet q X` if `C` is a permutation (`QuantumGroup.IsQMatrix.sum_perm_prod_col`).
Hence `qdet` of the product `Z i j = ∑ k, X i k ⊗ₜ Y k j` of `X` with any matrix `Y` is
`qdet q X ⊗ₜ qdet q Y` (`QuantumGroup.IsQMatrix.qdet_tmul`).

The proof lets `X` coact on a model of the quantum exterior algebra: if the `y r` satisfy its
relations, then so do the elements `∑ r, X r c ⊗ₜ y r`, and the sorting lemma
`QuantumGroup.prod_ofFn_comp` is applied to both families.
-/

open scoped TensorProduct

namespace QuantumGroup

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A sum over the sequences `Fin n → Fin n` of terms that vanish on the sequences that are not
injective is the sum over the permutations. -/
theorem sum_perm_eq_sum_fun {M : Type*} [AddCommMonoid M] (F : (Fin n → Fin n) → M)
    (hF : ∀ r, ¬ Function.Injective r → F r = 0) :
    ∑ σ : Equiv.Perm (Fin n), F σ = ∑ r : Fin n → Fin n, F r :=
  Fintype.sum_of_injective (fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n))
    DFunLike.coe_injective _ _
    (fun r hr => hF r fun hinj =>
      hr ⟨Equiv.ofBijective r (Finite.injective_iff_bijective.1 hinj), rfl⟩)
    fun _ => rfl

section Coaction

variable {B E : Type*} [Ring B] [Algebra R B] [Ring E] [Algebra R E] {q : Rˣ}
  {X : Fin n → Fin n → B} {y : Fin n → E}

/-- The product of two of the elements `∑ r, X r c ⊗ₜ y r`, for `y` satisfying the relations of the
quantum exterior algebra. -/
theorem coact_mul (X : Fin n → Fin n → B) {κ : R} (hy1 : ∀ c, y c * y c = 0)
    (hy2 : ∀ k l, k < l → y l * y k = κ • (y k * y l)) (c c' : Fin n) :
    (∑ r, X r c ⊗ₜ[R] y r) * (∑ s, X s c' ⊗ₜ[R] y s) =
      ∑ r, ∑ s, if r < s then
        (X r c * X s c' + κ • (X s c * X r c')) ⊗ₜ[R] (y r * y s) else 0 := by
  rw [Finset.sum_mul_sum]
  simp only [Algebra.TensorProduct.tmul_mul_tmul]
  rw [sum_sum_eq_diag_add_lt fun r s => (X r c * X s c') ⊗ₜ[R] (y r * y s)]
  simp only [hy1, TensorProduct.tmul_zero, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · rw [hy2 r s h, TensorProduct.tmul_smul, TensorProduct.add_tmul, TensorProduct.smul_tmul']
  · rfl

/-- If `X` is a quantum matrix and the `y r` satisfy `y c * y c = 0`, then so do the elements
`∑ r, X r c ⊗ₜ y r`. -/
theorem IsQMatrix.coact_mul_self (hX : IsQMatrix q X) (hy1 : ∀ c, y c * y c = 0)
    (hy2 : ∀ k l, k < l → y l * y k = (-(↑q⁻¹ : R)) • (y k * y l)) (c : Fin n) :
    (∑ r, X r c ⊗ₜ[R] y r) * (∑ s, X s c ⊗ₜ[R] y s) = 0 := by
  have hq : (q : R) * (↑q⁻¹ : R) = 1 := by simp
  rw [coact_mul X hy1 hy2]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
  split_ifs with h
  · have h0 : X r c * X s c + (-(↑q⁻¹ : R)) • (X s c * X r c) = 0 := by
      rw [hX.col h c, smul_smul]
      match_scalars
      grind
    rw [h0, TensorProduct.zero_tmul]
  · rfl

/-- If `X` is a quantum matrix and the `y r` satisfy the relations of the quantum exterior
algebra, then so do the elements `∑ r, X r c ⊗ₜ y r`. -/
theorem IsQMatrix.coact_mul_coact (hX : IsQMatrix q X) (hy1 : ∀ c, y c * y c = 0)
    (hy2 : ∀ k l, k < l → y l * y k = (-(↑q⁻¹ : R)) • (y k * y l)) {k l : Fin n} (hkl : k < l) :
    (∑ r, X r l ⊗ₜ[R] y r) * (∑ s, X s k ⊗ₜ[R] y s) =
      (-(↑q⁻¹ : R)) • ((∑ r, X r k ⊗ₜ[R] y r) * (∑ s, X s l ⊗ₜ[R] y s)) := by
  have hq : (q : R) * (↑q⁻¹ : R) = 1 := by simp
  rw [coact_mul X hy1 hy2, coact_mul X hy1 hy2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · have h0 : X r l * X s k + (-(↑q⁻¹ : R)) • (X s l * X r k) =
        (-(↑q⁻¹ : R)) • (X r k * X s l + (-(↑q⁻¹ : R)) • (X s k * X r l)) := by
      rw [← hX.anti h hkl, hX.diag h hkl]
      simp only [smul_add, smul_smul]
      match_scalars <;> grind
    rw [h0, TensorProduct.smul_tmul']
  · simp

/-- The ordered product of the elements `∑ r, X r (C a) ⊗ₜ y r` along a sequence `C` of columns,
expanded. -/
theorem prod_coact (X : Fin n → Fin n → B) (y : Fin n → E) (C : Fin n → Fin n) :
    (List.ofFn fun a => ∑ r, X r (C a) ⊗ₜ[R] y r).prod =
      ∑ r : Fin n → Fin n,
        (List.ofFn fun a => X (r a) (C a)).prod ⊗ₜ[R] (List.ofFn fun a => y (r a)).prod := by
  rw [prod_ofFn_sum]
  simp only [prod_ofFn_tmul]

/-- The ordered product of the elements `∑ r, X r (C a) ⊗ₜ y r` is the column-permuted quantum
determinant of `X` times the product of all the `y r`. -/
theorem prod_coact_eq (X : Fin n → Fin n → B) (hy1 : ∀ c, y c * y c = 0)
    (hy2 : ∀ k l, k < l → y l * y k = (-(↑q⁻¹ : R)) • (y k * y l)) (C : Fin n → Fin n) :
    (List.ofFn fun a => ∑ r, X r (C a) ⊗ₜ[R] y r).prod =
      (∑ σ : Equiv.Perm (Fin n),
        (-(↑q⁻¹ : R)) ^ inversions σ • (List.ofFn fun a => X (σ a) (C a)).prod) ⊗ₜ[R]
        (List.ofFn y).prod := by
  rw [prod_coact, TensorProduct.sum_tmul]
  calc ∑ r : Fin n → Fin n,
        (List.ofFn fun a => X (r a) (C a)).prod ⊗ₜ[R] (List.ofFn fun a => y (r a)).prod
      = ∑ r : Fin n → Fin n, if Function.Injective r then
          ((-(↑q⁻¹ : R)) ^ inversions r • (List.ofFn fun a => X (r a) (C a)).prod) ⊗ₜ[R]
            (List.ofFn y).prod else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [prod_ofFn_comp hy1 hy2 r]
        split_ifs with hr
        · rw [listInversions_ofFn_eq_inversions, TensorProduct.tmul_smul,
            TensorProduct.smul_tmul']
        · rw [TensorProduct.tmul_zero]
    _ = ∑ σ : Equiv.Perm (Fin n), if Function.Injective σ then
          ((-(↑q⁻¹ : R)) ^ inversions σ • (List.ofFn fun a => X (σ a) (C a)).prod) ⊗ₜ[R]
            (List.ofFn y).prod else 0 :=
        (sum_perm_eq_sum_fun _ fun r hr => if_neg hr).symm
    _ = ∑ σ : Equiv.Perm (Fin n),
          ((-(↑q⁻¹ : R)) ^ inversions σ • (List.ofFn fun a => X (σ a) (C a)).prod) ⊗ₜ[R]
            (List.ofFn y).prod :=
        Finset.sum_congr rfl fun σ _ => if_pos σ.injective

/-- The quantum determinant of a quantum matrix is alternating in the columns: along a sequence
`C` of columns it vanishes if a column repeats, and it is `(-q)⁻¹` to the number of inversions of
`C` times `qdet q X` if `C` is a permutation. -/
theorem IsQMatrix.sum_perm_prod_col (hX : IsQMatrix q X) (C : Fin n → Fin n) :
    ∑ σ : Equiv.Perm (Fin n),
        (-(↑q⁻¹ : R)) ^ inversions σ • (List.ofFn fun a => X (σ a) (C a)).prod =
      if Function.Injective C then (-(↑q⁻¹ : R)) ^ inversions C • qdet q X else 0 := by
  have hy1 : ∀ c : Fin n, wedge (-(↑q⁻¹ : R)) c * wedge (-(↑q⁻¹ : R)) c = 0 :=
    wedge_mul_self _
  have hy2 : ∀ k l : Fin n, k < l → wedge (-(↑q⁻¹ : R)) l * wedge (-(↑q⁻¹ : R)) k =
      (-(↑q⁻¹ : R)) • (wedge (-(↑q⁻¹ : R)) k * wedge (-(↑q⁻¹ : R)) l) :=
    fun k l h => wedge_mul_wedge _ h
  have h1 := prod_coact_eq X hy1 hy2 C
  have h2 : (List.ofFn fun c => ∑ r, X r c ⊗ₜ[R] wedge (-(↑q⁻¹ : R)) r).prod =
      qdet q X ⊗ₜ[R] (List.ofFn (wedge (n := n) (-(↑q⁻¹ : R)))).prod :=
    prod_coact_eq X hy1 hy2 id
  have h3 := prod_ofFn_comp (hX.coact_mul_self hy1 hy2)
    (fun k l hkl => hX.coact_mul_coact hy1 hy2 hkl) C
  rw [h1, h2] at h3
  have h4 := congrArg (fun t => TensorProduct.rid R B (LinearMap.lTensor B wedgeTop t)) h3
  simp only [LinearMap.lTensor_tmul, wedgeTop_prod, TensorProduct.rid_tmul, one_smul] at h4
  rw [h4]
  split_ifs with hC
  · rw [listInversions_ofFn_eq_inversions, map_smul, map_smul, LinearMap.lTensor_tmul,
      wedgeTop_prod, TensorProduct.rid_tmul, one_smul]
  · simp

end Coaction

section Mul

variable {B₁ B₂ : Type*} [Ring B₁] [Algebra R B₁] [Ring B₂] [Algebra R B₂] {q : Rˣ}
  {X : Fin n → Fin n → B₁}

/-- The quantum determinant is multiplicative: for a quantum matrix `X` and any matrix `Y`, the
product `Z i j = ∑ k, X i k ⊗ₜ Y k j` has `qdet q Z = qdet q X ⊗ₜ qdet q Y`. -/
theorem IsQMatrix.qdet_tmul (hX : IsQMatrix q X) (Y : Fin n → Fin n → B₂) :
    qdet q (fun i j => ∑ k, X i k ⊗ₜ[R] Y k j) = qdet q X ⊗ₜ[R] qdet q Y := by
  calc qdet q (fun i j => ∑ k, X i k ⊗ₜ[R] Y k j)
      = ∑ σ : Equiv.Perm (Fin n), (-(↑q⁻¹ : R)) ^ inversions σ • ∑ k : Fin n → Fin n,
          (List.ofFn fun i => X (σ i) (k i)).prod ⊗ₜ[R] (List.ofFn fun i => Y (k i) i).prod := by
        unfold qdet
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [prod_ofFn_sum]
        simp only [prod_ofFn_tmul]
    _ = ∑ k : Fin n → Fin n, (∑ σ : Equiv.Perm (Fin n), (-(↑q⁻¹ : R)) ^ inversions σ •
          (List.ofFn fun i => X (σ i) (k i)).prod) ⊗ₜ[R] (List.ofFn fun i => Y (k i) i).prod := by
        simp only [Finset.smul_sum, TensorProduct.sum_tmul, TensorProduct.smul_tmul']
        exact Finset.sum_comm
    _ = ∑ k : Fin n → Fin n, if Function.Injective k then
          qdet q X ⊗ₜ[R] ((-(↑q⁻¹ : R)) ^ inversions k • (List.ofFn fun i => Y (k i) i).prod)
          else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hX.sum_perm_prod_col k]
        split_ifs with hk
        · rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        · rw [TensorProduct.zero_tmul]
    _ = ∑ σ : Equiv.Perm (Fin n), if Function.Injective σ then
          qdet q X ⊗ₜ[R] ((-(↑q⁻¹ : R)) ^ inversions σ • (List.ofFn fun i => Y (σ i) i).prod)
          else 0 :=
        (sum_perm_eq_sum_fun _ fun r hr => if_neg hr).symm
    _ = qdet q X ⊗ₜ[R] qdet q Y := by
        unfold qdet
        rw [TensorProduct.tmul_sum]
        exact Finset.sum_congr rfl fun σ _ => if_pos σ.injective

end Mul


end QuantumGroup
