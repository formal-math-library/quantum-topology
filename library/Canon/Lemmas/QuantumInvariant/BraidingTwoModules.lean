/-
The braiding of two modules of a quantum group does not depend on the reduced word.
-/
import Canon.Lemmas.QuantumInvariant.TensorGeneration
import Canon.Lemmas.QuantumInvariant.BraidingIntertwiner

/-!
# The braiding of two modules and the reduced word

Let `V` and `W` be matrix modules of the quantum group `Uq K (s ^ D) (RootDatum.rootLattice C)`,
given by `ρ` and `ρ'`, at a parameter that is not a root of unity.  The braiding
`QuantumGroup.braiding C s ρ ρ' w : V ⊗ W → W ⊗ V` is written along a reduced word `w` of the
longest element of the Weyl group.  This file proves that it does not depend on `w` when `V` is
the sum of its weight spaces and `W` is a sum of highest weight modules
(`braiding_eq_of_isLongestWord_of_iSup_weightVectors`).

The proof goes through the direct sum `V ⊕ W` (`sumRep`), a module which is the sum of its weight
spaces, so that its braiding with itself commutes with the quantum group and has the triangular
values on `x ⊗ y` with `y` singular.  The block of that braiding from `V ⊗ W` to `W ⊗ V` is the
braiding of `V` and `W` (`braiding_sumRep_apply`): the weight projections and the root vectors of
`V ⊕ W` are block diagonal.  Hence the braiding of `V` and `W` has the same two properties
(`braiding_mul_tensorF`, `braiding_mulVec_of_isSingular`), and these determine a matrix, because
`V ⊗ W` is generated over the lowering operators by the vectors `x ⊗ y` with `y` singular
(`eq_of_mul_tensorF_of_mulVec`).
-/

open scoped Kronecker TensorProduct

namespace QuantumGroup

open QuantumInvariant

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
  (ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι' ι' K)

/-! ### The direct sum of two modules -/

/-- The block diagonal matrix of a pair of matrices, as a map of algebras. -/
def blockDiag (K : Type*) [Field K] (ι ι' : Type*) [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] : Matrix ι ι K × Matrix ι' ι' K →ₐ[K] Matrix (ι ⊕ ι') (ι ⊕ ι') K where
  toFun p := Matrix.fromBlocks p.1 0 0 p.2
  map_one' := Matrix.fromBlocks_one
  map_mul' p q := by simp [Matrix.fromBlocks_multiply]
  map_zero' := Matrix.fromBlocks_zero
  map_add' p q := by simp [Matrix.fromBlocks_add]
  commutes' r := by
    rw [Matrix.algebraMap_eq_diagonal]
    ext (a | a) (b | b) <;> simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]

/-- The direct sum of two matrix modules of the quantum group: the module of the block diagonal
matrices. -/
noncomputable def sumRep :
    Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (ι ⊕ ι') (ι ⊕ ι') K :=
  (blockDiag K ι ι').comp (ρ.prod ρ')

variable {C s ρ ρ'}

/-- An element acts on the direct sum by the block diagonal matrix of its two matrices. -/
theorem sumRep_apply (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    sumRep C s ρ ρ' u = Matrix.fromBlocks (ρ u) 0 0 (ρ' u) :=
  rfl

/-- The action of the direct sum on a vector, written on its two components. -/
theorem sumRep_mulVec (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) (x : ι → K)
    (y : ι' → K) :
    (sumRep C s ρ ρ' u).mulVec (Sum.elim x y) = Sum.elim ((ρ u).mulVec x) ((ρ' u).mulVec y) := by
  rw [sumRep_apply, Matrix.fromBlocks_mulVec]
  simp

/-- A vector of the direct sum is a weight vector exactly when its two components are. -/
theorem isWeightVector_sumRep_iff (μ : I → ℤ) (x : ι → K) (y : ι' → K) :
    IsWeightVector C s (sumRep C s ρ ρ') μ (Sum.elim x y) ↔
      IsWeightVector C s ρ μ x ∧ IsWeightVector C s ρ' μ y := by
  unfold IsWeightVector
  simp only [sumRep_mulVec]
  constructor
  · intro h
    refine ⟨fun i => funext fun a => ?_, fun i => funext fun a => ?_⟩
    · simpa using congrFun (h i) (Sum.inl a)
    · simpa using congrFun (h i) (Sum.inr a)
  · rintro ⟨h1, h2⟩ i
    rw [h1 i, h2 i]
    ext (a | a) <;> simp

/-- A vector of the direct sum is singular exactly when its two components are. -/
theorem isSingular_sumRep_iff (x : ι → K) (y : ι' → K) :
    IsSingular C s (sumRep C s ρ ρ') (Sum.elim x y) ↔ IsSingular C s ρ x ∧ IsSingular C s ρ' y := by
  unfold IsSingular
  simp only [sumRep_mulVec]
  constructor
  · intro h
    refine ⟨fun i => funext fun a => ?_, fun i => funext fun a => ?_⟩
    · simpa using congrFun (h i) (Sum.inl a)
    · simpa using congrFun (h i) (Sum.inr a)
  · rintro ⟨h1, h2⟩ i
    rw [h1 i, h2 i]
    ext (a | a) <;> simp

/-- The direct sum of two modules that are the sums of their weight spaces is the sum of its
weight spaces. -/
theorem iSup_weightVectors_sumRep (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    (hW' : ⨆ μ, weightVectors C s ρ' μ = ⊤) :
    ⨆ μ, weightVectors C s (sumRep C s ρ ρ') μ = ⊤ := by
  have key : ∀ x ∈ ⨆ μ, weightVectors C s ρ μ,
      Sum.elim x (0 : ι' → K) ∈ ⨆ μ, weightVectors C s (sumRep C s ρ ρ') μ := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem μ x hx =>
      exact Submodule.mem_iSup_of_mem μ
        ((isWeightVector_sumRep_iff μ x 0).2 ⟨hx, (weightVectors C s ρ' μ).zero_mem⟩)
    | zero =>
      have h0 : (Sum.elim (0 : ι → K) (0 : ι' → K)) = 0 := by
        ext (a | a) <;> rfl
      rw [h0]
      exact Submodule.zero_mem _
    | add x x' _ _ hx hx' =>
      have h0 : (Sum.elim (x + x') (0 : ι' → K)) =
          Sum.elim x (0 : ι' → K) + Sum.elim x' (0 : ι' → K) := by
        ext (a | a) <;> simp
      rw [h0]
      exact Submodule.add_mem _ hx hx'
  have key' : ∀ y ∈ ⨆ μ, weightVectors C s ρ' μ,
      Sum.elim (0 : ι → K) y ∈ ⨆ μ, weightVectors C s (sumRep C s ρ ρ') μ := by
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem μ y hy =>
      exact Submodule.mem_iSup_of_mem μ
        ((isWeightVector_sumRep_iff μ 0 y).2 ⟨(weightVectors C s ρ μ).zero_mem, hy⟩)
    | zero =>
      have h0 : (Sum.elim (0 : ι → K) (0 : ι' → K)) = 0 := by
        ext (a | a) <;> rfl
      rw [h0]
      exact Submodule.zero_mem _
    | add y y' _ _ hy hy' =>
      have h0 : (Sum.elim (0 : ι → K) (y + y')) =
          Sum.elim (0 : ι → K) y + Sum.elim (0 : ι → K) y' := by
        ext (a | a) <;> simp
      rw [h0]
      exact Submodule.add_mem _ hy hy'
  rw [eq_top_iff]
  intro z _
  have hz : z = Sum.elim (z ∘ Sum.inl) (0 : ι' → K) + Sum.elim (0 : ι → K) (z ∘ Sum.inr) := by
    ext (a | a) <;> simp
  rw [hz]
  exact Submodule.add_mem _ (key _ (hW ▸ Submodule.mem_top)) (key' _ (hW' ▸ Submodule.mem_top))

/-- The weight projections of the direct sum are block diagonal. -/
theorem weightProj_sumRep (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (hW' : ⨆ μ, weightVectors C s ρ' μ = ⊤) (μ : I → ℤ) :
    weightProj C s (sumRep C s ρ ρ') μ =
      Matrix.fromBlocks (weightProj C s ρ μ) 0 0 (weightProj C s ρ' μ) := by
  have hS := iSup_weightVectors_sumRep hW hW'
  refine matrix_ext_of_weightVectors hS fun ν z hz => ?_
  have hz' : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    ext (a | a) <;> rfl
  have hz2 : IsWeightVector C s (sumRep C s ρ ρ') ν (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
    rw [← hz']
    exact hz
  obtain ⟨h1, h2⟩ := (isWeightVector_sumRep_iff ν _ _).1 hz2
  rw [Matrix.fromBlocks_mulVec]
  by_cases hν : ν = μ
  · subst hν
    rw [weightProj_mulVec_of_mem hq hS hz, weightProj_mulVec_of_mem hq hW h1,
      weightProj_mulVec_of_mem hq hW' h2]
    ext (a | a) <;> simp
  · rw [weightProj_mulVec_of_mem_of_ne hq hS hz hν, weightProj_mulVec_of_mem_of_ne hq hW h1 hν,
      weightProj_mulVec_of_mem_of_ne hq hW' h2 hν]
    ext (a | a) <;> simp

/-! ### The block of the braiding of the direct sum -/

/-- The root vectors of the direct sum, conjugates of its matrices by its braid elements, are
block diagonal. -/
theorem braidConj_sumRep (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (hW' : ⨆ μ, weightVectors C s ρ' μ = ⊤) (w : List I)
    (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s (sumRep C s ρ ρ'))
        (fDiv C s (sumRep C s ρ ρ')) (weightProj C s (sumRep C s ρ ρ')) w (sumRep C s ρ ρ' u) =
      Matrix.fromBlocks
        (braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ) w
          (ρ u)) 0 0
        (braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ') (fDiv C s ρ') (weightProj C s ρ')
          w (ρ' u)) := by
  rw [braidConj_map hC hq (iSup_weightVectors_sumRep hW hW') w u, sumRep_apply,
    braidConj_map hC hq hW w u, braidConj_map hC hq hW' w u]

omit [Fintype I] [DecidableEq I] in
/-- The product formula as a product of finite sums, for data whose weight projections vanish
outside a finite set `S` of weights and whose divided powers in the first algebra vanish from
the exponent `N` on. -/
theorem rMatrix_eq_sum {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (χ : (I → ℤ) → (I → ℤ) → k) (v : I → kˣ) (e f : I → ℕ → A)
    (P : (I → ℤ) → A) (e' f' : I → ℕ → B) (P' : (I → ℤ) → B) (w : List I)
    (S : Finset (I → ℤ)) (N : ℕ) (hP : ∀ μ, μ ∉ S → P μ = 0) (hP' : ∀ μ, μ ∉ S → P' μ = 0)
    (he : ∀ i t, N ≤ t → e i t = 0) :
    rMatrixFormula χ v e f P e' f' P' w =
      (∑ x ∈ S ×ˢ S, χ x.1 x.2 • (P x.1 ⊗ₜ[k] P' x.2)) *
        (List.ofFn fun r : Fin w.length =>
          ∑ t ∈ Finset.range N, (((v (w.get r) ^ (t * (t + 1) / 2) : kˣ) : k) *
              (1 - ((v (w.get r) ^ (-2 : ℤ) : kˣ) : k)) ^ t * qFactorial (v (w.get r)) t) •
            (braidConj v e f P (w.take r) (e (w.get r) t) ⊗ₜ[k]
              braidConj v e' f' P' (w.take r) (f' (w.get r) t))).prod := by
  unfold rMatrixFormula
  congr 1
  · refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    rw [Function.mem_support] at hx
    rw [Finset.mem_coe, Finset.mem_product]
    by_contra h
    refine hx ?_
    by_cases h1 : x.1 ∈ S
    · have h2 : x.2 ∉ S := fun h2 => h ⟨h1, h2⟩
      rw [hP' _ h2, TensorProduct.tmul_zero, smul_zero]
    · rw [hP _ h1, TensorProduct.zero_tmul, smul_zero]
  · congr 2
    funext r
    refine finsum_eq_sum_of_support_subset _ fun t ht => ?_
    rw [Function.mem_support] at ht
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact ht (by rw [he _ _ (not_lt.1 h), braidConj_zero, TensorProduct.zero_tmul, smul_zero])

/-- On the image of a two-tensor of pairs of matrices under the block diagonal maps, the block
with rows and columns in `ι' × ι` is its image under the two projections. -/
theorem kroneckerAlgEquiv_map_blockDiag_apply
    (X : (Matrix ι ι K × Matrix ι' ι' K) ⊗[K] (Matrix ι ι K × Matrix ι' ι' K)) (a' b' : ι')
    (a b : ι) :
    Matrix.kroneckerAlgEquiv (ι ⊕ ι') (ι ⊕ ι') K
        (Algebra.TensorProduct.map (blockDiag K ι ι') (blockDiag K ι ι') X)
        (Sum.inr a', Sum.inl a) (Sum.inr b', Sum.inl b) =
      Matrix.kroneckerAlgEquiv ι' ι K
        (Algebra.TensorProduct.map (AlgHom.snd K (Matrix ι ι K) (Matrix ι' ι' K))
          (AlgHom.fst K (Matrix ι ι K) (Matrix ι' ι' K)) X) (a', a) (b', b) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      Matrix.kroneckerAlgEquiv_apply, Matrix.kroneckerAlgEquiv_apply, kroneckerLinearEquiv_tmul,
      kroneckerLinearEquiv_tmul]
    simp [blockDiag, Matrix.kroneckerMap_apply]
  | add X Y hX hY => rw [map_add, map_add, map_add, map_add, Matrix.add_apply, Matrix.add_apply,
      hX, hY]

/-- **The block of the braiding of the direct sum.**  For two modules that are the sums of
their weight spaces, at a parameter that is not a root of unity, the entries of the braiding of
`V ⊕ W` with itself from `V ⊗ W` to `W ⊗ V` are the entries of the braiding of `V` and `W`. -/
theorem braiding_sumRep_apply (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (hW' : ⨆ μ, weightVectors C s ρ' μ = ⊤) {w : List I}
    (hw : C.IsLongestWord w) (a' : ι') (a b : ι) (b' : ι') :
    braiding C s (sumRep C s ρ ρ') (sumRep C s ρ ρ') w (Sum.inr a', Sum.inl a)
        (Sum.inl b, Sum.inr b') =
      braiding C s ρ ρ' w (a', a) (b, b') := by
  classical
  have hC := hw.isFiniteType
  obtain ⟨N₁, hN₁⟩ := exists_dividedPower_eq_zero hq hW
  obtain ⟨N₂, hN₂⟩ := exists_dividedPower_eq_zero hq hW'
  set S : Finset (I → ℤ) := (finite_setOf_weightProj_ne_zero hq hW).toFinset ∪
    (finite_setOf_weightProj_ne_zero hq hW').toFinset with hSdef
  have hP : ∀ μ, μ ∉ S → weightProj C s ρ μ = 0 := by
    intro μ hμ
    by_contra h
    exact hμ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 h))
  have hP' : ∀ μ, μ ∉ S → weightProj C s ρ' μ = 0 := by
    intro μ hμ
    by_contra h
    exact hμ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 h))
  have hPσ : ∀ μ, μ ∉ S → weightProj C s (sumRep C s ρ ρ') μ = 0 := by
    intro μ hμ
    rw [weightProj_sumRep hq hW hW', hP μ hμ, hP' μ hμ, Matrix.fromBlocks_zero]
  have he : ∀ i t, max N₁ N₂ ≤ t → eDiv C s ρ i t = 0 := fun i t ht =>
    (hN₁ i t (le_trans (le_max_left _ _) ht)).1
  have he' : ∀ i t, max N₁ N₂ ≤ t → eDiv C s ρ' i t = 0 := fun i t ht =>
    (hN₂ i t (le_trans (le_max_right _ _) ht)).1
  have heσ : ∀ i t, max N₁ N₂ ≤ t → eDiv C s (sumRep C s ρ ρ') i t = 0 := by
    intro i t ht
    have h1 := he i t ht
    have h2 := he' i t ht
    unfold eDiv at h1 h2 ⊢
    rw [sumRep_apply, h1, h2, Matrix.fromBlocks_zero]
  -- the product formula for the pairs of matrices of the two modules
  let X : (Matrix ι ι K × Matrix ι' ι' K) ⊗[K] (Matrix ι ι K × Matrix ι' ι' K) :=
    (∑ x ∈ S ×ˢ S, ((s ^ C.scaledWeightForm x.1 x.2 : Kˣ) : K) •
      ((weightProj C s ρ x.1, weightProj C s ρ' x.1) ⊗ₜ[K]
        (weightProj C s ρ x.2, weightProj C s ρ' x.2))) *
    (List.ofFn fun r : Fin w.length =>
      ∑ t ∈ Finset.range (max N₁ N₂),
        (((((s ^ C.index) ^ C.d (w.get r)) ^ (t * (t + 1) / 2) : Kˣ) : K) *
          (1 - ((((s ^ C.index) ^ C.d (w.get r)) ^ (-2 : ℤ) : Kˣ) : K)) ^ t *
            qFactorial ((s ^ C.index) ^ C.d (w.get r)) t) •
        ((braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ)
              (weightProj C s ρ) (w.take r) (eDiv C s ρ (w.get r) t),
            braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ') (fDiv C s ρ')
              (weightProj C s ρ') (w.take r) (eDiv C s ρ' (w.get r) t)) ⊗ₜ[K]
          (braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ)
              (weightProj C s ρ) (w.take r) (fDiv C s ρ (w.get r) t),
            braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ') (fDiv C s ρ')
              (weightProj C s ρ') (w.take r) (fDiv C s ρ' (w.get r) t)))).prod
  have hA : Algebra.TensorProduct.map (blockDiag K ι ι') (blockDiag K ι ι') X =
      rMatrixFormula (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K))
        (fun i => (s ^ C.index) ^ C.d i) (eDiv C s (sumRep C s ρ ρ'))
        (fDiv C s (sumRep C s ρ ρ')) (weightProj C s (sumRep C s ρ ρ'))
        (eDiv C s (sumRep C s ρ ρ')) (fDiv C s (sumRep C s ρ ρ'))
        (weightProj C s (sumRep C s ρ ρ')) w := by
    rw [rMatrix_eq_sum _ _ _ _ _ _ _ _ w S (max N₁ N₂) hPσ hPσ heσ, map_mul, map_sum,
      map_list_prod, List.map_ofFn]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, Algebra.TensorProduct.map_tmul, weightProj_sumRep hq hW hW',
        weightProj_sumRep hq hW hW']
      rfl
    · congr 2
      funext r
      rw [Function.comp_apply, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, Algebra.TensorProduct.map_tmul]
      congr 2
      · exact (braidConj_sumRep hC hq hW hW' _ _).symm
      · exact (braidConj_sumRep hC hq hW hW' _ _).symm
  have hB : Algebra.TensorProduct.map (AlgHom.snd K (Matrix ι ι K) (Matrix ι' ι' K))
        (AlgHom.fst K (Matrix ι ι K) (Matrix ι' ι' K)) X =
      rMatrixFormula (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K))
        (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ') (fDiv C s ρ') (weightProj C s ρ')
        (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ) w := by
    rw [rMatrix_eq_sum _ _ _ _ _ _ _ _ w S (max N₁ N₂) hP' hP he', map_mul, map_sum,
      map_list_prod, List.map_ofFn]
    refine congrArg₂ _ (Finset.sum_congr rfl fun x _ => ?_) (congrArg _ (congrArg _ ?_))
    · rw [map_smul, Algebra.TensorProduct.map_tmul]
      rfl
    · funext r
      rw [Function.comp_apply, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, Algebra.TensorProduct.map_tmul]
      rfl
  rw [braiding_of_isLongestWord hw, braiding_of_isLongestWord hw, Matrix.submatrix_apply,
    Matrix.submatrix_apply]
  have h := kroneckerAlgEquiv_map_blockDiag_apply X a' b' a b
  rw [hA, hB] at h
  exact h

/-! ### The two properties of the braiding of two modules -/

/-- **The triangular values of the braiding of two modules.**  The braiding of `V` and `W`
along a reduced word of the longest element sends `z ⊗ y` to `v ^ (κ, ν) • y ⊗ z`, when `z` has
weight `κ` in `V` and `y` is a singular vector of weight `ν` in `W`. -/
theorem braiding_mulVec_of_isSingular (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (hW' : ⨆ μ, weightVectors C s ρ' μ = ⊤) {w : List I}
    (hw : C.IsLongestWord w) {κ ν : I → ℤ} {z : ι → K} {y : ι' → K}
    (hz : IsWeightVector C s ρ κ z) (hy : IsWeightVector C s ρ' ν y)
    (hys : IsSingular C s ρ' y) :
    (braiding C s ρ ρ' w).mulVec (fun p : ι × ι' => z p.1 * y p.2) =
      ((s ^ C.scaledWeightForm κ ν : Kˣ) : K) • fun p : ι' × ι => y p.1 * z p.2 := by
  have hbr := isBraiding_braiding_of_iSup_weightVectors hq (iSup_weightVectors_sumRep hW hW') hw
  have h := hbr.2.2.2 κ ν (Sum.elim z (0 : ι' → K)) (Sum.elim (0 : ι → K) y)
    ((isWeightVector_sumRep_iff κ z 0).2 ⟨hz, (weightVectors C s ρ' κ).zero_mem⟩)
    ((isWeightVector_sumRep_iff ν 0 y).2 ⟨(weightVectors C s ρ ν).zero_mem, hy⟩)
    ((isSingular_sumRep_iff 0 y).2 ⟨fun i => Matrix.mulVec_zero _, hys⟩)
  funext ⟨a', a⟩
  have h' := congrFun h (Sum.inr a', Sum.inl a)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add, Pi.smul_apply, braiding_sumRep_apply hq hW hW' hw] at h'
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.smul_apply]
  exact h'

/-- **The braiding of two modules commutes with the lowering operators.**  The braiding of `V`
and `W` along a reduced word of the longest element carries the action of `F_i` on `V ⊗ W`, by
the coproduct `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, to its action on `W ⊗ V`. -/
theorem braiding_mul_tensorF (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (hW' : ⨆ μ, weightVectors C s ρ' μ = ⊤) {w : List I}
    (hw : C.IsLongestWord w) (i : I) :
    braiding C s ρ ρ' w *
        (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₖ
            ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) +
          (1 : Matrix ι ι K) ⊗ₖ ρ' (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) =
      (ρ' (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₖ
            ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) +
          (1 : Matrix ι' ι' K) ⊗ₖ ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) *
        braiding C s ρ ρ' w := by
  have hbr := isBraiding_braiding_of_iSup_weightVectors hq (iSup_weightVectors_sumRep hW hW') hw
  ext ⟨a', a⟩ ⟨b, b'⟩
  have h := congrFun (congrFun (hbr.2.1 i) (Sum.inr a', Sum.inl a)) (Sum.inl b, Sum.inr b')
  simp only [tensorF, Matrix.mul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Fintype.sum_sum_type, sumRep_apply, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false,
    zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
    braiding_sumRep_apply hq hW hW' hw] at h
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply]
  exact h

/-! ### Uniqueness -/

variable (C s ρ ρ')

/-- **Uniqueness of the braiding of two modules.**  Let `V` be the sum of its weight spaces and
`W` a sum of highest weight modules, at a parameter that is not a root of unity.  Two matrices
from `V ⊗ W` to `W ⊗ V` that carry the action of every `F_i` on `V ⊗ W` to its action on `W ⊗ V`
and take the same values on the vectors `z ⊗ y`, for `z` a weight vector of `V` and `y` a
singular weight vector of `W`, are equal. -/
theorem eq_of_mul_tensorF_of_mulVec (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (col' : ι' → I → ℤ)
    (hρ' : IsLinkValue.IsHighestWeightSum C s ρ' col') {c c' : Matrix (ι' × ι) (ι × ι') K}
    (hc : ∀ i, c *
        (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₖ
            ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) +
          (1 : Matrix ι ι K) ⊗ₖ ρ' (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) =
      (ρ' (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₖ
            ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) +
          (1 : Matrix ι' ι' K) ⊗ₖ ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) * c)
    (hc' : ∀ i, c' *
        (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₖ
            ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) +
          (1 : Matrix ι ι K) ⊗ₖ ρ' (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) =
      (ρ' (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₖ
            ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) +
          (1 : Matrix ι' ι' K) ⊗ₖ ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) * c')
    (h : ∀ (κ ν : I → ℤ) (z : ι → K) (y : ι' → K), IsWeightVector C s ρ κ z →
      IsWeightVector C s ρ' ν y → IsSingular C s ρ' y →
        c.mulVec (fun p : ι × ι' => z p.1 * y p.2) =
          c'.mulVec (fun p : ι × ι' => z p.1 * y p.2)) :
    c = c' := by
  have hker : LinearMap.ker (Matrix.mulVecLin (c - c')) = ⊤ := by
    refine tensor_induction C s ρ' hq col' hρ'
      (fun i => ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) _ ?_ ?_
    · intro x y ν hy hys
      -- the vectors `x` with `(c - c') (x ⊗ y) = 0` form a subspace containing the weight spaces
      let S : Submodule K (ι → K) :=
        { carrier := {x | (c - c').mulVec (fun p : ι × ι' => x p.1 * y p.2) = 0}
          add_mem' := fun {x x'} hx hx' => by
            have h0 : (fun p : ι × ι' => (x + x') p.1 * y p.2) =
                (fun p : ι × ι' => x p.1 * y p.2) + fun p : ι × ι' => x' p.1 * y p.2 := by
              funext p
              simp [add_mul]
            show (c - c').mulVec (fun p : ι × ι' => (x + x') p.1 * y p.2) = 0
            rw [h0, Matrix.mulVec_add, hx, hx', add_zero]
          zero_mem' := by
            have h0 : (fun p : ι × ι' => (0 : ι → K) p.1 * y p.2) = 0 := by
              funext p
              simp
            show (c - c').mulVec (fun p : ι × ι' => (0 : ι → K) p.1 * y p.2) = 0
            rw [h0, Matrix.mulVec_zero]
          smul_mem' := fun a x hx => by
            have h0 : (fun p : ι × ι' => (a • x) p.1 * y p.2) =
                a • fun p : ι × ι' => x p.1 * y p.2 := by
              funext p
              simp [mul_assoc]
            show (c - c').mulVec (fun p : ι × ι' => (a • x) p.1 * y p.2) = 0
            rw [h0, Matrix.mulVec_smul, hx, smul_zero] }
      have hS : S = ⊤ := by
        rw [eq_top_iff, ← hW, iSup_le_iff]
        intro κ x hx
        show (c - c').mulVec (fun p : ι × ι' => x p.1 * y p.2) = 0
        rw [Matrix.sub_mulVec, h κ ν x y hx hy hys, sub_self]
      have hx : x ∈ S := by
        rw [hS]
        exact Submodule.mem_top
      exact LinearMap.mem_ker.2 hx
    · intro i t ht
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at ht ⊢
      rw [Matrix.mulVec_mulVec, Matrix.sub_mul, hc i, hc' i, ← Matrix.mul_sub,
        ← Matrix.mulVec_mulVec, ht, Matrix.mulVec_zero]
  have h0 : c - c' = 0 := by
    apply Matrix.mulVec_injective
    funext t
    have ht : t ∈ LinearMap.ker (Matrix.mulVecLin (c - c')) := by
      rw [hker]
      exact Submodule.mem_top
    rw [Matrix.zero_mulVec]
    exact LinearMap.mem_ker.1 ht
  exact sub_eq_zero.1 h0

/-- **The braiding of two modules does not depend on the reduced word.**  Let `V`, given by
`ρ`, be the sum of its weight spaces and `W`, given by `ρ'`, a sum of highest weight modules, at
a parameter that is not a root of unity.  The braidings `V ⊗ W → W ⊗ V` along any two reduced
words of the longest element of the Weyl group are equal. -/
theorem braiding_eq_of_isLongestWord_of_iSup_weightVectors
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    (col' : ι' → I → ℤ) (hρ' : IsLinkValue.IsHighestWeightSum C s ρ' col') {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    braiding C s ρ ρ' w = braiding C s ρ ρ' w' := by
  have hW' := hρ'.iSup_weightVectors_eq_top hq
  refine eq_of_mul_tensorF_of_mulVec C s ρ ρ' hq hW col' hρ'
    (braiding_mul_tensorF hq hW hW' hw) (braiding_mul_tensorF hq hW hW' hw') ?_
  intro κ ν z y hz hy hys
  rw [braiding_mulVec_of_isSingular hq hW hW' hw hz hy hys,
    braiding_mulVec_of_isSingular hq hW hW' hw' hz hy hys]

end QuantumGroup
