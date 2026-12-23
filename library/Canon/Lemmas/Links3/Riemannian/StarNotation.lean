/-
Algebra of Hamilton's star notation.
-/
import Canon.Published3.Riemannian.StarNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Contractions of contractions, and of products

* `Published3.Riemannian.IsContractionOf.trans`: a contraction of a contraction of `A` is a
  contraction of `A`.
* `Published3.Riemannian.tensorProduct_contraction`: the product of a contraction of `A` and a
  contraction of `B` is a contraction of `A ⊗ B`.
* closure under linear combinations and permutations of the indices.
-/

namespace Published3.Riemannian

variable {n : ℕ}

section Pattern

variable {m k l r s : ℕ}

/-- What happens to the indices in a contraction that is followed by another one. -/
def contractionTrans (σ : Fin m ≃ Fin k ⊕ Fin r ⊕ Fin r) (τ : Fin k ≃ Fin l ⊕ Fin s ⊕ Fin s) :
    Fin m ≃ Fin l ⊕ Fin (s + r) ⊕ Fin (s + r) :=
  σ.trans <| (Equiv.sumCongr τ (Equiv.refl _)).trans <| (Equiv.sumAssoc _ _ _).trans <|
    Equiv.sumCongr (Equiv.refl _) <| (Equiv.sumSumSumComm _ _ _ _).trans <|
      Equiv.sumCongr finSumFinEquiv finSumFinEquiv

/-- The values of all indices in a contraction that is followed by another one. -/
theorem elim_contractionTrans {α : Type*} (σ : Fin m ≃ Fin k ⊕ Fin r ⊕ Fin r)
    (τ : Fin k ≃ Fin l ⊕ Fin s ⊕ Fin s) (I : Fin l → α) (p' q' : Fin s → α) (p q : Fin r → α)
    (i : Fin m) :
    Sum.elim I (Sum.elim (Fin.append p' p) (Fin.append q' q)) (contractionTrans σ τ i) =
      Sum.elim (fun j => Sum.elim I (Sum.elim p' q') (τ j)) (Sum.elim p q) (σ i) := by
  simp only [contractionTrans, Equiv.trans_apply]
  rcases σ i with j | j | j
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
    rcases τ j with a | a | a <;> simp
  · simp
  · simp

end Pattern

/-- A contraction of a contraction is a contraction. -/
theorem contraction_contraction (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    {m k l r s : ℕ} (σ : Fin m ≃ Fin k ⊕ Fin r ⊕ Fin r) (τ : Fin k ≃ Fin l ⊕ Fin s ⊕ Fin s)
    (A : CovariantTensor n m) :
    contraction g τ (contraction g σ A) = contraction g (contractionTrans σ τ) A := by
  funext I y
  simp only [contraction]
  rw [← (Fin.appendEquiv s r).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p' _ => ?_
  have h : ∀ p : Fin r → Fin n, ∑ R : Fin (s + r) → Fin n,
      (∏ i, inverseMetric g y (Fin.appendEquiv s r (p', p) i) (R i)) *
        A (fun i => Sum.elim I (Sum.elim (Fin.appendEquiv s r (p', p)) R)
          (contractionTrans σ τ i)) y =
      ∑ q' : Fin s → Fin n, ∑ q : Fin r → Fin n, (∏ i, inverseMetric g y (p' i) (q' i)) *
        ((∏ i, inverseMetric g y (p i) (q i)) * A (fun i =>
          Sum.elim (fun j => Sum.elim I (Sum.elim p' q') (τ j)) (Sum.elim p q) (σ i)) y) := by
    intro p
    rw [← (Fin.appendEquiv s r).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun q _ => ?_
    change (∏ i, inverseMetric g y (Fin.append p' p i) (Fin.append q' q i)) *
      A (fun i => Sum.elim I (Sum.elim (Fin.append p' p) (Fin.append q' q))
        (contractionTrans σ τ i)) y = _
    simp only [elim_contractionTrans, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
      mul_assoc]
  rw [Finset.sum_congr rfl fun p _ => h p, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q' _ => ?_
  simp only [Finset.mul_sum]

/-- Contraction is additive. -/
theorem contraction_add (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {m k r : ℕ}
    (σ : Fin m ≃ Fin k ⊕ Fin r ⊕ Fin r) (A B : CovariantTensor n m) :
    contraction g σ (A + B) = contraction g σ A + contraction g σ B := by
  funext I y
  simp only [contraction, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Contraction commutes with multiplication by a constant. -/
theorem contraction_smul (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {m k r : ℕ}
    (σ : Fin m ≃ Fin k ⊕ Fin r ⊕ Fin r) (c : ℝ) (A : CovariantTensor n m) :
    contraction g σ (c • A) = c • contraction g σ A := by
  funext I y
  simp only [contraction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- A contraction in no pair of indices only renumbers the indices. -/
theorem contraction_zero_pairs (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    {m k : ℕ} (σ : Fin m ≃ Fin k) (A : CovariantTensor n m) :
    contraction g (r := 0) (σ.trans (Equiv.sumEmpty _ _).symm) A = fun I => A fun i => I (σ i) := by
  funext I y
  simp only [contraction, Finset.univ_unique, Finset.univ_eq_empty, Finset.prod_empty,
    Finset.sum_singleton, one_mul]
  rfl

variable {T : Type*} {g : T → EuclideanSpace ℝ (Fin n) →
  EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}

/-- A single contraction of `A` is a contraction of `A`. -/
theorem isContractionOf_contraction {m k r : ℕ} (σ : Fin m ≃ Fin k ⊕ Fin r ⊕ Fin r)
    (A : T → CovariantTensor n m) : IsContractionOf g A fun t => contraction (g t) σ (A t) :=
  Submodule.subset_span ⟨r, σ, rfl⟩

/-- The tensors that arise from `A` by renumbering the indices are contractions of `A`. -/
theorem isContractionOf_perm {m k : ℕ} (σ : Fin m ≃ Fin k) (A : T → CovariantTensor n m) :
    IsContractionOf g A fun t I => A t fun i => I (σ i) := by
  simpa only [contraction_zero_pairs] using
    isContractionOf_contraction (g := g) (r := 0) (σ.trans (Equiv.sumEmpty _ _).symm) A

/-- A tensor is a contraction of itself. -/
theorem isContractionOf_self {m : ℕ} (A : T → CovariantTensor n m) : IsContractionOf g A A :=
  isContractionOf_perm (Equiv.refl _) A

namespace IsContractionOf

variable {m k l : ℕ} {A : T → CovariantTensor n m} {B C : T → CovariantTensor n k}

/-- The sum of two contractions of `A`. -/
theorem add (hB : IsContractionOf g A B) (hC : IsContractionOf g A C) :
    IsContractionOf g A (B + C) :=
  Submodule.add_mem _ hB hC

/-- A constant multiple of a contraction of `A`. -/
theorem smul (c : ℝ) (hB : IsContractionOf g A B) : IsContractionOf g A (c • B) :=
  Submodule.smul_mem _ c hB

/-- The contractions of `A` are closed under contraction. -/
theorem contraction {r : ℕ} (hB : IsContractionOf g A B) (τ : Fin k ≃ Fin l ⊕ Fin r ⊕ Fin r) :
    IsContractionOf g A fun t => Riemannian.contraction (g t) τ (B t) := by
  refine Submodule.span_induction (p := fun B _ => IsContractionOf g A fun t =>
    Riemannian.contraction (g t) τ (B t)) ?_ ?_ ?_ ?_ hB
  · rintro _ ⟨s, σ, rfl⟩
    simp only [contraction_contraction]
    exact isContractionOf_contraction _ A
  · have h : (fun t => Riemannian.contraction (g t) τ ((0 : T → CovariantTensor n k) t)) = 0 := by
      funext t
      simpa using contraction_smul (g t) τ 0 0
    rw [h]
    exact Submodule.zero_mem _
  · intro B C _ _ hB hC
    simp only [Pi.add_apply, contraction_add]
    exact hB.add hC
  · intro c B _ hB
    simp only [Pi.smul_apply, contraction_smul]
    exact hB.smul c

/-- A contraction of a contraction of `A` is a contraction of `A`. -/
theorem trans {C : T → CovariantTensor n l} (hB : IsContractionOf g A B)
    (hC : IsContractionOf g B C) : IsContractionOf g A C := by
  refine Submodule.span_induction (p := fun C _ => IsContractionOf g A C) ?_ ?_ ?_ ?_ hC
  · rintro _ ⟨s, σ, rfl⟩
    exact hB.contraction σ
  · exact Submodule.zero_mem _
  · exact fun _ _ _ _ h h' => h.add h'
  · exact fun c _ _ h => h.smul c

end IsContractionOf

section Product

variable {a b k l r s : ℕ}

/-- What happens to the indices of a product of two contractions. -/
def contractionProd (σ : Fin a ≃ Fin k ⊕ Fin r ⊕ Fin r) (τ : Fin b ≃ Fin l ⊕ Fin s ⊕ Fin s) :
    Fin (a + b) ≃ Fin (k + l) ⊕ Fin (r + s) ⊕ Fin (r + s) :=
  finSumFinEquiv.symm.trans <| (Equiv.sumCongr σ τ).trans <| (Equiv.sumSumSumComm _ _ _ _).trans <|
    Equiv.sumCongr finSumFinEquiv <| (Equiv.sumSumSumComm _ _ _ _).trans <|
      Equiv.sumCongr finSumFinEquiv finSumFinEquiv

/-- The product of two contractions is a contraction of the product. -/
theorem tensorProduct_contraction (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (σ : Fin a ≃ Fin k ⊕ Fin r ⊕ Fin r) (τ : Fin b ≃ Fin l ⊕ Fin s ⊕ Fin s)
    (A : CovariantTensor n a) (B : CovariantTensor n b) :
    tensorProduct (contraction g σ A) (contraction g τ B) =
      contraction g (contractionProd σ τ) (tensorProduct A B) := by
  funext I y
  simp only [contraction, tensorProduct]
  rw [← (Fin.appendEquiv r s).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [← (Fin.appendEquiv r s).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q' _ => ?_
  have hl : ∀ i, Sum.elim I (Sum.elim (Fin.append p p') (Fin.append q q'))
      (contractionProd σ τ (Fin.castAdd b i)) =
      Sum.elim (fun j => I (Fin.castAdd l j)) (Sum.elim p q) (σ i) := by
    intro i
    simp only [contractionProd, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
    rcases h : σ i with j | j | j <;> simp [h]
  have hr : ∀ i, Sum.elim I (Sum.elim (Fin.append p p') (Fin.append q q'))
      (contractionProd σ τ (Fin.natAdd a i)) =
      Sum.elim (fun j => I (Fin.natAdd k j)) (Sum.elim p' q') (τ i) := by
    intro i
    simp only [contractionProd, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
    rcases h : τ i with j | j | j <;> simp [h]
  change _ = (∏ i, inverseMetric g y (Fin.append p p' i) (Fin.append q q' i)) *
    (A (fun i => Sum.elim I (Sum.elim (Fin.append p p') (Fin.append q q'))
      (contractionProd σ τ (Fin.castAdd b i))) y *
    B (fun i => Sum.elim I (Sum.elim (Fin.append p p') (Fin.append q q'))
      (contractionProd σ τ (Fin.natAdd a i))) y)
  simp only [hl, hr, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ring

/-- The product of a contraction of `A` and a contraction of `B` is of the form `A * B`. -/
theorem isStarProduct_tensorProduct {A : T → CovariantTensor n a} {B : T → CovariantTensor n b}
    {A' : T → CovariantTensor n k} {B' : T → CovariantTensor n l} (hA : IsContractionOf g A A')
    (hB : IsContractionOf g B B') :
    IsStarProduct g A B fun t => tensorProduct (A' t) (B' t) := by
  refine Submodule.span_induction (p := fun A' _ => IsStarProduct g A B fun t =>
    tensorProduct (A' t) (B' t)) ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨r, σ, rfl⟩
    refine Submodule.span_induction (p := fun B' _ => IsStarProduct g A B fun t =>
      tensorProduct (contraction (g t) σ (A t)) (B' t)) ?_ ?_ ?_ ?_ hB
    · rintro _ ⟨s, τ, rfl⟩
      simp only [tensorProduct_contraction]
      exact isContractionOf_contraction _ _
    · have h : (fun t => tensorProduct (contraction (g t) σ (A t))
          ((0 : T → CovariantTensor n l) t)) = 0 := by
        funext t I y
        exact mul_zero _
      rw [h]
      exact Submodule.zero_mem _
    · intro B C _ _ hB hC
      have h : (fun t => tensorProduct (contraction (g t) σ (A t)) ((B + C) t)) =
          (fun t => tensorProduct (contraction (g t) σ (A t)) (B t)) +
            fun t => tensorProduct (contraction (g t) σ (A t)) (C t) := by
        funext t I y
        exact mul_add _ _ _
      rw [h]
      exact IsContractionOf.add hB hC
    · intro c B _ hB
      have h : (fun t => tensorProduct (contraction (g t) σ (A t)) ((c • B) t)) =
          c • fun t => tensorProduct (contraction (g t) σ (A t)) (B t) := by
        funext t I y
        exact mul_left_comm _ _ _
      rw [h]
      exact IsContractionOf.smul c hB
  · have h : (fun t => tensorProduct ((0 : T → CovariantTensor n k) t) (B' t)) = 0 := by
      funext t I y
      exact zero_mul _
    rw [h]
    exact Submodule.zero_mem _
  · intro A C _ _ hA hC
    have h : (fun t => tensorProduct ((A + C) t) (B' t)) =
        (fun t => tensorProduct (A t) (B' t)) + fun t => tensorProduct (C t) (B' t) := by
      funext t I y
      exact add_mul _ _ _
    rw [h]
    exact IsContractionOf.add hA hC
  · intro c A _ hA
    have h : (fun t => tensorProduct ((c • A) t) (B' t)) =
        c • fun t => tensorProduct (A t) (B' t) := by
      funext t I y
      exact mul_assoc _ _ _
    rw [h]
    exact IsContractionOf.smul c hA

end Product

end Published3.Riemannian
