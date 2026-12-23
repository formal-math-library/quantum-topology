import Canon.Lemmas.AffineGroup.AdjointDeterminant
import Canon.Lemmas.BraidRep.SymmetricAction
import Canon.Lemmas.Comodule.Covectors
import Canon.Lemmas.MainEquivalence.LinearFunctions.Polynomials
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# The determinant as a vector

Let `W` be a representation of dimension `n` and `D` the line with the character `det⁻¹`.  The
alternating sum of the words in a basis is a fixed vector of the product of `D` with `n` factors
`W`.  The dual of `W` has the inverse determinant, so it has such a vector too, and in
characteristic zero multiples of the two have pairing one.

Original citation: Fulton, Harris, Representation Theory.
See more: Etingof, Lie groups and Lie algebras, arXiv:2201.09397, Section 27.3.

## Main results

* `MainEquivalence.exists_wordVectors`: words in vectors, with their coefficients and their pairing.
* `MainEquivalence.coact_sum_sign`: the alternating sum of the words spans a line.
* `MainEquivalence.exists_determinantVector`: the two fixed vectors.
-/

open CategoryTheory MonoidalCategory FDComod HopfAlgebra Functor.LaxMonoidal Functor.OplaxMonoidal
  BraidRep SatakeTheory.CoarseFunctor
open scoped TensorProduct

noncomputable section

universe u

namespace MainEquivalence

variable {k C : Type u} [Field k] [CommRing C]

section

variable [Bialgebra k C] {M N : FDComod.{u, u} k C} {m : ℕ}

/-- Coefficients of words with one more letter. -/
theorem coact_tmul_tail {ι : Type*} [Fintype ι] {u : ι → ι → C} {b : ι → M}
    (hb : ∀ i, M.coact (b i) = ∑ j, b j ⊗ₜ u j i) {t : (Fin m → ι) → N}
    (ht : ∀ f, N.coact (t f) = ∑ g, t g ⊗ₜ ∏ i, u (g i) (f i)) (f : Fin (m + 1) → ι) :
    (M ⊗ N).coact (b (f 0) ⊗ₜ[k] t (Fin.tail f)) =
      ∑ g : Fin (m + 1) → ι, (b (g 0) ⊗ₜ[k] t (Fin.tail g)) ⊗ₜ[k] ∏ i, u (g i) (f i) := by
  refine (tensorCoact_tmul M N _ _).trans ?_
  rw [hb, ht, ← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, mulTensor_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
  rw [Fin.prod_univ_succ]
  rfl

variable {n : ℕ} {u : Fin n → Fin n → C} {t : (Fin n → Fin n) → M}

/-- **The alternating sum of the words** spans a line, with the determinant as coefficient. -/
theorem coact_sum_sign (ht : ∀ f, M.coact (t f) = ∑ g, t g ⊗ₜ ∏ i, u (g i) (f i)) :
    M.coact (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • t σ) =
      (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • t σ) ⊗ₜ (Matrix.of u).det := by
  have h₁ : M.coact (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • t σ) =
      ∑ g, t g ⊗ₜ[k] ((Matrix.of u).submatrix g id).det := by
    simp only [map_sum, Units.smul_def, map_zsmul, ht, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Matrix.det_transpose, Matrix.det_apply, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, TensorProduct.tmul_smul]
    rfl
  rw [h₁, TensorProduct.sum_tmul]
  refine (Fintype.sum_of_injective (fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n))
    DFunLike.coe_injective _ _ (fun g hg => ?_) fun σ => ?_).symm
  · have hg' : ¬ Function.Injective g := fun h =>
      hg ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 h), rfl⟩
    simp only [Function.Injective, not_forall] at hg'
    obtain ⟨i, j, h, hij⟩ := hg'
    rw [Matrix.det_zero_of_row_eq hij (by ext; simp [h]), TensorProduct.tmul_zero]
  · rw [Matrix.det_permute]
    obtain h | h := Int.units_eq_one_or (Equiv.Perm.sign σ) <;>
      simp [h, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

/-- A fixed vector is a map from the unit. -/
theorem exists_hom_of_coact_eq {x : M} (hx : M.coact x = x ⊗ₜ 1) :
    ∃ v : 𝟙_ (FDComod.{u, u} k C) ⟶ M, Hom.toLinearMap v (1 : k) = x :=
  ⟨ofHom (LinearMap.toSpanSingleton k M x) (LinearMap.ext_ring (by
    change M.coact ((1 : k) • x) = ((1 : k) • x) ⊗ₜ 1
    rw [one_smul, hx])), one_smul k x⟩

/-- Products of vectors on which the group acts by inverse characters are fixed. -/
theorem exists_fixedProduct {x : M} {y : N} {c c' : C} (hx : M.coact x = x ⊗ₜ c)
    (hy : N.coact y = y ⊗ₜ c') (h : c * c' = 1) :
    ∃ v : 𝟙_ (FDComod.{u, u} k C) ⟶ M ⊗ N, Hom.toLinearMap v (1 : k) = x ⊗ₜ[k] y :=
  exists_hom_of_coact_eq ((tensorCoact_tmul M N x y).trans (by rw [hx, hy, mulTensor_tmul, h]))

/-- **The coefficients of the dual** of a comodule, in the dual basis. -/
theorem exists_dualVectors {W W' : FDComod.{u, u} k C} (b : Module.Basis (Fin n) k W)
    [ExactPairing W' W] : ∃ (b' : Fin n → W') (u' : Fin n → Fin n → C),
      (∀ j, W'.coact (b' j) = ∑ i, b' i ⊗ₜ u' i j) ∧
      (∀ i j, Hom.toLinearMap (ε_ W' W) (b i ⊗ₜ b' j) = if i = j then (1 : k) else 0) ∧
      (Matrix.of (coeff W b)).det * (Matrix.of u').det = 1 := by
  let e : W'.carrier ≃ₗ[k] Module.Dual k W.carrier := (evalForm W' W).flip.toPerfPair
  let b' := b.dualBasis.map e.symm
  have h₀ (i j) : Hom.toLinearMap (ε_ W' W) (b i ⊗ₜ b' j) = if i = j then (1 : k) else 0 := by
    have h : e (b' j) = b.dualBasis j := e.apply_symm_apply _
    refine (congrArg (fun f => f (b i)) h).trans ?_
    rw [b.coe_dualBasis, Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
  refine ⟨b', coeff W' b', fun j => coact_basis W' b' j, h₀, ?_⟩
  have h₁ (i j) : ∑ l, coeff W b l i * coeff W' b' l j = if i = j then 1 else 0 := by
    have h := congrArg (TensorProduct.lid k C) (Hom.comm_apply (ε_ W' W) (b i ⊗ₜ[k] b' j))
    have h₂ : (W ⊗ W').coact (b i ⊗ₜ[k] b' j) =
        ∑ l, ∑ m, (b l ⊗ₜ[k] b' m) ⊗ₜ[k] (coeff W b l i * coeff W' b' m j) := by
      refine (tensorCoact_tmul W W' (b i) (b' j)).trans ?_
      rw [coact_basis, coact_basis]
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, mulTensor_tmul]
      exact Finset.sum_comm
    rw [h₂, h₀] at h
    simp only [map_sum, LinearMap.rTensor_tmul, h₀, TensorProduct.lid_tmul] at h
    refine Eq.trans (h.trans ?_).symm (Eq.trans (TensorProduct.lid_tmul _ _) ?_)
    · exact Finset.sum_congr rfl fun l _ => by simp
    · split_ifs <;> simp
  rw [← Matrix.det_transpose, ← Matrix.det_mul]
  convert Matrix.det_one (n := Fin n) (R := C)
  ext i j
  rw [Matrix.one_apply, ← h₁ i j]
  rfl

/-- **Words in vectors** of two comodules, with their coefficients and their pairing. -/
theorem exists_wordVectors {X : FDComod.{u, u} k C × FDComod.{u, u} k C}
    (α : (MonoidalCategory.tensor (FDComod.{u, u} k C)).obj X ⟶ 𝟙_ _) {ι : Type*} [Fintype ι]
    {u u' : ι → ι → C} {b : ι → X.1} {b' : ι → X.2}
    (hb : ∀ i, X.1.coact (b i) = ∑ j, b j ⊗ₜ u j i)
    (hb' : ∀ i, X.2.coact (b' i) = ∑ j, b' j ⊗ₜ u' j i) (m : ℕ) :
    ∃ (t : (Fin m → ι) → (tensorPow X m).1) (t' : (Fin m → ι) → (tensorPow X m).2),
      (∀ f, (tensorPow X m).1.coact (t f) = ∑ g, t g ⊗ₜ ∏ i, u (g i) (f i)) ∧
      (∀ f, (tensorPow X m).2.coact (t' f) = ∑ g, t' g ⊗ₜ ∏ i, u' (g i) (f i)) ∧
      ∀ f g, Hom.toLinearMap (functionPower (MonoidalCategory.tensor _) α m) (t f ⊗ₜ[k] t' g) =
        ∏ i, (Hom.toLinearMap α (b (f i) ⊗ₜ[k] b' (g i)) : k) := by
  induction m with
  | zero =>
    refine ⟨fun _ => (1 : k), fun _ => (1 : k), fun f => ?_, fun f => ?_, fun f g => ?_⟩
    · rw [Fintype.sum_unique, Fin.prod_univ_zero]
      rfl
    · rw [Fintype.sum_unique, Fin.prod_univ_zero]
      rfl
    · rw [Fin.prod_univ_zero]
      exact one_smul k (1 : k)
  | succ m ih =>
    obtain ⟨t, t', ht, ht', h⟩ := ih
    refine ⟨fun f => b (f 0) ⊗ₜ[k] t (Fin.tail f), fun f => b' (f 0) ⊗ₜ[k] t' (Fin.tail f),
      coact_tmul_tail hb ht, coact_tmul_tail hb' ht', fun f g => ?_⟩
    rw [functionPower_succ, Fin.prod_univ_succ]
    exact congrArg (Hom.toLinearMap α (b (f 0) ⊗ₜ[k] b' (g 0)) * ·) (h (Fin.tail f) (Fin.tail g))

/-- **The pairing of the alternating sums** of the words in dual bases. -/
theorem pairing_sum_sign {P : Type*} [AddCommGroup P] {P' : Type*} [AddCommGroup P'] [Module k P]
    [Module k P'] {q : P ⊗[k] P' →ₗ[k] k} {t : (Fin n → Fin n) → P} {t' : (Fin n → Fin n) → P'}
    (h : ∀ f g, q (t f ⊗ₜ t' g) = ∏ i, if f i = g i then 1 else 0) :
    q ((∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • t σ) ⊗ₜ
      (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • t' σ)) = (n.factorial : k) := by
  have h₁ (σ τ : Equiv.Perm (Fin n)) :
      q ((Equiv.Perm.sign σ • t σ) ⊗ₜ (Equiv.Perm.sign τ • t' τ)) = if σ = τ then 1 else 0 := by
    have h₂ : q ((Equiv.Perm.sign σ • t σ) ⊗ₜ (Equiv.Perm.sign τ • t' τ)) =
        (Equiv.Perm.sign σ * Equiv.Perm.sign τ) • q (t σ ⊗ₜ t' τ) := by
      obtain h | h := Int.units_eq_one_or (Equiv.Perm.sign σ) <;>
        obtain h' | h' := Int.units_eq_one_or (Equiv.Perm.sign τ) <;>
          simp [h, h', TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    rw [h₂, h]
    split_ifs with h₃
    · simp [h₃]
    · obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
        by_contra! h₄
        exact h₃ (Equiv.ext h₄)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), smul_zero]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, h₁, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp [Fintype.card_perm]

end

/-- **The determinant as a vector**: a fixed vector of the products of `det⁻¹` with `n` vectors, and
one of the dual, with pairing one. -/
theorem exists_determinantVector [CharZero k] [HopfAlgebra k C] {n : ℕ} {u : Fin n → Fin n → C}
    {W W' D D' : FDComod.{u, u} k C} (b : Module.Basis (Fin n) k W)
    (hb : ∀ i j, FDComod.coeff W b i j = u i j) [ExactPairing W' W] (d : Module.Basis (Fin 1) k D)
    (hd : FDComod.coeff D d 0 0 = HopfAlgebra.antipode k (Matrix.of u).det) [ExactPairing D' D] :
    ∃ v : 𝟙_ (FDComod.{u, u} k C × FDComod.{u, u} k C) ⟶ (D, D') ⊗ tensorPow (W, W') n,
      ε (MonoidalCategory.tensor (FDComod.{u, u} k C)) ≫
        (MonoidalCategory.tensor (FDComod.{u, u} k C)).map v ≫ δ _ _ _ ≫
          (ε_ D' D ⊗ₘ functionPower (MonoidalCategory.tensor (FDComod.{u, u} k C)) (N := (W, W'))
            (ε_ W' W) n) ≫
            (λ_ _).hom = 𝟙 _ := by
  obtain ⟨b', u', hb', h, hu⟩ := exists_dualVectors (W' := W') b
  obtain ⟨d', c', hd', h', hc⟩ := exists_dualVectors (W' := D') d
  rw [Matrix.det_fin_one, Matrix.det_fin_one, Matrix.of_apply, Matrix.of_apply, hd] at hc
  obtain rfl : FDComod.coeff W b = u := funext fun i => funext (hb i)
  obtain ⟨t, t', ht, ht', hq⟩ :=
    exists_wordVectors (X := (W, W')) (ε_ W' W) (fun i => coact_basis W b i) hb' n
  have hdet := (isGroupLikeElem_det (isComatrix_coeff W b)).mul_antipode_cancel
  have hc' : c' 0 0 = (Matrix.of (FDComod.coeff W b)).det := by
    rw [← mul_one (Matrix.det _), ← hc, ← mul_assoc, hdet, one_mul]
  obtain ⟨v, hv⟩ := exists_fixedProduct (x := d 0) (y := ∑ σ : Equiv.Perm (Fin n),
    Equiv.Perm.sign σ • t σ) (by rw [coact_basis, Fin.sum_univ_one]) (coact_sum_sign ht)
    (by rw [hd, mul_comm, hdet])
  obtain ⟨v', hv'⟩ := exists_fixedProduct (x := d' 0) (y := (n.factorial : k)⁻¹ •
    ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • t' σ) (by rw [hd', Fin.sum_univ_one])
    (by rw [map_smul, coact_sum_sign ht', TensorProduct.smul_tmul']) (by rw [hc', hu])
  refine ⟨(v, v'), hom_ext (LinearMap.ext_ring ?_)⟩
  have h₁ : Hom.toLinearMap (functionPower (MonoidalCategory.tensor _) (N := (W, W')) (ε_ W' W) n)
      ((∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • t σ) ⊗ₜ[k] ((n.factorial : k)⁻¹ •
        ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • t' σ)) = (1 : k) := by
    rw [TensorProduct.tmul_smul, map_smul]
    refine (congrArg ((n.factorial : k)⁻¹ * ·) (pairing_sum_sign fun f g => (hq f g).trans
      (Finset.prod_congr rfl fun i _ => h _ _))).trans
        (inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero))
  have h₂ := congrArg₂ (fun a c : k => a * c) ((h' 0 0).trans (if_pos rfl)) h₁
  exact (congrArg₂ (fun x y => Hom.toLinearMap (δ (MonoidalCategory.tensor (FDComod.{u, u} k C))
    (D, D') (tensorPow (W, W') n) ≫ (ε_ D' D ⊗ₘ functionPower _ (N := (W, W')) (ε_ W' W) n) ≫
      (λ_ _).hom) (x ⊗ₜ[k] y)) hv hv').trans (h₂.trans (one_mul 1))

end MainEquivalence
