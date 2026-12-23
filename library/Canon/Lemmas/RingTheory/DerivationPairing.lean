/-
The pairing of a polynomial ring with the enveloping algebra of a Lie algebra of derivations.
-/
import Canon.Lemmas.Lie.EnvelopingPowerSpan
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The pairing of a polynomial ring with a Lie algebra of derivations

Let `σ` be finite, `h : σ → ℕ` positive weights, `n` a Lie algebra with a basis `b` indexed by `σ`
and `ρ` a homomorphism of `n` to the derivations of `MvPolynomial σ K`, `K` of characteristic
zero, such that `ρ (b i)` lowers the weight by `h i` and the constant term of `ρ (b i) (X j)` is
the Kronecker symbol. Then `⟨f, u⟩ = constantCoeff (u f)` pairs the polynomials with the
enveloping algebra of `n`.

## Main results

* `DerivationPairing.eq_zero_of_forall_pairing_eq_zero`: the pairing has trivial left
  kernel.
* `DerivationPairing.existsUnique_pairing_eq`: a functional on the enveloping algebra which kills
  the words of large weight is the pairing with exactly one polynomial.
* `DerivationPairing.expEval_apply`: the exponential of `x : n` at the origin,
  `f ↦ ∑ k, ⟨f, x ^ k⟩ / k!`, is an algebra homomorphism.
* `DerivationPairing.exists_expEval_eq_coefficient`: the matrix coefficients of the exponential
  in a representation killed by the words of large weight are polynomials.
* `DerivationPairing.bijective_expEval`: the exponential is a bijection of `n` onto the points
  of the polynomial ring.
-/

noncomputable section

open MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace DerivationPairing

variable {K : Type*} [Field K] {σ : Type*} {n : Type*} [LieRing n] [LieAlgebra K n]

variable (K) in
/-- The polynomials all of whose monomials have weight at most `m - c`. -/
def shiftDegLE (h : σ → ℕ) (c m : ℕ) : Submodule K (MvPolynomial σ K) :=
  restrictSupport K {a | Finsupp.weight h a + c ≤ m}

/-- Membership in `shiftDegLE`, monomial by monomial. -/
theorem mem_shiftDegLE {h : σ → ℕ} {c m : ℕ} {f : MvPolynomial σ K} :
    f ∈ shiftDegLE K h c m ↔ ∀ a ∈ f.support, Finsupp.weight h a + c ≤ m :=
  Iff.rfl

/-- A polynomial whose monomials would have negative weight is zero. -/
theorem eq_zero_of_mem_shiftDegLE_of_lt {h : σ → ℕ} {c m : ℕ} {f : MvPolynomial σ K}
    (hf : f ∈ shiftDegLE K h c m) (hc : m < c) : f = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  exact fun a ha => absurd (mem_shiftDegLE.1 hf a ha) (by omega)

/-- `shiftDegLE` depends monotonically on `m - c`. -/
theorem shiftDegLE_le {h : σ → ℕ} {c m c' m' : ℕ} (hcm : m + c' ≤ m' + c) :
    shiftDegLE K h c m ≤ shiftDegLE K h c' m' :=
  fun f hf => mem_shiftDegLE.2 fun a ha => by have := mem_shiftDegLE.1 hf a ha; omega

/-- Every polynomial has bounded weight. -/
theorem mem_shiftDegLE_self (h : σ → ℕ) (f : MvPolynomial σ K) :
    f ∈ shiftDegLE K h 0 (f.support.sup (Finsupp.weight h)) :=
  mem_shiftDegLE.2 fun a ha => by simpa using Finset.le_sup (f := Finsupp.weight h) ha

/-- The variable `X j` has weight `h j`. -/
theorem X_mem_shiftDegLE (h : σ → ℕ) (j : σ) :
    (X j : MvPolynomial σ K) ∈ shiftDegLE K h 0 (h j) := by
  classical
  refine mem_shiftDegLE.2 fun a ha => ?_
  rw [support_X, Finset.mem_singleton] at ha
  simp [ha, Finsupp.weight_single]

variable (K) in
/-- The underlying linear map, as a Lie homomorphism. -/
def derivationToEnd : Derivation K (MvPolynomial σ K) (MvPolynomial σ K) →ₗ⁅K⁆
    Module.End K (MvPolynomial σ K) where
  toFun D := D.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := Derivation.commutator_coe_linear_map

variable (ρ : n →ₗ⁅K⁆ Derivation K (MvPolynomial σ K) (MvPolynomial σ K))

/-- The action of the enveloping algebra extending a Lie algebra of derivations. -/
def toEnd : UniversalEnvelopingAlgebra K n →ₐ[K] Module.End K (MvPolynomial σ K) :=
  UniversalEnvelopingAlgebra.lift K ((derivationToEnd K).comp ρ)

/-- An element of the Lie algebra acts by its derivation. -/
theorem toEnd_ι_apply (x : n) (f : MvPolynomial σ K) :
    toEnd ρ (UniversalEnvelopingAlgebra.ι K x) f = ρ x f := by
  rw [toEnd, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- A power of an element acts by the iterated derivation. -/
theorem toEnd_ι_pow_apply (x : n) (k : ℕ) (f : MvPolynomial σ K) :
    toEnd ρ (UniversalEnvelopingAlgebra.ι K x ^ k) f = (ρ x)^[k] f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, toEnd_ι_apply, Function.iterate_succ_apply']

/-- The pairing `⟨f, u⟩`, the constant term of `u f`. -/
def pairing : MvPolynomial σ K →ₗ[K] UniversalEnvelopingAlgebra K n →ₗ[K] K :=
  LinearMap.mk₂ K (fun f u => constantCoeff (toEnd ρ u f))
    (fun f g u => by simp [map_add])
    (fun c f u => by
      rw [map_smul, smul_eq_C_mul, map_mul, constantCoeff_C, smul_eq_mul])
    (fun f u v => by simp [map_add])
    (fun c f u => by simp [map_smul, smul_eq_C_mul])

/-- The pairing is the constant term. -/
theorem pairing_apply (f : MvPolynomial σ K) (u : UniversalEnvelopingAlgebra K n) :
    pairing ρ f u = constantCoeff (toEnd ρ u f) :=
  rfl

/-- The right factor of a product can act on the polynomial first. -/
theorem pairing_apply_mul (f : MvPolynomial σ K) (u v : UniversalEnvelopingAlgebra K n) :
    pairing ρ f (u * v) = pairing ρ (toEnd ρ v f) u := by
  simp [pairing_apply]

/-- The pairing with a power of an element. -/
theorem pairing_ι_pow (f : MvPolynomial σ K) (x : n) (k : ℕ) :
    pairing ρ f (UniversalEnvelopingAlgebra.ι K x ^ k) = constantCoeff ((ρ x)^[k] f) := by
  rw [pairing_apply, toEnd_ι_pow_apply]

variable {h : σ → ℕ} {b : Module.Basis σ K n} {ρ}

section Lowering

/-! ### Lowering of the weight -/

variable (hdeg : ∀ i j, ∀ a ∈ (ρ (b i) (X j)).support, Finsupp.weight h a + h i ≤ h j)

include hdeg

/-- `ρ (b i)` lowers the weight by `h i`. -/
theorem apply_basis_mem_shiftDegLE {c m : ℕ} {f : MvPolynomial σ K}
    (hf : f ∈ shiftDegLE K h c m) (i : σ) : ρ (b i) f ∈ shiftDegLE K h (c + h i) m := by
  classical
  rw [← support_sum_monomial_coeff f, map_sum]
  refine sum_mem fun a ha => ?_
  have ha' := mem_shiftDegLE.1 hf a ha
  have hD : ρ (b i) = mkDerivation K fun j => ρ (b i) (X j) :=
    derivation_ext fun j => by rw [mkDerivation_X]
  rw [hD, mkDerivation_monomial]
  refine Submodule.smul_mem _ _ (sum_mem fun j hj => ?_)
  simp only [smul_eq_mul]
  refine mem_shiftDegLE.2 fun d hd => ?_
  obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hd)
  rw [Finset.mem_singleton.1 (support_monomial_subset hd₁)]
  have h₁ := Finsupp.weight_sub_single_add (w := h) (Finsupp.mem_support_iff.1 hj)
  have h₂ := hdeg i j d₂ hd₂
  rw [map_add]
  omega

/-- A word lowers the weight by its own weight. -/
theorem toEnd_list_prod_mem_shiftDegLE {m : ℕ} {f : MvPolynomial σ K}
    (hf : f ∈ shiftDegLE K h 0 m) (l : List σ) :
    toEnd ρ (l.map fun i => UniversalEnvelopingAlgebra.ι K (b i)).prod f ∈
      shiftDegLE K h (l.map h).sum m := by
  induction l with
  | nil => simpa using hf
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, Module.End.mul_apply,
      toEnd_ι_apply]
    rw [add_comm]
    exact apply_basis_mem_shiftDegLE hdeg ih i

/-- A polynomial of weight at most `m` pairs to zero with the words of weight above `m`. -/
theorem pairing_list_prod_eq_zero {m : ℕ} {f : MvPolynomial σ K}
    (hf : f ∈ shiftDegLE K h 0 m) {l : List σ} (hl : m < (l.map h).sum) :
    pairing ρ f (l.map fun i => UniversalEnvelopingAlgebra.ι K (b i)).prod = 0 := by
  rw [pairing_apply,
    eq_zero_of_mem_shiftDegLE_of_lt (toEnd_list_prod_mem_shiftDegLE hdeg hf l) hl, map_zero]

variable [Fintype σ] (hpos : ∀ i, 0 < h i)

include hpos

/-- Every element lowers the weight by at least one. -/
theorem apply_mem_shiftDegLE {c m : ℕ} {f : MvPolynomial σ K} (hf : f ∈ shiftDegLE K h c m)
    (x : n) : ρ x f ∈ shiftDegLE K h (c + 1) m := by
  rw [← b.sum_repr x, map_sum, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  refine sum_mem fun i _ => ?_
  rw [Derivation.coeFnAddMonoidHom_apply, map_smul, Derivation.smul_apply]
  exact Submodule.smul_mem _ _
    (shiftDegLE_le (by have := hpos i; omega) (apply_basis_mem_shiftDegLE hdeg hf i))

/-- Iterates lower the weight by at least the number of steps. -/
theorem iterate_mem_shiftDegLE {c m : ℕ} {f : MvPolynomial σ K} (hf : f ∈ shiftDegLE K h c m)
    (x : n) (k : ℕ) : (ρ x)^[k] f ∈ shiftDegLE K h (c + k) m := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← add_assoc]
    exact apply_mem_shiftDegLE hdeg hpos ih x

/-- A polynomial of weight at most `m` pairs to zero with higher powers. -/
theorem pairing_ι_pow_eq_zero {m k : ℕ} {f : MvPolynomial σ K} (hf : f ∈ shiftDegLE K h 0 m)
    (hk : m < k) (x : n) : pairing ρ f (UniversalEnvelopingAlgebra.ι K x ^ k) = 0 := by
  rw [pairing_ι_pow, eq_zero_of_mem_shiftDegLE_of_lt (iterate_mem_shiftDegLE hdeg hpos hf x k)
    (by omega), map_zero]

end Lowering

section Straightening

/-! ### Straightening -/

variable [Fintype σ]

/-- The word of an exponent, in some fixed order. -/
def exponentWord (b : Module.Basis σ K n) (a : σ →₀ ℕ) : UniversalEnvelopingAlgebra K n :=
  ((Finsupp.toMultiset a).toList.map fun i => UniversalEnvelopingAlgebra.ι K (b i)).prod

omit [Fintype σ] in
/-- The weight of an exponent is that of its word. -/
theorem sum_map_toList_toMultiset (h : σ → ℕ) (a : σ →₀ ℕ) :
    ((Finsupp.toMultiset a).toList.map h).sum = Finsupp.weight h a := by
  rw [Multiset.sum_map_toList, Finsupp.weight_apply]
  induction a using Finsupp.induction with
  | zero => simp
  | single_add i k g hi hk ih =>
    classical
    rw [map_add, Multiset.map_add, Multiset.sum_add, ih, Finsupp.toMultiset_single,
      Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul, Multiset.sum_singleton,
      Finsupp.sum_add_index' (by simp) (by intros; rw [add_smul]),
      Finsupp.sum_single_index (by simp)]

variable (b) in
/-- Reordering a word changes it by shorter words. -/
theorem prod_sub_prod_mem_span_of_perm {l l' : List σ} (hp : l.Perm l') :
    (l.map fun i => UniversalEnvelopingAlgebra.ι K (b i)).prod -
      (l'.map fun i => UniversalEnvelopingAlgebra.ι K (b i)).prod ∈
        Submodule.span K ((fun w : List σ =>
          (w.map fun i => UniversalEnvelopingAlgebra.ι K (b i)).prod) '' {w | w.length < l.length})
    := by
  induction hp with
  | nil => simp
  | @cons x l₁ l₂ _ ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_sub]
    refine (Submodule.map_span_le (LinearMap.mulLeft K (UniversalEnvelopingAlgebra.ι K (b x)))
      _ _).2 ?_ (Submodule.mem_map_of_mem ih)
    rintro _ ⟨w, hw, rfl⟩
    refine Submodule.subset_span ⟨x :: w, ?_, by simp⟩
    simpa using hw
  | swap x y l₁ =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.prod_cons,
      List.prod_cons, List.prod_cons, List.prod_cons, ← mul_assoc, ← mul_assoc, ← sub_mul,
      ← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, ← b.sum_repr ⁅b y, b x⁆,
      map_sum, Finset.sum_mul]
    refine sum_mem fun i _ => ?_
    rw [map_smul, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i :: l₁, by simp, by simp⟩)
  | @trans l₁ l₂ l₃ h₁₂ _ ih₁ ih₂ =>
    rw [← sub_add_sub_cancel _ (l₂.map fun i => UniversalEnvelopingAlgebra.ι K (b i)).prod _]
    exact add_mem ih₁ (h₁₂.length_eq ▸ ih₂)

variable (b) in
/-- Every word is a combination of the words of exponents. -/
theorem prod_mem_span_exponentWord (l : List σ) :
    (l.map fun i => UniversalEnvelopingAlgebra.ι K (b i)).prod ∈
      Submodule.span K (Set.range (exponentWord b)) := by
  classical
  generalize hk : l.length = k
  induction k using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    subst hk
    have hp : l.Perm (Finsupp.toMultiset (Multiset.toFinsupp (l : Multiset σ))).toList := by
      rw [← Multiset.coe_eq_coe, Multiset.coe_toList, Multiset.toFinsupp_toMultiset]
    rw [← sub_add_cancel (l.map fun i => UniversalEnvelopingAlgebra.ι K (b i)).prod
      (exponentWord b (Multiset.toFinsupp (l : Multiset σ)))]
    refine add_mem (Submodule.span_le.2 ?_ (prod_sub_prod_mem_span_of_perm b hp))
      (Submodule.subset_span ⟨_, rfl⟩)
    rintro _ ⟨w, hw, rfl⟩
    exact ih w.length hw w rfl

variable [CharZero K]

variable (b) in
/-- The words of the exponents span the enveloping algebra. -/
theorem span_exponentWord_eq_top : Submodule.span K (Set.range (exponentWord b)) = ⊤ := by
  classical
  have hmul : ∀ i, ∀ u ∈ Submodule.span K (Set.range (exponentWord b)),
      UniversalEnvelopingAlgebra.ι K (b i) * u ∈ Submodule.span K (Set.range (exponentWord b)) := by
    intro i u hu
    refine (Submodule.map_span_le (LinearMap.mulLeft K (UniversalEnvelopingAlgebra.ι K (b i)))
      _ _).2 ?_ (Submodule.mem_map_of_mem hu)
    rintro _ ⟨a, rfl⟩
    simpa [exponentWord] using prod_mem_span_exponentWord b (i :: (Finsupp.toMultiset a).toList)
  rw [eq_top_iff, ← UniversalEnvelopingAlgebra.span_range_ι_pow K n, Submodule.span_le]
  rintro _ ⟨⟨x, k⟩, rfl⟩
  induction k with
  | zero => exact Submodule.subset_span ⟨0, by simp [exponentWord]⟩
  | succ k ih =>
    simp only [SetLike.mem_coe] at ih ⊢
    rw [pow_succ']
    generalize UniversalEnvelopingAlgebra.ι K x ^ k = u at ih ⊢
    rw [← b.sum_repr x, map_sum, Finset.sum_mul]
    refine sum_mem fun i _ => ?_
    rw [map_smul, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (hmul i _ ih)

end Straightening

section Kernel

/-! ### The left kernel is trivial -/

variable [Fintype σ] [DecidableEq σ]
  (hdeg : ∀ i j, ∀ a ∈ (ρ (b i) (X j)).support, Finsupp.weight h a + h i ≤ h j)
  (hpos : ∀ i, 0 < h i) (hδ : ∀ i j, constantCoeff (ρ (b i) (X j)) = if i = j then 1 else 0)

include hdeg hpos hδ

/-- `ρ (b i)` takes the variables of weight at most `h i` to constants. -/
theorem apply_basis_X_eq_C {i j : σ} (hij : h j ≤ h i) :
    ρ (b i) (X j) = C (if i = j then 1 else 0) := by
  rw [← hδ i j]
  ext a
  by_cases ha : a = 0
  · simp [ha, constantCoeff_eq]
  · rw [coeff_C, if_neg (Ne.symm ha), ← notMem_support_iff]
    intro hmem
    have h₁ := hdeg i j a hmem
    obtain ⟨l, hl⟩ : ∃ l, a l ≠ 0 := by
      by_contra! hcon
      exact ha (Finsupp.ext hcon)
    have h₂ := Finsupp.le_weight_of_ne_zero' (w := h) hl
    have := hpos l
    omega

variable [CharZero K]

/-- A polynomial killed by all `ρ (b i)` is constant. -/
theorem eq_C_of_forall_apply_eq_zero {f : MvPolynomial σ K} (hf : ∀ i, ρ (b i) f = 0) :
    f = C (constantCoeff f) := by
  have hsum : ∀ i, ρ (b i) = ∑ j, ρ (b i) (X j) • pderiv j := fun i => by
    refine derivation_ext fun l => ?_
    rw [← Derivation.coeFnAddMonoidHom_apply, ← Derivation.coeFnAddMonoidHom_apply, map_sum,
      Finset.sum_apply, Finset.sum_eq_single l]
    · simp [Derivation.coeFnAddMonoidHom_apply]
    · intro j _ hj
      simp [Derivation.coeFnAddMonoidHom_apply, pderiv_X_of_ne (Ne.symm hj)]
    · simp
  have hp : ∀ i, pderiv i f = 0 := by
    classical
    by_contra! hne
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun i => pderiv i f ≠ 0) h
      (hne.elim fun i hi => ⟨i, by simpa using hi⟩)
    refine (Finset.mem_filter.1 hi).2 ?_
    have key : ρ (b i) f = pderiv i f := by
      rw [hsum i, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply,
        Finset.sum_eq_single i]
      · simp [Derivation.coeFnAddMonoidHom_apply,
          apply_basis_X_eq_C hdeg hpos hδ (le_refl (h i))]
      · intro j _ hj
        rw [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply]
        by_cases hjf : pderiv j f = 0
        · simp [hjf]
        · rw [apply_basis_X_eq_C hdeg hpos hδ (hmax j (by simpa using hjf)),
            if_neg (Ne.symm hj), map_zero, zero_smul]
      · simp
    rw [← key, hf i]
  ext a
  by_cases ha : a = 0
  · simp [ha, constantCoeff_eq]
  · rw [coeff_C, if_neg (Ne.symm ha)]
    obtain ⟨l, hl⟩ : ∃ l, a l ≠ 0 := by
      by_contra! hcon
      exact ha (Finsupp.ext hcon)
    have h₁ : coeff (a - Finsupp.single l 1) (pderiv l f) = 0 := by rw [hp l, coeff_zero]
    rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel hl] at h₁
    rcases mul_eq_zero.1 h₁ with h₂ | h₂
    · exact h₂
    · exact absurd h₂ (Nat.cast_add_one_ne_zero _)

/-- The pairing has trivial left kernel. -/
theorem eq_zero_of_forall_pairing_eq_zero {f : MvPolynomial σ K} (hf : ∀ u, pairing ρ f u = 0) :
    f = 0 := by
  suffices key : ∀ m, ∀ g ∈ shiftDegLE K h 0 m, (∀ u, pairing ρ g u = 0) → g = 0 from
    key _ f (mem_shiftDegLE_self h f) hf
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g hg hg0
    have hD : ∀ i, ρ (b i) g = 0 := fun i => by
      have hi := apply_basis_mem_shiftDegLE hdeg hg i
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact eq_zero_of_mem_shiftDegLE_of_lt hi (by have := hpos i; omega)
      refine ih (m - 1) (by omega) _ (shiftDegLE_le (by have := hpos i; omega) hi) fun u => ?_
      rw [← toEnd_ι_apply, ← pairing_apply_mul, hg0]
    rw [eq_C_of_forall_apply_eq_zero hdeg hpos hδ hD]
    have h1 := hg0 1
    simp only [pairing_apply, map_one, Module.End.one_apply] at h1
    rw [h1, map_zero]

/-- A functional killing the words of weight above `M` is the pairing with exactly one
polynomial. -/
theorem existsUnique_pairing_eq (ℓ : UniversalEnvelopingAlgebra K n →ₗ[K] K) {M : ℕ}
    (hℓ : ∀ l : List σ, M < (l.map h).sum →
      ℓ (l.map fun i => UniversalEnvelopingAlgebra.ι K (b i)).prod = 0) :
    ∃! f, pairing ρ f = ℓ := by
  classical
  let S : Set (σ →₀ ℕ) := {a | Finsupp.weight h a + 0 ≤ M}
  have : Finite S :=
    ((Finsupp.finite_of_nat_weight_le h (fun i => (hpos i).ne') M).subset
      fun a ha => by simpa [S] using ha).to_subtype
  let B : Module.Basis S K (shiftDegLE K h 0 M) := basisRestrictSupport K S
  have : FiniteDimensional K (shiftDegLE K h 0 M) := Module.Finite.of_basis B
  let Φ : shiftDegLE K h 0 M →ₗ[K] (S → K) :=
    LinearMap.pi fun a => ((pairing ρ).flip (exponentWord b a.1)).comp (Submodule.subtype _)
  have hagree : ∀ (f : shiftDegLE K h 0 M) (ℓ' : UniversalEnvelopingAlgebra K n →ₗ[K] K),
      (∀ l : List σ, M < (l.map h).sum →
        ℓ' (l.map fun i => UniversalEnvelopingAlgebra.ι K (b i)).prod = 0) →
      Φ f = (fun a : S => ℓ' (exponentWord b a.1)) → pairing ρ f.1 = ℓ' := by
    intro f ℓ' hℓ' hf
    refine LinearMap.ext_on (span_exponentWord_eq_top b) ?_
    rintro _ ⟨a, rfl⟩
    by_cases ha : a ∈ S
    · exact congrFun hf ⟨a, ha⟩
    · have hlt : M < ((Finsupp.toMultiset a).toList.map h).sum := by
        rw [sum_map_toList_toMultiset]
        simpa [S] using ha
      rw [exponentWord, hℓ' _ hlt, pairing_list_prod_eq_zero hdeg f.2 hlt]
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun f hf => Subtype.ext ?_
    have := hagree f 0 (fun _ _ => rfl) (by rw [hf]; rfl)
    exact eq_zero_of_forall_pairing_eq_zero hdeg hpos hδ fun u => by rw [this, LinearMap.zero_apply]
  have hfr : Module.finrank K (shiftDegLE K h 0 M) = Module.finrank K (S → K) := by
    have := Fintype.ofFinite S
    rw [Module.finrank_eq_card_basis B, Module.finrank_pi]
  obtain ⟨f, hf⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hinj
      fun a => ℓ (exponentWord b a.1)
  refine ⟨f.1, hagree f ℓ hℓ hf, fun g hg => sub_eq_zero.1 ?_⟩
  exact eq_zero_of_forall_pairing_eq_zero hdeg hpos hδ fun u => by
    rw [map_sub, LinearMap.sub_apply, hg, hagree f ℓ hℓ hf, sub_self]

end Kernel

/-! ### The exponential -/

/-- The Leibniz rule for iterated derivations. -/
theorem iterate_mul (D : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (k : ℕ)
    (f g : MvPolynomial σ K) :
    D^[k] (f * g) = ∑ ij ∈ Finset.antidiagonal k, k.choose ij.1 • (D^[ij.1] f * D^[ij.2] g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (fun i j => D^[i] f * D^[j] g) k]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz,
      smul_add, Finset.sum_add_distrib, smul_eq_mul, mul_comm (D^[_] g)]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_)
    rw [k.choose_symm_of_eq_add (Finset.mem_antidiagonal.1 hij).symm, mul_comm]

variable (ρ h) in
/-- The exponential of `x` at the origin, as a point of the polynomial ring. -/
def expEval (x : n) : MvPolynomial σ K →ₐ[K] K :=
  aeval fun j => ∑ k ∈ Finset.range (h j + 1),
    (k.factorial : K)⁻¹ * pairing ρ (X j) (UniversalEnvelopingAlgebra.ι K x ^ k)

variable [Fintype σ] [CharZero K]
  (hdeg : ∀ i j, ∀ a ∈ (ρ (b i) (X j)).support, Finsupp.weight h a + h i ≤ h j)
  (hpos : ∀ i, 0 < h i)

include hdeg hpos

/-- The exponential is `f ↦ ∑ k, ⟨f, x ^ k⟩ / k!`. -/
theorem expEval_apply (x : n) {N : ℕ} {f : MvPolynomial σ K} (hf : f ∈ shiftDegLE K h 0 N) :
    expEval ρ h x f = ∑ k ∈ Finset.range (N + 1),
      (k.factorial : K)⁻¹ * pairing ρ f (UniversalEnvelopingAlgebra.ι K x ^ k) := by
  set c : ℕ → MvPolynomial σ K → K := fun k g =>
    (k.factorial : K)⁻¹ * constantCoeff ((ρ x)^[k] g) with hc
  have hcX : ∀ j k, h j < k → c k (X j) = 0 := fun j k hk => by
    have := pairing_ι_pow_eq_zero hdeg hpos (X_mem_shiftDegLE h j) hk x
    rw [pairing_ι_pow] at this
    simp [hc, this]
  let Q : MvPolynomial σ K →ₐ[K] Polynomial K :=
    aeval fun j => ∑ k ∈ Finset.range (h j + 1), Polynomial.monomial k (c k (X j))
  have hQX : ∀ j k, (Q (X j)).coeff k = c k (X j) := fun j k => by
    simp only [Q, aeval_X, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hk
    · rfl
    · exact (hcX j k (by omega)).symm
  have hQ : ∀ g k, (Q g).coeff k = c k g := fun g => by
    induction g using MvPolynomial.induction_on with
    | C r =>
      intro k
      cases k with
      | zero => simp [hc]
      | succ k =>
        have : (ρ x)^[k + 1] (C r) = 0 := by
          rw [Function.iterate_succ_apply, derivation_C]
          exact Function.iterate_fixed (map_zero _) k
        simp [hc, this]
    | add p q hp hq =>
      intro k
      simp [hc, hp, hq, map_add, Polynomial.coeff_add, iterate_map_add, mul_add]
    | mul_X p j hp =>
      intro k
      rw [map_mul, Polynomial.coeff_mul]
      simp only [hp, hQX, hc]
      rw [iterate_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨i, l⟩ hil => ?_
      have hkil : k = i + l := (Finset.mem_antidiagonal.1 hil).symm
      subst hkil
      have hne : ∀ m : ℕ, (m.factorial : K) ≠ 0 := fun m => by
        exact_mod_cast m.factorial_ne_zero
      rw [map_nsmul, nsmul_eq_mul, map_mul, Nat.cast_choose K (Nat.le_add_right i l),
        Nat.add_sub_cancel_left]
      field_simp [hne]
  have hev : (Polynomial.aeval (1 : K)).comp Q = expEval ρ h x := algHom_ext fun j => by
    simp [Q, expEval, hc, pairing_ι_pow, Polynomial.eval_finsetSum,
      -UniversalEnvelopingAlgebra.ι_apply]
  have hdegQ : (Q f).natDegree ≤ N := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    rw [hQ]
    have := pairing_ι_pow_eq_zero hdeg hpos hf hk x
    rw [pairing_ι_pow] at this
    simp [hc, this]
  rw [← hev, AlgHom.comp_apply, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdegQ)]
  simp [hQ, hc, pairing_ι_pow, -UniversalEnvelopingAlgebra.ι_apply]

/-! ### Matrix coefficients -/

section Representation

variable {V : Type*} [AddCommGroup V] [Module K V] (τ : n →ₗ⁅K⁆ Module.End K V) {M : ℕ}
  (hτ : ∀ l : List σ, M < (l.map h).sum → (l.map fun i => τ (b i)).prod = 0)

include hτ

omit hdeg [CharZero K] in
/-- In a representation killed by the words of weight above `M` the operators are nilpotent. -/
theorem pow_eq_zero_of_words {k : ℕ} (hk : M < k) (x : n) : τ x ^ k = 0 := by
  suffices key : ∀ (k : ℕ) (l : List σ), M < (l.map h).sum + k →
      τ x ^ k * (l.map fun i => τ (b i)).prod = 0 by
    simpa using key k [] (by simpa using hk)
  intro k
  induction k with
  | zero => exact fun l hl => by rw [pow_zero, one_mul, hτ l (by omega)]
  | succ k ih =>
    intro l hl
    rw [pow_succ, mul_assoc]
    nth_rw 2 [← b.sum_repr x]
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, smul_mul_assoc, mul_smul_comm]
    have h' := ih (i :: l) (by have := hpos i; simp only [List.map_cons, List.sum_cons]; omega)
    rw [List.map_cons, List.prod_cons] at h'
    rw [h', smul_zero]

variable [DecidableEq σ] (hδ : ∀ i j, constantCoeff (ρ (b i) (X j)) = if i = j then 1 else 0)

include hδ

/-- The matrix coefficients of the exponential in such a representation are polynomials, which
pair with the enveloping algebra by the matrix coefficients of the representation. -/
theorem exists_expEval_eq_coefficient (φ : Module.Dual K V) (v : V) :
    ∃ f, (∀ x : n, expEval ρ h x f =
      φ (∑ k ∈ Finset.range (M + 1), (k.factorial : K)⁻¹ • (τ x ^ k) v)) ∧
        ∀ u, pairing ρ f u = φ (UniversalEnvelopingAlgebra.lift K τ u v) := by
  let T := UniversalEnvelopingAlgebra.lift K τ
  let ℓ : UniversalEnvelopingAlgebra K n →ₗ[K] K :=
    φ ∘ₗ (LinearMap.applyₗ v) ∘ₗ T.toLinearMap
  obtain ⟨f, hf, -⟩ := existsUnique_pairing_eq hdeg hpos hδ ℓ (M := M) fun l hl => by
    simp [ℓ, T, map_list_prod, List.map_map, Function.comp_def,
      UniversalEnvelopingAlgebra.lift_ι_apply, hτ l hl, -UniversalEnvelopingAlgebra.ι_apply]
  refine ⟨f, fun x => ?_, fun u => LinearMap.congr_fun hf u⟩
  have hN : f ∈ shiftDegLE K h 0 (max M (f.support.sup (Finsupp.weight h))) :=
    shiftDegLE_le (by omega) (mem_shiftDegLE_self h f)
  rw [expEval_apply hdeg hpos x hN, map_sum]
  have hval : ∀ k, pairing ρ f (UniversalEnvelopingAlgebra.ι K x ^ k) = φ ((τ x ^ k) v) :=
    fun k => by
      rw [hf]
      simp [ℓ, T, map_pow, UniversalEnvelopingAlgebra.lift_ι_apply,
        -UniversalEnvelopingAlgebra.ι_apply]
  simp only [hval, map_smul, smul_eq_mul]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_).symm
  rw [pow_eq_zero_of_words hpos τ hτ (by simpa using hk) x, LinearMap.zero_apply, map_zero,
    mul_zero]

end Representation

omit [CharZero K] in
/-- `ρ x` only depends on the coordinates of weight at most `m` on polynomials of weight at
most `m`. -/
theorem iterate_congr {m : ℕ} {x y : n} (hxy : ∀ i, h i ≤ m → b.repr x i = b.repr y i) (k : ℕ)
    {f : MvPolynomial σ K} (hf : f ∈ shiftDegLE K h 0 m) : (ρ x)^[k] f = (ρ y)^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    have hg := iterate_mem_shiftDegLE hdeg hpos hf x k
    generalize (ρ x)^[k] f = g at hg ⊢
    rw [← b.sum_repr x, ← b.sum_repr y, map_sum, map_sum, ← Derivation.coeFnAddMonoidHom_apply,
      ← Derivation.coeFnAddMonoidHom_apply, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Derivation.coeFnAddMonoidHom_apply, map_smul, Derivation.smul_apply]
    by_cases hi : h i ≤ m
    · rw [hxy i hi]
    · rw [eq_zero_of_mem_shiftDegLE_of_lt (apply_basis_mem_shiftDegLE hdeg hg i) (by omega),
        smul_zero, smul_zero]

variable [DecidableEq σ] (hδ : ∀ i j, constantCoeff (ρ (b i) (X j)) = if i = j then 1 else 0)

include hδ

omit [CharZero K] in
/-- The exponential in coordinates is unitriangular. -/
theorem expEval_X_sub_congr {x y : n} {j : σ}
    (hxy : ∀ i, h i < h j → b.repr x i = b.repr y i) :
    expEval ρ h x (X j) - b.repr x j = expEval ρ h y (X j) - b.repr y j := by
  have h₁ : ∀ z : n, constantCoeff (ρ z (X j)) = b.repr z j := fun z => by
    conv_lhs => rw [← b.sum_repr z, map_sum]
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply, map_sum]
    simp [Derivation.coeFnAddMonoidHom_apply, hδ, smul_eq_C_mul]
  obtain ⟨c, hc⟩ : ∃ c : K, ρ x (X j) = ρ y (X j) + C c := by
    refine ⟨∑ i, (b.repr x i - b.repr y i) * (if i = j then 1 else 0), ?_⟩
    rw [← sub_eq_iff_eq_add', ← Derivation.sub_apply, ← map_sub]
    conv_lhs => rw [← b.sum_repr (x - y), map_sum]
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Derivation.coeFnAddMonoidHom_apply, map_smul, Derivation.smul_apply, map_sub,
      Finsupp.sub_apply]
    by_cases hi : h i < h j
    · simp [hxy i hi]
    · rw [apply_basis_X_eq_C hdeg hpos hδ (by omega), smul_eq_C_mul, ← C_mul]
  have hrest : ∀ k, (ρ x)^[k + 2] (X j) = (ρ y)^[k + 2] (X j) := fun k => by
    rw [Function.iterate_succ_apply (n := k + 1), Function.iterate_succ_apply (n := k + 1), hc,
      iterate_map_add, Function.iterate_succ_apply (x := C c), derivation_C,
      Function.iterate_fixed (map_zero _), add_zero]
    refine iterate_congr hdeg hpos (m := h j - 1) (fun i hi => hxy i ?_) (k + 1)
      (shiftDegLE_le ?_ (apply_mem_shiftDegLE hdeg hpos (X_mem_shiftDegLE h j) y))
    · have := hpos j; omega
    · have := hpos j; omega
  obtain ⟨d, hd⟩ : ∃ d, h j = d + 1 := ⟨h j - 1, by have := hpos j; omega⟩
  have hrest' : ∀ k, (ρ x)^[k] (ρ x (ρ x (X j))) = (ρ y)^[k] (ρ y (ρ y (X j))) := fun k => by
    simpa [Function.iterate_succ_apply] using hrest k
  simp [expEval, hd, Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ' _ d, pairing_ι_pow,
    hrest', h₁, -UniversalEnvelopingAlgebra.ι_apply]

omit [CharZero K] in
/-- The exponential is a bijection of the Lie algebra onto the points of the polynomial ring. -/
theorem bijective_expEval : Function.Bijective (expEval ρ h) := by
  have step : ∀ {x y : n} {j : σ}, (∀ i, h i < h j → b.repr x i = b.repr y i) →
      expEval ρ h x (X j) - b.repr x j = expEval ρ h y (X j) - b.repr y j :=
    expEval_X_sub_congr hdeg hpos hδ
  constructor
  · intro x y hxy
    refine b.repr.injective (Finsupp.ext fun j => ?_)
    suffices key : ∀ m, ∀ j, h j = m → b.repr x j = b.repr y j from key _ j rfl
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j hj
      have := step fun i hi => ih (h i) (hj ▸ hi) i rfl
      rw [hxy] at this
      exact sub_right_injective this
  · intro χ
    suffices key : ∀ m, ∃ x : n, ∀ j, h j < m → expEval ρ h x (X j) = χ (X j) by
      obtain ⟨x, hx⟩ := key (Finset.univ.sup h + 1)
      exact ⟨x, algHom_ext fun j => hx j (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j)))⟩
    intro m
    induction m with
    | zero => exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨x, hx⟩ := ih
      set y := b.equivFun.symm fun j =>
        if h j = m then χ (X j) - (expEval ρ h x (X j) - b.repr x j) else b.repr x j with hy
      have hy' : ∀ j, b.repr y j =
          if h j = m then χ (X j) - (expEval ρ h x (X j) - b.repr x j) else b.repr x j :=
        fun j => by rw [hy, ← b.equivFun_apply, LinearEquiv.apply_symm_apply]
      refine ⟨y, fun j hj => ?_⟩
      have := step (x := y) (y := x) (j := j) fun i hi => by
        rw [hy', if_neg (by omega)]
      rw [hy'] at this
      split_ifs at this with hjm
      · linear_combination this
      · rw [sub_left_inj] at this
        rw [this, hx j (by omega)]

/-- A polynomial vanishing at all exponentials is zero. -/
theorem eq_zero_of_forall_expEval_eq_zero {f : MvPolynomial σ K}
    (hf : ∀ x, expEval ρ h x f = 0) : f = 0 := by
  have : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  refine MvPolynomial.funext fun v => ?_
  obtain ⟨x, hx⟩ := (bijective_expEval hdeg hpos hδ).2 (aeval v)
  rw [map_zero, ← hf x, hx, aeval_eq_eval]

end DerivationPairing

end
